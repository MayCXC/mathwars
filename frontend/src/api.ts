import type {
  ProofNode,
  RowProbeResponse,
  SequentDetail,
  SequentSummary,
  SheetData,
  SolutionsResponse,
} from "./types";

async function requestJson<T>(path: string, init?: RequestInit): Promise<T> {
  const res = await fetch(path, {
    credentials: "include",
    headers: {
      "Content-Type": "application/json",
      ...(init?.headers ?? {}),
    },
    ...init,
  });
  if (!res.ok) {
    const text = await res.text();
    throw new Error(text || `HTTP ${res.status}`);
  }
  return (await res.json()) as T;
}

export async function listSequents(): Promise<SequentSummary[]> {
  const data = await requestJson<{ sequents: SequentSummary[] }>("/api/sequents");
  return data.sequents;
}

export async function getSequent(id: string): Promise<SequentDetail> {
  return requestJson<SequentDetail>(`/api/sequents/${encodeURIComponent(id)}`);
}

export async function getSequentDag(id: string): Promise<{
  root_state_id: string;
  nodes: ProofNode[];
}> {
  return requestJson(`/api/sequents/${encodeURIComponent(id)}/dag`);
}

/**
 * Subscribe to real-time Proof-DAG updates over Server-Sent Events (`/api/sequents/{id}/dag/stream`)
 * so concurrent `/mcp` agent branches and multi-tab transitions stream live without polling.
 */
export function subscribeSequentDag(
  sequentId: string,
  onUpdate: (payload: { sequent_id: string; root_state_id: string; nodes: ProofNode[] }) => void,
): () => void {
  if (typeof EventSource === "undefined") {
    return () => {};
  }
  const url = `/api/sequents/${encodeURIComponent(sequentId)}/dag/stream`;
  const es = new EventSource(url, { withCredentials: true });
  const closeOnUnload = () => es.close();
  if (typeof window !== "undefined") {
    window.addEventListener("beforeunload", closeOnUnload);
  }
  const handler = (ev: MessageEvent) => {
    try {
      const parsed = JSON.parse(String(ev.data)) as {
        sequent_id: string;
        root_state_id: string;
        nodes: ProofNode[];
      };
      if (parsed.sequent_id === sequentId && Array.isArray(parsed.nodes)) {
        onUpdate(parsed);
      }
    } catch {
      // Ignore malformed frames
    }
  };
  es.addEventListener("dag", handler);
  return () => {
    if (typeof window !== "undefined") {
      window.removeEventListener("beforeunload", closeOnUnload);
    }
    es.removeEventListener("dag", handler);
    es.close();
  };
}

export async function stepDag(params: {
  sequentId: string;
  parentStateId: string;
  op: unknown;
  verifyKernel?: boolean;
}): Promise<{
  node: ProofNode;
  nodes: ProofNode[];
  auto_solved: boolean;
  solution_id: string | null;
}> {
  return requestJson("/api/dag/step", {
    method: "POST",
    body: JSON.stringify({
      sequent_id: params.sequentId,
      parent_state_id: params.parentStateId,
      op: params.op,
      verify_kernel: params.verifyKernel ?? true,
    }),
  });
}

export async function expandHoleBranches(params: {
  sequentId: string;
  stateId: string;
  rollouts?: number;
}): Promise<{
  explored_state_ids: string[];
  winning_state_id: string | null;
  nodes: ProofNode[];
}> {
  return requestJson("/api/dag/mcts", {
    method: "POST",
    body: JSON.stringify({
      sequent_id: params.sequentId,
      root_state_id: params.stateId,
      rollouts: params.rollouts ?? 2,
    }),
  });
}

export async function getSolutions(
  sequentId: string,
  axis: "balanced" | "clear" | "clever" = "balanced",
): Promise<SolutionsResponse> {
  return requestJson(
    `/api/sequents/${encodeURIComponent(sequentId)}/solutions?axis=${axis}`,
  );
}

export async function voteSolution(
  solutionId: string,
  axis: "clear" | "clever",
): Promise<void> {
  await requestJson(`/api/solutions/${encodeURIComponent(solutionId)}/vote`, {
    method: "POST",
    body: JSON.stringify({ axis, value: 1.0 }),
  });
}

export async function probeRowDraft(
  params: {
    sequentId: string;
    sheet: SheetData;
    focusCellId: string;
    symbolQuery?: string;
  },
  signal?: AbortSignal,
): Promise<RowProbeResponse> {
  return requestJson<RowProbeResponse>("/api/proof/probe", {
    method: "POST",
    signal,
    body: JSON.stringify({
      sequent_id: params.sequentId,
      sheet: params.sheet,
      focus_cell_id: params.focusCellId,
      symbol_query: params.symbolQuery ?? "",
    }),
  });
}

export async function generateSequent(topicPrompt: string): Promise<SequentSummary> {
  const res = await requestJson<{ published_sequent: SequentSummary | null }>(
    "/api/ai/generate-sequent",
    {
      method: "POST",
      body: JSON.stringify({ topic_prompt: topicPrompt }),
    },
  );
  if (!res.published_sequent) {
    throw new Error("Generated sequent did not pass Lean 4 reference-proof verification.");
  }
  return res.published_sequent;
}
