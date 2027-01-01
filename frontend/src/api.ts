import type {
  ProofNode,
  SequentDetail,
  SequentSummary,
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

export async function generateSequent(topicPrompt: string): Promise<SequentSummary> {
  const res = await requestJson<{ sequent: SequentSummary }>(
    "/api/ai/generate-sequent",
    {
      method: "POST",
      body: JSON.stringify({ topic_prompt: topicPrompt }),
    },
  );
  return res.sequent;
}
