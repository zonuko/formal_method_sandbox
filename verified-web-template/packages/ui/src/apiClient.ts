import { ErrorResponseSchema, WorkspaceSnapshotSchema, type WorkspaceSnapshot } from "@app/shared";

export type ApiOutcome = { ok: true; snapshot: WorkspaceSnapshot } | { ok: false; error: string };

export async function fetchWorkspace(): Promise<WorkspaceSnapshot> {
  const res = await fetch("/api/workspace");
  return WorkspaceSnapshotSchema.parse(await res.json());
}

export async function postWorkspace(
  endpoint: string,
  payload?: Record<string, unknown>,
): Promise<ApiOutcome> {
  const res = await fetch(`/api/workspace/${endpoint}`, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: payload ? JSON.stringify(payload) : "{}",
  });
  const body: unknown = await res.json();
  if (!res.ok) {
    const parsed = ErrorResponseSchema.safeParse(body);
    return { ok: false, error: parsed.success ? parsed.data.error : `HTTP_${res.status}` };
  }
  return { ok: true, snapshot: WorkspaceSnapshotSchema.parse(body) };
}
