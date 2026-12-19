import {
  ActionErrorResponseSchema,
  EventStateResponseSchema,
  type EventStateResponse,
} from "@ticket-escrow/shared";

export type ApiOutcome = { ok: true; state: EventStateResponse } | { ok: false; error: string };

async function requestJson(url: string, init?: RequestInit): Promise<ApiOutcome> {
  const response = await fetch(url, init);
  const body: unknown = await response.json();
  if (!response.ok) {
    const errParsed = ActionErrorResponseSchema.safeParse(body);
    return {
      ok: false,
      error: errParsed.success ? errParsed.data.error : `HTTP_${response.status}`,
    };
  }
  return { ok: true, state: EventStateResponseSchema.parse(body) };
}

export async function fetchEventState(): Promise<EventStateResponse> {
  const res = await fetch("/api/event");
  const body: unknown = await res.json();
  return EventStateResponseSchema.parse(body);
}

export async function postSeatAction(
  seatIdx: number,
  endpoint: string,
  payload: Record<string, unknown>,
): Promise<ApiOutcome> {
  return requestJson(`/api/seats/${seatIdx}/${endpoint}`, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify(payload),
  });
}

export async function postResetEvent(): Promise<EventStateResponse> {
  const res = await fetch("/api/event/reset", { method: "POST" });
  const body: unknown = await res.json();
  return EventStateResponseSchema.parse(body);
}
