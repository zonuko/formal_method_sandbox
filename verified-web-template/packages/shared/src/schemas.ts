import { z } from "zod";

export const MAX_SAFE_JS_INT = 9_007_199_254_740_991;
export const MAX_QUOTA_LIMIT = 1_000_000_000_000_000;

export const ItemStatusSchema = z.enum(["Draft", "Active", "Archived"]);
export type ItemStatus = z.infer<typeof ItemStatusSchema>;

export const ActorRoleSchema = z.enum(["Owner", "Admin", "Outsider"]);
export type ActorRole = z.infer<typeof ActorRoleSchema>;

export const WorkflowActionSchema = z.enum(["Publish", "Archive"]);
export type WorkflowAction = z.infer<typeof WorkflowActionSchema>;

export const QuotaAuditSchema = z.object({
  limit: z.number().int().nonnegative().max(MAX_SAFE_JS_INT),
  used: z.number().int().nonnegative().max(MAX_SAFE_JS_INT),
  remaining: z.number().int().nonnegative().max(MAX_SAFE_JS_INT),
  conservation_holds: z.boolean(),
  js_safe_integer_holds: z.boolean(),
});
export type QuotaAudit = z.infer<typeof QuotaAuditSchema>;

export const WorkspaceSnapshotSchema = z.object({
  status: ItemStatusSchema,
  audit: QuotaAuditSchema,
  appliedIdempotencyKeys: z.array(z.string()),
});
export type WorkspaceSnapshot = z.infer<typeof WorkspaceSnapshotSchema>;

export const ErrorResponseSchema = z.object({
  ok: z.literal(false),
  error: z.string(),
});

export const TransitionBodySchema = z.object({
  role: ActorRoleSchema,
  action: WorkflowActionSchema,
});

export const QuotaOpBodySchema = z.object({
  amount: z.number().int().positive().max(MAX_QUOTA_LIMIT),
  idempotencyKey: z.string().min(1).max(128),
});
