export const WORKSPACE_SCHEMA_SQL = `
CREATE TABLE IF NOT EXISTS workspace_state (
  workspace_id TEXT PRIMARY KEY,
  status TEXT NOT NULL,
  quota_limit INTEGER NOT NULL,
  quota_used INTEGER NOT NULL
);

CREATE TABLE IF NOT EXISTS idempotency_keys (
  workspace_id TEXT NOT NULL,
  idem_key TEXT NOT NULL,
  created_at TEXT NOT NULL,
  PRIMARY KEY (workspace_id, idem_key)
);
`;

export const SELECT_WORKSPACE_SQL = `
SELECT workspace_id, status, quota_limit, quota_used
FROM workspace_state
WHERE workspace_id = ?1
`;
