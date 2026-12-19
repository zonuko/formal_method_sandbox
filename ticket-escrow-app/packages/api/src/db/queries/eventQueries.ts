export const EVENT_SCHEMA_SQL = `
CREATE TABLE IF NOT EXISTS events (
  event_id TEXT PRIMARY KEY,
  name TEXT NOT NULL,
  total_buyer_paid INTEGER NOT NULL DEFAULT 0,
  escrow_held INTEGER NOT NULL DEFAULT 0,
  organizer_payable INTEGER NOT NULL DEFAULT 0,
  platform_fee_total INTEGER NOT NULL DEFAULT 0,
  seller_payout_total INTEGER NOT NULL DEFAULT 0,
  refunded_total INTEGER NOT NULL DEFAULT 0
);

CREATE TABLE IF NOT EXISTS seats (
  event_id TEXT NOT NULL,
  seat_idx INTEGER NOT NULL,
  seat_id INTEGER NOT NULL,
  label TEXT NOT NULL,
  tier TEXT NOT NULL,
  face_price INTEGER NOT NULL,
  status TEXT NOT NULL,
  owner_id INTEGER NOT NULL DEFAULT 0,
  paid_amount INTEGER NOT NULL DEFAULT 0,
  listed_price INTEGER NOT NULL DEFAULT 0,
  PRIMARY KEY (event_id, seat_idx)
);

CREATE TABLE IF NOT EXISTS idempotency_keys (
  event_id TEXT NOT NULL,
  idem_key TEXT NOT NULL,
  created_at TEXT NOT NULL,
  PRIMARY KEY (event_id, idem_key)
);
`;

export const SELECT_EVENT_SEATS_SQL = `
SELECT seat_idx, seat_id, label, tier, face_price, status, owner_id, paid_amount, listed_price
FROM seats
WHERE event_id = ?1
ORDER BY seat_idx ASC
`;
