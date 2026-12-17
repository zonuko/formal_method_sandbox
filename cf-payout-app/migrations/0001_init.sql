-- 同人電子書籍クリエイター売上管理・支払／組戻基盤 (Cloudflare D1 スキーマ)

CREATE TABLE IF NOT EXISTS creators (
    id TEXT PRIMARY KEY,
    display_name TEXT NOT NULL,
    bank_code TEXT NOT NULL,
    branch_code TEXT NOT NULL,
    account_number TEXT NOT NULL,
    account_holder TEXT NOT NULL,
    created_at TEXT NOT NULL DEFAULT (datetime('now'))
);

CREATE TABLE IF NOT EXISTS sales (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    idempotency_key TEXT NOT NULL UNIQUE,
    creator_id TEXT NOT NULL,
    period INTEGER NOT NULL,
    book_title TEXT NOT NULL,
    gross_yen INTEGER NOT NULL,
    platform_fee_yen INTEGER NOT NULL,
    creator_net_yen INTEGER NOT NULL,
    created_at TEXT NOT NULL DEFAULT (datetime('now')),
    FOREIGN KEY (creator_id) REFERENCES creators(id)
);

CREATE TABLE IF NOT EXISTS payout_batches (
    batch_id INTEGER NOT NULL,
    creator_id TEXT NOT NULL,
    gross_payout_yen INTEGER NOT NULL,
    bank_fee_yen INTEGER NOT NULL,
    transfer_amount_yen INTEGER NOT NULL,
    return_fee_yen INTEGER NOT NULL DEFAULT 0,
    refunded_yen INTEGER NOT NULL DEFAULT 0,
    status TEXT NOT NULL,
    note TEXT NOT NULL DEFAULT '',
    updated_at TEXT NOT NULL DEFAULT (datetime('now')),
    PRIMARY KEY (creator_id, batch_id),
    FOREIGN KEY (creator_id) REFERENCES creators(id)
);

-- 初期デモデータ（同人サークル 2 組）
INSERT OR IGNORE INTO creators (id, display_name, bank_code, branch_code, account_number, account_holder) VALUES
    ('circle-alice', 'アリス書房（技術同人）', '0001', '101', '1234567', 'アリスショボウ'),
    ('circle-bob',   'ボブ製作所（数学マンガ）', '0005', '202', '7654321', 'ボブセイサクショ');
