use serde::{Deserialize, Serialize};

/// 振込データ（全銀風 CSV）の 1 明細行
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PayoutExportRow {
    pub batch_id: u64,
    pub creator_id: String,
    pub bank_code: String,
    pub branch_code: String,
    pub account_number: String,
    pub account_holder: String,
    pub transfer_amount_yen: u64,
}

/// 振込用 CSV を生成する（ヘッダ＋明細＋合計検算行）
pub fn build_payout_csv(rows: &[PayoutExportRow]) -> String {
    let mut out = String::from(
        "batch_id,creator_id,bank_code,branch_code,account_number,account_holder,transfer_amount_yen\n",
    );
    let mut total: u64 = 0;
    for r in rows {
        total = total.saturating_add(r.transfer_amount_yen);
        out.push_str(&format!(
            "{},{},{},{},{},{},{}\n",
            r.batch_id,
            sanitize_csv(&r.creator_id),
            sanitize_csv(&r.bank_code),
            sanitize_csv(&r.branch_code),
            sanitize_csv(&r.account_number),
            sanitize_csv(&r.account_holder),
            r.transfer_amount_yen
        ));
    }
    out.push_str(&format!("TOTAL,,,,,,{}\n", total));
    out
}

/// 証明書検証（Result Checking）風の CSV 検算器：
/// 生成された振込 CSV の各行金額の合計が、期待する確定振込合計額と 1 円単位で一致するか検証する
pub fn verify_payout_csv_total(csv: &str, expected_total_yen: u64) -> bool {
    let mut lines = csv.lines();
    let Some(header) = lines.next() else {
        return false;
    };
    if header != "batch_id,creator_id,bank_code,branch_code,account_number,account_holder,transfer_amount_yen" {
        return false;
    }

    let mut sum: u64 = 0;
    let mut saw_trailer = false;
    for line in lines {
        if saw_trailer {
            return false;
        }
        let cols: Vec<&str> = line.split(',').collect();
        if cols.len() != 7 {
            return false;
        }
        let Ok(amt) = cols[6].parse::<u64>() else {
            return false;
        };
        if cols[0] == "TOTAL" {
            if amt != sum || amt != expected_total_yen {
                return false;
            }
            saw_trailer = true;
        } else {
            let Some(next_sum) = sum.checked_add(amt) else {
                return false;
            };
            sum = next_sum;
        }
    }
    saw_trailer && sum == expected_total_yen
}

fn sanitize_csv(s: &str) -> String {
    s.replace([',', '\n', '\r'], " ")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_csv_export_and_verify() {
        let rows = vec![
            PayoutExportRow {
                batch_id: 1,
                creator_id: "circle-alice".into(),
                bank_code: "0001".into(),
                branch_code: "101".into(),
                account_number: "1234567".into(),
                account_holder: "アリスドウジン".into(),
                transfer_amount_yen: 1480,
            },
            PayoutExportRow {
                batch_id: 2,
                creator_id: "circle-bob".into(),
                bank_code: "0005".into(),
                branch_code: "202".into(),
                account_number: "7654321".into(),
                account_holder: "ボブサークル".into(),
                transfer_amount_yen: 8780,
            },
        ];
        let csv = build_payout_csv(&rows);
        assert!(verify_payout_csv_total(&csv, 1480 + 8780));
        assert!(!verify_payout_csv_total(&csv, 9999));
    }
}
