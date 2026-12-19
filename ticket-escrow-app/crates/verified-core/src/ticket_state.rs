use vstd::prelude::*;

verus! {

/// チケット座席の状態機械（終端状態は CheckedIn / Refunded）。
#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SeatStatus {
    /// 空席（購入・仮押さえ可能）
    Available,
    /// 仮押さえ中（決済確定待ち・タイムアウト対象）
    Held,
    /// 発券済み（有効チケット・エスクロー留保中）
    Issued,
    /// 公式リセール出品中（原価はエスクロー留保継続）
    ListedForResale,
    /// 会場入場済み（終端状態・主催者配分確定）
    CheckedIn,
    /// 返金・無効化済み（終端状態）
    Refunded,
}

/// チケット操作時のアクターの立場。
#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TicketActorRole {
    /// 空席または公式リセールを購入しようとする第三者
    Buyer,
    /// 現在の仮押さえ者・チケット保有者本人
    Holder,
    /// イベント主催者・入場ゲートスタッフ
    Organizer,
    /// タイムアウト期限切れを解放するシステム
    System,
    /// 権限のない部外者
    Outsider,
}

/// チケットに対して実行可能な業務アクション。
#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TicketAction {
    Hold,
    ExpireHold,
    ReleaseHold,
    ConfirmPurchase,
    ListForResale,
    CancelResale,
    BuyResale,
    CheckIn,
    Refund,
}

/// 仕様関数: 終端状態判定。
pub open spec fn is_terminal_seat_spec(status: SeatStatus) -> bool {
    match status {
        SeatStatus::CheckedIn | SeatStatus::Refunded => true,
        SeatStatus::Available
        | SeatStatus::Held
        | SeatStatus::Issued
        | SeatStatus::ListedForResale => false,
    }
}

/// 実行用: 終端状態判定。
pub fn is_terminal_seat(status: SeatStatus) -> (res: bool)
    ensures
        res == is_terminal_seat_spec(status),
{
    match status {
        SeatStatus::CheckedIn | SeatStatus::Refunded => true,
        SeatStatus::Available
        | SeatStatus::Held
        | SeatStatus::Issued
        | SeatStatus::ListedForResale => false,
    }
}

/// 仕様関数: エスクロー口座に原価が留保されている状態か。
pub open spec fn is_escrow_active_spec(status: SeatStatus) -> bool {
    match status {
        SeatStatus::Issued | SeatStatus::ListedForResale => true,
        SeatStatus::Available
        | SeatStatus::Held
        | SeatStatus::CheckedIn
        | SeatStatus::Refunded => false,
    }
}

/// 実行用: エスクロー留保中判定。
pub fn is_escrow_active(status: SeatStatus) -> (res: bool)
    ensures
        res == is_escrow_active_spec(status),
{
    match status {
        SeatStatus::Issued | SeatStatus::ListedForResale => true,
        SeatStatus::Available
        | SeatStatus::Held
        | SeatStatus::CheckedIn
        | SeatStatus::Refunded => false,
    }
}

/// 仕様関数: アクター ID・主催者フラグ・システムフラグ・保有者 ID から立場を解決する。
/// 重要: 保有者本人（`actor_id == owner_id && owner_id != 0`）は必ず `Holder` となり、
/// 自分の出品チケットを `Buyer` として自己購入することは構造的にできない。
pub open spec fn resolve_ticket_role_spec(
    owner_id: u64,
    actor_id: u64,
    is_organizer: bool,
    is_system: bool,
) -> TicketActorRole {
    if is_system {
        TicketActorRole::System
    } else if is_organizer {
        TicketActorRole::Organizer
    } else if actor_id == 0 {
        TicketActorRole::Outsider
    } else if owner_id != 0 && actor_id == owner_id {
        TicketActorRole::Holder
    } else {
        TicketActorRole::Buyer
    }
}

/// 実行用: アクターの立場解決。
pub fn resolve_ticket_role(
    owner_id: u64,
    actor_id: u64,
    is_organizer: bool,
    is_system: bool,
) -> (res: TicketActorRole)
    ensures
        res == resolve_ticket_role_spec(owner_id, actor_id, is_organizer, is_system),
        (!is_system && !is_organizer && owner_id != 0 && actor_id == owner_id) ==> res
            == TicketActorRole::Holder,
        (!is_system && !is_organizer && actor_id == 0) ==> res == TicketActorRole::Outsider,
{
    if is_system {
        TicketActorRole::System
    } else if is_organizer {
        TicketActorRole::Organizer
    } else if actor_id == 0 {
        TicketActorRole::Outsider
    } else if owner_id != 0 && actor_id == owner_id {
        TicketActorRole::Holder
    } else {
        TicketActorRole::Buyer
    }
}

/// 仕様関数: チケット状態遷移テーブル（単一の真実源）。
pub open spec fn next_ticket_state_spec(
    status: SeatStatus,
    role: TicketActorRole,
    action: TicketAction,
) -> Option<SeatStatus> {
    match (status, role, action) {
        (SeatStatus::Available, TicketActorRole::Buyer, TicketAction::Hold) => {
            Some(SeatStatus::Held)
        }
        (SeatStatus::Held, TicketActorRole::System, TicketAction::ExpireHold) => {
            Some(SeatStatus::Available)
        }
        (SeatStatus::Held, TicketActorRole::Holder, TicketAction::ReleaseHold) => {
            Some(SeatStatus::Available)
        }
        (SeatStatus::Held, TicketActorRole::Holder, TicketAction::ConfirmPurchase) => {
            Some(SeatStatus::Issued)
        }
        (SeatStatus::Issued, TicketActorRole::Holder, TicketAction::ListForResale) => {
            Some(SeatStatus::ListedForResale)
        }
        (SeatStatus::ListedForResale, TicketActorRole::Holder, TicketAction::CancelResale) => {
            Some(SeatStatus::Issued)
        }
        (SeatStatus::ListedForResale, TicketActorRole::Buyer, TicketAction::BuyResale) => {
            Some(SeatStatus::Issued)
        }
        (SeatStatus::Issued, TicketActorRole::Organizer, TicketAction::CheckIn) => {
            Some(SeatStatus::CheckedIn)
        }
        (SeatStatus::Issued, TicketActorRole::Organizer, TicketAction::Refund) => {
            Some(SeatStatus::Refunded)
        }
        _ => None,
    }
}

/// 実行用: チケット状態遷移の認可・次状態計算。
pub fn authorize_ticket_action(
    status: SeatStatus,
    role: TicketActorRole,
    action: TicketAction,
) -> (res: Option<SeatStatus>)
    ensures
        res == next_ticket_state_spec(status, role, action),
        is_terminal_seat_spec(status) ==> res.is_none(),
        role == TicketActorRole::Outsider ==> res.is_none(),
        (status == SeatStatus::Held && action == TicketAction::CheckIn) ==> res.is_none(),
        (status == SeatStatus::ListedForResale && action == TicketAction::CheckIn)
            ==> res.is_none(),
{
    match (status, role, action) {
        (SeatStatus::Available, TicketActorRole::Buyer, TicketAction::Hold) => {
            Some(SeatStatus::Held)
        }
        (SeatStatus::Held, TicketActorRole::System, TicketAction::ExpireHold) => {
            Some(SeatStatus::Available)
        }
        (SeatStatus::Held, TicketActorRole::Holder, TicketAction::ReleaseHold) => {
            Some(SeatStatus::Available)
        }
        (SeatStatus::Held, TicketActorRole::Holder, TicketAction::ConfirmPurchase) => {
            Some(SeatStatus::Issued)
        }
        (SeatStatus::Issued, TicketActorRole::Holder, TicketAction::ListForResale) => {
            Some(SeatStatus::ListedForResale)
        }
        (SeatStatus::ListedForResale, TicketActorRole::Holder, TicketAction::CancelResale) => {
            Some(SeatStatus::Issued)
        }
        (SeatStatus::ListedForResale, TicketActorRole::Buyer, TicketAction::BuyResale) => {
            Some(SeatStatus::Issued)
        }
        (SeatStatus::Issued, TicketActorRole::Organizer, TicketAction::CheckIn) => {
            Some(SeatStatus::CheckedIn)
        }
        (SeatStatus::Issued, TicketActorRole::Organizer, TicketAction::Refund) => {
            Some(SeatStatus::Refunded)
        }
        _ => None,
    }
}

/// 定理 1: 終端状態（CheckedIn / Refunded）は吸収状態であり、再入場・二重返金・転売は不可能。
pub proof fn lemma_terminal_seat_is_absorbing(
    status: SeatStatus,
    role: TicketActorRole,
    action: TicketAction,
)
    requires
        is_terminal_seat_spec(status),
    ensures
        next_ticket_state_spec(status, role, action).is_none(),
{
}

/// 定理 2: 保有者本人は自己リセール購入できない。
pub proof fn lemma_no_self_resale_purchase(owner_id: u64)
    requires
        owner_id != 0,
    ensures
        next_ticket_state_spec(
            SeatStatus::ListedForResale,
            resolve_ticket_role_spec(owner_id, owner_id, false, false),
            TicketAction::BuyResale,
        ).is_none(),
{
}

/// 定理 3: 未決済（Held）およびリセール出品中（ListedForResale）のまま入場（CheckIn）はできない。
pub proof fn lemma_only_issued_can_checkin(status: SeatStatus, role: TicketActorRole)
    requires
        status != SeatStatus::Issued,
    ensures
        next_ticket_state_spec(status, role, TicketAction::CheckIn).is_none(),
{
}

/// 定理 4: 部外者（Outsider）はいかなる状態遷移も起こせない。
pub proof fn lemma_outsider_cannot_mutate(status: SeatStatus, action: TicketAction)
    ensures
        next_ticket_state_spec(status, TicketActorRole::Outsider, action).is_none(),
{
}

} // verus!
