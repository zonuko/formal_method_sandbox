use vstd::prelude::*;

verus! {

/// Generic resource lifecycle state machine.
/// Replace or extend these states with your application's core domain workflow.
#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ItemStatus {
    Draft,
    Active,
    Archived,
}

/// Generic actor role for authorization checks.
#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ActorRole {
    Owner,
    Admin,
    Outsider,
}

/// Generic lifecycle actions.
#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WorkflowAction {
    Publish,
    Archive,
}

pub open spec fn is_terminal_status_spec(status: ItemStatus) -> bool {
    match status {
        ItemStatus::Archived => true,
        ItemStatus::Draft | ItemStatus::Active => false,
    }
}

pub fn is_terminal_status(status: ItemStatus) -> (res: bool)
    ensures
        res == is_terminal_status_spec(status),
{
    match status {
        ItemStatus::Archived => true,
        ItemStatus::Draft | ItemStatus::Active => false,
    }
}

/// Single source of truth for state transitions and role authorization.
pub open spec fn next_workflow_state_spec(
    status: ItemStatus,
    role: ActorRole,
    action: WorkflowAction,
) -> Option<ItemStatus> {
    match (status, role, action) {
        (ItemStatus::Draft, ActorRole::Owner, WorkflowAction::Publish) => Some(ItemStatus::Active),
        (ItemStatus::Draft, ActorRole::Admin, WorkflowAction::Publish) => Some(ItemStatus::Active),
        (ItemStatus::Active, ActorRole::Owner, WorkflowAction::Archive) => {
            Some(ItemStatus::Archived)
        }
        (ItemStatus::Active, ActorRole::Admin, WorkflowAction::Archive) => {
            Some(ItemStatus::Archived)
        }
        _ => None,
    }
}

pub fn authorize_workflow(
    status: ItemStatus,
    role: ActorRole,
    action: WorkflowAction,
) -> (res: Option<ItemStatus>)
    ensures
        res == next_workflow_state_spec(status, role, action),
        is_terminal_status_spec(status) ==> res.is_none(),
        role == ActorRole::Outsider ==> res.is_none(),
{
    match (status, role, action) {
        (ItemStatus::Draft, ActorRole::Owner, WorkflowAction::Publish) => Some(ItemStatus::Active),
        (ItemStatus::Draft, ActorRole::Admin, WorkflowAction::Publish) => Some(ItemStatus::Active),
        (ItemStatus::Active, ActorRole::Owner, WorkflowAction::Archive) => {
            Some(ItemStatus::Archived)
        }
        (ItemStatus::Active, ActorRole::Admin, WorkflowAction::Archive) => {
            Some(ItemStatus::Archived)
        }
        _ => None,
    }
}

/// Theorem 1: Archived is an absorbing terminal state.
pub proof fn lemma_archived_is_absorbing(role: ActorRole, action: WorkflowAction)
    ensures
        next_workflow_state_spec(ItemStatus::Archived, role, action).is_none(),
{
}

/// Theorem 2: Outsider cannot perform any transition.
pub proof fn lemma_outsider_denied(status: ItemStatus, action: WorkflowAction)
    ensures
        next_workflow_state_spec(status, ActorRole::Outsider, action).is_none(),
{
}

} // verus!
