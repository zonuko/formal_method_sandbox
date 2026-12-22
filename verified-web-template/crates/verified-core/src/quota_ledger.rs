use vstd::prelude::*;

verus! {

/// JS Number.MAX_SAFE_INTEGER (2^53 - 1) for safe TS <-> WASM numeric boundary.
pub const MAX_SAFE_JS_INT: u64 = 9_007_199_254_740_991;

/// Maximum allowed quota/balance limit (10^15 < MAX_SAFE_JS_INT).
pub const MAX_QUOTA_LIMIT: u64 = 1_000_000_000_000_000;

#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuotaError {
    InvalidAmount,
    LimitExceeded,
    InsufficientRemaining,
    InsufficientUsed,
}

/// Generic conservation ledger (usable as quota, inventory, credits, or capacity).
/// Invariant: `used + remaining == limit <= MAX_QUOTA_LIMIT <= MAX_SAFE_JS_INT`.
#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QuotaLedger {
    pub limit: u64,
    pub used: u64,
    pub remaining: u64,
}

#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QuotaAudit {
    pub limit: u64,
    pub used: u64,
    pub remaining: u64,
    pub conservation_holds: bool,
    pub js_safe_integer_holds: bool,
}

impl QuotaLedger {
    pub open spec fn inv(&self) -> bool {
        &&& self.limit <= MAX_QUOTA_LIMIT
        &&& MAX_QUOTA_LIMIT <= MAX_SAFE_JS_INT
        &&& (self.used as int) + (self.remaining as int) == (self.limit as int)
    }

    pub open spec fn same_state(&self, other: &Self) -> bool {
        &&& self.limit == other.limit
        &&& self.used == other.used
        &&& self.remaining == other.remaining
    }

    pub fn try_new(limit: u64) -> (res: Result<Self, QuotaError>)
        ensures
            limit > MAX_QUOTA_LIMIT ==> res == Err::<Self, QuotaError>(QuotaError::LimitExceeded),
            match res {
                Ok(l) => l.inv() && l.limit == limit && l.used == 0 && l.remaining == limit,
                Err(_) => true,
            },
    {
        if limit > MAX_QUOTA_LIMIT {
            return Err(QuotaError::LimitExceeded);
        }
        Ok(QuotaLedger {
            limit,
            used: 0,
            remaining: limit,
        })
    }

    pub fn reserve(&mut self, amount: u64) -> (res: Result<(), QuotaError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).limit == old(self).limit,
            match res {
                Ok(()) => {
                    amount > 0
                        && final(self).used as int == old(self).used as int + amount as int
                        && final(self).remaining as int
                            == old(self).remaining as int - amount as int
                }
                Err(_) => final(self).same_state(old(self)),
            },
    {
        if amount == 0 {
            return Err(QuotaError::InvalidAmount);
        }
        if amount > self.remaining {
            return Err(QuotaError::InsufficientRemaining);
        }
        self.used = self.used + amount;
        self.remaining = self.remaining - amount;
        Ok(())
    }

    pub fn release(&mut self, amount: u64) -> (res: Result<(), QuotaError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).limit == old(self).limit,
            match res {
                Ok(()) => {
                    amount > 0
                        && final(self).used as int == old(self).used as int - amount as int
                        && final(self).remaining as int
                            == old(self).remaining as int + amount as int
                }
                Err(_) => final(self).same_state(old(self)),
            },
    {
        if amount == 0 {
            return Err(QuotaError::InvalidAmount);
        }
        if amount > self.used {
            return Err(QuotaError::InsufficientUsed);
        }
        self.used = self.used - amount;
        self.remaining = self.remaining + amount;
        Ok(())
    }

    pub fn audit(&self) -> (res: QuotaAudit)
        requires
            self.inv(),
        ensures
            res.conservation_holds,
            res.js_safe_integer_holds,
    {
        QuotaAudit {
            limit: self.limit,
            used: self.used,
            remaining: self.remaining,
            conservation_holds: self.used + self.remaining == self.limit,
            js_safe_integer_holds: self.limit <= MAX_SAFE_JS_INT,
        }
    }
}

/// Preview whether a reservation amount can fit into current remaining capacity.
pub fn preview_reserve_checked(remaining: u64, amount: u64) -> (res: Result<u64, QuotaError>)
    requires
        remaining <= MAX_QUOTA_LIMIT,
    ensures
        amount == 0 ==> res == Err::<u64, QuotaError>(QuotaError::InvalidAmount),
        (amount > 0 && amount > remaining) ==> res == Err::<u64, QuotaError>(
            QuotaError::InsufficientRemaining,
        ),
        match res {
            Ok(after) => after as int == remaining as int - amount as int,
            Err(_) => true,
        },
{
    if amount == 0 {
        return Err(QuotaError::InvalidAmount);
    }
    if amount > remaining {
        return Err(QuotaError::InsufficientRemaining);
    }
    Ok(remaining - amount)
}

} // verus!
