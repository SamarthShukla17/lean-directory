import TokenSwap

namespace TokenSwap

-- ============================================================
-- Utility lemmas
-- ============================================================

private theorem nat_sq (n : Nat) : n ^ 2 = n * n := by
  simp [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

private theorem mul_cross (a b c : Nat) : (a * c) * (b * c) = a * b * (c * c) := by
  rw [Nat.mul_assoc, Nat.mul_left_comm c b c, ← Nat.mul_assoc]

-- ============================================================
-- Deposit helper: when L*eA ≤ uA*S and L*eB ≤ uB*S,
-- then eA*eB*(S+L)^2 ≤ (eA+uA)*(eB+uB)*S^2
-- ============================================================

private theorem deposit_product_le (eA eB S uA uB L : Nat)
    (h1 : L * eA ≤ uA * S) (h2 : L * eB ≤ uB * S) :
    eA * eB * (S + L) ^ 2 ≤ (eA + uA) * (eB + uB) * S ^ 2 := by
  rw [nat_sq, nat_sq]
  have k1 : eA * (S + L) ≤ (eA + uA) * S := by
    rw [Nat.mul_add, Nat.add_mul]
    have : eA * L ≤ uA * S := by rw [Nat.mul_comm] at h1; exact h1
    omega
  have k2 : eB * (S + L) ≤ (eB + uB) * S := by
    rw [Nat.mul_add, Nat.add_mul]
    have : eB * L ≤ uB * S := by rw [Nat.mul_comm] at h2; exact h2
    omega
  calc eA * eB * ((S + L) * (S + L))
      = (eA * (S + L)) * (eB * (S + L)) := (mul_cross eA eB (S + L)).symm
    _ ≤ ((eA + uA) * S) * ((eB + uB) * S) := Nat.mul_le_mul k1 k2
    _ = (eA + uA) * (eB + uB) * (S * S) := mul_cross (eA + uA) (eB + uB) S

-- General withdraw helper using floor division
private theorem withdraw_div_nondecreasing (eA eB S amount : Nat) :
    eA * eB * (S - amount) ^ 2 ≤
      (eA - amount * eA / S) * (eB - amount * eB / S) * S ^ 2 := by
  rw [nat_sq, nat_sq]
  have dA : amount * eA / S * S ≤ amount * eA := Nat.div_mul_le_self (amount * eA) S
  have dB : amount * eB / S * S ≤ amount * eB := Nat.div_mul_le_self (amount * eB) S
  have k1 : (S - amount) * eA ≤ (eA - amount * eA / S) * S := by
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm S eA]
    omega
  have k2 : (S - amount) * eB ≤ (eB - amount * eB / S) * S := by
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm S eB]
    omega
  calc eA * eB * ((S - amount) * (S - amount))
      = (eA * (S - amount)) * (eB * (S - amount)) := (mul_cross eA eB (S - amount)).symm
    _ = ((S - amount) * eA) * ((S - amount) * eB) := by
        rw [Nat.mul_comm eA, Nat.mul_comm eB]
    _ ≤ ((eA - amount * eA / S) * S) * ((eB - amount * eB / S) * S) := Nat.mul_le_mul k1 k2
    _ = (eA - amount * eA / S) * (eB - amount * eB / S) * (S * S) :=
        mul_cross (eA - amount * eA / S) (eB - amount * eB / S) S

-- ============================================================
-- Claim case helpers
-- ============================================================

private theorem claim_effectiveA_eq (pool pool' : Pool) (w w' : Wallet)
    (hp : pool.Inv)
    (h : claimAdminFees pool w = .ok (pool', w')) :
    pool'.effectiveA = pool.effectiveA := by
  have := hp.owedA_le; have := hp.owedB_le
  have := hp.vaultA_lt; have := hp.vaultB_lt
  unfold claimAdminFees at h
  simp only [debit, credit] at h
  repeat' (first | (split at h) | (split at *))
  all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  all_goals (obtain ⟨rfl, -⟩ := h)
  all_goals simp [Pool.effectiveA]
  all_goals omega

private theorem claim_effectiveB_eq (pool pool' : Pool) (w w' : Wallet)
    (hp : pool.Inv)
    (h : claimAdminFees pool w = .ok (pool', w')) :
    pool'.effectiveB = pool.effectiveB := by
  have := hp.owedA_le; have := hp.owedB_le
  have := hp.vaultA_lt; have := hp.vaultB_lt
  unfold claimAdminFees at h
  simp only [debit, credit] at h
  repeat' (first | (split at h) | (split at *))
  all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  all_goals (obtain ⟨rfl, -⟩ := h)
  all_goals simp [Pool.effectiveB]
  all_goals omega

private theorem claim_lpSupply_eq (pool pool' : Pool) (w w' : Wallet)
    (h : claimAdminFees pool w = .ok (pool', w')) :
    pool'.lpSupply = pool.lpSupply := by
  unfold claimAdminFees at h
  simp only [debit, credit] at h
  repeat' (first | (split at h) | (split at *))
  all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  all_goals (obtain ⟨rfl, -⟩ := h)
  all_goals rfl

-- ============================================================
-- Swap case helpers
-- ============================================================

private theorem swap_lpSupply_eq (config : Config) (pool pool' : Pool)
    (w w' : Wallet) (inputIsA : Bool) (input minimumOutput : Nat)
    (h : swapTokens config pool w inputIsA input minimumOutput = .ok (pool', w')) :
    pool'.lpSupply = pool.lpSupply := by
  unfold swapTokens feeSplit swapOutput at h
  cases inputIsA <;>
    simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
      not_true_eq_false, ↓reduceIte] at h <;>
    (simp only [bind_eq_ok, map_eq_ok, ite_eq_ok, throw_eq_ok, pure_eq_ok, require_eq_ok,
      mul128_eq_ok, add128_eq_ok, add64_eq_ok, sub64_eq_ok, checkedDiv_eq_ok, toU64_eq_ok,
      debit_eq_ok, credit_eq_ok, exists_false, false_and, and_false, false_or, or_false,
      and_assoc, exists_eq_left, exists_and_left, exists_eq_left', Prod.exists, Prod.mk.injEq,
      exists_prop] at h) <;>
    (repeat' (first | (obtain ⟨_, h⟩ := (h : And _ _))
                     | (obtain ⟨_, h⟩ := (h : Exists _))
                     | (rcases (h : Or _ _) with (h | h)))) <;>
    (try subst_vars) <;>
    rfl

private theorem swap_k_nondecreasing (config : Config) (pool pool' : Pool)
    (w w' : Wallet) (inputIsA : Bool) (input minimumOutput : Nat)
    (h : swapTokens config pool w inputIsA input minimumOutput = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB ≤ pool'.effectiveA * pool'.effectiveB := by
  unfold swapTokens feeSplit swapOutput at h
  cases inputIsA <;>
    simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
      not_true_eq_false, ↓reduceIte] at h <;>
    (simp only [bind_eq_ok, map_eq_ok, ite_eq_ok, throw_eq_ok, pure_eq_ok, require_eq_ok,
      mul128_eq_ok, add128_eq_ok, add64_eq_ok, sub64_eq_ok, checkedDiv_eq_ok, toU64_eq_ok,
      debit_eq_ok, credit_eq_ok, exists_false, false_and, and_false, false_or, or_false,
      and_assoc, exists_eq_left, exists_and_left, exists_eq_left', Prod.exists, Prod.mk.injEq,
      exists_prop] at h) <;>
    (repeat' (first | (obtain ⟨_, h⟩ := (h : And _ _))
                     | (obtain ⟨_, h⟩ := (h : Exists _))
                     | (rcases (h : Or _ _) with (h | h)))) <;>
    (try subst_vars) <;>
    simp only [Pool.effectiveA, Pool.effectiveB] <;>
    omega

-- Multiply both sides of an inequality by a common factor
private theorem mul_le_mul_right_pow2 (a b n : Nat) (h : a ≤ b) :
    a * n ^ 2 ≤ b * n ^ 2 :=
  Nat.mul_le_mul_right (n ^ 2) h

-- ============================================================
-- Deposit case: LP share value nondecreasing
-- ============================================================

set_option maxHeartbeats 800000

private theorem deposit_share_nondecreasing (pool pool' : Pool)
    (w w' : Wallet) (amountA amountB minimumLpOut : Nat) (hp : pool.Inv)
    (h : depositLiquidity pool w amountA amountB minimumLpOut = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have hoA := hp.owedA_le; have hoB := hp.owedB_le
  have heA := hp.effectiveA_pos; have heB := hp.effectiveB_pos
  have hvA := hp.vaultA_lt; have hvB := hp.vaultB_lt
  simp only [Pool.effectiveA, Pool.effectiveB] at heA heB
  unfold depositLiquidity depositAndMint at h
  ok_facts h
  all_goals (try subst_vars)
  all_goals simp only [Pool.effectiveA, Pool.effectiveB]
  -- Both branches: rewrite pool.vaultX + Y - pool.owedX = eX + Y, and lpSupply sum
  all_goals (
    -- Rewrite the vault + deposit - owed expressions
    try rw [show ∀ x, pool.vaultA + x - pool.owedA = pool.vaultA - pool.owedA + x from
      fun x => by omega]
    try rw [show ∀ x, pool.vaultB + x - pool.owedB = pool.vaultB - pool.owedB + x from
      fun x => by omega]
    -- Rewrite lpSupply + L + MIN = (lpSupply + MIN) + L
    try rw [Nat.add_right_comm pool.lpSupply _ MINIMUM_LIQUIDITY]
    -- Apply deposit_product_le
    apply deposit_product_le
    -- Goal 1: L * eA ≤ uA * S
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) (Nat.div_mul_le_self _ _)
    -- Goal 2: L * eB ≤ uB * S
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) (Nat.div_mul_le_self _ _))

-- ============================================================
-- Withdraw case: LP share value nondecreasing
-- ============================================================

private theorem withdraw_share_nondecreasing (pool pool' : Pool)
    (w w' : Wallet) (amount minimumAOut minimumBOut : Nat) (hp : pool.Inv)
    (h : withdrawLiquidity pool w amount minimumAOut minimumBOut = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have hoA := hp.owedA_le; have hoB := hp.owedB_le
  have heA := hp.effectiveA_pos; have heB := hp.effectiveB_pos
  have hvA := hp.vaultA_lt; have hvB := hp.vaultB_lt
  simp only [Pool.effectiveA, Pool.effectiveB] at heA heB
  unfold withdrawLiquidity at h
  ok_facts h
  all_goals (try subst_vars)
  all_goals simp only [Pool.effectiveA, Pool.effectiveB]
  -- After withdrawal:
  -- pool'.vaultA = pool.vaultA - outA, pool'.owedA = pool.owedA
  -- effectiveA' = pool.vaultA - outA - pool.owedA = eA - outA (when outA ≤ eA)
  -- pool'.lpSupply = pool.lpSupply - amount
  -- outA = amount * eA / S, outB = amount * eB / S
  -- S = pool.lpSupply + MINIMUM_LIQUIDITY
  all_goals (
    -- Rewrite pool.vaultA - outA - pool.owedA = (pool.vaultA - pool.owedA) - outA
    try rw [show ∀ x, pool.vaultA - x - pool.owedA = pool.vaultA - pool.owedA - x from
      fun x => by omega]
    try rw [show ∀ x, pool.vaultB - x - pool.owedB = pool.vaultB - pool.owedB - x from
      fun x => by omega]
    -- Rewrite pool.lpSupply - amount + MINIMUM_LIQUIDITY = (pool.lpSupply + MINIMUM_LIQUIDITY) - amount
    try rw [show pool.lpSupply - amount + MINIMUM_LIQUIDITY =
      pool.lpSupply + MINIMUM_LIQUIDITY - amount from by omega]
    -- Apply withdraw_div_nondecreasing helper
    exact withdraw_div_nondecreasing (pool.vaultA - pool.owedA) (pool.vaultB - pool.owedB)
      (pool.lpSupply + MINIMUM_LIQUIDITY) amount)

end TokenSwap

-- ============================================================
-- Main theorem
-- ============================================================

open TokenSwap in
theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | claim w w' h =>
    rw [claim_effectiveA_eq pool pool' w w' hp h,
        claim_effectiveB_eq pool pool' w w' hp h,
        claim_lpSupply_eq pool pool' w w' h]
    exact Nat.le.refl
  | swap w w' inputIsA input minimumOutput h =>
    have hlp := swap_lpSupply_eq config pool pool' w w' inputIsA input minimumOutput h
    have hk := swap_k_nondecreasing config pool pool' w w' inputIsA input minimumOutput h
    rw [hlp]
    exact mul_le_mul_right_pow2 _ _ _ hk
  | deposit w w' amountA amountB minimumLpOut h =>
    exact deposit_share_nondecreasing pool pool' w w' amountA amountB minimumLpOut hp h
  | withdraw w w' amount minimumAOut minimumBOut h =>
    exact withdraw_share_nondecreasing pool pool' w w' amount minimumAOut minimumBOut hp h
