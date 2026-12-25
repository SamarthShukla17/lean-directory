import AmmMath.TickMath

namespace AmmMath.TickMath

private def checkRatioSlice : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | n + 1, fuel + 1, prev =>
    let cur := ratioAtAbsTick n
    if prev < cur then checkRatioSlice n fuel cur else false
  | 0, _ + 1, _ => false

private theorem checkRatioSlice_sound : ∀ (n fuel prev a : Nat),
    prev = ratioAtAbsTick n →
    checkRatioSlice n fuel prev = true →
    n - fuel ≤ a → a < n →
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ ha; omega
  | succ k ih =>
    intro fuel prev a hprev h hlo hhi
    match fuel with
    | 0 => omega
    | fuel' + 1 =>
      have hdef : checkRatioSlice (k + 1) (fuel' + 1) prev =
          (let cur := ratioAtAbsTick k
           if prev < cur then checkRatioSlice k fuel' cur else false) := rfl
      rw [hdef] at h
      simp only at h
      by_cases hlt : prev < ratioAtAbsTick k
      · rw [ite_eq_left hlt] at h
        by_cases hk : a < k
        · exact ih fuel' (ratioAtAbsTick k) a rfl h (by omega) hk
        · have hak : a = k := by omega
          subst hak; rw [hprev] at hlt; exact hlt
      · rw [ite_eq_right hlt] at h; exact absurd h (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_00 : checkRatioSlice 443636 10000 (ratioAtAbsTick 443636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_01 : checkRatioSlice 433636 10000 (ratioAtAbsTick 433636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_02 : checkRatioSlice 423636 10000 (ratioAtAbsTick 423636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_03 : checkRatioSlice 413636 10000 (ratioAtAbsTick 413636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_04 : checkRatioSlice 403636 10000 (ratioAtAbsTick 403636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_05 : checkRatioSlice 393636 10000 (ratioAtAbsTick 393636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_06 : checkRatioSlice 383636 10000 (ratioAtAbsTick 383636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_07 : checkRatioSlice 373636 10000 (ratioAtAbsTick 373636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_08 : checkRatioSlice 363636 10000 (ratioAtAbsTick 363636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_09 : checkRatioSlice 353636 10000 (ratioAtAbsTick 353636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_10 : checkRatioSlice 343636 10000 (ratioAtAbsTick 343636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_11 : checkRatioSlice 333636 10000 (ratioAtAbsTick 333636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_12 : checkRatioSlice 323636 10000 (ratioAtAbsTick 323636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_13 : checkRatioSlice 313636 10000 (ratioAtAbsTick 313636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_14 : checkRatioSlice 303636 10000 (ratioAtAbsTick 303636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_15 : checkRatioSlice 293636 10000 (ratioAtAbsTick 293636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_16 : checkRatioSlice 283636 10000 (ratioAtAbsTick 283636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_17 : checkRatioSlice 273636 10000 (ratioAtAbsTick 273636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_18 : checkRatioSlice 263636 10000 (ratioAtAbsTick 263636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_19 : checkRatioSlice 253636 10000 (ratioAtAbsTick 253636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_20 : checkRatioSlice 243636 10000 (ratioAtAbsTick 243636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_21 : checkRatioSlice 233636 10000 (ratioAtAbsTick 233636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_22 : checkRatioSlice 223636 10000 (ratioAtAbsTick 223636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_23 : checkRatioSlice 213636 10000 (ratioAtAbsTick 213636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_24 : checkRatioSlice 203636 10000 (ratioAtAbsTick 203636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_25 : checkRatioSlice 193636 10000 (ratioAtAbsTick 193636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_26 : checkRatioSlice 183636 10000 (ratioAtAbsTick 183636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_27 : checkRatioSlice 173636 10000 (ratioAtAbsTick 173636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_28 : checkRatioSlice 163636 10000 (ratioAtAbsTick 163636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_29 : checkRatioSlice 153636 10000 (ratioAtAbsTick 153636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_30 : checkRatioSlice 143636 10000 (ratioAtAbsTick 143636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_31 : checkRatioSlice 133636 10000 (ratioAtAbsTick 133636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_32 : checkRatioSlice 123636 10000 (ratioAtAbsTick 123636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_33 : checkRatioSlice 113636 10000 (ratioAtAbsTick 113636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_34 : checkRatioSlice 103636 10000 (ratioAtAbsTick 103636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_35 : checkRatioSlice 93636 10000 (ratioAtAbsTick 93636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_36 : checkRatioSlice 83636 10000 (ratioAtAbsTick 83636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_37 : checkRatioSlice 73636 10000 (ratioAtAbsTick 73636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_38 : checkRatioSlice 63636 10000 (ratioAtAbsTick 63636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_39 : checkRatioSlice 53636 10000 (ratioAtAbsTick 53636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_40 : checkRatioSlice 43636 10000 (ratioAtAbsTick 43636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_41 : checkRatioSlice 33636 10000 (ratioAtAbsTick 33636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_42 : checkRatioSlice 23636 10000 (ratioAtAbsTick 23636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_43 : checkRatioSlice 13636 10000 (ratioAtAbsTick 13636) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slice_44 : checkRatioSlice 3636 3636 (ratioAtAbsTick 3636) = true := by rfl

private theorem ratio_decreasing (a : Nat) (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a :=
  if _ : 433636 ≤ a then checkRatioSlice_sound 443636 10000 _ a rfl slice_00 (by omega) (by omega) else
  if _ : 423636 ≤ a then checkRatioSlice_sound 433636 10000 _ a rfl slice_01 (by omega) (by omega) else
  if _ : 413636 ≤ a then checkRatioSlice_sound 423636 10000 _ a rfl slice_02 (by omega) (by omega) else
  if _ : 403636 ≤ a then checkRatioSlice_sound 413636 10000 _ a rfl slice_03 (by omega) (by omega) else
  if _ : 393636 ≤ a then checkRatioSlice_sound 403636 10000 _ a rfl slice_04 (by omega) (by omega) else
  if _ : 383636 ≤ a then checkRatioSlice_sound 393636 10000 _ a rfl slice_05 (by omega) (by omega) else
  if _ : 373636 ≤ a then checkRatioSlice_sound 383636 10000 _ a rfl slice_06 (by omega) (by omega) else
  if _ : 363636 ≤ a then checkRatioSlice_sound 373636 10000 _ a rfl slice_07 (by omega) (by omega) else
  if _ : 353636 ≤ a then checkRatioSlice_sound 363636 10000 _ a rfl slice_08 (by omega) (by omega) else
  if _ : 343636 ≤ a then checkRatioSlice_sound 353636 10000 _ a rfl slice_09 (by omega) (by omega) else
  if _ : 333636 ≤ a then checkRatioSlice_sound 343636 10000 _ a rfl slice_10 (by omega) (by omega) else
  if _ : 323636 ≤ a then checkRatioSlice_sound 333636 10000 _ a rfl slice_11 (by omega) (by omega) else
  if _ : 313636 ≤ a then checkRatioSlice_sound 323636 10000 _ a rfl slice_12 (by omega) (by omega) else
  if _ : 303636 ≤ a then checkRatioSlice_sound 313636 10000 _ a rfl slice_13 (by omega) (by omega) else
  if _ : 293636 ≤ a then checkRatioSlice_sound 303636 10000 _ a rfl slice_14 (by omega) (by omega) else
  if _ : 283636 ≤ a then checkRatioSlice_sound 293636 10000 _ a rfl slice_15 (by omega) (by omega) else
  if _ : 273636 ≤ a then checkRatioSlice_sound 283636 10000 _ a rfl slice_16 (by omega) (by omega) else
  if _ : 263636 ≤ a then checkRatioSlice_sound 273636 10000 _ a rfl slice_17 (by omega) (by omega) else
  if _ : 253636 ≤ a then checkRatioSlice_sound 263636 10000 _ a rfl slice_18 (by omega) (by omega) else
  if _ : 243636 ≤ a then checkRatioSlice_sound 253636 10000 _ a rfl slice_19 (by omega) (by omega) else
  if _ : 233636 ≤ a then checkRatioSlice_sound 243636 10000 _ a rfl slice_20 (by omega) (by omega) else
  if _ : 223636 ≤ a then checkRatioSlice_sound 233636 10000 _ a rfl slice_21 (by omega) (by omega) else
  if _ : 213636 ≤ a then checkRatioSlice_sound 223636 10000 _ a rfl slice_22 (by omega) (by omega) else
  if _ : 203636 ≤ a then checkRatioSlice_sound 213636 10000 _ a rfl slice_23 (by omega) (by omega) else
  if _ : 193636 ≤ a then checkRatioSlice_sound 203636 10000 _ a rfl slice_24 (by omega) (by omega) else
  if _ : 183636 ≤ a then checkRatioSlice_sound 193636 10000 _ a rfl slice_25 (by omega) (by omega) else
  if _ : 173636 ≤ a then checkRatioSlice_sound 183636 10000 _ a rfl slice_26 (by omega) (by omega) else
  if _ : 163636 ≤ a then checkRatioSlice_sound 173636 10000 _ a rfl slice_27 (by omega) (by omega) else
  if _ : 153636 ≤ a then checkRatioSlice_sound 163636 10000 _ a rfl slice_28 (by omega) (by omega) else
  if _ : 143636 ≤ a then checkRatioSlice_sound 153636 10000 _ a rfl slice_29 (by omega) (by omega) else
  if _ : 133636 ≤ a then checkRatioSlice_sound 143636 10000 _ a rfl slice_30 (by omega) (by omega) else
  if _ : 123636 ≤ a then checkRatioSlice_sound 133636 10000 _ a rfl slice_31 (by omega) (by omega) else
  if _ : 113636 ≤ a then checkRatioSlice_sound 123636 10000 _ a rfl slice_32 (by omega) (by omega) else
  if _ : 103636 ≤ a then checkRatioSlice_sound 113636 10000 _ a rfl slice_33 (by omega) (by omega) else
  if _ : 93636 ≤ a then checkRatioSlice_sound 103636 10000 _ a rfl slice_34 (by omega) (by omega) else
  if _ : 83636 ≤ a then checkRatioSlice_sound 93636 10000 _ a rfl slice_35 (by omega) (by omega) else
  if _ : 73636 ≤ a then checkRatioSlice_sound 83636 10000 _ a rfl slice_36 (by omega) (by omega) else
  if _ : 63636 ≤ a then checkRatioSlice_sound 73636 10000 _ a rfl slice_37 (by omega) (by omega) else
  if _ : 53636 ≤ a then checkRatioSlice_sound 63636 10000 _ a rfl slice_38 (by omega) (by omega) else
  if _ : 43636 ≤ a then checkRatioSlice_sound 53636 10000 _ a rfl slice_39 (by omega) (by omega) else
  if _ : 33636 ≤ a then checkRatioSlice_sound 43636 10000 _ a rfl slice_40 (by omega) (by omega) else
  if _ : 23636 ≤ a then checkRatioSlice_sound 33636 10000 _ a rfl slice_41 (by omega) (by omega) else
  if _ : 13636 ≤ a then checkRatioSlice_sound 23636 10000 _ a rfl slice_42 (by omega) (by omega) else
  if _ : 3636 ≤ a then checkRatioSlice_sound 13636 10000 _ a rfl slice_43 (by omega) (by omega) else
  checkRatioSlice_sound 3636 3636 _ a rfl slice_44 (by omega) (by omega)

private theorem ratio_strict_anti (a b : Nat) (hb : b ≤ 443636) (hab : a < b) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  induction hab with
  | refl => exact ratio_decreasing a (by omega)
  | @step m _ ih => exact Nat.lt_trans (ratio_decreasing m (by omega)) (ih (by omega))

private theorem ratio_pos (a : Nat) : 0 < ratioAtAbsTick a :=
  (sqrt_price_at_tick_well_defined (Int.ofNat a)).1

private theorem ratio_le_Q64' (a : Nat) : ratioAtAbsTick a ≤ Q64 :=
  (sqrt_price_at_tick_well_defined (Int.ofNat a)).2.1

private theorem ratio_lt_Q64 (a : Nat) (ha : 0 < a) (ha' : a ≤ 443636) :
    ratioAtAbsTick a < Q64 :=
  (by rfl : ratioAtAbsTick 0 = Q64) ▸ ratio_strict_anti 0 a ha' ha

private theorem u128_div_strict_anti {r₁ r₂ : Nat} (hr₂ : 0 < r₂) (hr : r₂ < r₁)
    (hr₁ : r₁ ≤ Q64) : U128_MAX / r₁ < U128_MAX / r₂ := by
  have hr₁_pos : 0 < r₁ := by omega
  have hq_ge : r₁ - 1 ≤ U128_MAX / r₁ := by
    exact (Nat.le_div_iff_mul_le hr₁_pos).2
      (Nat.le_trans (Nat.mul_le_mul (by omega : r₁ - 1 ≤ Q64 - 1) hr₁)
        (by decide : (Q64 - 1) * Q64 ≤ U128_MAX))
  have hqr : (U128_MAX / r₁ + 1) * r₂ ≤ U128_MAX := by
    have h1 : (U128_MAX / r₁ + 1) * r₂ ≤ (U128_MAX / r₁ + 1) * (r₁ - 1) :=
      Nat.mul_le_mul_left _ (by omega : r₂ ≤ r₁ - 1)
    have h2 : (U128_MAX / r₁ + 1) * (r₁ - 1) ≤ (U128_MAX / r₁) * r₁ := by
      rw [Nat.succ_mul]
      calc (U128_MAX / r₁) * (r₁ - 1) + (r₁ - 1)
          ≤ (U128_MAX / r₁) * (r₁ - 1) + (U128_MAX / r₁) := Nat.add_le_add_left hq_ge _
        _ = (U128_MAX / r₁) * r₁ := by rw [← Nat.mul_succ, show (r₁ - 1).succ = r₁ from by omega]
    calc (U128_MAX / r₁ + 1) * r₂
        ≤ (U128_MAX / r₁ + 1) * (r₁ - 1) := h1
      _ ≤ (U128_MAX / r₁) * r₁ := h2
      _ ≤ U128_MAX := Nat.div_mul_le_self U128_MAX r₁
  exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hr₂).2 hqr)

private theorem crossover_bound (a : Nat) (ha : 0 < a) (ha' : a ≤ 443636) :
    Q64 + 1 ≤ U128_MAX / ratioAtAbsTick a := by
  apply (Nat.le_div_iff_mul_le (ratio_pos a)).2
  have hlt : ratioAtAbsTick a ≤ Q64 - 1 := by
    have := ratio_lt_Q64 a ha ha'; omega
  calc (Q64 + 1) * ratioAtAbsTick a
      ≤ (Q64 + 1) * (Q64 - 1) := Nat.mul_le_mul_left _ hlt
    _ = U128_MAX := by decide

end AmmMath.TickMath

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  unfold sqrtPriceAtTick
  by_cases ht : 0 < t
  · have ht' : 0 < t' := by omega
    rw [ite_eq_left ht, ite_eq_left ht']
    exact u128_div_strict_anti (ratio_pos t'.natAbs)
      (ratio_strict_anti t.natAbs t'.natAbs
        (by unfold MAX_TICK at hhi; omega) (by omega))
      (ratio_le_Q64' t.natAbs)
  · by_cases ht' : 0 < t'
    · rw [ite_eq_right ht, ite_eq_left ht']
      have hcross : Q64 + 1 ≤ U128_MAX / ratioAtAbsTick t'.natAbs :=
        crossover_bound t'.natAbs (by omega) (by unfold MAX_TICK at hhi; omega)
      have hle : ratioAtAbsTick t.natAbs ≤ Q64 := ratio_le_Q64' t.natAbs
      omega
    · rw [ite_eq_right ht, ite_eq_right ht']
      exact ratio_strict_anti t'.natAbs t.natAbs
        (by unfold MIN_TICK at hlo; omega) (by omega)