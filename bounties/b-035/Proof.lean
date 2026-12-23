import LeanGuard

namespace LeanGuard

private theorem opt_bind_some {α β : Type _} {x : Option α} {f : α → Option β} {b : β}
    (h : x >>= f = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => simp [bind, Option.bind] at h
  | some a => exact ⟨a, rfl, h⟩

private theorem opt_map_some {α β : Type _} {x : Option α} {f : α → β} {b : β}
    (h : x.map f = some b) : ∃ a, x = some a ∧ f a = b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, by simpa using h⟩

private theorem pow256_eq (w : Nat) : (256 : Nat) ^ w = 2 ^ (8 * w) := by
  induction w with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, ih]
    have hmul : 8 * (n + 1) = 8 * n + 8 := by omega
    rw [hmul, Nat.pow_add]

private theorem decLE_lt : ∀ (bs : Bytes), decLE bs < 256 ^ bs.length
  | [] => by decide
  | b :: bs => by
    simp only [decLE, List.length_cons, Nat.pow_succ]
    have hb := b.toNat_lt
    have ih := decLE_lt bs
    omega

private theorem encLE_decLE : ∀ (bs : Bytes), encLE bs.length (decLE bs) = bs
  | [] => rfl
  | b :: bs => by
    simp only [encLE, decLE, List.length_cons]
    have hb := b.toNat_lt
    have ih := encLE_decLE bs
    have h1 : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have h2 : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    simp only [h1, h2, ih, UInt8.ofNat_toNat]

private theorem takeN_inv {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    k.length = w ∧ bs = k ++ r := by
  unfold takeN at h
  split at h
  · next hle =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.length_take_of_le hle, (List.take_append_drop w bs).symm⟩
  · cases h

private theorem readLE_inv {w : Nat} {bs : Bytes} {n : Nat} {r : Bytes}
    (h : readLE w bs = some (n, r)) :
    n < 256 ^ w ∧ encLE w n ++ r = bs := by
  unfold readLE at h
  obtain ⟨p, htk, heq⟩ := opt_map_some h
  obtain ⟨k, r'⟩ := p
  dsimp only at heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hn, hr⟩ := heq
  subst hn; subst hr
  obtain ⟨hlen, hbs⟩ := takeN_inv htk
  exact ⟨by rw [← hlen]; exact decLE_lt k,
         by rw [← hlen, encLE_decLE]; exact hbs.symm⟩

private theorem done_inv {α : Type _} {a a' : α} {r : Bytes} (h : done a r = some a') :
    a = a' ∧ r = [] := by
  unfold done at h
  split at h
  · next hr => exact ⟨Option.some.inj h, hr⟩
  · cases h

private theorem decodeOptKey_inv {bs : Bytes} {k : Option Pubkey} {r : Bytes}
    (h : decodeOptKey bs = some (k, r)) :
    (k = none ∧ bs = 0 :: r) ∨
    (∃ key, k = some key ∧ key.length = 32 ∧ bs = 1 :: key ++ r) := by
  unfold decodeOptKey at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl⟩
  · rename_i r'
    obtain ⟨⟨key, r''⟩, htk, heq⟩ := opt_map_some h
    dsimp only at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨hlen, hbs⟩ := takeN_inv htk
    exact Or.inr ⟨key, rfl, hlen, by rw [hbs]; simp⟩
  · cases h

end LeanGuard

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system =>
    simp only [decodeOp] at h
    unfold decodeSystem at h; split at h
    · rename_i r
      obtain ⟨⟨n, r'⟩, hrl, hd⟩ := opt_bind_some h; dsimp only at hd
      obtain ⟨hlt, henc⟩ := readLE_inv hrl
      obtain ⟨rfl, rfl⟩ := done_inv hd
      simp only [List.append_nil] at henc
      refine ⟨rfl, lt_of_lt_of_eq hlt (pow256_eq 8), ?_⟩
      simp [encodeOp, ← henc]
    · cases h
  | token =>
    simp only [decodeOp] at h
    unfold decodeToken at h; split at h
    · -- 3 :: r => tokTransfer
      rename_i r
      obtain ⟨⟨a, r'⟩, hrl, hd⟩ := opt_bind_some h; dsimp only at hd
      obtain ⟨hlt, henc⟩ := readLE_inv hrl
      obtain ⟨rfl, rfl⟩ := done_inv hd
      simp only [List.append_nil] at henc
      refine ⟨rfl, lt_of_lt_of_eq hlt (pow256_eq 8), ?_⟩
      simp [encodeOp, ← henc]
    · -- 12 :: r => tokTransferChecked
      rename_i r
      obtain ⟨⟨a, r1⟩, hr1, h1⟩ := opt_bind_some h; dsimp only at h1
      obtain ⟨⟨d1, r2⟩, hr2, hd⟩ := opt_bind_some h1; dsimp only at hd
      obtain ⟨hlt1, henc1⟩ := readLE_inv hr1
      obtain ⟨hlt2, henc2⟩ := readLE_inv hr2
      obtain ⟨rfl, rfl⟩ := done_inv hd
      simp only [List.append_nil] at henc2
      rw [← henc2] at henc1
      refine ⟨rfl, ⟨lt_of_lt_of_eq hlt1 (pow256_eq 8), lt_of_lt_of_eq hlt2 (pow256_eq 1)⟩, ?_⟩
      simp [encodeOp, ← henc1]
    · -- 4 :: r => tokApprove
      rename_i r
      obtain ⟨⟨a, r'⟩, hrl, hd⟩ := opt_bind_some h; dsimp only at hd
      obtain ⟨hlt, henc⟩ := readLE_inv hrl
      obtain ⟨rfl, rfl⟩ := done_inv hd
      simp only [List.append_nil] at henc
      refine ⟨rfl, lt_of_lt_of_eq hlt (pow256_eq 8), ?_⟩
      simp [encodeOp, ← henc]
    · -- 13 :: r => tokApproveChecked
      rename_i r
      obtain ⟨⟨a, r1⟩, hr1, h1⟩ := opt_bind_some h; dsimp only at h1
      obtain ⟨⟨d1, r2⟩, hr2, hd⟩ := opt_bind_some h1; dsimp only at hd
      obtain ⟨hlt1, henc1⟩ := readLE_inv hr1
      obtain ⟨hlt2, henc2⟩ := readLE_inv hr2
      obtain ⟨rfl, rfl⟩ := done_inv hd
      simp only [List.append_nil] at henc2
      rw [← henc2] at henc1
      refine ⟨rfl, ⟨lt_of_lt_of_eq hlt1 (pow256_eq 8), lt_of_lt_of_eq hlt2 (pow256_eq 1)⟩, ?_⟩
      simp [encodeOp, ← henc1]
    · -- 6 :: r => tokSetAuthority
      rename_i r
      obtain ⟨⟨t, r1⟩, hr1, h1⟩ := opt_bind_some h; dsimp only at h1
      obtain ⟨⟨optk, r2⟩, hr2, hd⟩ := opt_bind_some h1; dsimp only at hd
      obtain ⟨hlt1, henc1⟩ := readLE_inv hr1
      obtain ⟨rfl, rfl⟩ := done_inv hd
      cases decodeOptKey_inv hr2 with
      | inl h =>
        obtain ⟨rfl, hbs⟩ := h
        refine ⟨rfl, ⟨lt_of_lt_of_eq hlt1 (pow256_eq 1), fun _ hk => by cases hk⟩, ?_⟩
        simp [encodeOp, ← henc1, hbs]
      | inr h =>
        obtain ⟨key, rfl, hlen, hbs⟩ := h
        simp only [List.append_nil] at hbs
        refine ⟨rfl, ⟨lt_of_lt_of_eq hlt1 (pow256_eq 1), fun k' hk => by cases hk; exact hlen⟩, ?_⟩
        simp [encodeOp, ← henc1, hbs]
    · -- 9 :: r => tokClose
      rename_i r
      obtain ⟨rfl, rfl⟩ := done_inv h
      exact ⟨rfl, trivial, rfl⟩
    · -- 8 :: r => tokBurn
      rename_i r
      obtain ⟨⟨a, r'⟩, hrl, hd⟩ := opt_bind_some h; dsimp only at hd
      obtain ⟨hlt, henc⟩ := readLE_inv hrl
      obtain ⟨rfl, rfl⟩ := done_inv hd
      simp only [List.append_nil] at henc
      refine ⟨rfl, lt_of_lt_of_eq hlt (pow256_eq 8), ?_⟩
      simp [encodeOp, ← henc]
    · -- 15 :: r => tokBurnChecked
      rename_i r
      obtain ⟨⟨a, r1⟩, hr1, h1⟩ := opt_bind_some h; dsimp only at h1
      obtain ⟨⟨d1, r2⟩, hr2, hd⟩ := opt_bind_some h1; dsimp only at hd
      obtain ⟨hlt1, henc1⟩ := readLE_inv hr1
      obtain ⟨hlt2, henc2⟩ := readLE_inv hr2
      obtain ⟨rfl, rfl⟩ := done_inv hd
      simp only [List.append_nil] at henc2
      rw [← henc2] at henc1
      refine ⟨rfl, ⟨lt_of_lt_of_eq hlt1 (pow256_eq 8), lt_of_lt_of_eq hlt2 (pow256_eq 1)⟩, ?_⟩
      simp [encodeOp, ← henc1]
    · cases h
  | computeBudget =>
    simp only [decodeOp] at h
    unfold decodeComputeBudget at h; split at h
    · -- 2 :: r => cuLimit
      rename_i r
      obtain ⟨⟨u, r'⟩, hrl, hd⟩ := opt_bind_some h; dsimp only at hd
      obtain ⟨hlt, henc⟩ := readLE_inv hrl
      obtain ⟨rfl, rfl⟩ := done_inv hd
      simp only [List.append_nil] at henc
      refine ⟨rfl, lt_of_lt_of_eq hlt (pow256_eq 4), ?_⟩
      simp [encodeOp, ← henc]
    · -- 3 :: r => cuPrice
      rename_i r
      obtain ⟨⟨p, r'⟩, hrl, hd⟩ := opt_bind_some h; dsimp only at hd
      obtain ⟨hlt, henc⟩ := readLE_inv hrl
      obtain ⟨rfl, rfl⟩ := done_inv hd
      simp only [List.append_nil] at henc
      refine ⟨rfl, lt_of_lt_of_eq hlt (pow256_eq 8), ?_⟩
      simp [encodeOp, ← henc]
    · cases h
  | escrow =>
    simp only [decodeOp] at h
    obtain ⟨e, hesc, rfl⟩ := opt_map_some h
    unfold decodeEsc at hesc; split at hesc
    · -- 0 :: r => openEscrow
      rename_i r
      obtain ⟨⟨a, r1⟩, hr1, hd⟩ := opt_bind_some hesc; dsimp only at hd
      obtain ⟨hlen, hbs⟩ := takeN_inv hr1
      obtain ⟨rfl, rfl⟩ := done_inv hd
      simp only [List.append_nil] at hbs
      exact ⟨rfl, hlen, by simp [encodeOp, ← hbs]⟩
    · -- 1 :: r => commit
      rename_i r
      obtain ⟨⟨hash, r1⟩, hr1, hd⟩ := opt_bind_some hesc; dsimp only at hd
      obtain ⟨hlen, hbs⟩ := takeN_inv hr1
      obtain ⟨rfl, rfl⟩ := done_inv hd
      simp only [List.append_nil] at hbs
      exact ⟨rfl, hlen, by simp [encodeOp, ← hbs]⟩
    · -- 2 :: r => release
      rename_i r
      obtain ⟨⟨ph, r1⟩, hr1, h1⟩ := opt_bind_some hesc; dsimp only at h1
      obtain ⟨⟨pay, r2⟩, hr2, h2⟩ := opt_bind_some h1; dsimp only at h2
      obtain ⟨⟨salt, r3⟩, hr3, h3⟩ := opt_bind_some h2; dsimp only at h3
      obtain ⟨⟨n, r4⟩, hr4, h4⟩ := opt_bind_some h3; dsimp only at h4
      obtain ⟨⟨proof, r5⟩, hr5, h5⟩ := opt_bind_some h4; dsimp only at h5
      obtain ⟨⟨pv, r6⟩, hr6, hd⟩ := opt_bind_some h5; dsimp only at hd
      obtain ⟨hlen1, hbs1⟩ := takeN_inv hr1
      obtain ⟨hlen2, hbs2⟩ := takeN_inv hr2
      obtain ⟨hlen3, hbs3⟩ := takeN_inv hr3
      obtain ⟨hlt4, henc4⟩ := readLE_inv hr4
      obtain ⟨hlen5, hbs5⟩ := takeN_inv hr5
      obtain ⟨hlen6, hbs6⟩ := takeN_inv hr6
      obtain ⟨rfl, rfl⟩ := done_inv hd
      simp only [List.append_nil] at *
      refine ⟨rfl, ⟨hlen1, hlen2, hlen3, ?_, hlen6⟩, ?_⟩
      · rw [hlen5]; exact lt_of_lt_of_eq hlt4 (pow256_eq 4)
      · show 2 :: (ph ++ (pay ++ (salt ++ (encLE 4 proof.length ++ (proof ++ pv))))) = 2 :: r
        rw [hlen5, hbs1, hbs2, hbs3, ← henc4, hbs5, hbs6]
    · -- [3] => withdraw
      cases hesc; exact ⟨rfl, trivial, rfl⟩
    · -- [4] => closeCommitment
      cases hesc; exact ⟨rfl, trivial, rfl⟩
    · -- 5 :: r => rotateAttestor
      rename_i r
      obtain ⟨⟨k', r1⟩, hr1, hd⟩ := opt_bind_some hesc; dsimp only at hd
      obtain ⟨hlen, hbs⟩ := takeN_inv hr1
      obtain ⟨rfl, rfl⟩ := done_inv hd
      simp only [List.append_nil] at hbs
      exact ⟨rfl, hlen, by simp [encodeOp, ← hbs]⟩
    · cases hesc
  | ata =>
    simp only [decodeOp] at h
    unfold decodeAta at h; split at h
    · cases h; exact ⟨rfl, trivial, rfl⟩
    · cases h
  | memo =>
    simp only [decodeOp] at h; cases h; exact ⟨rfl, trivial, rfl⟩
