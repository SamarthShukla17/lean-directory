import LeanMultisig.Model.Proofs

open LeanMultisig.Model in
open LeanMultisig.Model.Proofs in

/-- Helper: decompose a successful Except bind into its two parts. -/
private theorem Except.bind_ok_elim {α β ε : Type _} {x : Except ε α}
    {f : α → Except ε β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | error e => simp [bind, Except.bind] at h

/-- Helper: after a successful proposalApprove, every key in q'.approved
    is either the new voter or was already in q.approved. -/
private theorem proposalApprove_approved_mem
    (m : LeanMultisig.Model.Multisig) (q q' : LeanMultisig.Model.Proposal)
    (member : LeanMultisig.Model.Pubkey) (now : Int)
    (h : LeanMultisig.Model.proposalApprove m q member now = .ok q') :
    ∀ k ∈ q'.approved, k = member ∨ k ∈ q.approved := by
  unfold LeanMultisig.Model.proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active _ =>
    rw [hst] at h; dsimp only at h
    split at h; · cases h
    split at h; · cases h
    cases h
    intro k hk; dsimp only at hk
    exact (LeanMultisig.Model.Proofs.mem_insertKeySorted member k q.approved).mp hk
  | _ => rw [hst] at h; cases h

/-- Helper: after a successful proposalReject, every key in q'.approved
    was already in q.approved. -/
private theorem proposalReject_approved_sub
    (m : LeanMultisig.Model.Multisig) (q q' : LeanMultisig.Model.Proposal)
    (member : LeanMultisig.Model.Pubkey) (now : Int)
    (h : LeanMultisig.Model.proposalReject m q member now = .ok q') :
    ∀ k ∈ q'.approved, k ∈ q.approved := by
  unfold LeanMultisig.Model.proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active _ =>
    rw [hst] at h; dsimp only at h
    split at h; · cases h
    split at h; · cases h
    cases h
    intro k hk; dsimp only at hk
    exact LeanMultisig.Model.Proofs.mem_removeKey_imp member k q.approved hk
  | _ => rw [hst] at h; cases h

/-- Helper: proposalReject never sets the status to .approved. -/
private theorem proposalReject_not_approved
    (m : LeanMultisig.Model.Multisig) (q q' : LeanMultisig.Model.Proposal)
    (member : LeanMultisig.Model.Pubkey) (now : Int)
    (h : LeanMultisig.Model.proposalReject m q member now = .ok q')
    (t : Int) : q'.status ≠ .approved t := by
  unfold LeanMultisig.Model.proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
    rw [hst] at h; dsimp only at h
    split at h; · cases h
    split at h; · cases h
    cases h; dsimp only
    split <;> intro habs <;> cases habs
  | _ => rw [hst] at h; cases h

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  -- Step 1: Extract initial conditions from proposalCreate (draft = false → Active, empty lists)
  have hp0A : p0.approved = [] := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate; rfl
  have hp0R : p0.rejected = [] := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate; rfl
  have hp0S : ∀ t, p0.status ≠ ProposalStatus.approved t := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate; intro t ht; cases ht
  -- Step 2: Prove the generalized inductive invariant
  -- Invariant: Nodup, vote-permission, and threshold-on-approved are preserved through any vote sequence
  suffices key : ∀ (vs : List (Bool × Pubkey × Int)) (q : Proposal),
      q.approved.Nodup → q.rejected.Nodup →
      (∀ k, k ∈ q.approved → k ∉ q.rejected) →
      (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) →
      (∀ t, q.status = .approved t → ms.threshold ≤ q.approved.length) →
      vs.foldlM (fun (r : Proposal) (v : Bool × Pubkey × Int) =>
          if v.1 then proposalApprove ms r v.2.1 v.2.2 else proposalReject ms r v.2.1 v.2.2)
          q = .ok p →
      p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t, p.status = .approved t → ms.threshold ≤ p.approved.length) by
    obtain ⟨h1, h2, h3⟩ := key votes p0
      (by rw [hp0A]; exact List.nodup_nil)
      (by rw [hp0R]; exact List.nodup_nil)
      (by intro k hk; rw [hp0A] at hk; exact absurd hk (List.not_mem_nil))
      (by intro k hk; rw [hp0A] at hk; exact absurd hk (List.not_mem_nil))
      (by intro t ht; exact absurd ht (hp0S t))
      hrun
    exact ⟨h1, h2, h3 ts happ⟩
  -- Step 3: Induction on the vote list
  intro vs
  induction vs with
  | nil =>
    -- Base case: no votes, p = q
    intro q hndA _ _ hvote hthresh hfold
    -- [].foldlM f q = pure q = .ok q, so q = p
    unfold List.foldlM at hfold
    simp only [pure, Except.pure, Except.ok.injEq] at hfold
    subst hfold
    exact ⟨hndA, hvote, hthresh⟩
  | cons v rest ih =>
    -- Inductive case: one vote step, then the rest
    intro q hndA hndR hdisj hvote hthresh hfold
    -- Unfold foldlM for the cons case to get: step >>= rest
    unfold List.foldlM at hfold
    -- Case split on whether this is an approve or reject vote
    by_cases hv : v.1 = true
    · -- *** Approve branch ***
      simp only [hv, ite_true] at hfold
      -- Decompose the bind: proposalApprove must succeed with some q'
      obtain ⟨q', hstep, hrest⟩ := Except.bind_ok_elim hfold
      -- Establish the invariant conditions for q'
      -- (a) Nodup and disjointness preserved
      have hpres := Proofs.proposalApprove_preserves_disjoint_and_nodup ms q q' v.2.1 v.2.2
          hndA hndR hdisj hstep
      -- (b) The approver has vote permission
      have hvreq := Proofs.proposalApprove_requires_vote ms q q' v.2.1 v.2.2 hstep
      -- (c) All keys in q'.approved have vote permission
      have hvote' : ∀ k ∈ q'.approved, ms.memberHasPermission k .vote = true := by
        intro k hk
        have := proposalApprove_approved_mem ms q q' v.2.1 v.2.2 hstep k hk
        cases this with
        | inl h => subst h; exact hvreq.2
        | inr h => exact hvote k h
      -- (d) If q' is already Approved, threshold is met
      have hthresh' : ∀ t, q'.status = .approved t → ms.threshold ≤ q'.approved.length :=
        fun t ht => Proofs.proposalApprove_approved_implies_threshold ms q q' v.2.1 v.2.2 t hstep ht
      -- Apply the induction hypothesis
      exact ih q' hpres.1 hpres.2.1 hpres.2.2 hvote' hthresh' hrest
    · -- *** Reject branch ***
      have hv' : v.1 = false := by cases hb : v.1 <;> simp_all
      simp only [hv'] at hfold
      -- Decompose the bind: proposalReject must succeed with some q'
      obtain ⟨q', hstep, hrest⟩ := Except.bind_ok_elim hfold
      -- (a) Nodup and disjointness preserved
      have hpres := Proofs.proposalReject_preserves_disjoint_and_nodup ms q q' v.2.1 v.2.2
          hndA hndR hdisj hstep
      -- (b) All keys in q'.approved have vote permission (approved only shrinks)
      have hvote' : ∀ k ∈ q'.approved, ms.memberHasPermission k .vote = true := by
        intro k hk
        exact hvote k (proposalReject_approved_sub ms q q' v.2.1 v.2.2 hstep k hk)
      -- (c) Reject never sets status to .approved, so threshold condition is vacuously preserved
      have hthresh' : ∀ t, q'.status = .approved t → ms.threshold ≤ q'.approved.length := by
        intro t ht
        exact absurd ht (proposalReject_not_approved ms q q' v.2.1 v.2.2 hstep t)
      -- Apply the induction hypothesis
      exact ih q' hpres.1 hpres.2.1 hpres.2.2 hvote' hthresh' hrest
