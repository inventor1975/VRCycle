-- VRCycle/Numbers/RealsOmniscience.lean
-- A zero test on VR's reals implies an omniscience principle (the curator, 2026-12-16: «Делай, что можешь»).
--
-- The Spectrum table says "ℝ_op: DecidableEq ✗ (Markov)" — as a comment.  Here it becomes a theorem, in the shape the
-- curator's square suggests: the TOP ROW of the square — a branch that may be all zeros.  A branch `α` (a Boolean row)
-- names the real `x α` whose n-th approximation is `ε_j` for the first `j ≤ n` with `α j = true`, and `0` if there is
-- none yet.  Then
--   * `x α ≈ 0 ↔ α is all zeros`                                     (`xr_zero_iff`)
--   * `0 < x α → a 1 exists in α` (existence; the proof uses no axiom)  (`xr_pos_found`)
-- and so
--   * a zero test on the reals decides, for every branch, "all zeros or not"        (WLPO, `wlpo_of_zero_test`)
--   * a sign test (`0 < x ∨ x ≤ 0`) decides "all zeros, or here is a 1"           (LPO, `lpo_of_sign_test`).
-- NOT claimed: that VR refutes the tests (it cannot — it is consistent with classical logic).  Claimed: what they cost —
-- at least the decision of an infinite Boolean row (test ⇒ WLPO/LPO; the converses are not stated here),
-- the same OPEN as ZTL's `A ∨ ¬A` at `Z`.
--
-- MEASURED (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 6, commit cc54fda).
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsComplete
import VR.Continuum.Branch

namespace VR.Numbers

open VR

set_option genInjectivity false

/-- The first `1` of the row up to `n`, if any. -/
def hit (α : Nat → Bool) : Nat → Option Nat
  | 0 => match α 0 with
    | true => some 0
    | false => none
  | n + 1 => match hit α n with
    | some j => some j
    | none => match α (n + 1) with
      | true => some (n + 1)
      | false => none

theorem hit_succ_some {α : Nat → Bool} {n j : Nat} (h : hit α n = some j) : hit α (n + 1) = some j := by
  unfold hit; rw [h]

theorem hit_mono {α : Nat → Bool} {n j : Nat} (h : hit α n = some j) {m : Nat} (hm : n ≤ m) : hit α m = some j := by
  induction hm with
  | refl => exact h
  | step _ ih => exact hit_succ_some ih

theorem hit_spec (α : Nat → Bool) (n : Nat) : ∀ j, hit α n = some j → α j = true ∧ j ≤ n := by
  induction n with
  | zero =>
    intro j h
    unfold hit at h
    cases h0 : α 0 with
    | false => rw [h0] at h; change none = some j at h; cases h
    | true => rw [h0] at h; have e := Option.some.inj h; subst e; exact ⟨h0, Nat.le_refl 0⟩
  | succ n ih =>
    intro j h
    unfold hit at h
    cases hn : hit α n with
    | some j' =>
      rw [hn] at h; have e := Option.some.inj h; subst e
      exact ⟨(ih j' hn).1, Nat.le_succ_of_le (ih j' hn).2⟩
    | none =>
      rw [hn] at h
      cases ha : α (n + 1) with
      | false => rw [ha] at h; change none = some j at h; cases h
      | true => rw [ha] at h; have e := Option.some.inj h; subst e; exact ⟨ha, Nat.le_refl _⟩

theorem hit_at_true {α : Nat → Bool} {j : Nat} (ha : α j = true) : ∃ j', hit α j = some j' := by
  cases j with
  | zero => refine ⟨0, ?_⟩; unfold hit; rw [ha]
  | succ i =>
    cases hi : hit α i with
    | some j' => refine ⟨j', ?_⟩; unfold hit; rw [hi]
    | none => refine ⟨i + 1, ?_⟩; unfold hit; rw [hi, ha]

theorem hit_none_false {α : Nat → Bool} {m j : Nat} (hm : hit α m = none) (ha : α j = true) (hj : j ≤ m) : False := by
  obtain ⟨j', h⟩ := hit_at_true ha
  rw [hit_mono h hj] at hm
  cases hm

theorem hit_unique {α : Nat → Bool} {m n j j' : Nat} (h : hit α m = some j) (h' : hit α n = some j') : j = j' := by
  have e1 := hit_mono h (Nat.le_add_right m n)
  have e2 := hit_mono h' (Nat.le_add_left n m)
  rw [e1] at e2
  exact Option.some.inj e2

theorem hit_none_of_all {α : Nat → Bool} (h : ∀ n, α n = false) : ∀ n, hit α n = none := by
  intro n
  induction n with
  | zero => unfold hit; rw [h 0]
  | succ n ih => unfold hit; rw [ih, h (n + 1)]

/-- The n-th approximation of the row's real. -/
def xseq (α : Nat → Bool) (n : Nat) : QExpr :=
  match hit α n with
  | some j => qeps j
  | none => qzero

theorem xseq_some {α : Nat → Bool} {n j : Nat} (h : hit α n = some j) : xseq α n = qeps j := by unfold xseq; rw [h]
theorem xseq_none {α : Nat → Bool} {n : Nat} (h : hit α n = none) : xseq α n = qzero := by unfold xseq; rw [h]

theorem close_zero_eps {j k : Nat} (h : k ≤ j) : qclose qzero (qeps j) (qeps k) := by
  have ha := rc_qeps_anti h
  have h0 := qeps_nonneg j
  have h1 := qeps_nonneg k
  have hs : qEq (qsub qzero (qeps j)) (qneg (qeps j)) := by unfold qsub; rat_ring
  exact ⟨by rat_linarith, by rat_linarith⟩

theorem close_eps_zero {j k : Nat} (h : k ≤ j) : qclose (qeps j) qzero (qeps k) := qclose_symm (close_zero_eps h)

theorem k_le_of_none_some {α : Nat → Bool} {m n j k : Nat} (hm : hit α m = none) (hn : hit α n = some j)
    (hk : k ≤ m) : k ≤ j := by
  rcases Nat.lt_or_ge m j with hlt | hge
  · exact Nat.le_trans hk (Nat.le_of_lt hlt)
  · exact (hit_none_false hm (hit_spec α n j hn).1 hge).elim

/-- The real named by the row: `ε_j` at the first `1`, `0` while there is none. -/
def xr (α : Nat → Bool) : RExpr where
  seq := xseq α
  cauchy := fun k => ⟨k, fun m n hm hn => by
    cases hm' : hit α m with
    | none =>
      cases hn' : hit α n with
      | none => rw [xseq_none hm', xseq_none hn']; exact qclose_refl _ _ (qeps_nonneg k)
      | some j => rw [xseq_none hm', xseq_some hn']; exact close_zero_eps (k_le_of_none_some hm' hn' hm)
    | some j =>
      cases hn' : hit α n with
      | none => rw [xseq_some hm', xseq_none hn']; exact close_eps_zero (k_le_of_none_some hn' hm' hn)
      | some j' =>
        rw [xseq_some hm', xseq_some hn', hit_unique hm' hn']; exact qclose_refl _ _ (qeps_nonneg k)⟩

/-- An upper bound `x α ≤ 0` (eventually below every `ε_k`) kills every `1` of the row. -/
theorem xr_upper_kills {α : Nat → Bool}
    (h : ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → qle (qsub ((xr α).seq n) qzero) (qeps k)) : ∀ j, α j = false := by
  intro j
  cases hj : α j with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨N, hN⟩ := h (j + 1)
    obtain ⟨j', hh⟩ := hit_at_true hj
    have hsp := hit_spec α j j' hh
    have hb := hN (N + j) (Nat.le_add_right N j)
    change qle (qsub (xseq α (N + j)) qzero) (qeps (j + 1)) at hb
    rw [xseq_some (hit_mono hh (Nat.le_add_left j N))] at hb
    have ha := rc_qeps_anti hsp.2
    have he := qeps_succ_add j
    have hs : qEq (qsub (qeps j') qzero) (qeps j') := by unfold qsub; rat_ring
    have hle : qle (qeps (j + 1)) qzero := by rat_linarith
    exact (qlt_iff_le_not_le.mp (qeps_pos (j + 1))).2 hle

/-- **The top row: `x α ≈ 0` iff the row is all zeros.** -/
theorem xr_zero_iff (α : Nat → Bool) : rEq (xr α) rzero ↔ ∀ n, α n = false := by
  constructor
  · intro h
    exact xr_upper_kills (fun k => (h k).elim fun N hN => ⟨N, fun n hn => (hN n hn).1⟩)
  · intro h k
    refine ⟨0, fun n _ => ?_⟩
    change qclose (xseq α n) qzero (qeps k)
    rw [xseq_none (hit_none_of_all h n)]
    exact qclose_refl _ _ (qeps_nonneg k)

/-- **`0 < x α` gives a `1` in the row** (existence, on the empty axiom list). -/
theorem xr_pos_found {α : Nat → Bool} (h : rlt rzero (xr α)) : ∃ n, α n = true := by
  obtain ⟨k, N, hN⟩ := h
  have hb := hN N (Nat.le_refl N)
  change qle (qeps k) (qsub (xseq α N) qzero) at hb
  cases hh : hit α N with
  | some j => exact ⟨j, (hit_spec α N j hh).1⟩
  | none =>
    exfalso
    rw [xseq_none hh] at hb
    have hs : qEq (qsub qzero qzero) qzero := by unfold qsub; rat_ring
    have hle : qle (qeps k) qzero := by rat_linarith
    exact (qlt_iff_le_not_le.mp (qeps_pos k)).2 hle

/-- **A zero test on the reals decides every branch's top row: zero test ⇒ WLPO** (converse not stated). -/
theorem wlpo_of_zero_test (D : ∀ x : RExpr, rEq x rzero ∨ ¬ rEq x rzero) (α : VRCycle.Continuum.Branch) :
    (∀ n, α n = false) ∨ ¬ (∀ n, α n = false) :=
  (D (xr α)).elim (fun h => Or.inl ((xr_zero_iff α).mp h))
    (fun h => Or.inr (fun hall => h ((xr_zero_iff α).mpr hall)))

/-- **A sign test on the reals finds the 1 or proves there is none: LPO.** -/
theorem lpo_of_sign_test (D : ∀ x : RExpr, rlt rzero x ∨ rle x rzero) (α : VRCycle.Continuum.Branch) :
    (∀ n, α n = false) ∨ ∃ n, α n = true :=
  (D (xr α)).elim (fun h => Or.inr (xr_pos_found h)) (fun h => Or.inl (xr_upper_kills h))

end VR.Numbers

#print axioms VR.Numbers.xr
#print axioms VR.Numbers.xr_zero_iff
#print axioms VR.Numbers.xr_pos_found
#print axioms VR.Numbers.wlpo_of_zero_test
#print axioms VR.Numbers.lpo_of_sign_test
