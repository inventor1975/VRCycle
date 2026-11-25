-- VRCycle/Continuum/FunExt.lean
-- Operational Continuum (Path 1) — FUNCTION EXTENSIONALITY ON UNVERIFIED POINTS, licensed by continuity.  (2026-11-25)
--
-- THE LINE (the curator, 2026-11-25, "ZTL без propext → математика", direction A).  ZTL refutes the reading of
-- `funext` / `Quot.sound` on unverified data: two formulas that agree on every CLEAN input are not the same function
-- (`ZTL/lean/ZAxiomsRead.funext_obs_fails`: x ∧ x against x), while for ONE connective agreeing on the clean inputs IS
-- agreeing everywhere (`funext_obs_lift1/2`: a lift's value at Z is fixed by its clean values).  The continuum asks
-- the same question at the level of points: a VERIFIED point is finite information — a performed segment, nothing
-- claimed after it (`cut α N`: α's first N bits, then `false`); an UNVERIFIED point is a branch with an open, lawless
-- tail.  Do two functionals that agree at every verified point agree everywhere?
--
--   * `nbhd_funext` — YES for operationally presented functionals (`NbhdFun`): the value at any point is fixed by a
--     finite segment, and that segment extends to a verified point.  Continuity is what licenses funext on the
--     unverified — exactly as the lift licenses it for one ZTL connective;
--   * `continuity_funext` — the same for any F, G under the hypothesis `Continuity` (WC-N), carried, never adopted;
--   * `funext_finite_check` — under `Continuity` and `FanTheorem` (carried), identity reduces to FINITELY many
--     verified points: there is one depth M such that F = G everywhere iff F and G agree at every verified point of
--     depth M (2^M of them).  In ZTL's words: function identity becomes EARNABLE or REFUTABLE by a finite check —
--     no longer Z.
--   * the classical boundary (`VRClassical/Continuum/FunExtBoundary.lean`): without continuity, agreement at every
--     verified point does NOT give identity (a classical function separating eventually-false branches).
--
-- NOT NEW MATHEMATICS: this is density of the verified points and the classical equality test for total functionals
-- on Cantor space (Berger 1990; Escardó, "Seemingly impossible functional programs", 2007).  New here: the reading
-- — continuity is the condition under which ZTL's refused `funext` becomes safe on unverified input — and the proof
-- on VR's operational continuum, on the empty axiom list.

import VR.Continuum.Model

namespace VRCycle.Continuum

set_option genInjectivity false

/-- The VERIFIED point of depth `N` under `α`: α's first `N` bits, then nothing claimed (`false`). -/
def cut (α : Branch) (N : Nat) : Branch := fun i => if i < N then α i else false

theorem cut_below (α : Branch) {N i : Nat} (h : i < N) : cut α N i = α i := by
  show (if i < N then α i else false) = α i
  rw [if_pos h]

/-- Two branches that agree below `n` have the same performed segment of length `n`. -/
theorem take_of_agree {α β : Branch} : ∀ (n : Nat), (∀ i, i < n → α i = β i) → α.take n = β.take n
  | 0, _ => rfl
  | n + 1, h => by
    rw [Branch.take_succ, Branch.take_succ, take_of_agree n (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n)]

/-- A verified point of depth `N` keeps every performed segment of α up to `N`. -/
theorem take_cut (α : Branch) {N n : Nat} (h : n ≤ N) : (cut α N).take n = α.take n :=
  take_of_agree n (fun _ hi => cut_below α (Nat.lt_of_lt_of_le hi h))

/-- **Funext on unverified points, licensed by continuity (operational register).**  Two operationally presented
functionals that agree at every verified point agree at every point. -/
theorem nbhd_funext (F G : NbhdFun) (h : ∀ α N, F.eval (cut α N) = G.eval (cut α N)) (α : Branch) :
    F.eval α = G.eval α := by
  obtain ⟨n1, h1⟩ := NbhdFun.continuity_of_nbhd F α
  obtain ⟨n2, h2⟩ := NbhdFun.continuity_of_nbhd G α
  have eF : F.eval α = F.eval (cut α (n1 + n2)) :=
    h1 _ (take_cut α (Nat.le_add_right n1 n2)).symm
  have eG : G.eval α = G.eval (cut α (n1 + n2)) :=
    h2 _ (take_cut α (Nat.le_add_left n2 n1)).symm
  rw [eF, eG]
  exact h α (n1 + n2)

/-- The same for any functions, under `Continuity` (WC-N) carried as a hypothesis. -/
theorem continuity_funext (hC : Continuity) (F G : Branch → Nat) (h : ∀ α N, F (cut α N) = G (cut α N))
    (α : Branch) : F α = G α := by
  obtain ⟨n1, h1⟩ := hC F α
  obtain ⟨n2, h2⟩ := hC G α
  have eF : F α = F (cut α (n1 + n2)) := h1 _ (take_cut α (Nat.le_add_right n1 n2)).symm
  have eG : G α = G (cut α (n1 + n2)) := h2 _ (take_cut α (Nat.le_add_left n2 n1)).symm
  rw [eF, eG]
  exact h α (n1 + n2)

/-- **A finite check decides identity** under `Continuity` and `FanTheorem` (both carried): one depth `M` such that
F = G everywhere iff F and G agree at every verified point of depth `M` — a point of depth `M` is fixed by its
first `M` bits, so these are 2^M checks. -/
theorem funext_finite_check (hC : Continuity) (hF : FanTheorem) (F G : Branch → Nat) :
    ∃ M, (∀ α, F α = G α) ↔ (∀ α, F (cut α M) = G (cut α M)) := by
  obtain ⟨NF, hNF⟩ := uniform_continuity hC hF F
  obtain ⟨NG, hNG⟩ := uniform_continuity hC hF G
  refine ⟨NF + NG, fun h α => h (cut α (NF + NG)), fun h α => ?_⟩
  have eF : F α = F (cut α (NF + NG)) := hNF α _ (take_cut α (Nat.le_add_right NF NG)).symm
  have eG : G α = G (cut α (NF + NG)) := hNG α _ (take_cut α (Nat.le_add_left NG NF)).symm
  rw [eF, eG]
  exact h α

end VRCycle.Continuum

#print axioms VRCycle.Continuum.take_cut
#print axioms VRCycle.Continuum.nbhd_funext
#print axioms VRCycle.Continuum.continuity_funext
#print axioms VRCycle.Continuum.funext_finite_check
