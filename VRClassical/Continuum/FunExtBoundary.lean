-- VRCycle/Continuum/FunExtBoundary.lean — the classical boundary of `VR/Continuum/FunExt.lean`.  (2026-11-25)
--
-- Without continuity, agreement at every VERIFIED point (`cut α N`: finite information, nothing claimed after it)
-- does NOT give identity: classically there is a function that is 0 on every eventually-false branch and 1 on the
-- others.  It agrees with the constant 0 at every verified point and differs from it at the all-true branch — an
-- unverified point (an open tail) that no finite segment settles.  This is ZTL's `funext_obs_fails` on the
-- continuum: what the operational register earns by continuity (`nbhd_funext`), the classical register refuses.
--
-- Axiom profile: [propext, Classical.choice, Quot.sound] — by design: the counter-function decides "eventually
-- false", which only the excluded middle does.

import VR.Continuum.FunExt
import Mathlib.Data.Nat.Notation
import Mathlib.Order.Basic

namespace VRCycle.Continuum

/-- **Funext from the verified points needs continuity.** -/
theorem funext_needs_continuity :
    ∃ F G : Branch → ℕ, (∀ α N, F (cut α N) = G (cut α N)) ∧ F (fun _ => true) ≠ G (fun _ => true) := by
  classical
  refine ⟨fun _ => 0, fun α => if (∃ N, ∀ i, N ≤ i → α i = false) then 0 else 1, ?_, ?_⟩
  · intro α N
    show 0 = (if (∃ M, ∀ i, M ≤ i → cut α N i = false) then 0 else 1)
    rw [if_pos ⟨N, fun i hi => by
      show (if i < N then α i else false) = false
      rw [if_neg (Nat.not_lt.mpr hi)]⟩]
  · show 0 ≠ (if (∃ M, ∀ i, M ≤ i → (fun _ => true : Branch) i = false) then 0 else 1)
    rw [if_neg (fun ⟨M, hM⟩ => Bool.noConfusion (hM M (Nat.le_refl M)))]
    decide

#print axioms funext_needs_continuity

end VRCycle.Continuum
