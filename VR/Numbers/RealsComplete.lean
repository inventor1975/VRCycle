-- VRCycle/Numbers/RealsComplete.lean
-- Cauchy completeness of VR's operational reals, on the empty axiom list (the curator, 2026-12-16 17:37: «Делай»).
--
-- Already in hand before this file: division (`rinvPos`, here in RealsOp; the constructive ordered field `ZRealCF.rCF`
-- in ZTL) and nested-interval completeness with Archimedes (`ZRootVR.vr_complete` in ZTL).  Missing was the general
-- form: the limit of a Cauchy SEQUENCE OF REALS.
--
-- The act must be in hand.  `RExpr.cauchy` says "∀ k, ∃ N" as a proposition: it asserts that a modulus exists, it does
-- not hand one over, and a limit cannot be DEFINED from a mere assertion without choice.  So a sequence of reals is
-- given here WITH its moduli as data — an inner modulus `μ i` for each real and an outer modulus `ν` (monotone) for the
-- sequence — and then the limit is one explicit act: `L(n) = x_{ν(n+2)}` read at `μ(ν(n+2), n+2)`.
--
-- MEASURED (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 4, commit 7030d6b):
--   * `RCauchySeq.lim`  — the limit is a VR real (its own Cauchy modulus: precision k from index k on);
--   * `lim_isLim`       — every x_i with i ≥ ν(k+2) is eventually within ε_k of it;
--   * `lim_unique`      — any two limits are identical (rEq);
--   * `reals_complete`  — together: every Cauchy sequence of reals with its moduli in hand has exactly one limit.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).  No `omega` (Lean 4.29.1
-- trap): ε-monotonicity by induction on `≤`.
import VR.Numbers.RealsOp

namespace VR.Numbers

open VR

set_option genInjectivity false

/-- Smaller index, larger precision bound: `a ≤ b → ε_b ≤ ε_a`. -/
theorem rc_qeps_anti {a b : Nat} (h : a ≤ b) : qle (qeps b) (qeps a) := by
  induction h with
  | refl => exact qle_refl _
  | step _ ih => exact qle_trans (qeps_succ_le _) ih

/-- Three quarters fit in one: `ε_{k+2} + ε_{k+2} + ε_{k+2} ≤ ε_k`. -/
theorem rc_three_eps (k : Nat) : qle (qadd (qadd (qeps (k + 2)) (qeps (k + 2))) (qeps (k + 2))) (qeps k) := by
  have h1 : qEq (qadd (qeps (k + 2)) (qeps (k + 2))) (qeps (k + 1)) := qeps_succ_add (k + 1)
  have h2 : qEq (qadd (qeps (k + 1)) (qeps (k + 1))) (qeps k) := qeps_succ_add k
  have h3 := qeps_nonneg (k + 2)
  rat_linarith

theorem rc_le_add_two {a b : Nat} (h : a ≤ b) : a + 2 ≤ b + 2 := Nat.succ_le_succ (Nat.succ_le_succ h)

/-- A Cauchy sequence of reals, WITH its moduli in hand. -/
structure RCauchySeq where
  x : Nat → RExpr
  /-- inner modulus: the modulus of the `i`-th real, as data -/
  μ : Nat → Nat → Nat
  hμ : ∀ i k m n, μ i k ≤ m → μ i k ≤ n → qclose ((x i).seq m) ((x i).seq n) (qeps k)
  /-- outer modulus: from index `ν k` on, the reals are eventually `ε_k`-close -/
  ν : Nat → Nat
  ν_mono : ∀ k, ν k ≤ ν (k + 1)
  hν : ∀ k i j, ν k ≤ i → ν k ≤ j → ∃ N, ∀ n, N ≤ n → qclose ((x i).seq n) ((x j).seq n) (qeps k)

namespace RCauchySeq

variable (S : RCauchySeq)

theorem ν_le {a b : Nat} (h : a ≤ b) : S.ν a ≤ S.ν b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (S.ν_mono _)

/-- **The limit**, one explicit act: `L(n) = x_{ν(n+2)}` read at `μ(ν(n+2), n+2)`. -/
def lim : RExpr :=
  ⟨fun n => (S.x (S.ν (n + 2))).seq (S.μ (S.ν (n + 2)) (n + 2)), fun k => by
    refine ⟨k, fun m n hm hn => ?_⟩
    obtain ⟨N', hN'⟩ := S.hν (k + 2) (S.ν (m + 2)) (S.ν (n + 2))
      (S.ν_le (rc_le_add_two hm)) (S.ν_le (rc_le_add_two hn))
    have hpr : S.μ (S.ν (m + 2)) (m + 2) ≤ S.μ (S.ν (m + 2)) (m + 2) + S.μ (S.ν (n + 2)) (n + 2) + N' :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hqr : S.μ (S.ν (n + 2)) (n + 2) ≤ S.μ (S.ν (m + 2)) (m + 2) + S.μ (S.ν (n + 2)) (n + 2) + N' :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    have hNr : N' ≤ S.μ (S.ν (m + 2)) (m + 2) + S.μ (S.ν (n + 2)) (n + 2) + N' := Nat.le_add_left _ _
    have a1 := qclose_mono (S.hμ (S.ν (m + 2)) (m + 2) _ _ (Nat.le_refl _) hpr) (rc_qeps_anti (rc_le_add_two hm))
    have a2 := hN' _ hNr
    have a3 := qclose_mono (S.hμ (S.ν (n + 2)) (n + 2) _ _ hqr (Nat.le_refl _)) (rc_qeps_anti (rc_le_add_two hn))
    exact qclose_mono (qclose_trans (qclose_trans a1 a2) a3) (rc_three_eps k)⟩

/-- `L` is a limit of the sequence. -/
def IsLim (L : RExpr) : Prop :=
  ∀ k, ∃ I, ∀ i, I ≤ i → ∃ N, ∀ n, N ≤ n → qclose ((S.x i).seq n) (L.seq n) (qeps k)

/-- **The limit is a limit.** -/
theorem lim_isLim : S.IsLim S.lim := by
  intro k
  refine ⟨S.ν (k + 2), fun i hi => ⟨S.μ i (k + 2) + k, fun n hn => ?_⟩⟩
  have hkn : k ≤ n := Nat.le_trans (Nat.le_add_left k _) hn
  have hmn : S.μ i (k + 2) ≤ n := Nat.le_trans (Nat.le_add_right _ k) hn
  obtain ⟨N', hN'⟩ := S.hν (k + 2) i (S.ν (n + 2)) hi (S.ν_le (rc_le_add_two hkn))
  have hns : n ≤ n + S.μ (S.ν (n + 2)) (n + 2) + N' := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hps : S.μ (S.ν (n + 2)) (n + 2) ≤ n + S.μ (S.ν (n + 2)) (n + 2) + N' :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hNs : N' ≤ n + S.μ (S.ν (n + 2)) (n + 2) + N' := Nat.le_add_left _ _
  have b1 := S.hμ i (k + 2) n _ hmn (Nat.le_trans hmn hns)
  have b2 := hN' _ hNs
  have b3 := qclose_mono (S.hμ (S.ν (n + 2)) (n + 2) _ _ hps (Nat.le_refl _)) (rc_qeps_anti (rc_le_add_two hkn))
  exact qclose_mono (qclose_trans (qclose_trans b1 b2) b3) (rc_three_eps k)

/-- **The limit is unique**: any two limits are identical. -/
theorem lim_unique {L L' : RExpr} (h : S.IsLim L) (h' : S.IsLim L') : rEq L L' := by
  intro k
  obtain ⟨I1, h1⟩ := h (k + 1)
  obtain ⟨I2, h2⟩ := h' (k + 1)
  obtain ⟨N1, hN1⟩ := h1 (I1 + I2) (Nat.le_add_right _ _)
  obtain ⟨N2, hN2⟩ := h2 (I1 + I2) (Nat.le_add_left _ _)
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have c1 := qclose_symm (hN1 n (Nat.le_trans (Nat.le_add_right N1 N2) hn))
  have c2 := hN2 n (Nat.le_trans (Nat.le_add_left N2 N1) hn)
  exact qclose_mono (qclose_trans c1 c2) (qle_of_qEq (qeps_succ_add k))

end RCauchySeq

/-- **VR's reals are Cauchy complete**: every Cauchy sequence of reals with its moduli in hand has a limit, unique up to `rEq`. -/
theorem reals_complete (S : RCauchySeq) :
    ∃ L : RExpr, S.IsLim L ∧ ∀ L' : RExpr, S.IsLim L' → rEq L L' :=
  ⟨S.lim, S.lim_isLim, fun _ h' => S.lim_unique S.lim_isLim h'⟩

end VR.Numbers

#print axioms VR.Numbers.rc_qeps_anti
#print axioms VR.Numbers.rc_three_eps
#print axioms VR.Numbers.RCauchySeq.lim
#print axioms VR.Numbers.RCauchySeq.lim_isLim
#print axioms VR.Numbers.RCauchySeq.lim_unique
#print axioms VR.Numbers.reals_complete
