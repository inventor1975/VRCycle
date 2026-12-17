-- VRCycle/Numbers/RealsMetricPoints.lean
-- Formal points: every point of a metric space is a formal point of its ball topology — the bridge in the other
-- direction, and the positive side of the 2026-12-17 locality repair (a ball containing a point cannot be covered by a
-- family with no member). The curator's queue (16.12 «закрываем дыры»).
--   * P1 `IsPoint T α` — inhabited, up-closed, down-directed, splits covers (any formal topology)
--   * P2 `ptOf M x` — the balls having x strictly inside; `ptOf_isPoint`, splitting by induction on the five rules
--   * P3 `ballTop_nondegenerate` — in ℚ every cover of the ball (0, ½) has a member
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 33, commit 5ae5fc8):
-- that every formal point comes from a point (completeness); points of the binary spread.
-- Sabotage, kinds named: (a) CLAIM FALSE, argued in the prediction (not compiled) — with the non-strict ptOf, x = ½ lies
-- in the closed ball (0, 1), whose roundness cover has no ball containing ½; (b) PROOF — up-closure needs d_tri (said).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsMetricCont

namespace VR.Numbers

open VR VRCycle VRCycle.Topology

set_option genInjectivity false

/-- **A formal point** of a formal topology. -/
structure IsPoint (T : FormalTopology) (α : T.S → Prop) : Prop where
  inhabited : ∃ a, α a
  up : ∀ a b, α a → T.le a b → α b
  down : ∀ a b, α a → α b → ∃ c, α c ∧ T.le c a ∧ T.le c b
  split : ∀ a (U : Set T.S), α a → T.cov a U → ∃ u, u ∈ U ∧ α u

namespace MetricOp

/-- The balls having `x` strictly inside. -/
def ptOf (M : MetricOp) (x : M.X) (a : M.X × Nat) : Prop :=
  ∃ m, rle (radd (M.d a.1 x) (rofQ (qeps m))) (rofQ (qeps a.2))

/-- `x` is strictly inside every ball centred at it. -/
theorem ptOf_self (M : MetricOp) (x : M.X) (k : Nat) : M.ptOf x (x, k) := by
  refine ⟨k + 1, ?_⟩
  have e : rEq (radd (M.d x x) (rofQ (qeps (k + 1)))) (rofQ (qeps (k + 1))) :=
    rEq_trans (radd_respects (M.d_self x) (rEq_refl _)) (rzero_add _)
  exact rle_trans (rle_of_rEq e) (rle_rofQ (rc_qeps_anti (Nat.le_succ k)))

theorem ptOf_up (M : MetricOp) (x : M.X) (a b : M.X × Nat) (ha : M.ptOf x a) (hab : M.ballLe a b) : M.ptOf x b := by
  obtain ⟨m, H⟩ := ha
  refine ⟨m, ?_⟩
  have t := radd_le_add (M.d_tri b.1 a.1 x) (rle_refl (rofQ (qeps m)))
  have r : rEq (radd (radd (M.d b.1 a.1) (M.d a.1 x)) (rofQ (qeps m)))
      (radd (M.d b.1 a.1) (radd (M.d a.1 x) (rofQ (qeps m)))) :=
    rEq_of_seq fun n => by
      change qEq (qadd (qadd ((M.d b.1 a.1).seq n) ((M.d a.1 x).seq n)) (qeps m))
        (qadd ((M.d b.1 a.1).seq n) (qadd ((M.d a.1 x).seq n) (qeps m)))
      rat_ring
  have u := radd_le_add (rle_of_rEq (M.d_symm b.1 a.1)) H
  exact rle_trans t (rle_trans (rle_of_rEq r) (rle_trans u hab))

/-- The ball `(x, r)` lies below a ball having `x` inside with room `ε_m`, once `r ≥ m`. -/
theorem center_below (M : MetricOp) (x : M.X) (a : M.X × Nat) {m r : Nat}
    (H : rle (radd (M.d a.1 x) (rofQ (qeps m))) (rofQ (qeps a.2))) (hr : m ≤ r) : M.ballLe (x, r) a :=
  rle_trans (radd_le_add (rle_of_rEq (M.d_symm x a.1)) (rle_rofQ (rc_qeps_anti hr))) H

theorem ptOf_down (M : MetricOp) (x : M.X) (a b : M.X × Nat) (ha : M.ptOf x a) (hb : M.ptOf x b) :
    ∃ c, M.ptOf x c ∧ M.ballLe c a ∧ M.ballLe c b := by
  obtain ⟨ma, Ha⟩ := ha
  obtain ⟨mb, Hb⟩ := hb
  exact ⟨(x, ma + mb), M.ptOf_self x _, M.center_below x a Ha (Nat.le_add_right ma mb),
    M.center_below x b Hb (Nat.le_add_left mb ma)⟩

theorem ptOf_split (M : MetricOp) (x : M.X) {a : M.X × Nat} {U : Set (M.X × Nat)} (h : (M.ballTop).cov a U) :
    M.ptOf x a → ∃ u, u ∈ U ∧ M.ptOf x u := by
  change CoverGen M.ballLe M.ballCov a U at h
  induction h with
  | basic hb =>
    intro ha
    rcases hb with hround | ⟨J, hJ⟩
    · obtain ⟨m, H⟩ := ha
      refine ⟨(x, m + 1), hround _ ⟨m + 1, ?_⟩, M.ptOf_self x _⟩
      have H' : rle (radd (M.d x _) (rofQ (qeps m))) (rofQ (qeps _)) :=
        rle_trans (radd_le_add (rle_of_rEq (M.d_symm _ _)) (rle_refl _)) H
      exact room_split H'
    · exact ⟨(x, J), hJ x, M.ptOf_self x J⟩
  | mem hm => intro ha; exact ⟨_, hm, ha⟩
  | trans _ _ ih1 ih2 =>
    intro ha
    obtain ⟨u, hu, hpu⟩ := ih1 ha
    exact ih2 u hu hpu
  | ref_mono hab _ ih =>
    intro ha
    exact ih (M.ptOf_up x _ _ ha hab)
  | meet _ _ ih1 ih2 =>
    intro ha
    obtain ⟨u, hu, hpu⟩ := ih1 ha
    obtain ⟨v, hv, hpv⟩ := ih2 ha
    obtain ⟨c, hpc, hcu, hcv⟩ := M.ptOf_down x u v hpu hpv
    exact ⟨c, ⟨u, hu, v, hv, hcu, hcv⟩, hpc⟩

/-- **Every point of a metric space is a formal point of its ball topology.** -/
theorem ptOf_isPoint (M : MetricOp) (x : M.X) : IsPoint M.ballTop (M.ptOf x) where
  inhabited := ⟨(x, 0), M.ptOf_self x 0⟩
  up := M.ptOf_up x
  down := M.ptOf_down x
  split := fun _ _ ha h => M.ptOf_split x h ha

end MetricOp

/-- **Non-degeneracy**: in the ball topology of ℚ every cover of the ball (0, ½) has a member. -/
theorem ballTop_nondegenerate (U : Set (QExpr × Nat)) (h : (qMetric.ballTop).cov (qzero, 1) U) : ∃ u, u ∈ U :=
  (qMetric.ptOf_split qzero h (qMetric.ptOf_self qzero 1)).elim fun u ⟨hu, _⟩ => ⟨u, hu⟩

end VR.Numbers

#print axioms VR.Numbers.MetricOp.ptOf_self
#print axioms VR.Numbers.MetricOp.ptOf_up
#print axioms VR.Numbers.MetricOp.center_below
#print axioms VR.Numbers.MetricOp.ptOf_down
#print axioms VR.Numbers.MetricOp.ptOf_split
#print axioms VR.Numbers.MetricOp.ptOf_isPoint
#print axioms VR.Numbers.ballTop_nondegenerate
