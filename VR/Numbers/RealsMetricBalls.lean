-- VRCycle/Numbers/RealsMetricBalls.lean
-- Metric spaces on the empty axiom list, step 5a: the ball formal topology (Vickers' localic completion, its formal
-- side) — the bridge from VR's metric spaces to VR's formal topology (the curator, 2026-12-17 13:45: «Да»).
--   * T1 formal balls `(x, k)` = b(x, ε_k); `(x, k) ≤ (y, j) :⇔ d(x, y) + ε_k ≤ ε_j` — a preorder from d x x ≈ 0 and
--     the triangle inequality                                                             (`ballLe`, `ballLe_refl/trans`)
--   * T2 strictly inside: `∃ m, d(x, y) + ε_j + ε_m ≤ ε_k`; it implies ≤                    (`ballLt`, `ballLe_of_lt`)
--   * T3 basic covers as supersets (no equality of sets): roundness, and "every point's ε_j-ball";
--     `ballTop M` — a FormalTopology for every metric space                                 (`ballCov`, `ballTop`)
--   * T4 `(x, k+1) ≤ (x, k)`; ≤ respects the space's equality; the two basic covers hold    (`ball_shrink`, …)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 30, commit 3ccbabc):
-- UC maps as ContinuousMaps (5b), formal points, the operational layer.
-- Sabotage, kinds named (rule of 2026-12-17): (a) CLAIM FALSE, argued by counterexample in the prediction — without the
-- radius in ≤, (0,2) ≤ (½,1) ≤ (1,1) but d(0,1) = 1 > ½; (b) PROOF — the only bound on d(x,z) here is d_tri (not run).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsMetricLim
import VR.Topology.FormalTopology

namespace VR.Numbers

open VR VRCycle VRCycle.Topology

set_option genInjectivity false

/-- `a ≤ a'`, `b ≤ b'` give `a + b ≤ a' + b'`. -/
theorem radd_le_add {a a' b b' : RExpr} (ha : rle a a') (hb : rle b b') : rle (radd a b) (radd a' b') := fun j => by
  obtain ⟨N1, h1⟩ := ha (j + 1)
  obtain ⟨N2, h2⟩ := hb (j + 1)
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have u := h1 n (Nat.le_trans (Nat.le_add_right N1 N2) hn)
  have v := h2 n (Nat.le_trans (Nat.le_add_left N2 N1) hn)
  change qle (qsub (a.seq n) (a'.seq n)) (qeps (j + 1)) at u
  change qle (qsub (b.seq n) (b'.seq n)) (qeps (j + 1)) at v
  change qle (qsub (qadd (a.seq n) (b.seq n)) (qadd (a'.seq n) (b'.seq n))) (qeps j)
  have e := qeps_succ_add j
  unfold qsub at *; rat_linarith

namespace MetricOp

-- ── T1 ──────────────────────────────────────────────────────────────────────────────────────────────────────────

/-- Formal inclusion of balls: `b(x, ε_k) ≤ b(y, ε_j) :⇔ d(x, y) + ε_k ≤ ε_j`. -/
def ballLe (M : MetricOp) (a b : M.X × Nat) : Prop :=
  rle (radd (M.d a.1 b.1) (rofQ (qeps a.2))) (rofQ (qeps b.2))

theorem ballLe_refl (M : MetricOp) (a : M.X × Nat) : M.ballLe a a :=
  rle_of_rEq (rEq_trans (radd_respects (M.d_self a.1) (rEq_refl _)) (rzero_add _))

theorem ballLe_trans (M : MetricOp) (a b c : M.X × Nat) (hab : M.ballLe a b) (hbc : M.ballLe b c) :
    M.ballLe a c := by
  -- d(x,z) + ε_k ≤ (d(x,y) + d(y,z)) + ε_k = d(y,z) + (d(x,y) + ε_k) ≤ d(y,z) + ε_j = (d(y,z) + ε_j) ≤ ε_i
  have t := radd_le_add (M.d_tri a.1 b.1 c.1) (rle_refl (rofQ (qeps a.2)))
  have r1 : rEq (radd (radd (M.d a.1 b.1) (M.d b.1 c.1)) (rofQ (qeps a.2)))
      (radd (M.d b.1 c.1) (radd (M.d a.1 b.1) (rofQ (qeps a.2)))) :=
    rEq_of_seq fun n => by
      change qEq (qadd (qadd ((M.d a.1 b.1).seq n) ((M.d b.1 c.1).seq n)) (qeps a.2))
        (qadd ((M.d b.1 c.1).seq n) (qadd ((M.d a.1 b.1).seq n) (qeps a.2)))
      rat_ring
  have u := radd_le_add (rle_refl (M.d b.1 c.1)) hab
  have r2 : rEq (radd (M.d b.1 c.1) (rofQ (qeps b.2))) (radd (M.d b.1 c.1) (rofQ (qeps b.2))) := rEq_refl _
  exact rle_trans t (rle_trans (rle_of_rEq r1) (rle_trans u (rle_trans (rle_of_rEq r2) hbc)))

-- ── T2 ──────────────────────────────────────────────────────────────────────────────────────────────────────────

/-- `a` lies strictly inside `b`: some `ε_m` of room is left. -/
def ballLt (M : MetricOp) (a b : M.X × Nat) : Prop :=
  ∃ m, rle (radd (radd (M.d a.1 b.1) (rofQ (qeps a.2))) (rofQ (qeps m))) (rofQ (qeps b.2))

theorem ballLe_of_lt (M : MetricOp) {a b : M.X × Nat} (h : M.ballLt a b) : M.ballLe a b := by
  obtain ⟨m, hm⟩ := h
  have z : rle (radd (M.d a.1 b.1) (rofQ (qeps a.2)))
      (radd (radd (M.d a.1 b.1) (rofQ (qeps a.2))) (rofQ (qeps m))) :=
    rle_of_seq_le fun n => by
      have := qeps_nonneg m
      change qle (qadd ((M.d a.1 b.1).seq n) (qeps a.2)) (qadd (qadd ((M.d a.1 b.1).seq n) (qeps a.2)) (qeps m))
      rat_linarith
  exact rle_trans z hm

-- ── T3 ──────────────────────────────────────────────────────────────────────────────────────────────────────────

/-- The basic covers, as supersets: (roundness) a family containing every ball strictly inside `a`; (radius) a family
containing, for some j, the ε_j-ball around every point. -/
def ballCov (M : MetricOp) (a : M.X × Nat) (U : Set (M.X × Nat)) : Prop :=
  (∀ c, M.ballLt c a → c ∈ U) ∨ (∃ j, ∀ y : M.X, (y, j) ∈ U)

/-- **The ball formal topology** of a metric space. -/
def ballTop (M : MetricOp) : FormalTopology :=
  FormalTopology.ofPresentation (M.X × Nat) M.ballLe M.ballLe_refl M.ballLe_trans M.ballCov

-- ── T4 ──────────────────────────────────────────────────────────────────────────────────────────────────────────

theorem ball_shrink (M : MetricOp) (x : M.X) (k : Nat) : M.ballLe (x, k + 1) (x, k) := by
  have e : rEq (radd (M.d x x) (rofQ (qeps (k + 1)))) (rofQ (qeps (k + 1))) :=
    rEq_trans (radd_respects (M.d_self x) (rEq_refl _)) (rzero_add _)
  exact rle_trans (rle_of_rEq e) (rle_rofQ (rc_qeps_anti (Nat.le_succ k)))

/-- Formal inclusion respects the space's equality. -/
theorem ballLe_respects (M : MetricOp) {x x' : M.X} (k : Nat) (h : M.eqv x x') : M.ballLe (x, k) (x', k) :=
  rle_trans (rle_of_rEq (rEq_trans (radd_respects h (rEq_refl _)) (rzero_add _))) (rle_refl _)

theorem cov_round (M : MetricOp) (a : M.X × Nat) : (M.ballTop).cov a (fun c => M.ballLt c a) :=
  CoverGen.basic (Or.inl fun _ h => h)

theorem cov_radius (M : MetricOp) (a : M.X × Nat) (j : Nat) : (M.ballTop).cov a (fun c => c.2 = j) :=
  CoverGen.basic (Or.inr ⟨j, fun _ => rfl⟩)

end MetricOp

end VR.Numbers

#print axioms VR.Numbers.radd_le_add
#print axioms VR.Numbers.MetricOp.ballLe_refl
#print axioms VR.Numbers.MetricOp.ballLe_trans
#print axioms VR.Numbers.MetricOp.ballLe_of_lt
#print axioms VR.Numbers.MetricOp.ballTop
#print axioms VR.Numbers.MetricOp.ball_shrink
#print axioms VR.Numbers.MetricOp.ballLe_respects
#print axioms VR.Numbers.MetricOp.cov_round
#print axioms VR.Numbers.MetricOp.cov_radius
