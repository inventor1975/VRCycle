-- VRCycle/Numbers/RealsMetric.lean
-- Metric spaces on the empty axiom list, step 1 (the curator, 2026-12-17 12:39: «Да» on the shape).
--
-- Bishop's definition: a carrier `X` and a distance `d : X → X → ℝ_VR` with `d x x ≈ 0`, `d x y ≈ d y x` and the
-- triangle inequality (rle). VR's equality of points is a witness, so the space's equality is DEFINED by the distance:
-- `x ≈ y :⇔ d x y ≈ 0`.
--   * M1 derived, not assumed: `0 ≤ d x y`; `≈` is an equivalence; `d` respects `≈`
--                                                         (`d_nonneg`, `eqv_refl/symm/trans`, `d_respects_l`)
--   * M2 `|q| = max(q, −q)` (a decision, no LEM) and its laws; `|x|` of a VR real, termwise    (`qabs_*`, `rabs`)
--   * M3 ℚ with `|x − y|` is a metric space, its equality is exactly `qEq`  (`qMetric`, `qMetric_eqv_iff`)
--   * M4 VR's reals with `|x − y|` is a metric space, its equality is exactly `rEq` (`rMetric`, `rMetric_eqv_iff`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 24, commit 661a860):
-- [0,1] and products, Cauchy sequences and completeness, uniform continuity, Banach — steps 2–3.
-- Sabotage: (a) symmetry is needed for the equality to be symmetric — ARGUED by a counterexample, not compiled: the
-- quasi-metric d(x,y) = max(y − x, 0) has d x x = 0 and the triangle inequality, yet d(0,1) = 0 and d(1,0) = 1.
-- (b) MEASURED, and the prediction's reason was WRONG: with `|q| = q` (d x y = x − y) the triangle inequality still
-- holds (it is an identity); what is refused is symmetry (`x − y ≈ y − x`: normal forms differ).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsArch

namespace VR.Numbers

open VR

set_option genInjectivity false

-- ── M2: the absolute value ──────────────────────────────────────────────────────────────────────────────────────

/-- `|q| = max(q, −q)`: a decision on the order, no LEM. -/
def qabs (q : QExpr) : QExpr := qmx q (qneg q)

theorem qabs_ge (q : QExpr) : qle q (qabs q) := qmx_ge_l _ _
theorem qabs_ge_neg (q : QExpr) : qle (qneg q) (qabs q) := qmx_ge_r _ _
theorem qabs_le {q c : QExpr} (h1 : qle q c) (h2 : qle (qneg q) c) : qle (qabs q) c := qmx_le h1 h2

theorem qabs_nonneg (q : QExpr) : qle qzero (qabs q) := by
  have := qabs_ge q; have := qabs_ge_neg q; rat_linarith

theorem qabs_respects {a b : QExpr} (h : qEq a b) : qEq (qabs a) (qabs b) := by
  have a1 := qabs_ge a; have a2 := qabs_ge_neg a; have b1 := qabs_ge b; have b2 := qabs_ge_neg b
  exact qle_antisymm (qabs_le (by rat_linarith) (by rat_linarith)) (qabs_le (by rat_linarith) (by rat_linarith))

theorem qabs_neg (q : QExpr) : qEq (qabs (qneg q)) (qabs q) := by
  have a1 := qabs_ge q; have a2 := qabs_ge_neg q; have b1 := qabs_ge (qneg q); have b2 := qabs_ge_neg (qneg q)
  exact qle_antisymm (qabs_le (by rat_linarith) (by rat_linarith)) (qabs_le (by rat_linarith) (by rat_linarith))

theorem qabs_add (a b : QExpr) : qle (qabs (qadd a b)) (qadd (qabs a) (qabs b)) := by
  have a1 := qabs_ge a; have a2 := qabs_ge_neg a; have b1 := qabs_ge b; have b2 := qabs_ge_neg b
  exact qabs_le (by rat_linarith) (by rat_linarith)

/-- `||a| − |b|| ≤ e` whenever `|a − b| ≤ e`. -/
theorem qabs_close {a b e : QExpr} (h : qclose a b e) : qclose (qabs a) (qabs b) e := by
  obtain ⟨h1, h2⟩ := h
  have a1 := qabs_ge a; have a2 := qabs_ge_neg a; have b1 := qabs_ge b; have b2 := qabs_ge_neg b
  unfold qsub at h1 h2
  have u : qle (qabs a) (qadd (qabs b) e) := qabs_le (by rat_linarith) (by rat_linarith)
  have v : qle (qabs b) (qadd (qabs a) e) := qabs_le (by rat_linarith) (by rat_linarith)
  unfold qclose qsub; exact ⟨by rat_linarith, by rat_linarith⟩

theorem qabs_zero_of {q : QExpr} (h : qEq q qzero) : qEq (qabs q) qzero := by
  have a1 := qabs_ge q; have a2 := qabs_ge_neg q
  exact qle_antisymm (qabs_le (by rat_linarith) (by rat_linarith)) (qabs_nonneg q)

theorem zero_of_qabs {q : QExpr} (h : qEq (qabs q) qzero) : qEq q qzero := by
  have a1 := qabs_ge q; have a2 := qabs_ge_neg q
  exact qle_antisymm (by rat_linarith) (by rat_linarith)

/-- `|q| ≤ e` is `q` within `e` of zero. -/
theorem qclose_of_qabs {q e : QExpr} (h : qle (qabs q) e) : qclose q qzero e := by
  have a1 := qabs_ge q; have a2 := qabs_ge_neg q
  unfold qclose qsub; exact ⟨by rat_linarith, by rat_linarith⟩

theorem qabs_of_qclose {q e : QExpr} (h : qclose q qzero e) : qle (qabs q) e := by
  obtain ⟨h1, h2⟩ := h
  unfold qsub at h1 h2
  exact qabs_le (by rat_linarith) (by rat_linarith)

/-- `|x|` of a VR real: termwise, Cauchy with `x`'s own modulus. -/
def rabs (x : RExpr) : RExpr :=
  ⟨fun n => qabs (x.seq n), fun k => by
    obtain ⟨N, hN⟩ := x.cauchy k
    exact ⟨N, fun m n hm hn => qabs_close (hN m n hm hn)⟩⟩

/-- Termwise `≤` is `rle`. -/
theorem rle_of_seq_le {x y : RExpr} (h : ∀ n, qle (x.seq n) (y.seq n)) : rle x y := fun k =>
  ⟨0, fun n _ => by have := h n; have := qeps_nonneg k; unfold qsub; rat_linarith⟩

/-- `0 ≤ a + a` gives `0 ≤ a`. -/
theorem rle_half {a : RExpr} (h : rle rzero (radd a a)) : rle rzero a := fun k => by
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  change qle (qsub qzero (qadd (a.seq n) (a.seq n))) (qeps k) at h1
  change qle (qsub qzero (a.seq n)) (qeps k)
  have := qeps_nonneg k
  unfold qsub at *; rat_linarith

-- ── M1: the definition ──────────────────────────────────────────────────────────────────────────────────────────

/-- A metric space in Bishop's sense, the distance a VR real. -/
structure MetricOp where
  X : Type
  d : X → X → RExpr
  d_self : ∀ x, rEq (d x x) rzero
  d_symm : ∀ x y, rEq (d x y) (d y x)
  d_tri : ∀ x y z, rle (d x z) (radd (d x y) (d y z))

namespace MetricOp

/-- Equality of points, DEFINED by the distance. -/
def eqv (M : MetricOp) (x y : M.X) : Prop := rEq (M.d x y) rzero

theorem d_nonneg (M : MetricOp) (x y : M.X) : rle rzero (M.d x y) := by
  have t := M.d_tri x y x
  have h1 := rle_respects (M.d_self x) (radd_respects (rEq_refl _) (M.d_symm y x)) t
  exact rle_half h1

theorem eqv_refl (M : MetricOp) (x : M.X) : M.eqv x x := M.d_self x

theorem eqv_symm (M : MetricOp) {x y : M.X} (h : M.eqv x y) : M.eqv y x := rEq_trans (M.d_symm y x) h

/-- `a ≈ 0` and `b ≤ a + c` give `b ≤ c`. -/
theorem rle_drop_zero {a b c : RExpr} (ha : rEq a rzero) (h : rle b (radd a c)) : rle b c :=
  rle_respects (rEq_refl b) (rEq_trans (radd_respects ha (rEq_refl c)) (rzero_add c)) h

theorem eqv_trans (M : MetricOp) {x y z : M.X} (hxy : M.eqv x y) (hyz : M.eqv y z) : M.eqv x z := by
  have t := M.d_tri x y z
  have h1 : rle (M.d x z) rzero :=
    rle_respects (rEq_refl _) (rEq_trans (radd_respects hxy hyz) (radd_zero rzero)) t
  exact rle_antisymm h1 (M.d_nonneg x z)

/-- The distance respects equality of points (in its first place; the second by symmetry). -/
theorem d_respects_l (M : MetricOp) {x x' : M.X} (y : M.X) (h : M.eqv x x') : rEq (M.d x y) (M.d x' y) := by
  have t1 := rle_drop_zero h (M.d_tri x x' y)
  have t2 := rle_drop_zero (M.eqv_symm h) (M.d_tri x' x y)
  exact rle_antisymm t1 t2

end MetricOp

-- ── M3: the rationals ───────────────────────────────────────────────────────────────────────────────────────────

/-- ℚ with `|x − y|`. -/
def qMetric : MetricOp where
  X := QExpr
  d := fun x y => rofQ (qabs (qsub x y))
  d_self := fun x => rEq_of_seq fun _ => qabs_zero_of (by unfold qsub; rat_ring)
  d_symm := fun x y => rEq_of_seq fun _ =>
    qEq_trans (qabs_respects (show qEq (qsub x y) (qneg (qsub y x)) by unfold qsub; rat_ring)) (qabs_neg _)
  d_tri := fun x y z => rle_of_seq_le fun _ => by
    have a1 := qabs_ge (qsub x y); have a2 := qabs_ge_neg (qsub x y)
    have b1 := qabs_ge (qsub y z); have b2 := qabs_ge_neg (qsub y z)
    change qle (qabs (qsub x z)) (qadd (qabs (qsub x y)) (qabs (qsub y z)))
    unfold qsub at *
    exact qabs_le (by rat_linarith) (by rat_linarith)

/-- The metric equality of ℚ is exactly `qEq`. -/
theorem qMetric_eqv_iff (x y : QExpr) : qMetric.eqv x y ↔ qEq x y := by
  constructor
  · intro h
    have e := zero_of_qabs (qEq_of_rEq_rofQ h)
    unfold qsub at e; exact qle_antisymm (by rat_linarith) (by rat_linarith)
  · intro h
    exact rEq_of_seq fun _ => qabs_zero_of (by unfold qsub; exact qle_antisymm (by rat_linarith) (by rat_linarith))

-- ── M4: VR's reals ──────────────────────────────────────────────────────────────────────────────────────────────

/-- VR's reals with `|x − y|`. -/
def rMetric : MetricOp where
  X := RExpr
  d := fun x y => rabs (radd x (rneg y))
  d_self := fun x => rEq_of_seq fun n => qabs_zero_of (qadd_neg (x.seq n))
  d_symm := fun x y => rEq_of_seq fun n =>
    qEq_trans (qabs_respects (show qEq (qadd (x.seq n) (qneg (y.seq n))) (qneg (qadd (y.seq n) (qneg (x.seq n))))
      by rat_ring)) (qabs_neg _)
  d_tri := fun x y z => rle_of_seq_le fun n => by
    have a1 := qabs_ge (qadd (x.seq n) (qneg (y.seq n))); have a2 := qabs_ge_neg (qadd (x.seq n) (qneg (y.seq n)))
    have b1 := qabs_ge (qadd (y.seq n) (qneg (z.seq n))); have b2 := qabs_ge_neg (qadd (y.seq n) (qneg (z.seq n)))
    change qle (qabs (qadd (x.seq n) (qneg (z.seq n))))
      (qadd (qabs (qadd (x.seq n) (qneg (y.seq n)))) (qabs (qadd (y.seq n) (qneg (z.seq n)))))
    exact qabs_le (by rat_linarith) (by rat_linarith)

/-- The metric equality of VR's reals is exactly `rEq`. -/
theorem rMetric_eqv_iff (x y : RExpr) : rMetric.eqv x y ↔ rEq x y := by
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := h k
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    change qclose (qabs (qadd (x.seq n) (qneg (y.seq n)))) qzero (qeps k) at h1
    obtain ⟨c1, _⟩ := h1
    have a1 := qabs_ge (qadd (x.seq n) (qneg (y.seq n))); have a2 := qabs_ge_neg (qadd (x.seq n) (qneg (y.seq n)))
    unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
  · intro h k
    obtain ⟨N, hN⟩ := h k
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨c1, c2⟩ := hN n hn
    change qclose (qabs (qadd (x.seq n) (qneg (y.seq n)))) qzero (qeps k)
    have u : qle (qabs (qadd (x.seq n) (qneg (y.seq n)))) (qeps k) := by
      unfold qsub at c1 c2; exact qabs_le (by rat_linarith) (by rat_linarith)
    have z := qabs_nonneg (qadd (x.seq n) (qneg (y.seq n)))
    have := qeps_nonneg k
    unfold qclose qsub; exact ⟨by rat_linarith, by rat_linarith⟩

end VR.Numbers

#print axioms VR.Numbers.qabs_respects
#print axioms VR.Numbers.qabs_add
#print axioms VR.Numbers.qabs_close
#print axioms VR.Numbers.rabs
#print axioms VR.Numbers.MetricOp.d_nonneg
#print axioms VR.Numbers.MetricOp.eqv_trans
#print axioms VR.Numbers.MetricOp.d_respects_l
#print axioms VR.Numbers.qMetric
#print axioms VR.Numbers.qMetric_eqv_iff
#print axioms VR.Numbers.rMetric
#print axioms VR.Numbers.rMetric_eqv_iff
