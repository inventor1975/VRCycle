-- VRCycle/Numbers/ComplexOp.lean
-- ℂ over VR's operational reals, on the empty axiom list (the curator, 2026-12-16 17:49: «Делай, что можешь»).
--
-- Already in hand: ℚ(i) — the Gaussian rationals `GaussE` (witnessed layer on `[]`) and their quotient bridge `GaussQ`
-- (VRClassical/Continuum/GaussianRational.lean, the ℂ node of the spectrum ℤ → ℚ → ℂ → ℝ → Ω).  Missing was ℂ with REAL
-- parts.  Here: a complex number is a pair of operational reals; identity is componentwise `rEq`; the ring laws are
-- `cr_ring` identities on the components; the inverse takes the act in hand — a positivity witness for |z|² — exactly
-- as `rinvPos` does for the reals (zero is not decidable on ℝ, so it is not on ℂ either).  No order is attempted.
--
-- MEASURED (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 5, commit 01769bc):
--   `cEq` an equivalence; `cxadd`/`cneg`/`cxmul` respect it; commutative-ring laws; `ci_sq` (i·i ≈ −1);
--   `cxmul_cinv` (z · z⁻¹ ≈ 1 given the witness); `cxconj` with `cxmul_cxconj` (z · z̄ ≈ |z|²).
--
-- Names `cx…`, not `c…`: VRClassical/Numbers/Complex.lean owns cadd/cmul/cconj/cone/czero in the same namespace
-- (the two collided when VRClassical.Numbers imports both; CI red 16.12 from 406f20d, renamed the same day).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsOp

namespace VR.Numbers

open VR

set_option genInjectivity false

/-- A complex number over the operational reals. -/
structure CExpr where
  re : RExpr
  im : RExpr

/-- Identity: componentwise. -/
def cEq (z w : CExpr) : Prop := rEq z.re w.re ∧ rEq z.im w.im

theorem cEq_refl (z : CExpr) : cEq z z := ⟨rEq_refl _, rEq_refl _⟩
theorem cEq_symm {z w : CExpr} (h : cEq z w) : cEq w z := ⟨rEq_symm h.1, rEq_symm h.2⟩
theorem cEq_trans {z w u : CExpr} (h1 : cEq z w) (h2 : cEq w u) : cEq z u :=
  ⟨rEq_trans h1.1 h2.1, rEq_trans h1.2 h2.2⟩

def cxzero : CExpr := ⟨rzero, rzero⟩
def cxone : CExpr := ⟨rone, rzero⟩
/-- The imaginary unit. -/
def ci : CExpr := ⟨rzero, rone⟩
/-- A real as a complex number. -/
def cofR (x : RExpr) : CExpr := ⟨x, rzero⟩

def cxadd (z w : CExpr) : CExpr := ⟨radd z.re w.re, radd z.im w.im⟩
def cneg (z : CExpr) : CExpr := ⟨rneg z.re, rneg z.im⟩
/-- `(a + bi)(c + di) = (ac − bd) + (ad + bc)i`. -/
def cxmul (z w : CExpr) : CExpr :=
  ⟨radd (rmul z.re w.re) (rneg (rmul z.im w.im)), radd (rmul z.re w.im) (rmul z.im w.re)⟩
/-- The conjugate. -/
def cxconj (z : CExpr) : CExpr := ⟨z.re, rneg z.im⟩
/-- `|z|² = re² + im²`, a real. -/
def cnormSq (z : CExpr) : RExpr := radd (rmul z.re z.re) (rmul z.im z.im)

/-! ### The operations respect the identity -/

theorem cxadd_respects {z z' w w' : CExpr} (hz : cEq z z') (hw : cEq w w') : cEq (cxadd z w) (cxadd z' w') :=
  ⟨radd_respects hz.1 hw.1, radd_respects hz.2 hw.2⟩

theorem cneg_respects {z z' : CExpr} (hz : cEq z z') : cEq (cneg z) (cneg z') :=
  ⟨rneg_respects hz.1, rneg_respects hz.2⟩

theorem cxmul_respects {z z' w w' : CExpr} (hz : cEq z z') (hw : cEq w w') : cEq (cxmul z w) (cxmul z' w') :=
  ⟨radd_respects (rmul_respects hz.1 hw.1) (rneg_respects (rmul_respects hz.2 hw.2)),
   radd_respects (rmul_respects hz.1 hw.2) (rmul_respects hz.2 hw.1)⟩

/-! ### Commutative-ring laws (componentwise `cr_ring`) -/

theorem cxadd_comm (z w : CExpr) : cEq (cxadd z w) (cxadd w z) := by
  refine ⟨?_, ?_⟩ <;> dsimp only [cxadd, cxmul] <;> cr_ring RExpr.cr
theorem cxadd_assoc (z w u : CExpr) : cEq (cxadd (cxadd z w) u) (cxadd z (cxadd w u)) := by
  refine ⟨?_, ?_⟩ <;> dsimp only [cxadd, cxmul] <;> cr_ring RExpr.cr
theorem cxzero_add (z : CExpr) : cEq (cxadd cxzero z) z :=
  ⟨by change rEq (radd rzero z.re) z.re; cr_ring RExpr.cr, by change rEq (radd rzero z.im) z.im; cr_ring RExpr.cr⟩
theorem cxadd_neg (z : CExpr) : cEq (cxadd z (cneg z)) cxzero :=
  ⟨by change rEq (radd z.re (rneg z.re)) rzero; cr_ring RExpr.cr,
   by change rEq (radd z.im (rneg z.im)) rzero; cr_ring RExpr.cr⟩
theorem cxmul_comm (z w : CExpr) : cEq (cxmul z w) (cxmul w z) := by
  refine ⟨?_, ?_⟩ <;> dsimp only [cxadd, cxmul] <;> cr_ring RExpr.cr
theorem cxmul_assoc (z w u : CExpr) : cEq (cxmul (cxmul z w) u) (cxmul z (cxmul w u)) := by
  refine ⟨?_, ?_⟩ <;> dsimp only [cxadd, cxmul] <;> cr_ring RExpr.cr
theorem cxone_mul (z : CExpr) : cEq (cxmul cxone z) z :=
  ⟨by change rEq (radd (rmul rone z.re) (rneg (rmul rzero z.im))) z.re; cr_ring RExpr.cr,
   by change rEq (radd (rmul rone z.im) (rmul rzero z.re)) z.im; cr_ring RExpr.cr⟩
theorem cxmul_add (z w u : CExpr) : cEq (cxmul z (cxadd w u)) (cxadd (cxmul z w) (cxmul z u)) := by
  refine ⟨?_, ?_⟩ <;> dsimp only [cxadd, cxmul] <;> cr_ring RExpr.cr

/-- **i · i ≈ −1.** -/
theorem ci_sq : cEq (cxmul ci ci) (cneg cxone) :=
  ⟨by change rEq (radd (rmul rzero rzero) (rneg (rmul rone rone))) (rneg rone); cr_ring RExpr.cr,
   by change rEq (radd (rmul rzero rone) (rmul rone rzero)) (rneg rzero); cr_ring RExpr.cr⟩

/-- `z · z̄ ≈ |z|²` (a real). -/
theorem cxmul_cxconj (z : CExpr) : cEq (cxmul z (cxconj z)) (cofR (cnormSq z)) :=
  ⟨by change rEq (radd (rmul z.re z.re) (rneg (rmul z.im (rneg z.im)))) (radd (rmul z.re z.re) (rmul z.im z.im))
      cr_ring RExpr.cr,
   by change rEq (radd (rmul z.re (rneg z.im)) (rmul z.im z.re)) rzero; cr_ring RExpr.cr⟩

/-! ### The inverse, with the act in hand -/

/-- `z⁻¹ = z̄ / |z|²`, given a positivity witness for `|z|²`. -/
def cinv (z : CExpr) (k N : Nat) (hw : PosWitness (cnormSq z) k N) : CExpr :=
  ⟨rmul z.re (rinvPos (cnormSq z) k N hw), rneg (rmul z.im (rinvPos (cnormSq z) k N hw))⟩

/-- **z · z⁻¹ ≈ 1**, given a positivity witness for `|z|²`. -/
theorem cxmul_cinv (z : CExpr) (k N : Nat) (hw : PosWitness (cnormSq z) k N) : cEq (cxmul z (cinv z k N hw)) cxone := by
  have hu := rinvPos_mul (cnormSq z) k N hw
  refine ⟨?_, ?_⟩
  · have e : rEq (radd (rmul z.re (rmul z.re (rinvPos (cnormSq z) k N hw)))
        (rneg (rmul z.im (rneg (rmul z.im (rinvPos (cnormSq z) k N hw))))))
        (rmul (radd (rmul z.re z.re) (rmul z.im z.im)) (rinvPos (cnormSq z) k N hw)) := by cr_ring RExpr.cr
    exact rEq_trans e hu
  · change rEq (radd (rmul z.re (rneg (rmul z.im (rinvPos (cnormSq z) k N hw))))
        (rmul z.im (rmul z.re (rinvPos (cnormSq z) k N hw)))) rzero
    cr_ring RExpr.cr

end VR.Numbers

#print axioms VR.Numbers.cxmul_respects
#print axioms VR.Numbers.cxmul_assoc
#print axioms VR.Numbers.cxmul_add
#print axioms VR.Numbers.ci_sq
#print axioms VR.Numbers.cxmul_cxconj
#print axioms VR.Numbers.cxmul_cinv
