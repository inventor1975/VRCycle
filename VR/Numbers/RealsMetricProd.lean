-- VRCycle/Numbers/RealsMetricProd.lean
-- Metric spaces on the empty axiom list, step 4: products and Lipschitz maps (the curator, 2026-12-17 13:23:
-- «Ок, продолжай»).
--   * P1 `rmx x y` — the max of two VR reals, termwise; `qmx_close`, `rmx_respects`, `rmx_zero`, `rmx_le_add`
--   * P2 `prod M N` with `d = max(d_M, d_N)`; its equality is exactly "equal in both components" (`prod_eqv_iff`);
--     the projections are UC with ω = id (`UC_fst`, `UC_snd`)
--   * P3 `Lip f c :⇔ d(f x, f y) ≤ c·d(x, y)`; Lipschitz ⇒ UC with ω k = k + B, `c ≤ 2^B` (`Lip.uc`); compositions
--     multiply the constants (`Lip.comp`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 27, commit f691c9d):
-- a general contraction constant c < 1 in Banach; the sum metric; infinite products.
-- Sabotage: (a) ARGUED, not compiled — ω = id fails for c > 1: f x = 2x has d(x,y) ≤ ε_k but d(f x, f y) = 2·d(x,y).
-- (b) MEASURED, as predicted — the sum metric d_M + d_N is ALSO a metric on [] (built and checked in a scratch file,
-- not kept: the max is the one used here).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsMetricLim

namespace VR.Numbers

open VR

set_option genInjectivity false

-- ── P1: the max of two reals ────────────────────────────────────────────────────────────────────────────────────

theorem qmx_close {a a' b b' e : QExpr} (ha : qclose a a' e) (hb : qclose b b' e) : qclose (qmx a b) (qmx a' b') e := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  have g1 := qmx_ge_l a b; have g2 := qmx_ge_r a b; have g3 := qmx_ge_l a' b'; have g4 := qmx_ge_r a' b'
  unfold qsub at a1 a2 b1 b2
  have u : qle (qmx a b) (qadd (qmx a' b') e) := qmx_le (by rat_linarith) (by rat_linarith)
  have v : qle (qmx a' b') (qadd (qmx a b) e) := qmx_le (by rat_linarith) (by rat_linarith)
  unfold qclose qsub; exact ⟨by rat_linarith, by rat_linarith⟩

/-- The larger of two VR reals, termwise. -/
def rmx (x y : RExpr) : RExpr :=
  ⟨fun n => qmx (x.seq n) (y.seq n), fun k => by
    obtain ⟨N1, h1⟩ := x.cauchy k
    obtain ⟨N2, h2⟩ := y.cauchy k
    exact ⟨N1 + N2, fun m n hm hn => qmx_close
      (h1 m n (Nat.le_trans (Nat.le_add_right N1 N2) hm) (Nat.le_trans (Nat.le_add_right N1 N2) hn))
      (h2 m n (Nat.le_trans (Nat.le_add_left N2 N1) hm) (Nat.le_trans (Nat.le_add_left N2 N1) hn))⟩⟩

theorem rmx_respects {x x' y y' : RExpr} (hx : rEq x x') (hy : rEq y y') : rEq (rmx x y) (rmx x' y') := fun k => by
  obtain ⟨N1, h1⟩ := hx k
  obtain ⟨N2, h2⟩ := hy k
  exact ⟨N1 + N2, fun n hn => qmx_close (h1 n (Nat.le_trans (Nat.le_add_right N1 N2) hn))
    (h2 n (Nat.le_trans (Nat.le_add_left N2 N1) hn))⟩

theorem rmx_zero : rEq (rmx rzero rzero) rzero :=
  rEq_of_seq fun _ => qle_antisymm (qmx_le (qle_refl _) (qle_refl _)) (qmx_ge_l _ _)

theorem rle_rmx_l (a b : RExpr) : rle a (rmx a b) := rle_of_seq_le fun _ => qmx_ge_l _ _
theorem rle_rmx_r (a b : RExpr) : rle b (rmx a b) := rle_of_seq_le fun _ => qmx_ge_r _ _

/-- `a ≤ a₁ + a₂`, `b ≤ b₁ + b₂` give `max(a, b) ≤ max(a₁, b₁) + max(a₂, b₂)`. -/
theorem rmx_le_add {a b a1 a2 b1 b2 : RExpr} (ha : rle a (radd a1 a2)) (hb : rle b (radd b1 b2)) :
    rle (rmx a b) (radd (rmx a1 b1) (rmx a2 b2)) := fun j => by
  obtain ⟨N1, h1⟩ := ha j
  obtain ⟨N2, h2⟩ := hb j
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have u := h1 n (Nat.le_trans (Nat.le_add_right N1 N2) hn)
  have v := h2 n (Nat.le_trans (Nat.le_add_left N2 N1) hn)
  change qle (qsub (a.seq n) (qadd (a1.seq n) (a2.seq n))) (qeps j) at u
  change qle (qsub (b.seq n) (qadd (b1.seq n) (b2.seq n))) (qeps j) at v
  change qle (qsub (qmx (a.seq n) (b.seq n)) (qadd (qmx (a1.seq n) (b1.seq n)) (qmx (a2.seq n) (b2.seq n)))) (qeps j)
  have g1 := qmx_ge_l (a1.seq n) (b1.seq n); have g2 := qmx_ge_r (a1.seq n) (b1.seq n)
  have g3 := qmx_ge_l (a2.seq n) (b2.seq n); have g4 := qmx_ge_r (a2.seq n) (b2.seq n)
  unfold qsub at u v
  have w : qle (qmx (a.seq n) (b.seq n)) (qadd (qadd (qmx (a1.seq n) (b1.seq n)) (qmx (a2.seq n) (b2.seq n))) (qeps j)) :=
    qmx_le (by rat_linarith) (by rat_linarith)
  unfold qsub; rat_linarith

namespace MetricOp

-- ── P2: products ────────────────────────────────────────────────────────────────────────────────────────────────

/-- `M × N` with the max of the two distances. -/
def prod (M N : MetricOp) : MetricOp where
  X := M.X × N.X
  d := fun p q => rmx (M.d p.1 q.1) (N.d p.2 q.2)
  d_self := fun p => rEq_trans (rmx_respects (M.d_self p.1) (N.d_self p.2)) rmx_zero
  d_symm := fun p q => rmx_respects (M.d_symm p.1 q.1) (N.d_symm p.2 q.2)
  d_tri := fun p q r => rmx_le_add (M.d_tri p.1 q.1 r.1) (N.d_tri p.2 q.2 r.2)

/-- Equal in the product is equal in both components. -/
theorem prod_eqv_iff (M N : MetricOp) (p q : M.X × N.X) :
    (prod M N).eqv p q ↔ M.eqv p.1 q.1 ∧ N.eqv p.2 q.2 := by
  constructor
  · intro h
    have h' : rle (rmx (M.d p.1 q.1) (N.d p.2 q.2)) rzero := rle_of_rEq h
    exact ⟨rle_antisymm (rle_trans (rle_rmx_l _ _) h') (M.d_nonneg _ _),
      rle_antisymm (rle_trans (rle_rmx_r _ _) h') (N.d_nonneg _ _)⟩
  · intro ⟨h1, h2⟩
    exact rEq_trans (rmx_respects h1 h2) rmx_zero

theorem UC_fst (M N : MetricOp) : UC (prod M N) M (fun p => p.1) (fun k => k) :=
  fun _ _ _ h => rle_trans (rle_rmx_l _ _) h

theorem UC_snd (M N : MetricOp) : UC (prod M N) N (fun p => p.2) (fun k => k) :=
  fun _ _ _ h => rle_trans (rle_rmx_r _ _) h

-- ── P3: Lipschitz maps ──────────────────────────────────────────────────────────────────────────────────────────

/-- `f` is Lipschitz with the rational constant `c`. -/
def Lip (M N : MetricOp) (f : M.X → N.X) (c : QExpr) : Prop :=
  ∀ x y, rle (N.d (f x) (f y)) (rmul (rofQ c) (M.d x y))

/-- Scaling a small real: `0 ≤ c ≤ 2^B` and `a ≤ ε_{k+B}` give `c·a ≤ ε_k`. -/
theorem rle_scale {a : RExpr} {c : QExpr} {B k : Nat} (c0 : qle qzero c) (hB : qle c (qofInt (pow2 B)))
    (h : rle a (rofQ (qeps (k + B)))) : rle (rmul (rofQ c) a) (rofQ (qeps k)) := fun j => by
  obtain ⟨N, hN⟩ := h (j + B)
  refine ⟨N, fun n hn => ?_⟩
  have u := hN n hn
  change qle (qsub (a.seq n) (qeps (k + B))) (qeps (j + B)) at u
  change qle (qsub (qmul c (a.seq n)) (qeps k)) (qeps j)
  have u' : qle (a.seq n) (qadd (qeps (k + B)) (qeps (j + B))) := by unfold qsub at u; rat_linarith
  have m1 := qmul_le_mul_of_nonneg u' c0
  have e1 := qeps_nonneg (k + B); have e2 := qeps_nonneg (j + B)
  have m2 := qmul_le_mul_of_nonneg hB e1
  have m3 := qmul_le_mul_of_nonneg hB e2
  have p1 := qpow2_mul_eps B k
  have p2 := qpow2_mul_eps B j
  have i1 : qEq (qmul (qadd (qeps (k + B)) (qeps (j + B))) c) (qadd (qmul c (qeps (k + B))) (qmul c (qeps (j + B)))) := by
    rat_ring
  have i2 : qEq (qmul (a.seq n) c) (qmul c (a.seq n)) := by rat_ring
  have i3 : qEq (qmul c (qeps (k + B))) (qmul (qeps (k + B)) c) := by rat_ring
  have i4 : qEq (qmul c (qeps (j + B))) (qmul (qeps (j + B)) c) := by rat_ring
  have i5 : qEq (qmul (qofInt (pow2 B)) (qeps (k + B))) (qmul (qeps (k + B)) (qofInt (pow2 B))) := by rat_ring
  have i6 : qEq (qmul (qofInt (pow2 B)) (qeps (j + B))) (qmul (qeps (j + B)) (qofInt (pow2 B))) := by rat_ring
  unfold qsub; rat_linarith

/-- **Lipschitz ⇒ uniformly continuous**, with ω k = k + B. -/
theorem Lip.uc {M N : MetricOp} {f : M.X → N.X} {c : QExpr} {B : Nat} (hf : Lip M N f c) (c0 : qle qzero c)
    (hB : qle c (qofInt (pow2 B))) : UC M N f (fun k => k + B) :=
  fun _ x y h => rle_trans (hf x y) (rle_scale c0 hB h)

/-- Multiplying by `c ≥ 0` keeps `rle`. -/
theorem rmul_mono_l {a b : RExpr} {c : QExpr} (c0 : qle qzero c) (h : rle a b) : rle (rmul (rofQ c) a) (rmul (rofQ c) b) :=
  fun j => by
  obtain ⟨B, hB, _⟩ := qexpr_bound c
  obtain ⟨N, hN⟩ := h (j + B)
  refine ⟨N, fun n hn => ?_⟩
  have u := hN n hn
  change qle (qsub (a.seq n) (b.seq n)) (qeps (j + B)) at u
  change qle (qsub (qmul c (a.seq n)) (qmul c (b.seq n))) (qeps j)
  have u' : qle (a.seq n) (qadd (b.seq n) (qeps (j + B))) := by unfold qsub at u; rat_linarith
  have m1 := qmul_le_mul_of_nonneg u' c0
  have hB' : qle c (qofInt (pow2 B)) := by unfold qsub at hB; rat_linarith
  have m2 := qmul_le_mul_of_nonneg hB' (qeps_nonneg (j + B))
  have p := qpow2_mul_eps B j
  have i1 : qEq (qmul (qadd (b.seq n) (qeps (j + B))) c) (qadd (qmul c (b.seq n)) (qmul c (qeps (j + B)))) := by rat_ring
  have i2 : qEq (qmul (a.seq n) c) (qmul c (a.seq n)) := by rat_ring
  have i3 : qEq (qmul c (qeps (j + B))) (qmul (qeps (j + B)) c) := by rat_ring
  have i4 : qEq (qmul (qofInt (pow2 B)) (qeps (j + B))) (qmul (qeps (j + B)) (qofInt (pow2 B))) := by rat_ring
  unfold qsub; rat_linarith

/-- **Compositions multiply the constants.** -/
theorem Lip.comp {M N P : MetricOp} {f : M.X → N.X} {g : N.X → P.X} {c c' : QExpr} (hf : Lip M N f c)
    (hg : Lip N P g c') (c0' : qle qzero c') : Lip M P (fun x => g (f x)) (qmul c' c) := fun x y => by
  have a := hg (f x) (f y)
  have b := rmul_mono_l c0' (hf x y)
  have e : rEq (rmul (rofQ c') (rmul (rofQ c) (M.d x y))) (rmul (rofQ (qmul c' c)) (M.d x y)) :=
    rEq_of_seq fun n => by
      change qEq (qmul c' (qmul c ((M.d x y).seq n))) (qmul (qmul c' c) ((M.d x y).seq n))
      rat_ring
  exact rle_trans a (rle_trans b (rle_of_rEq e))

end MetricOp

end VR.Numbers

#print axioms VR.Numbers.qmx_close
#print axioms VR.Numbers.rmx
#print axioms VR.Numbers.rmx_respects
#print axioms VR.Numbers.rmx_zero
#print axioms VR.Numbers.rmx_le_add
#print axioms VR.Numbers.MetricOp.prod
#print axioms VR.Numbers.MetricOp.prod_eqv_iff
#print axioms VR.Numbers.MetricOp.UC_fst
#print axioms VR.Numbers.MetricOp.rle_scale
#print axioms VR.Numbers.MetricOp.Lip.uc
#print axioms VR.Numbers.MetricOp.rmul_mono_l
#print axioms VR.Numbers.MetricOp.Lip.comp
