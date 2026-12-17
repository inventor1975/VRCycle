-- VRCycle/Numbers/RealsBanachLt.lean
-- Finding p from c < 1 (Bernoulli), and Banach for every witnessed c < 1 (the curator, 2026-12-17 13:23: «Ок, продолжай»).
-- "c < 1" comes with its witness m: c ≤ 1 − ε_m; then p = 2^m (`tp m`, written as doubling) has c^p + c^p ≤ 1.
--   * F1 Bernoulli: x ≥ 0 ⇒ (1 + x)^n ≥ 1 + n·x  (`n·x` written `nmul n x`, repeated addition)        (`bernoulli`)
--   * F2 0 ≤ x ≤ 1 ⇒ (1 − x)^n·(1 + x)^n ≤ 1, as (1 − x²)^n                                          (`cpow_mul`, `cpow_le_one`)
--   * F3 (1 − ε_m)^(2^m) + (1 − ε_m)^(2^m) ≤ 1, from F1, F2 and 2^m·ε_m = 1, without division        (`half_pow`)
--   * F4 0 ≤ c ≤ b ⇒ c^n ≤ b^n                                                                        (`cpow_mono`)
--   * F5 Banach for every witnessed c < 1                                                             (`banach_lt`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 29, commit d001f5c):
-- the best p; c given as "not ≥ 1" without a witness (not operational).
-- Sabotage: (a) MEASURED and a MISS in substance — with the exponent 2^m − 1 THIS proof is refused (Bernoulli gives
-- only 2 − ε_m), yet the statement stays true for small m by direct count ((1 − ε_m)^(2^m − 1)·2 is 1, 54/64, ≈0.78 for
-- m = 1, 2, 3): the prediction confused a failing proof with a false claim. (b) ARGUED — F2 needs x ≤ 1 (else 1 − x² < 0);
-- here x = ε_m, so it is internal.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsBanachGen

namespace VR.Numbers

open VR

set_option genInjectivity false

/-- `n·x` as repeated addition. -/
def nmul : Nat → QExpr → QExpr
  | 0, _ => qzero
  | n + 1, x => qadd x (nmul n x)

/-- `2^m`, written as doubling. -/
def tp : Nat → Nat
  | 0 => 1
  | m + 1 => tp m + tp m

theorem nmul_add (x : QExpr) (a : Nat) : ∀ b, qEq (nmul (a + b) x) (qadd (nmul a x) (nmul b x))
  | 0 => by change qEq (nmul a x) (qadd (nmul a x) qzero); rat_ring
  | b + 1 => by
    change qEq (qadd x (nmul (a + b) x)) (qadd (nmul a x) (qadd x (nmul b x)))
    have ih := nmul_add x a b
    have e := qadd_respects (qEq_refl x) ih
    exact qEq_trans e (by rat_ring)

theorem nmul_lin (x y : QExpr) : ∀ n, qEq (qadd (nmul n x) (nmul n y)) (nmul n (qadd x y))
  | 0 => by change qEq (qadd qzero qzero) qzero; rat_ring
  | n + 1 => by
    change qEq (qadd (qadd x (nmul n x)) (qadd y (nmul n y))) (qadd (qadd x y) (nmul n (qadd x y)))
    have ih := nmul_lin x y n
    have e := qadd_respects (qEq_refl (qadd x y)) ih
    exact qEq_trans (by rat_ring) e

theorem nmul_respects {x y : QExpr} (h : qEq x y) : ∀ n, qEq (nmul n x) (nmul n y)
  | 0 => qEq_refl _
  | n + 1 => qadd_respects h (nmul_respects h n)

theorem nmul_nonneg {x : QExpr} (hx : qle qzero x) : ∀ n, qle qzero (nmul n x)
  | 0 => qle_refl _
  | n + 1 => by have := nmul_nonneg hx n; change qle qzero (qadd x (nmul n x)); rat_linarith

/-- `2^m·ε_m = 1`. -/
theorem nmul_tp : ∀ m, qEq (nmul (tp m) (qeps m)) qone
  | 0 => by change qEq (qadd (qeps 0) qzero) qone; have e : qEq (qeps 0) qone := qeps_zero; exact qle_antisymm (by rat_linarith) (by rat_linarith)
  | m + 1 => by
    change qEq (nmul (tp m + tp m) (qeps (m + 1))) qone
    have a := nmul_add (qeps (m + 1)) (tp m) (tp m)
    have b := nmul_lin (qeps (m + 1)) (qeps (m + 1)) (tp m)
    have c := nmul_respects (qeps_succ_add m) (tp m)
    exact qEq_trans a (qEq_trans b (qEq_trans c (nmul_tp m)))

theorem cpow_mono {a b : QExpr} (a0 : qle qzero a) (hab : qle a b) : ∀ n, qle (cpow a n) (cpow b n)
  | 0 => qle_refl _
  | n + 1 => by
    have ih := cpow_mono a0 hab n
    have p := cpow_nonneg a0 n
    have b0 : qle qzero b := qle_trans a0 hab
    have m1 := qmul_le_mul_of_nonneg hab p
    have m2 := qmul_le_mul_of_nonneg ih b0
    have i1 : qEq (qmul a (cpow a n)) (qmul (cpow a n) a) := by rat_ring
    have i2 : qEq (qmul b (cpow a n)) (qmul (cpow a n) b) := by rat_ring
    have i3 : qEq (qmul b (cpow b n)) (qmul (cpow b n) b) := by rat_ring
    change qle (qmul a (cpow a n)) (qmul b (cpow b n))
    rat_linarith

theorem cpow_le_one {a : QExpr} (a0 : qle qzero a) (a1 : qle a qone) : ∀ n, qle (cpow a n) qone
  | 0 => qle_refl _
  | n + 1 => by
    have ih := cpow_le_one a0 a1 n
    have p := cpow_nonneg a0 n
    have m := qmul_le_mul_of_nonneg a1 p
    have m2 := qmul_le_mul_of_nonneg ih (qle_of_qlt qone_pos)
    have i1 : qEq (qmul a (cpow a n)) (qmul (cpow a n) a) := by rat_ring
    have i2 : qEq (qmul qone (cpow a n)) (qmul (cpow a n) qone) := by rat_ring
    have i3 : qEq (qmul (cpow a n) qone) (cpow a n) := by rat_ring
    change qle (qmul a (cpow a n)) qone
    rat_linarith

theorem cpow_mul (a b : QExpr) : ∀ n, qEq (qmul (cpow a n) (cpow b n)) (cpow (qmul a b) n)
  | 0 => by change qEq (qmul qone qone) qone; rat_ring
  | n + 1 => by
    change qEq (qmul (qmul a (cpow a n)) (qmul b (cpow b n))) (qmul (qmul a b) (cpow (qmul a b) n))
    have ih := cpow_mul a b n
    have e := qmul_respects (qEq_refl (qmul a b)) ih
    exact qEq_trans (by rat_ring) e

/-- **F1. Bernoulli**: `(1 + x)^n ≥ 1 + n·x` for `x ≥ 0`. -/
theorem bernoulli {x : QExpr} (hx : qle qzero x) : ∀ n, qle (qadd qone (nmul n x)) (cpow (qadd qone x) n)
  | 0 => by change qle (qadd qone qzero) qone; rat_linarith
  | n + 1 => by
    have ih := bernoulli hx n
    have one0 : qle qzero (qadd qone x) := by have := qle_of_qlt qone_pos; rat_linarith
    have m := qmul_le_mul_of_nonneg ih one0
    have xn := qmul_nonneg (nmul_nonneg hx n) hx
    have i1 : qEq (qmul (qadd qone (nmul n x)) (qadd qone x))
        (qadd (qadd (qadd qone x) (nmul n x)) (qmul (nmul n x) x)) := by rat_ring
    have i2 : qEq (qmul (cpow (qadd qone x) n) (qadd qone x)) (qmul (qadd qone x) (cpow (qadd qone x) n)) := by rat_ring
    change qle (qadd qone (qadd x (nmul n x))) (qmul (qadd qone x) (cpow (qadd qone x) n))
    rat_linarith

/-- **F3**: `(1 − ε_m)^(2^m) + (1 − ε_m)^(2^m) ≤ 1`. -/
theorem half_pow (m : Nat) :
    qle (qadd (cpow (qsub qone (qeps m)) (tp m)) (cpow (qsub qone (qeps m)) (tp m))) qone := by
  have e0 := qeps_nonneg m
  have e1 : qle (qeps m) qone := by
    have := rc_qeps_anti (Nat.zero_le m); have z : qEq (qeps 0) qone := qeps_zero; rat_linarith
  have y0 : qle qzero (qsub qone (qeps m)) := by unfold qsub; rat_linarith
  -- (1 − x)(1 + x) = 1 − x², in [0, 1]
  have xx := qmul_nonneg e0 e0
  have xx1 := qmul_le_mul_of_nonneg e1 e0
  have i0 : qEq (qmul qone (qeps m)) (qeps m) := by rat_ring
  have w0 : qle qzero (qmul (qsub qone (qeps m)) (qadd qone (qeps m))) := by
    have i : qEq (qmul (qsub qone (qeps m)) (qadd qone (qeps m))) (qsub qone (qmul (qeps m) (qeps m))) := by
      unfold qsub; rat_ring
    unfold qsub at *; rat_linarith
  have w1 : qle (qmul (qsub qone (qeps m)) (qadd qone (qeps m))) qone := by
    have i : qEq (qmul (qsub qone (qeps m)) (qadd qone (qeps m))) (qsub qone (qmul (qeps m) (qeps m))) := by
      unfold qsub; rat_ring
    unfold qsub at *; rat_linarith
  have F2 := cpow_le_one w0 w1 (tp m)
  have prod := cpow_mul (qsub qone (qeps m)) (qadd qone (qeps m)) (tp m)
  -- (1 + x)^N ≥ 1 + N·x = 2
  have B := bernoulli e0 (tp m)
  have nt := nmul_tp m
  have yN := cpow_nonneg y0 (tp m)
  have zN2 : qle (qadd qone qone) (cpow (qadd qone (qeps m)) (tp m)) := by rat_linarith
  have mm := qmul_le_mul_of_nonneg zN2 yN
  have i1 : qEq (qmul (qadd qone qone) (cpow (qsub qone (qeps m)) (tp m)))
      (qadd (cpow (qsub qone (qeps m)) (tp m)) (cpow (qsub qone (qeps m)) (tp m))) := by rat_ring
  have i2 : qEq (qmul (cpow (qadd qone (qeps m)) (tp m)) (cpow (qsub qone (qeps m)) (tp m)))
      (qmul (cpow (qsub qone (qeps m)) (tp m)) (cpow (qadd qone (qeps m)) (tp m))) := by rat_ring
  rat_linarith

namespace MetricOp

/-- **F5. Banach for every witnessed c < 1**: complete M, `f` c-Lipschitz with `0 ≤ c ≤ 1 − ε_m` ⇒ a fixed point,
unique up to the space's equality. -/
theorem banach_lt (M : MetricOp) (hc : M.Complete) (f : M.X → M.X) {c : QExpr} (hf : Lip M M f c)
    (c0 : qle qzero c) (m : Nat) (hm : qle c (qsub qone (qeps m))) (x0 : M.X) :
    ∃ L, M.eqv (f L) L ∧ ∀ L', M.eqv (f L') L' → M.eqv L L' := by
  have mono := cpow_mono c0 hm (tp m)
  have h := half_pow m
  exact banach_gen M hc f hf c0 (tp m) (by rat_linarith) x0

end MetricOp

end VR.Numbers

#print axioms VR.Numbers.nmul_add
#print axioms VR.Numbers.nmul_lin
#print axioms VR.Numbers.nmul_tp
#print axioms VR.Numbers.cpow_mono
#print axioms VR.Numbers.cpow_le_one
#print axioms VR.Numbers.cpow_mul
#print axioms VR.Numbers.bernoulli
#print axioms VR.Numbers.half_pow
#print axioms VR.Numbers.MetricOp.banach_lt
