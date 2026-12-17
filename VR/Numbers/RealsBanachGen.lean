-- VRCycle/Numbers/RealsBanachGen.lean
-- Banach's fixed point theorem with a general constant (the curator, 2026-12-17 13:23: «Ок, продолжай»).
--   * G1 `fiter f p`; `Lip f c` ⇒ `Lip (fiter f p) (c^p)`; `fiter f p (f x) = f (fiter f p x)`   (`Lip.fiter`, `fiter_comm`)
--   * G2 `0 ≤ q`, `q + q ≤ 1`, `d(g x, g y) ≤ q·d(x, y)` ⇒ `g` is a contraction by ½            (`contr_of_lip`)
--   * G3 complete M, `Lip f c`, `c ≥ 0`, a p (DATA) with `c^p + c^p ≤ 1` ⇒ a fixed point, unique (`banach_gen`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 28, commit be3e159):
-- FINDING p from c < 1 (an Archimedean search, a separate statement); c ≥ 1.
-- Sabotage: (a) MEASURED — `c^p ≤ 1` in place of `c^p + c^p ≤ 1` is refused in G2 (no certificate for 0 ≤ 1 − 2q).
-- (b) the prediction said f's respect of equality is needed "only" for `f L` being a fixed point of the iterate — a MISS
-- in that detail: it is needed twice, there and in carrying uniqueness over (a fixed point of f is one of the iterate).
-- Found on the way: `rat_linarith` does not see q·ε ≥ 0 from q ≥ 0, ε ≥ 0 — products must be supplied.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsBanach
import VR.Numbers.RealsMetricProd

namespace VR.Numbers

open VR

set_option genInjectivity false

/-- `c^p` for a rational `c`. -/
def cpow (c : QExpr) : Nat → QExpr
  | 0 => qone
  | n + 1 => qmul c (cpow c n)

theorem cpow_nonneg {c : QExpr} (c0 : qle qzero c) : ∀ n, qle qzero (cpow c n)
  | 0 => qle_of_qlt qone_pos
  | n + 1 => qmul_nonneg c0 (cpow_nonneg c0 n)

namespace MetricOp

/-- The p-fold iterate. -/
def fiter {M : MetricOp} (f : M.X → M.X) : Nat → M.X → M.X
  | 0, x => x
  | n + 1, x => f (fiter f n x)

theorem fiter_comm {M : MetricOp} (f : M.X → M.X) : ∀ p x, fiter f p (f x) = f (fiter f p x)
  | 0, _ => rfl
  | p + 1, x => by
    show f (fiter f p (f x)) = f (f (fiter f p x))
    rw [fiter_comm f p x]

/-- The identity is Lipschitz with constant 1. -/
theorem Lip.id (M : MetricOp) : Lip M M (fun x => x) qone := fun x y =>
  rle_of_rEq (rEq_symm (rEq_of_seq fun n => by
    change qEq (qmul qone ((M.d x y).seq n)) ((M.d x y).seq n)
    rat_ring))

/-- **G1**: the p-fold iterate of a `c`-Lipschitz map is `c^p`-Lipschitz. -/
theorem Lip.fiter {M : MetricOp} {f : M.X → M.X} {c : QExpr} (hf : Lip M M f c) (c0 : qle qzero c) :
    ∀ p, Lip M M (fiter f p) (cpow c p)
  | 0 => Lip.id M
  | p + 1 => by
    show Lip M M (fun x => f (MetricOp.fiter f p x)) (qmul c (cpow c p))
    exact Lip.comp (f := MetricOp.fiter f p) (g := f) (Lip.fiter hf c0 p) hf c0

/-- **G2**: `d(g x, g y) ≤ q·d(x, y)` with `0 ≤ q`, `q + q ≤ 1` is a contraction by ½. -/
theorem contr_of_lip {M : MetricOp} {g : M.X → M.X} {q : QExpr} (hg : Lip M M g q) (q0 : qle qzero q)
    (hq : qle (qadd q q) qone) : M.Contr g := fun x y j => by
  obtain ⟨N1, h1⟩ := hg x y (j + 2)
  obtain ⟨N2, h2⟩ := M.d_nonneg x y (j + 2)
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have u := h1 n (Nat.le_trans (Nat.le_add_right N1 N2) hn)
  have v := h2 n (Nat.le_trans (Nat.le_add_left N2 N1) hn)
  change qle (qsub ((M.d (g x) (g y)).seq n) (qmul q ((M.d x y).seq n))) (qeps (j + 2)) at u
  change qle (qsub qzero ((M.d x y).seq n)) (qeps (j + 2)) at v
  change qle (qsub (qadd ((M.d (g x) (g y)).seq n) ((M.d (g x) (g y)).seq n)) ((M.d x y).seq n)) (qeps j)
  -- (1 − 2q)·(D + ε) ≥ 0
  have w := qmul_nonneg (show qle qzero (qsub qone (qadd q q)) by unfold qsub; rat_linarith)
    (show qle qzero (qadd ((M.d x y).seq n) (qeps (j + 2))) by unfold qsub at v; rat_linarith)
  have i : qEq (qmul (qsub qone (qadd q q)) (qadd ((M.d x y).seq n) (qeps (j + 2))))
      (qadd (qadd (qsub ((M.d x y).seq n) (qadd (qmul q ((M.d x y).seq n)) (qmul q ((M.d x y).seq n)))) (qeps (j + 2)))
        (qneg (qadd (qmul q (qeps (j + 2))) (qmul q (qeps (j + 2)))))) := by unfold qsub; rat_ring
  have m := qmul_le_mul_of_nonneg hq (qeps_nonneg (j + 2))
  have i2 : qEq (qmul (qadd q q) (qeps (j + 2))) (qadd (qmul q (qeps (j + 2))) (qmul q (qeps (j + 2)))) := by rat_ring
  have i3 : qEq (qmul qone (qeps (j + 2))) (qeps (j + 2)) := by rat_ring
  have t := rc_three_eps j
  have e0 := qeps_nonneg (j + 2)
  have qe := qmul_nonneg q0 e0
  unfold qsub at *; rat_linarith

/-- A `c`-Lipschitz map respects the space's equality. -/
theorem Lip.respects {M : MetricOp} {f : M.X → M.X} {c : QExpr} (hf : Lip M M f c) (c0 : qle qzero c)
    {x y : M.X} (h : M.eqv x y) : M.eqv (f x) (f y) := by
  obtain ⟨B, hB, _⟩ := qexpr_bound c
  have hB' : qle c (qofInt (pow2 B)) := by unfold qsub at hB; rat_linarith
  exact UC.respects (Lip.uc hf c0 hB') h

/-- **G3. Banach's fixed point theorem, general constant**: complete M, `Lip f c`, `c ≥ 0`, and a p with
`c^p + c^p ≤ 1` ⇒ a fixed point `f L ≈ L`, unique up to the space's equality. -/
theorem banach_gen (M : MetricOp) (hc : M.Complete) (f : M.X → M.X) {c : QExpr} (hf : Lip M M f c)
    (c0 : qle qzero c) (p : Nat) (hp : qle (qadd (cpow c p) (cpow c p)) qone) (x0 : M.X) :
    ∃ L, M.eqv (f L) L ∧ ∀ L', M.eqv (f L') L' → M.eqv L L' := by
  have hg : M.Contr (fiter f p) := contr_of_lip (Lip.fiter hf c0 p) (cpow_nonneg c0 p) hp
  obtain ⟨L, hfix, huniq⟩ := banach M hc (fiter f p) hg x0
  -- f L is a fixed point of the iterate too
  have h1 : M.eqv (fiter f p (f L)) (f L) := by
    rw [fiter_comm f p L]
    exact Lip.respects hf c0 hfix
  have h2 : M.eqv L (f L) := huniq (f L) h1
  refine ⟨L, M.eqv_symm h2, fun L' hL' => huniq L' ?_⟩
  -- a fixed point of f is one of the iterate
  have it : ∀ n, M.eqv (fiter f n L') L' := by
    intro n
    induction n with
    | zero => exact M.eqv_refl L'
    | succ n ih => exact M.eqv_trans (Lip.respects hf c0 ih) hL'
  exact it p

end MetricOp

end VR.Numbers

#print axioms VR.Numbers.cpow_nonneg
#print axioms VR.Numbers.MetricOp.fiter_comm
#print axioms VR.Numbers.MetricOp.Lip.id
#print axioms VR.Numbers.MetricOp.Lip.fiter
#print axioms VR.Numbers.MetricOp.contr_of_lip
#print axioms VR.Numbers.MetricOp.Lip.respects
#print axioms VR.Numbers.MetricOp.banach_gen
