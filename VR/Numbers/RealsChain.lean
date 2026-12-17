-- VRCycle/Numbers/RealsChain.lean
-- The chain rule for VR's derivative (the curator, 2026-12-16 23:21: «закрываем дыры»).
--
-- Stated for the raw predicate `HasDeriv p g δ` of `RealsProduct` (x ≤ y in [0,1], y − x ≤ ε_{δ k}:
-- `(p x − ε_k)(y − x) ≤ g y − g x ≤ (p x + ε_k)(y − x)`).
--   * C0 the increment, centred: `|g y − g x − p x·(y − x)| ≤ ε_k·(y − x)`                        (`hasDeriv_centre`)
--   * C1 g is Lipschitz: `|p x| ≤ C`, `ε_k ≤ 1` ⇒ `|g y − g x| ≤ (C + 1)(y − x)`                     (`hasDeriv_lip`)
--   * C1′ a Lipschitz increment over a step `ε_{n+B}` is within `ε_n` once `C + 1 ≤ 2^B`               (`lip_small`)
--   * C2 chain rule: P, Q UCFuns, `g' = P.f`, `h' = Q.f`, g maps [0,1] into [0,1] ⇒
--     `(h ∘ g)' = Q.f ∘ g · P.f`, modulus `δ k = δ₁ j + (δ₂ j + (Q.ω j + B))`, `j = k + 2 + B`        (`chain_rule`)
--     By cases on the decidable order of g x, g y (`qle_total`, no LEM): if g x ≤ g y, h's derivative at g x;
--     if g y ≤ g x, h's derivative at g y, then Q's modulus moves Q.f (g y) to Q.f (g x).
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 22, commit afd8851):
-- that `Q.f ∘ g · P.f` is a UCFun; g with values outside [0,1]; the inverse function rule.
-- Sabotage, measured: (a) the wrong formula `Q.f x · P.f x` (no composition) is refused at the last linear step (no
-- certificate). (b) Dropping `Q.ω j` from δ fails to compile, but only because THIS proof uses it; the prediction's
-- reason («nothing else bounds |Q.f (g y) − Q.f (g x)|») was WRONG: a uniform derivative already makes Q.f uniformly
-- continuous (a < b < c with equal steps: two increments give |Q.f b − Q.f a| ≤ 4·ε), so Q's own modulus is a
-- convenience here, not a necessity. Recorded as a miss in ZTL girard_ztl.PREDICTION.md.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsProduct

namespace VR.Numbers

open VR

set_option genInjectivity false

/-- **C0**: the increment of `g`, centred at `p x·(y − x)`, is within `ε_k·(y − x)`. -/
theorem hasDeriv_centre {p g : QExpr → QExpr} {δ : Nat → Nat} (hg : HasDeriv p g δ) {k : Nat} {x y : QExpr}
    (hx : inUnit x) (hy : inUnit y) (hxy : qle x y) (hΔ : qle (qsub y x) (qeps (δ k))) :
    qclose (qsub (qsub (g y) (g x)) (qmul (p x) (qsub y x))) qzero (qmul (qeps k) (qsub y x)) := by
  obtain ⟨a1, a2⟩ := hg k x y hx hy hxy hΔ
  have ia1 : qEq (qmul (qsub (p x) (qeps k)) (qsub y x))
      (qsub (qmul (p x) (qsub y x)) (qmul (qeps k) (qsub y x))) := by unfold qsub; rat_ring
  have ia2 : qEq (qmul (qadd (p x) (qeps k)) (qsub y x))
      (qadd (qmul (p x) (qsub y x)) (qmul (qeps k) (qsub y x))) := by unfold qsub; rat_ring
  unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩

/-- **C1**: `|p x| ≤ C` and `ε_k ≤ 1` give `|g y − g x| ≤ (C + 1)(y − x)`. -/
theorem hasDeriv_lip {p g : QExpr → QExpr} {δ : Nat → Nat} (hg : HasDeriv p g δ) {k : Nat} {x y : QExpr}
    (hx : inUnit x) (hy : inUnit y) (hxy : qle x y) (hΔ : qle (qsub y x) (qeps (δ k))) {C : QExpr}
    (hC : qclose (p x) qzero C) (hk : qle (qeps k) qone) :
    qclose (qsub (g y) (g x)) qzero (qmul (qadd C qone) (qsub y x)) := by
  obtain ⟨t1, t2⟩ := hasDeriv_centre hg hx hy hxy hΔ
  obtain ⟨c1, c2⟩ := hC
  have d0 : qle qzero (qsub y x) := by unfold qsub; rat_linarith
  have m1 := qmul_le_mul_of_nonneg (show qle (p x) C by unfold qsub at c1; rat_linarith) d0
  have m2 := qmul_le_mul_of_nonneg (show qle (qneg C) (p x) by unfold qsub at c2; rat_linarith) d0
  have m3 := qmul_le_mul_of_nonneg hk d0
  have en := qmul_nonneg (qeps_nonneg k) d0
  have i1 : qEq (qmul (qadd C qone) (qsub y x)) (qadd (qmul C (qsub y x)) (qmul qone (qsub y x))) := by rat_ring
  have i2 : qEq (qmul (qneg C) (qsub y x)) (qneg (qmul C (qsub y x))) := by rat_ring
  unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩

/-- **C1′**: an increment bounded by `K·d` with `0 ≤ K ≤ 2^B` and `0 ≤ d ≤ ε_{n+B}` is within `ε_n`. -/
theorem lip_small {D K d : QExpr} {B n : Nat} (hD : qclose D qzero (qmul K d)) (k0 : qle qzero K)
    (hK : qle K (qofInt (pow2 B))) (d0 : qle qzero d) (hd : qle d (qeps (n + B))) : qclose D qzero (qeps n) := by
  have p0 : qle qzero (qofInt (pow2 B)) := qle_trans k0 hK
  have m1 := qmul_le_mul_of_nonneg hK d0
  have m2 := qmul_le_mul_of_nonneg hd p0
  have i1 : qEq (qmul (qofInt (pow2 B)) d) (qmul d (qofInt (pow2 B))) := by rat_ring
  have i2 : qEq (qmul (qeps (n + B)) (qofInt (pow2 B))) (qmul (qofInt (pow2 B)) (qeps (n + B))) := by rat_ring
  have e := qpow2_mul_eps B n
  obtain ⟨h1, h2⟩ := hD
  unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩

/-- The outer increment, centred at `Q.f (g x)·(g y − g x)`, in both orders of `g x`, `g y`. -/
theorem chain_outer (Q : UCFun) {h : QExpr → QExpr} {δ₂ : Nat → Nat} (hh : HasDeriv Q.f h δ₂) {J : Nat}
    {X Y K d : QExpr} (hX : inUnit X) (hY : inUnit Y)
    (lg : qclose (qsub Y X) qzero (qmul K d)) (s2 : qclose (qsub Y X) qzero (qeps (δ₂ J)))
    (s3 : qclose (qsub Y X) qzero (qeps (Q.ω J))) :
    qclose (qsub (qsub (h Y) (h X)) (qmul (Q.f X) (qsub Y X))) qzero
      (qmul (qadd (qeps J) (qeps J)) (qmul K d)) := by
  have en := qeps_nonneg J
  obtain ⟨l1, l2⟩ := lg
  obtain ⟨u1, u2⟩ := s2
  rcases qle_total X Y with hl | hr
  · have hD : qle (qsub Y X) (qeps (δ₂ J)) := by unfold qsub at *; rat_linarith
    obtain ⟨c1, c2⟩ := hasDeriv_centre hh hX hY hl hD
    have D0 : qle qzero (qsub Y X) := by unfold qsub; rat_linarith
    have m := qmul_le_mul_of_nonneg (show qle (qsub Y X) (qmul K d) by unfold qsub at *; rat_linarith) en
    have p0 := qmul_nonneg en D0
    have i1 : qEq (qmul (qeps J) (qsub Y X)) (qmul (qsub Y X) (qeps J)) := by rat_ring
    have i2 : qEq (qmul (qadd (qeps J) (qeps J)) (qmul K d))
        (qadd (qmul (qmul K d) (qeps J)) (qmul (qmul K d) (qeps J))) := by rat_ring
    unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
  · have hD : qle (qsub X Y) (qeps (δ₂ J)) := by unfold qsub at *; rat_linarith
    obtain ⟨c1, c2⟩ := hasDeriv_centre hh hY hX hr hD
    obtain ⟨v1, v2⟩ := s3
    have hc : qclose Y X (qeps (Q.ω J)) := by unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
    obtain ⟨w1, w2⟩ := Q.hω J Y X hY hX hc
    have hu : qclose (qsub (Q.f Y) (Q.f X)) qzero (qeps J) := by
      unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
    have W0 : qle qzero (qsub X Y) := by unfold qsub; rat_linarith
    have hw : qclose (qsub X Y) qzero (qsub X Y) := by
      unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
    obtain ⟨t1, t2⟩ := qmul_close hu hw
    have m := qmul_le_mul_of_nonneg (show qle (qsub X Y) (qmul K d) by unfold qsub at *; rat_linarith) en
    have p0 := qmul_nonneg en W0
    have i0 : qEq (qsub (qsub (h Y) (h X)) (qmul (Q.f X) (qsub Y X)))
        (qsub (qneg (qsub (qsub (h X) (h Y)) (qmul (Q.f Y) (qsub X Y))))
          (qmul (qsub (Q.f Y) (Q.f X)) (qsub X Y))) := by unfold qsub; rat_ring
    have i1 : qEq (qmul (qeps J) (qsub X Y)) (qmul (qsub X Y) (qeps J)) := by rat_ring
    have i2 : qEq (qmul (qadd (qeps J) (qeps J)) (qmul K d))
        (qadd (qmul (qmul K d) (qeps J)) (qmul (qmul K d) (qeps J))) := by rat_ring
    unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩

/-- **C2. Chain rule**: `g' = P.f`, `h' = Q.f`, g maps [0,1] into [0,1] ⇒ `(h ∘ g)' = Q.f ∘ g · P.f`, with the
explicit modulus `δ k = δ₁ j + (δ₂ j + (Q.ω j + B))`, `j = k + 2 + B`, `2^B` above `2(|P.f| + 1) + |Q.f|`. -/
theorem chain_rule (P Q : UCFun) {g h : QExpr → QExpr} {δ₁ δ₂ : Nat → Nat}
    (hg : HasDeriv P.f g δ₁) (hh : HasDeriv Q.f h δ₂) (hmap : ∀ x, inUnit x → inUnit (g x)) :
    ∃ B : Nat, HasDeriv (fun x => qmul (Q.f (g x)) (P.f x)) (fun x => h (g x))
      (fun k => δ₁ (k + 2 + B) + (δ₂ (k + 2 + B) + (Q.ω (k + 2 + B) + B))) := by
  obtain ⟨Cp, cp0, hCp⟩ := ucf_bound P
  obtain ⟨Cq, cq0, hCq⟩ := ucf_bound Q
  obtain ⟨B, hB, _⟩ := qexpr_bound (qadd (qadd (qadd Cp qone) (qadd Cp qone)) Cq)
  refine ⟨B, fun k x y hx hy hxy hΔ => ?_⟩
  change qle (qsub y x) (qeps (δ₁ (k + 2 + B) + (δ₂ (k + 2 + B) + (Q.ω (k + 2 + B) + B)))) at hΔ
  change qle (qmul (qsub (qmul (Q.f (g x)) (P.f x)) (qeps k)) (qsub y x)) (qsub (h (g y)) (h (g x))) ∧
    qle (qsub (h (g y)) (h (g x))) (qmul (qadd (qmul (Q.f (g x)) (P.f x)) (qeps k)) (qsub y x))
  have e1 : qle (qsub y x) (qeps (δ₁ (k + 2 + B))) :=
    qle_trans hΔ (rc_qeps_anti (Nat.le_add_right _ _))
  have e2 : qle (qsub y x) (qeps (δ₂ (k + 2 + B) + B)) :=
    qle_trans hΔ (rc_qeps_anti (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left B (Q.ω (k + 2 + B))) _)
      (Nat.le_add_left _ (δ₁ (k + 2 + B)))))
  have e3 : qle (qsub y x) (qeps (Q.ω (k + 2 + B) + B)) :=
    qle_trans hΔ (rc_qeps_anti (Nat.le_trans (Nat.le_add_left (Q.ω (k + 2 + B) + B) (δ₂ (k + 2 + B)))
      (Nat.le_add_left _ (δ₁ (k + 2 + B)))))
  have d0 : qle qzero (qsub y x) := by unfold qsub; rat_linarith
  have ej1 : qle (qeps (k + 2 + B)) qone := by
    have := rc_qeps_anti (Nat.zero_le (k + 2 + B)); have e0 : qEq (qeps 0) qone := qeps_zero; rat_linarith
  have hX := hmap x hx
  have hY := hmap y hy
  have k0 : qle qzero (qadd Cp qone) := by
    have := qeps_nonneg 0; have e0 : qEq (qeps 0) qone := qeps_zero; rat_linarith
  have hM : qle (qadd (qadd (qadd Cp qone) (qadd Cp qone)) Cq) (qofInt (pow2 B)) := by
    unfold qsub at hB; rat_linarith
  have kM : qle (qadd Cp qone) (qofInt (pow2 B)) := by rat_linarith
  -- the inner increment: centred, and Lipschitz
  have tg := hasDeriv_centre hg hx hy hxy e1
  have lg := hasDeriv_lip hg hx hy hxy e1 (hCp x hx) ej1
  have s2 := lip_small lg k0 kM d0 e2
  have s3 := lip_small lg k0 kM d0 e3
  -- the outer increment, centred at Q.f (g x)
  obtain ⟨o1, o2⟩ := chain_outer Q hh hX hY lg s2 s3
  -- Q.f (g x) times the inner error
  obtain ⟨q1, q2⟩ := qmul_close (hCq (g x) hX) tg
  -- the error bounds sum to M·(ε_j·d) ≤ 2^B·ε_j·d = ε_{k+2}·d ≤ ε_k·d
  have ed0 := qmul_nonneg (qeps_nonneg (k + 2 + B)) d0
  have r1 : qEq (qadd (qmul (qadd (qeps (k + 2 + B)) (qeps (k + 2 + B))) (qmul (qadd Cp qone) (qsub y x)))
      (qmul Cq (qmul (qeps (k + 2 + B)) (qsub y x))))
      (qmul (qadd (qadd (qadd Cp qone) (qadd Cp qone)) Cq) (qmul (qeps (k + 2 + B)) (qsub y x))) := by rat_ring
  have r2 := qmul_le_mul_of_nonneg hM ed0
  have r3 : qEq (qmul (qofInt (pow2 B)) (qmul (qeps (k + 2 + B)) (qsub y x)))
      (qmul (qmul (qofInt (pow2 B)) (qeps (k + 2 + B))) (qsub y x)) := by rat_ring
  have r4 := qmul_le_mul_of_nonneg (qle_of_qEq (qpow2_mul_eps B (k + 2))) d0
  have r5 := qmul_le_mul_of_nonneg (qeps_le_add k 2) d0
  -- the exact decomposition of the increment of h ∘ g
  have main : qEq (qsub (h (g y)) (h (g x)))
      (qadd (qadd (qsub (qsub (h (g y)) (h (g x))) (qmul (Q.f (g x)) (qsub (g y) (g x))))
        (qmul (Q.f (g x)) (qsub (qsub (g y) (g x)) (qmul (P.f x) (qsub y x)))))
        (qmul (qmul (Q.f (g x)) (P.f x)) (qsub y x))) := by unfold qsub; rat_ring
  have gl : qEq (qmul (qsub (qmul (Q.f (g x)) (P.f x)) (qeps k)) (qsub y x))
      (qsub (qmul (qmul (Q.f (g x)) (P.f x)) (qsub y x)) (qmul (qeps k) (qsub y x))) := by unfold qsub; rat_ring
  have gu : qEq (qmul (qadd (qmul (Q.f (g x)) (P.f x)) (qeps k)) (qsub y x))
      (qadd (qmul (qmul (Q.f (g x)) (P.f x)) (qsub y x)) (qmul (qeps k) (qsub y x))) := by rat_ring
  unfold qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

end VR.Numbers

#print axioms VR.Numbers.hasDeriv_centre
#print axioms VR.Numbers.hasDeriv_lip
#print axioms VR.Numbers.lip_small
#print axioms VR.Numbers.chain_outer
#print axioms VR.Numbers.chain_rule
