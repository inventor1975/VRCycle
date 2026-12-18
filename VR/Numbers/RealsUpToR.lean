-- VRCycle/Numbers/RealsUpToR.lean
-- The integral up to a REAL endpoint (2026-12-18, the holes queue: «вещественные концы»).
--
--   * R1 the modulus of `∫₀^q` is `F.ω k` uniformly in the rational `q`                         (`upTo_cauchy`, RealsIntegralUpTo)
--   * R2 at every depth, `|I_x − I_y| ≤ C·d` when `|x − y| ≤ d` and `|f| ≤ C` on [0,1]          (`I_lip`)
--   * R3 for a real `x` with terms in [0,1], the diagonal `n ↦ I_{x_n}(n)` is a real, `∫₀ˣ f`    (`upToR`)
--     — the bound is NOT supplied: the Cauchy condition is a Prop, so `ucf_bound`'s existence is opened inside it
--   * R4 equal reals give equal integrals: `∫₀ˣ` is a function of the real, not of its presentation  (`upToR_respects`)
--   * R5 at a rational `q` it is `∫₀^q`                                                         (`upToR_rat`)
--   * R6 `∫ₐᵇ = ∫₀ᵇ − ∫₀ᵃ` for real `a, b`; additive in the endpoints                             (`betweenR`, `betweenR_add`)
--   * F1/F2 the fundamental theorem at real points: `(F(x) ∓ ε_k)(y − x)` bands `∫₀ʸ − ∫₀ˣ` when, on every term,
--     `x_n ≤ y_n` and `y_n − x_n ≤ ε_{ω k}` (base `y`: `ε_{ω k + 1}`)                                (`ftcR`, `ftcR_left`)
-- Not claimed (predictions frozen before the code: ZTL dilemmas/girard_ztl.PREDICTION.md, addenda 43 (482fe2e) and
-- 44 (912de45)): endpoints whose terms leave [0,1]; F1/F2 with hypotheses stated on the reals (`rle`) rather than on
-- the representatives; Newton–Leibniz at real points.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsProduct
import VR.Numbers.RealsBetween

namespace VR.Numbers

open VR

set_option genInjectivity false

namespace UCFun

/-- **R2**: at every depth the clipped sum is `C`-Lipschitz in the clip point. -/
theorem I_lip (F : UCFun) {C : QExpr} (hC : ∀ p, inUnit p → qclose (F.f p) qzero C) {x y d : QExpr}
    (hx : inUnit x) (hy : inUnit y) (hxy : qclose x y d) (n : Nat) :
    qclose (F.I x qzero 0 n) (F.I y qzero 0 n) (qmul C d) := by
  have C0 : qle qzero C := by
    obtain ⟨c1, c2⟩ := hC x hx
    unfold qsub at c1 c2; rat_linarith
  have hb : ∀ p, inUnit p → qle (qneg C) (F.f p) ∧ qle (F.f p) C := fun p hp => by
    obtain ⟨c1, c2⟩ := hC p hp
    have s : qEq (qsub (F.f p) qzero) (F.f p) := by unfold qsub; rat_ring
    exact ⟨by rat_linarith, by rat_linarith⟩
  obtain ⟨d1, d2⟩ := hxy
  rcases qle_total x y with h | h
  · obtain ⟨b1, b2⟩ := F.diff_band hx hy h (qneg C) C n (fun p hp _ _ => hb p hp)
    change qle (qmul (qneg C) (qsub y x)) (qsub (F.I y qzero 0 n) (F.I x qzero 0 n)) at b1
    change qle (qsub (F.I y qzero 0 n) (F.I x qzero 0 n)) (qmul C (qsub y x)) at b2
    have hd : qle (qsub y x) d := by unfold qsub at *; rat_linarith
    have m := qmul_le_mul_of_nonneg hd C0
    have r1 : qEq (qmul (qneg C) (qsub y x)) (qneg (qmul (qsub y x) C)) := by rat_ring
    have r2 : qEq (qmul C (qsub y x)) (qmul (qsub y x) C) := by rat_ring
    have r3 : qEq (qmul C d) (qmul d C) := by rat_ring
    unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
  · obtain ⟨b1, b2⟩ := F.diff_band hy hx h (qneg C) C n (fun p hp _ _ => hb p hp)
    change qle (qmul (qneg C) (qsub x y)) (qsub (F.I x qzero 0 n) (F.I y qzero 0 n)) at b1
    change qle (qsub (F.I x qzero 0 n) (F.I y qzero 0 n)) (qmul C (qsub x y)) at b2
    have hd : qle (qsub x y) d := by unfold qsub at *; rat_linarith
    have m := qmul_le_mul_of_nonneg hd C0
    have r1 : qEq (qmul (qneg C) (qsub x y)) (qneg (qmul (qsub x y) C)) := by rat_ring
    have r2 : qEq (qmul C (qsub x y)) (qmul (qsub x y) C) := by rat_ring
    have r3 : qEq (qmul C d) (qmul d C) := by rat_ring
    unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩

/-- `C·ε_{k+B} ≤ ε_k` when `C ≤ 2^B`. -/
theorem bound_eps {C : QExpr} {B : Nat} (hB : qle C (qofInt (pow2 B))) (k : Nat) :
    qle (qmul C (qeps (k + B))) (qeps k) := by
  have m := qmul_le_mul_of_nonneg hB (qeps_nonneg (k + B))
  have e := qpow2_mul_eps B k
  have r1 : qEq (qmul C (qeps (k + B))) (qmul C (qeps (k + B))) := qEq_refl _
  rat_linarith

/-- **R3. `∫₀ˣ f` for a real `x`** whose terms lie in [0,1]: the diagonal of the clipped sums. -/
def upToR (F : UCFun) (x : RExpr) (hx : ∀ n, inUnit (x.seq n)) : RExpr where
  seq := fun n => F.I (x.seq n) qzero 0 n
  cauchy := fun k => by
    obtain ⟨C, _, hC⟩ := ucf_bound F
    obtain ⟨B, hB1, _⟩ := qexpr_bound C
    have hB : qle C (qofInt (pow2 B)) := by unfold qsub at hB1; have s := qadd_zero C; rat_linarith
    obtain ⟨N, hN⟩ := x.cauchy (k + 1 + B)
    refine ⟨N + F.ω (k + 1), fun m n hm hn => ?_⟩
    have t1 := upTo_cauchy F (x.seq m) (k + 1) m n (Nat.le_trans (Nat.le_add_left _ _) hm)
      (Nat.le_trans (Nat.le_add_left _ _) hn)
    have t2 := I_lip F hC (hx m) (hx n)
      (hN m n (Nat.le_trans (Nat.le_add_right _ _) hm) (Nat.le_trans (Nat.le_add_right _ _) hn)) n
    have b := bound_eps hB (k + 1)
    have e := qeps_succ_add k
    obtain ⟨a1, a2⟩ := t1
    obtain ⟨c1, c2⟩ := t2
    unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩

/-- **R4. Equal reals give equal integrals.** -/
theorem upToR_respects (F : UCFun) {x y : RExpr} (hx : ∀ n, inUnit (x.seq n)) (hy : ∀ n, inUnit (y.seq n))
    (hxy : rEq x y) : rEq (F.upToR x hx) (F.upToR y hy) := by
  intro k
  obtain ⟨C, _, hC⟩ := ucf_bound F
  obtain ⟨B, hB1, _⟩ := qexpr_bound C
  have hB : qle C (qofInt (pow2 B)) := by unfold qsub at hB1; have s := qadd_zero C; rat_linarith
  obtain ⟨N, hN⟩ := hxy (k + B)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨c1, c2⟩ := I_lip F hC (hx n) (hy n) (hN n hn) n
  have b := bound_eps hB k
  change qclose (F.I (x.seq n) qzero 0 n) (F.I (y.seq n) qzero 0 n) (qeps k)
  unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩

/-- **R5. At a rational it is `∫₀^q`.** -/
theorem upToR_rat (F : UCFun) (q : QExpr) (hq : inUnit q) :
    rEq (F.upToR (rofQ q) (fun _ => hq)) (F.upTo q) :=
  rEq_of_seq fun _ => qEq_refl _

/-- **R6. `∫ₐᵇ f` for real endpoints.** -/
def betweenR (F : UCFun) (a b : RExpr) (ha : ∀ n, inUnit (a.seq n)) (hb : ∀ n, inUnit (b.seq n)) : RExpr :=
  radd (F.upToR b hb) (rneg (F.upToR a ha))

/-- **R6. Additivity in the endpoints**: `∫ₐᵇ + ∫_b^c ≈ ∫ₐᶜ`. -/
theorem betweenR_add (F : UCFun) (a b c : RExpr) (ha : ∀ n, inUnit (a.seq n)) (hb : ∀ n, inUnit (b.seq n))
    (hc : ∀ n, inUnit (c.seq n)) :
    rEq (radd (F.betweenR a b ha hb) (F.betweenR b c hb hc)) (F.betweenR a c ha hc) :=
  rEq_of_seq fun n => by
    change qEq (qadd (qadd ((F.upToR b hb).seq n) (qneg ((F.upToR a ha).seq n)))
      (qadd ((F.upToR c hc).seq n) (qneg ((F.upToR b hb).seq n))))
      (qadd ((F.upToR c hc).seq n) (qneg ((F.upToR a ha).seq n)))
    rat_ring

/-! ## The fundamental theorem at real points (addendum 44) -/

/-- **F1, the fundamental theorem at real points** (base point `x`): if on every term `x_n ≤ y_n` and
`y_n − x_n ≤ ε_{ω k}` (a hypothesis on the representatives), then, as reals,
`(F(x) − ε_k)(y − x) ≤ ∫₀ʸ f − ∫₀ˣ f ≤ (F(x) + ε_k)(y − x)`. -/
theorem ftcR (F : UCFun) (x y : RExpr) (hx : ∀ n, inUnit (x.seq n)) (hy : ∀ n, inUnit (y.seq n)) (k : Nat)
    (hxy : ∀ n, qle (x.seq n) (y.seq n)) (hyx : ∀ n, qle (qsub (y.seq n) (x.seq n)) (qeps (F.ω k))) :
    rle (rmul (radd (F.onR x hx) (rneg (rofQ (qeps k)))) (radd y (rneg x)))
      (radd (F.upToR y hy) (rneg (F.upToR x hx))) ∧
    rle (radd (F.upToR y hy) (rneg (F.upToR x hx)))
      (rmul (radd (F.onR x hx) (rofQ (qeps k))) (radd y (rneg x))) := by
  refine ⟨fun j => ⟨F.ω k, fun n hn => ?_⟩, fun j => ⟨F.ω k, fun n hn => ?_⟩⟩
  · obtain ⟨s1, _⟩ := F.ftc_seq (hx n) (hy n) (hxy n) k n (hyx n) hn
    have ej := qeps_nonneg j
    change qle _ (qsub (F.I (y.seq n) qzero 0 n) (F.I (x.seq n) qzero 0 n)) at s1
    change qle (qsub (qmul (qadd (F.f (x.seq n)) (qneg (qeps k))) (qadd (y.seq n) (qneg (x.seq n))))
      (qadd (F.I (y.seq n) qzero 0 n) (qneg (F.I (x.seq n) qzero 0 n)))) (qeps j)
    unfold qsub at *
    rat_linarith
  · obtain ⟨_, s2⟩ := F.ftc_seq (hx n) (hy n) (hxy n) k n (hyx n) hn
    have ej := qeps_nonneg j
    change qle (qsub (F.I (y.seq n) qzero 0 n) (F.I (x.seq n) qzero 0 n)) _ at s2
    change qle (qsub (qadd (F.I (y.seq n) qzero 0 n) (qneg (F.I (x.seq n) qzero 0 n)))
      (qmul (qadd (F.f (x.seq n)) (qeps k)) (qadd (y.seq n) (qneg (x.seq n))))) (qeps j)
    unfold qsub at *
    rat_linarith

/-- **F2, the same from the left** (base point `y`; `y_n − x_n ≤ ε_{ω k + 1}` on every term). -/
theorem ftcR_left (F : UCFun) (x y : RExpr) (hx : ∀ n, inUnit (x.seq n)) (hy : ∀ n, inUnit (y.seq n)) (k : Nat)
    (hxy : ∀ n, qle (x.seq n) (y.seq n)) (hyx : ∀ n, qle (qsub (y.seq n) (x.seq n)) (qeps (F.ω k + 1))) :
    rle (rmul (radd (F.onR y hy) (rneg (rofQ (qeps k)))) (radd y (rneg x)))
      (radd (F.upToR y hy) (rneg (F.upToR x hx))) ∧
    rle (radd (F.upToR y hy) (rneg (F.upToR x hx)))
      (rmul (radd (F.onR y hy) (rofQ (qeps k))) (radd y (rneg x))) := by
  refine ⟨fun j => ⟨F.ω k + 1, fun n hn => ?_⟩, fun j => ⟨F.ω k + 1, fun n hn => ?_⟩⟩
  · obtain ⟨s1, _⟩ := F.ftc_seq_left (hx n) (hy n) (hxy n) k n (hyx n) hn
    have ej := qeps_nonneg j
    change qle _ (qsub (F.I (y.seq n) qzero 0 n) (F.I (x.seq n) qzero 0 n)) at s1
    change qle (qsub (qmul (qadd (F.f (y.seq n)) (qneg (qeps k))) (qadd (y.seq n) (qneg (x.seq n))))
      (qadd (F.I (y.seq n) qzero 0 n) (qneg (F.I (x.seq n) qzero 0 n)))) (qeps j)
    unfold qsub at *
    rat_linarith
  · obtain ⟨_, s2⟩ := F.ftc_seq_left (hx n) (hy n) (hxy n) k n (hyx n) hn
    have ej := qeps_nonneg j
    change qle (qsub (F.I (y.seq n) qzero 0 n) (F.I (x.seq n) qzero 0 n)) _ at s2
    change qle (qsub (qadd (F.I (y.seq n) qzero 0 n) (qneg (F.I (x.seq n) qzero 0 n)))
      (qmul (qadd (F.f (y.seq n)) (qeps k)) (qadd (y.seq n) (qneg (x.seq n))))) (qeps j)
    unfold qsub at *
    rat_linarith

end UCFun

end VR.Numbers

#print axioms VR.Numbers.UCFun.I_lip
#print axioms VR.Numbers.UCFun.bound_eps
#print axioms VR.Numbers.UCFun.upToR
#print axioms VR.Numbers.UCFun.upToR_respects
#print axioms VR.Numbers.UCFun.upToR_rat
#print axioms VR.Numbers.UCFun.betweenR
#print axioms VR.Numbers.UCFun.betweenR_add
#print axioms VR.Numbers.UCFun.ftcR
#print axioms VR.Numbers.UCFun.ftcR_left
