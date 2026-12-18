-- VRCycle/Numbers/RealsBetween.lean
-- The integral over [a,b] as a real, for rational a ≤ b in [0,1] (the curator, 2026-12-16 23:21: «закрываем дыры»).
--
-- Same acts (`UCFun`), the clipped sums of `RealsIntegralUpTo`.  `∫ₐᵇ f := ∫₀^b f − ∫₀^a f` (`between`).
--   * I2 `∫ₐᵇ + ∫_b^c ≈ ∫ₐᶜ` for any rationals a, b, c                                         (`between_add`)
--   * I3 `lo ≤ f ≤ hi` at the rationals of [a,b] ONLY ⇒ `lo·(b − a) ≤ ∫ₐᵇ f ≤ hi·(b − a)` (`rle`)  (`between_band`)
--     — exact: the cells just left of `a` are within `ε_j` of `f a` by the modulus (`near_a`), and cost
--     `ε_j·(b − a) ≤ ε_j`, which `rle` absorbs.
--   * I4 the constant `c`: `∫ₐᵇ c ≈ c·(b − a)`                                                    (`between_const`)
--   * I5 additivity in the act: `∫₀ˣ(f+g) ≈ ∫₀ˣf + ∫₀ˣg`, `∫₀ˣ(−f) ≈ −∫₀ˣf` (`upTo_add`, `upTo_neg`), and over [a,b]
--     (`between_fadd`, `between_neg`) — term by term of the sequences             (2026-12-18, addendum 40, 13e13cb)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 17, commit 4a169a7):
-- real endpoints (later: `RealsUpToR`, addendum 43). (Scalar multiples `c·f`, with `|c| ≤ 2^B` supplied: `RealsIntegralSmul`,
-- addendum 41.)
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsFTC

namespace VR.Numbers

open VR

set_option genInjectivity false

namespace UCFun

/-- **I1. The integral over [a,b]**: `∫₀^b f − ∫₀^a f`. -/
def between (F : UCFun) (a b : QExpr) : RExpr := radd (F.upTo b) (rneg (F.upTo a))

/-- **I2. Additivity in the bounds**: `∫ₐᵇ f + ∫_b^c f ≈ ∫ₐᶜ f`, for any rationals `a, b, c`. -/
theorem between_add (F : UCFun) (a b c : QExpr) :
    rEq (radd (F.between a b) (F.between b c)) (F.between a c) :=
  rEq_of_seq fun n => by
    change qEq (qadd (qadd ((F.upTo b).seq n) (qneg ((F.upTo a).seq n)))
      (qadd ((F.upTo c).seq n) (qneg ((F.upTo b).seq n)))) (qadd ((F.upTo c).seq n) (qneg ((F.upTo a).seq n)))
    rat_ring

/-- A band on the rationals of `[a,b]` widens by `ε_j` on `[a − ε_n, b]` once `n ≥ ω j` (the modulus at `a`). -/
theorem near_a (F : UCFun) {a b : QExpr} (ha : inUnit a) (hab : qle a b) (lo hi : QExpr)
    (h : ∀ p, inUnit p → qle a p → qle p b → qle lo (F.f p) ∧ qle (F.f p) hi) (j n : Nat) (hn : F.ω j ≤ n) :
    ∀ p, inUnit p → qle (qsub a (qeps n)) p → qle p b →
      qle (qsub lo (qeps j)) (F.f p) ∧ qle (F.f p) (qadd hi (qeps j)) := by
  intro p hp p1 p2
  have ej := qeps_nonneg j
  cases qle_total a p with
  | inl hap =>
    obtain ⟨l, u⟩ := h p hp hap p2
    unfold qsub at *
    exact ⟨by rat_linarith, by rat_linarith⟩
  | inr hpa =>
    obtain ⟨l, u⟩ := h a ha (qle_refl a) hab
    have ea := rc_qeps_anti hn
    have c : qclose p a (qeps (F.ω j)) := by unfold qclose qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
    obtain ⟨c1, c2⟩ := F.hω j p a hp ha c
    unfold qsub at *
    exact ⟨by rat_linarith, by rat_linarith⟩

/-- **I3. The band, for the reals**: `lo ≤ f ≤ hi` at the rationals of `[a,b]` ⇒ `lo·(b − a) ≤ ∫ₐᵇ f ≤ hi·(b − a)`. -/
theorem between_band (F : UCFun) {a b : QExpr} (ha : inUnit a) (hb : inUnit b) (hab : qle a b) (lo hi : QExpr)
    (h : ∀ p, inUnit p → qle a p → qle p b → qle lo (F.f p) ∧ qle (F.f p) hi) :
    rle (rofQ (qmul lo (qsub b a))) (F.between a b) ∧ rle (F.between a b) (rofQ (qmul hi (qsub b a))) := by
  have w1 : qle (qsub b a) qone := by obtain ⟨a0, _⟩ := ha; obtain ⟨_, b1⟩ := hb; unfold qsub; rat_linarith
  refine ⟨fun j => ⟨F.ω j, fun n hn => ?_⟩, fun j => ⟨F.ω j, fun n hn => ?_⟩⟩
  · obtain ⟨s1, _⟩ := F.diff_band ha hb hab _ _ n (F.near_a ha hab lo hi h j n hn)
    have r : qEq (qmul (qsub lo (qeps j)) (qsub b a)) (qsub (qmul lo (qsub b a)) (qmul (qsub b a) (qeps j))) := by
      unfold qsub; rat_ring
    have m : qle (qmul (qsub b a) (qeps j)) (qmul qone (qeps j)) := qmul_le_mul_of_nonneg w1 (qeps_nonneg j)
    have o := qone_mul (qeps j)
    change qle (qsub (qmul lo (qsub b a)) (qadd ((F.upTo b).seq n) (qneg ((F.upTo a).seq n)))) (qeps j)
    try unfold qsub at *
    rat_linarith
  · obtain ⟨_, s2⟩ := F.diff_band ha hb hab _ _ n (F.near_a ha hab lo hi h j n hn)
    have r : qEq (qmul (qadd hi (qeps j)) (qsub b a)) (qadd (qmul hi (qsub b a)) (qmul (qsub b a) (qeps j))) := by
      unfold qsub; rat_ring
    have m : qle (qmul (qsub b a) (qeps j)) (qmul qone (qeps j)) := qmul_le_mul_of_nonneg w1 (qeps_nonneg j)
    have o := qone_mul (qeps j)
    change qle (qsub (qadd ((F.upTo b).seq n) (qneg ((F.upTo a).seq n))) (qmul hi (qsub b a))) (qeps j)
    try unfold qsub at *
    rat_linarith

-- I5 (2026-12-18, addendum 40): additivity in the act — over [0,x] and over [a,b].

theorem I_add (F G : UCFun) (x : QExpr) (n : Nat) : ∀ (a : QExpr) (d : Nat),
    qEq ((F.add G).I x a d n) (qadd (F.I x a d n) (G.I x a d n)) := by
  induction n with
  | zero =>
    intro a d
    change qEq (qmul (qadd (F.f a) (G.f a)) (W x a d)) (qadd (qmul (F.f a) (W x a d)) (qmul (G.f a) (W x a d)))
    rat_ring
  | succ n ih =>
    intro a d
    have h1 := ih a (d + 1)
    have h2 := ih (qadd a (qeps (d + 1))) (d + 1)
    change qEq (qadd ((F.add G).I x a (d + 1) n) ((F.add G).I x (qadd a (qeps (d + 1))) (d + 1) n))
      (qadd (qadd (F.I x a (d + 1) n) (F.I x (qadd a (qeps (d + 1))) (d + 1) n))
        (qadd (G.I x a (d + 1) n) (G.I x (qadd a (qeps (d + 1))) (d + 1) n)))
    have r := qadd_respects h1 h2
    have r2 : qEq (qadd (qadd (F.I x a (d + 1) n) (G.I x a (d + 1) n))
        (qadd (F.I x (qadd a (qeps (d + 1))) (d + 1) n) (G.I x (qadd a (qeps (d + 1))) (d + 1) n)))
        (qadd (qadd (F.I x a (d + 1) n) (F.I x (qadd a (qeps (d + 1))) (d + 1) n))
          (qadd (G.I x a (d + 1) n) (G.I x (qadd a (qeps (d + 1))) (d + 1) n))) := by rat_ring
    exact qEq_trans r r2

theorem I_neg (F : UCFun) (x : QExpr) (n : Nat) : ∀ (a : QExpr) (d : Nat),
    qEq (F.neg.I x a d n) (qneg (F.I x a d n)) := by
  induction n with
  | zero =>
    intro a d
    change qEq (qmul (qneg (F.f a)) (W x a d)) (qneg (qmul (F.f a) (W x a d)))
    rat_ring
  | succ n ih =>
    intro a d
    have h1 := ih a (d + 1)
    have h2 := ih (qadd a (qeps (d + 1))) (d + 1)
    change qEq (qadd (F.neg.I x a (d + 1) n) (F.neg.I x (qadd a (qeps (d + 1))) (d + 1) n))
      (qneg (qadd (F.I x a (d + 1) n) (F.I x (qadd a (qeps (d + 1))) (d + 1) n)))
    have r := qadd_respects h1 h2
    have r2 : qEq (qadd (qneg (F.I x a (d + 1) n)) (qneg (F.I x (qadd a (qeps (d + 1))) (d + 1) n)))
        (qneg (qadd (F.I x a (d + 1) n) (F.I x (qadd a (qeps (d + 1))) (d + 1) n))) := by rat_ring
    exact qEq_trans r r2

/-- **∫₀ˣ(f+g) ≈ ∫₀ˣf + ∫₀ˣg**, term by term, for any rational `x`. -/
theorem upTo_add (F G : UCFun) (x : QExpr) : rEq ((F.add G).upTo x) (radd (F.upTo x) (G.upTo x)) :=
  rEq_of_seq fun n => I_add F G x n qzero 0

/-- **∫₀ˣ(−f) ≈ −∫₀ˣf**, term by term. -/
theorem upTo_neg (F : UCFun) (x : QExpr) : rEq (F.neg.upTo x) (rneg (F.upTo x)) :=
  rEq_of_seq fun n => I_neg F x n qzero 0

/-- **∫ₐᵇ(f+g) ≈ ∫ₐᵇf + ∫ₐᵇg**: additivity in the act over [a,b]. -/
theorem between_fadd (F G : UCFun) (a b : QExpr) :
    rEq ((F.add G).between a b) (radd (F.between a b) (G.between a b)) :=
  rEq_of_seq fun n => by
    have hb := I_add F G b n qzero 0
    have ha := I_add F G a n qzero 0
    change qEq (qadd ((F.add G).I b qzero 0 n) (qneg ((F.add G).I a qzero 0 n)))
      (qadd (qadd (F.I b qzero 0 n) (qneg (F.I a qzero 0 n))) (qadd (G.I b qzero 0 n) (qneg (G.I a qzero 0 n))))
    generalize (F.add G).I b qzero 0 n = Sb at hb ⊢
    generalize (F.add G).I a qzero 0 n = Sa at ha ⊢
    generalize F.I b qzero 0 n = Fb at hb ⊢
    generalize F.I a qzero 0 n = Fa at ha ⊢
    generalize G.I b qzero 0 n = Gb at hb ⊢
    generalize G.I a qzero 0 n = Ga at ha ⊢
    exact qle_antisymm (by rat_linarith) (by rat_linarith)

/-- **∫ₐᵇ(−f) ≈ −∫ₐᵇf**. -/
theorem between_neg (F : UCFun) (a b : QExpr) : rEq (F.neg.between a b) (rneg (F.between a b)) :=
  rEq_of_seq fun n => by
    have hb := I_neg F b n qzero 0
    have ha := I_neg F a n qzero 0
    change qEq (qadd (F.neg.I b qzero 0 n) (qneg (F.neg.I a qzero 0 n)))
      (qneg (qadd (F.I b qzero 0 n) (qneg (F.I a qzero 0 n))))
    generalize F.neg.I b qzero 0 n = Sb at hb ⊢
    generalize F.neg.I a qzero 0 n = Sa at ha ⊢
    generalize F.I b qzero 0 n = Fb at hb ⊢
    generalize F.I a qzero 0 n = Fa at ha ⊢
    exact qle_antisymm (by rat_linarith) (by rat_linarith)

end UCFun

/-- **I4. Non-vacuity**: the constant `c` over `[a,b]` integrates to `c·(b − a)`. -/
theorem between_const (c : QExpr) {a b : QExpr} (ha : inUnit a) (hb : inUnit b) (hab : qle a b) :
    rEq (rofQ (qmul c (qsub b a))) ((constF c).between a b) :=
  have hb' := (constF c).between_band ha hb hab c c (fun _ _ _ _ => ⟨qle_refl c, qle_refl c⟩)
  rle_antisymm hb'.1 hb'.2

end VR.Numbers

#print axioms VR.Numbers.UCFun.between
#print axioms VR.Numbers.UCFun.between_add
#print axioms VR.Numbers.UCFun.near_a
#print axioms VR.Numbers.UCFun.between_band
#print axioms VR.Numbers.between_const
#print axioms VR.Numbers.UCFun.I_add
#print axioms VR.Numbers.UCFun.upTo_add
#print axioms VR.Numbers.UCFun.upTo_neg
#print axioms VR.Numbers.UCFun.between_fadd
#print axioms VR.Numbers.UCFun.between_neg
