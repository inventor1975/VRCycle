-- VRCycle/Numbers/RealsArch.lean
-- The Archimedean lemma for VR's rationals (the curator, 2026-12-16 23:21: «закрываем дыры»).
--
-- Found missing while proving `RealsNLUpTo` (its P4 could say `g x ≈ g 0` only as reals).
--   * A1 `∀ k, q ≤ ε_k` ⇒ `q ≤ 0` — by cases on the DECIDABLE `num ≤ 0`: otherwise `1 ≤ num`, `den ≤ 2^B`,
--     and `q ≤ ε_{B+1}` gives `2^{B+1} ≤ num·2^{B+1} ≤ den ≤ 2^B`                                (`qle_zero_of_eps`)
--   * A2 `∀ k, |a − b| ≤ ε_k` ⇒ `a = b`                                                          (`qEq_of_close`)
--   * A3 `rofQ a ≈ rofQ b` ⇒ `a = b`: the rationals embed faithfully into the reals               (`qEq_of_rEq_rofQ`)
--   * A4 `g' = 0` ⇒ `g x = g 0` as rationals, for rational `x ∈ [0,1]`                            (`const_of_zero_deriv_q`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 20, commit 6c0c66d):
-- anything new about reals; product and chain rules.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsNLUpTo

namespace VR.Numbers

open VR

set_option genInjectivity false

/-- **A1. Archimedes**: a pre-rational below every `ε_k` is `≤ 0`. -/
theorem qle_zero_of_eps (q : QExpr) (h : ∀ k, qle q (qeps k)) : qle q qzero := by
  obtain ⟨B, hu, _⟩ := intExpr_bound q.den
  have hd := one_le_den q
  have hk : intLe (imul q.num (pow2 (B + 1))) (imul oneI q.den) := h (B + 1)
  have ps := pow2_succ B
  have p1 := one_le_pow2 B
  change intLe (imul q.num oneI) (imul zeroI q.den)
  cases intLe.decidable q.num zeroI with
  | isTrue hn => int_linarith
  | isFalse hn =>
    have h0 : zeroI ≤ᵢ q.num := (intLe_total q.num zeroI).elim (fun h' => (hn h').elim) id
    have lt : zeroI <ᵢ q.num := intLt_iff_le_not_le.mpr ⟨h0, hn⟩
    have m : imul (iadd zeroI oneI) (pow2 (B + 1)) ≤ᵢ imul q.num (pow2 (B + 1)) := intLe_mul_right (pow2_pos (B + 1)) lt
    int_linarith

/-- **A2.** `|a − b| ≤ ε_k` for every `k` ⇒ `a = b`. -/
theorem qEq_of_close {a b : QExpr} (h : ∀ k, qclose a b (qeps k)) : qEq a b := by
  have u := qle_zero_of_eps (qsub a b) (fun k => (h k).1)
  have v := qle_zero_of_eps (qsub b a) (fun k => by
    obtain ⟨_, h2⟩ := h k
    have s : qEq (qsub b a) (qneg (qsub a b)) := by unfold qsub; rat_ring
    unfold qsub at *
    rat_linarith)
  unfold qsub at u v
  exact qle_antisymm (by rat_linarith) (by rat_linarith)

/-- **A3.** The rationals embed faithfully: `rofQ a ≈ rofQ b` ⇒ `a = b`. -/
theorem qEq_of_rEq_rofQ {a b : QExpr} (h : rEq (rofQ a) (rofQ b)) : qEq a b :=
  qEq_of_close fun k => by
    obtain ⟨N, hN⟩ := h k
    exact hN N (Nat.le_refl N)

/-- **A4. Zero derivative ⇒ constant, as rationals**: `g' = 0` gives `g x = g 0` for rational `x ∈ [0,1]`. -/
theorem const_of_zero_deriv_q {g : QExpr → QExpr} {δ : Nat → Nat} (hg : (constF qzero).Antideriv g δ) {x : QExpr}
    (hx : inUnit x) : qEq (g x) (g qzero) :=
  qEq_of_rEq_rofQ (const_of_zero_deriv hg hx)

end VR.Numbers

#print axioms VR.Numbers.qle_zero_of_eps
#print axioms VR.Numbers.qEq_of_close
#print axioms VR.Numbers.qEq_of_rEq_rofQ
#print axioms VR.Numbers.const_of_zero_deriv_q
