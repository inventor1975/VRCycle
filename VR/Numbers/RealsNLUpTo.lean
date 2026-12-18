-- VRCycle/Numbers/RealsNLUpTo.lean
-- Newton–Leibniz on [0,x] and on [a,b]; zero derivative ⇒ constant (the curator, 2026-12-16 23:21: «закрываем дыры»).
--
-- Same acts (`UCFun`), the clipped sums of `RealsIntegralUpTo`, the derivative `Antideriv` of `RealsNewtonLeibniz`.
--   * P1 on a box `[a, a + ε_d]`, mesh `ε_{d+n} ≤ ε_{δ k}`: the clipped sum left of `x` is within `ε_k·W` of
--     `g(a + W) − g(a)`, `W` the clipped weight — proportional to `W`, so it adds up              (`chordC`)
--   * P2 `∫₀^x f ≈ g x − g 0` for rational `x ∈ [0,1]`                                         (`nl_upTo`)
--   * P3 `∫ₐᵇ f ≈ g b − g a` for rational `a, b ∈ [0,1]`                                        (`nl_between`)
--   * P4 `g' = 0` ⇒ `g x ≈ g 0` (as reals) for every rational `x ∈ [0,1]`                        (`const_of_zero_deriv`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 19, commit bd52718):
-- real `x`; `g x = g 0` as rationals (`qEq` — VR/Numbers has no Archimedean lemma); product and chain rules.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsDeriv
import VR.Numbers.RealsBetween

namespace VR.Numbers

open VR

set_option genInjectivity false

namespace UCFun

/-- **P1. The clipped chord**: on `[a, a + ε_d]` with mesh below `δ k`, the clipped sum left of `x` is within
`ε_k·W` of `g(a + W) − g(a)`, `W = W x a d`. -/
theorem chordC (F : UCFun) {g : QExpr → QExpr} {δ : Nat → Nat} (hg : F.Antideriv g δ) (x : QExpr) (k n : Nat) :
    ∀ (a : QExpr) (d : Nat), Box a d → δ k ≤ d + n →
    qle (F.I x a d n) (qadd (qsub (g (qadd a (W x a d))) (g a)) (qmul (qeps k) (W x a d))) ∧
    qle (qsub (g (qadd a (W x a d))) (g a)) (qadd (F.I x a d n) (qmul (qeps k) (W x a d))) := by
  induction n with
  | zero =>
    intro a d hb hk
    have hk' : δ k ≤ d := hk
    obtain ⟨b1, b2⟩ := hb
    have ed := qeps_nonneg d
    have ea := rc_qeps_anti hk'
    have w0 : qle qzero (W x a d) := wcl_nonneg a (qeps d) x ed
    have w1 : qle (W x a d) (qeps d) := wcl_le a (qeps d) x ed
    have hu : inUnit a := ⟨b1, by rat_linarith⟩
    have hv : inUnit (qadd a (W x a d)) := ⟨by rat_linarith, by rat_linarith⟩
    have hs : qle (qsub (qadd a (W x a d)) a) (qeps (δ k)) := by unfold qsub; rat_linarith
    obtain ⟨c1, c2⟩ := hg k a (qadd a (W x a d)) hu hv (by rat_linarith) hs
    have r1 : qEq (qmul (qsub (F.f a) (qeps k)) (qsub (qadd a (W x a d)) a))
        (qadd (qmul (F.f a) (W x a d)) (qneg (qmul (qeps k) (W x a d)))) := by unfold qsub; rat_ring
    have r2 : qEq (qmul (qadd (F.f a) (qeps k)) (qsub (qadd a (W x a d)) a))
        (qadd (qmul (F.f a) (W x a d)) (qmul (qeps k) (W x a d))) := by unfold qsub; rat_ring
    change qle (qmul (F.f a) (W x a d)) (qadd (qsub (g (qadd a (W x a d))) (g a)) (qmul (qeps k) (W x a d))) ∧
      qle (qsub (g (qadd a (W x a d))) (g a)) (qadd (qmul (F.f a) (W x a d)) (qmul (qeps k) (W x a d)))
    unfold qsub at *
    exact ⟨by rat_linarith, by rat_linarith⟩
  | succ n ih =>
    intro a d hb hk
    rw [add_succ_eq] at hk
    obtain ⟨l1, l2⟩ := ih a (d + 1) (box_left hb) hk
    obtain ⟨r1, r2⟩ := ih (qadd a (qeps (d + 1))) (d + 1) (box_right hb) hk
    have e2 := qeps_succ_add d
    obtain ⟨b1, b2⟩ := hb
    have ed := qeps_nonneg (d + 1)
    have ed0 := qeps_nonneg d
    have hW := W_add x a d
    have wL0 : qle qzero (W x a (d + 1)) := wcl_nonneg a (qeps (d + 1)) x ed
    have wL1 : qle (W x a (d + 1)) (qeps (d + 1)) := wcl_le a (qeps (d + 1)) x ed
    have wR0 : qle qzero (W x (qadd a (qeps (d + 1))) (d + 1)) := wcl_nonneg _ (qeps (d + 1)) x ed
    have wR1 : qle (W x (qadd a (qeps (d + 1))) (d + 1)) (qeps (d + 1)) := wcl_le _ (qeps (d + 1)) x ed
    have m := qmul_respects (qEq_refl (qeps k)) hW
    have r : qEq (qmul (qeps k) (qadd (W x a (d + 1)) (W x (qadd a (qeps (d + 1))) (d + 1))))
        (qadd (qmul (qeps k) (W x a (d + 1))) (qmul (qeps k) (W x (qadd a (qeps (d + 1))) (d + 1)))) := by rat_ring
    have u1 : inUnit (qadd a (W x a d)) := ⟨by rat_linarith, by rat_linarith⟩
    have u2 : inUnit (qadd a (W x a (d + 1))) := ⟨by rat_linarith, by rat_linarith⟩
    have u3 : inUnit (qadd (qadd a (qeps (d + 1))) (W x (qadd a (qeps (d + 1))) (d + 1))) :=
      ⟨by rat_linarith, by rat_linarith⟩
    have u4 : inUnit (qadd a (qeps (d + 1))) := ⟨by rat_linarith, by rat_linarith⟩
    change qle (qadd (F.I x a (d + 1) n) (F.I x (qadd a (qeps (d + 1))) (d + 1) n))
        (qadd (qsub (g (qadd a (W x a d))) (g a)) (qmul (qeps k) (W x a d))) ∧
      qle (qsub (g (qadd a (W x a d))) (g a))
        (qadd (qadd (F.I x a (d + 1) n) (F.I x (qadd a (qeps (d + 1))) (d + 1) n)) (qmul (qeps k) (W x a d)))
    cases qle_total x (qadd a (qeps (d + 1))) with
    | inl hA =>
      have z : qEq (W x (qadd a (qeps (d + 1))) (d + 1)) qzero := wcl_left ed hA
      have q1 : qEq (qadd a (W x a d)) (qadd a (W x a (d + 1))) := qle_antisymm (by rat_linarith) (by rat_linarith)
      have q2 : qEq (qadd (qadd a (qeps (d + 1))) (W x (qadd a (qeps (d + 1))) (d + 1))) (qadd a (qeps (d + 1))) :=
        qle_antisymm (by rat_linarith) (by rat_linarith)
      have g1 := F.g_resp hg u1 u2 q1
      have g2 := F.g_resp hg u3 u4 q2
      unfold qsub at *
      exact ⟨by rat_linarith, by rat_linarith⟩
    | inr hB =>
      have f : qEq (W x a (d + 1)) (qeps (d + 1)) := wcl_full ed hB
      have q1 : qEq (qadd a (W x a (d + 1))) (qadd a (qeps (d + 1))) := qle_antisymm (by rat_linarith) (by rat_linarith)
      have q2 : qEq (qadd a (W x a d)) (qadd (qadd a (qeps (d + 1))) (W x (qadd a (qeps (d + 1))) (d + 1))) :=
        qle_antisymm (by rat_linarith) (by rat_linarith)
      have g1 := F.g_resp hg u2 u4 q1
      have g2 := F.g_resp hg u1 u3 q2
      unfold qsub at *
      exact ⟨by rat_linarith, by rat_linarith⟩

/-- **P2 at one depth**: `n ≥ δ k` gives `|S_n(x) − (g x − g 0)| ≤ ε_k`, uniformly in the rational `x ∈ [0,1]`. -/
theorem nl_upTo_seq (F : UCFun) {g : QExpr → QExpr} {δ : Nat → Nat} (hg : F.Antideriv g δ) {x : QExpr}
    (hx : inUnit x) (k n : Nat) (hn : δ k ≤ n) : qclose (F.I x qzero 0 n) (qsub (g x) (g qzero)) (qeps k) := by
  have hk : δ k ≤ 0 + n := by rw [zero_add']; exact hn
  obtain ⟨s1, s2⟩ := F.chordC hg x k n qzero 0 box0 hk
  have wt := W_top hx
  have sw := small_W x k
  have ws := qmul_nonneg (qeps_nonneg k) (wcl_nonneg qzero (qeps 0) x (qeps_nonneg 0))
  obtain ⟨x0, x1⟩ := hx
  have u : inUnit (qadd qzero (W x qzero 0)) := ⟨by rat_linarith, by rat_linarith⟩
  have q : qEq (qadd qzero (W x qzero 0)) x := qle_antisymm (by rat_linarith) (by rat_linarith)
  have gq := F.g_resp hg u ⟨x0, x1⟩ q
  unfold qclose qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- **P2. Newton–Leibniz on [0,x]**: `∫₀^x f ≈ g x − g 0` for rational `x ∈ [0,1]`; the depth is `δ k` whatever `x`
(`nl_upTo_seq`). -/
theorem nl_upTo (F : UCFun) {g : QExpr → QExpr} {δ : Nat → Nat} (hg : F.Antideriv g δ) {x : QExpr} (hx : inUnit x) :
    rEq (F.upTo x) (rofQ (qsub (g x) (g qzero))) :=
  fun k => ⟨δ k, fun n hn => F.nl_upTo_seq hg hx k n hn⟩

/-- **P3. Newton–Leibniz on [a,b]**: `∫ₐᵇ f ≈ g b − g a` for rational `a, b ∈ [0,1]`. -/
theorem nl_between (F : UCFun) {g : QExpr → QExpr} {δ : Nat → Nat} (hg : F.Antideriv g δ) {a b : QExpr}
    (ha : inUnit a) (hb : inUnit b) : rEq (F.between a b) (rofQ (qsub (g b) (g a))) := by
  intro k
  obtain ⟨N1, h1⟩ := F.nl_upTo hg hb (k + 1)
  obtain ⟨N2, h2⟩ := F.nl_upTo hg ha (k + 1)
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have c1 := h1 n (Nat.le_trans (Nat.le_add_right N1 N2) hn)
  have c2 := h2 n (Nat.le_trans (Nat.le_add_left N2 N1) hn)
  have e := qeps_succ_add k
  change qclose (qadd ((F.upTo b).seq n) (qneg ((F.upTo a).seq n))) (qsub (g b) (g a)) (qeps k)
  change qclose ((F.upTo b).seq n) (qsub (g b) (g qzero)) (qeps (k + 1)) at c1
  change qclose ((F.upTo a).seq n) (qsub (g a) (g qzero)) (qeps (k + 1)) at c2
  obtain ⟨c1a, c1b⟩ := c1
  obtain ⟨c2a, c2b⟩ := c2
  unfold qclose qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

end UCFun

/-- **P4. Zero derivative ⇒ constant**: `g' = 0` gives `g x ≈ g 0` (as reals) for every rational `x ∈ [0,1]`. -/
theorem const_of_zero_deriv {g : QExpr → QExpr} {δ : Nat → Nat} (hg : (constF qzero).Antideriv g δ) {x : QExpr}
    (hx : inUnit x) : rEq (rofQ (g x)) (rofQ (g qzero)) := by
  intro k
  obtain ⟨N, h⟩ := (constF qzero).nl_upTo hg hx k
  refine ⟨N, fun n hn => ?_⟩
  have c := h n hn
  obtain ⟨b1, b2⟩ := upTo_const qzero x hx n
  have z : qEq (qmul qzero x) qzero := by rat_ring
  change qclose (g x) (g qzero) (qeps k)
  change qclose (((constF qzero).upTo x).seq n) (qsub (g x) (g qzero)) (qeps k) at c
  obtain ⟨ca, cb⟩ := c
  unfold qclose qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

end VR.Numbers

#print axioms VR.Numbers.UCFun.chordC
#print axioms VR.Numbers.UCFun.nl_upTo_seq
#print axioms VR.Numbers.UCFun.nl_upTo
#print axioms VR.Numbers.UCFun.nl_between
#print axioms VR.Numbers.const_of_zero_deriv
