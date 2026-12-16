-- VRCycle/Numbers/RealsIVT.lean
-- The intermediate value theorem for every uniformly continuous act (the curator, 2026-12-16 19:13: «идём дальше»).
--
-- ZTL's `ZRoot` / `ZRootVR` prove it for dyadic polynomials and for the grammar `+ − × / exp ln sqrt …`.  Here for ANY
-- function given as an act: `f` on rationals with rational values, and its modulus of uniform continuity on [0,1] in hand
-- (`x, y ∈ [0,1]`, `|x − y| ≤ ε_{ω k}` ⇒ `|f x − f y| ≤ ε_k`).  `f` extends to the reals of [0,1] (`n ↦ f(x_n)`).
-- If `f(0) ≤ 0 ≤ f(1)`, bisection gives a real `c ∈ [0,1]` with `f(c) ≈ 0` — EXACTLY, not approximately: the sign of
-- `f` at a rational is a rational comparison, decidable, an act.
--
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 8, commit 64f7a0b):
-- the same for functions whose values at rationals are REALS — there the sign test is LPO (`RealsOmniscience`).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsComplete

namespace VR.Numbers

open VR

set_option genInjectivity false

/-- `x ∈ [0,1]`. -/
def inUnit (x : QExpr) : Prop := qle qzero x ∧ qle x qone

/-- A uniformly continuous function on [0,1], as an act: values on rationals, modulus in hand. -/
structure UCFun where
  f : QExpr → QExpr
  ω : Nat → Nat
  hω : ∀ k x y, inUnit x → inUnit y → qclose x y (qeps (ω k)) → qclose (f x) (f y) (qeps k)

namespace UCFun

variable (F : UCFun)

/-- `f` on a real of [0,1]. -/
def onR (x : RExpr) (hx : ∀ n, inUnit (x.seq n)) : RExpr where
  seq := fun n => F.f (x.seq n)
  cauchy := fun k => (x.cauchy (F.ω k)).elim fun N hN =>
    ⟨N, fun m n hm hn => F.hω k _ _ (hx m) (hx n) (hN m n hm hn)⟩

/-- One bisection step on `[a, b]` of width `ε_n`: the midpoint is `a + ε_{n+1}`. -/
def stp (a b : QExpr) (n : Nat) : QExpr × QExpr :=
  match qle.decidable (F.f (qadd a (qeps (n + 1)))) qzero with
  | isTrue _ => (qadd a (qeps (n + 1)), b)
  | isFalse _ => (a, qadd a (qeps (n + 1)))

theorem stp_cases (a b : QExpr) (n : Nat) :
    (qle (F.f (qadd a (qeps (n + 1)))) qzero ∧ (F.stp a b n).1 = qadd a (qeps (n + 1)) ∧ (F.stp a b n).2 = b) ∨
    (¬ qle (F.f (qadd a (qeps (n + 1)))) qzero ∧ (F.stp a b n).1 = a ∧ (F.stp a b n).2 = qadd a (qeps (n + 1))) := by
  unfold stp
  cases qle.decidable (F.f (qadd a (qeps (n + 1)))) qzero with
  | isTrue h => exact Or.inl ⟨h, rfl, rfl⟩
  | isFalse h => exact Or.inr ⟨h, rfl, rfl⟩

/-- The bisection. -/
def bis (F : UCFun) : Nat → QExpr × QExpr
  | 0 => (qzero, qone)
  | n + 1 => F.stp (F.bis n).1 (F.bis n).2 n

def lo (n : Nat) : QExpr := (F.bis n).1
def hi (n : Nat) : QExpr := (F.bis n).2

/-- One step of nesting. -/
theorem step_le (n : Nat) :
    qle (F.lo n) (F.lo (n + 1)) ∧ qle (qadd (F.lo (n + 1)) (qeps (n + 1))) (qadd (F.lo n) (qeps n)) := by
  change qle (F.lo n) (F.stp (F.lo n) (F.hi n) n).1 ∧
    qle (qadd (F.stp (F.lo n) (F.hi n) n).1 (qeps (n + 1))) (qadd (F.lo n) (qeps n))
  have h2 : qEq (qadd (qeps (n + 1)) (qeps (n + 1))) (qeps n) := qeps_succ_add n
  have h0 := qeps_nonneg (n + 1)
  rcases F.stp_cases (F.lo n) (F.hi n) n with ⟨_, e1, _⟩ | ⟨_, e1, _⟩
  · rw [e1]; exact ⟨by rat_linarith, by rat_linarith⟩
  · rw [e1]; exact ⟨by rat_linarith, by rat_linarith⟩

theorem nest {n m : Nat} (h : n ≤ m) :
    qle (F.lo n) (F.lo m) ∧ qle (qadd (F.lo m) (qeps m)) (qadd (F.lo n) (qeps n)) := by
  induction h with
  | refl => exact ⟨qle_refl _, qle_refl _⟩
  | @step m' _ ih =>
    have hs := F.step_le m'
    exact ⟨qle_trans ih.1 hs.1, qle_trans hs.2 ih.2⟩

theorem close_in {k m n : Nat} (hm : k ≤ m) (hn : k ≤ n) : qclose (F.lo m) (F.lo n) (qeps k) := by
  obtain ⟨a1, b1⟩ := F.nest hm
  obtain ⟨a2, b2⟩ := F.nest hn
  have e1 := qeps_nonneg m
  have e2 := qeps_nonneg n
  have hs : qEq (qsub (F.lo m) (F.lo n)) (qadd (F.lo m) (qneg (F.lo n))) := by unfold qsub; rat_ring
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- **The root**, one act: the lower ends of the bisection. -/
def root : RExpr := ⟨F.lo, fun k => ⟨k, fun _ _ hm hn => F.close_in hm hn⟩⟩

theorem lo_unit (m : Nat) : inUnit (F.lo m) := by
  obtain ⟨a1, b1⟩ := F.nest (Nat.zero_le m)
  change qle qzero (F.lo m) at a1
  change qle (qadd (F.lo m) (qeps m)) (qadd qzero qone) at b1
  have e1 := qeps_nonneg m
  exact ⟨a1, by rat_linarith⟩

/-- The bisection invariant: `f(lo) ≤ 0 ≤ f(hi)` and `hi = lo + ε_n`. -/
theorem inv (h0 : qle (F.f qzero) qzero) (h1 : qle qzero (F.f qone)) : ∀ n,
    qle (F.f (F.lo n)) qzero ∧ qle qzero (F.f (F.hi n)) ∧
    qle (F.hi n) (qadd (F.lo n) (qeps n)) ∧ qle (qadd (F.lo n) (qeps n)) (F.hi n) := by
  intro n
  induction n with
  | zero =>
    change qle (F.f qzero) qzero ∧ qle qzero (F.f qone) ∧ qle qone (qadd qzero qone) ∧ qle (qadd qzero qone) qone
    exact ⟨h0, h1, by rat_linarith, by rat_linarith⟩
  | succ n ih =>
    obtain ⟨a1, a2, a3, a4⟩ := ih
    change qle (F.f (F.stp (F.lo n) (F.hi n) n).1) qzero ∧ qle qzero (F.f (F.stp (F.lo n) (F.hi n) n).2) ∧
      qle (F.stp (F.lo n) (F.hi n) n).2 (qadd (F.stp (F.lo n) (F.hi n) n).1 (qeps (n + 1))) ∧
      qle (qadd (F.stp (F.lo n) (F.hi n) n).1 (qeps (n + 1))) (F.stp (F.lo n) (F.hi n) n).2
    have h2 : qEq (qadd (qeps (n + 1)) (qeps (n + 1))) (qeps n) := qeps_succ_add n
    rcases F.stp_cases (F.lo n) (F.hi n) n with ⟨hq, e1, e2⟩ | ⟨hq, e1, e2⟩
    · rw [e1, e2]; exact ⟨hq, a2, by rat_linarith, by rat_linarith⟩
    · rw [e1, e2]
      exact ⟨a1, (qle_total _ _).elim (fun h => (hq h).elim) id, by rat_linarith, by rat_linarith⟩

theorem hi_unit (h0 : qle (F.f qzero) qzero) (h1 : qle qzero (F.f qone)) (n : Nat) : inUnit (F.hi n) := by
  obtain ⟨_, _, a3, a4⟩ := F.inv h0 h1 n
  obtain ⟨u1, _⟩ := F.lo_unit n
  obtain ⟨_, b1⟩ := F.nest (Nat.zero_le n)
  change qle (qadd (F.lo n) (qeps n)) (qadd qzero qone) at b1
  have e := qeps_nonneg n
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- **f(root) ≈ 0.** -/
theorem root_zero (h0 : qle (F.f qzero) qzero) (h1 : qle qzero (F.f qone)) :
    rEq (F.onR F.root F.lo_unit) rzero := by
  intro k
  refine ⟨F.ω k, fun n hn => ?_⟩
  change qclose (F.f (F.lo n)) qzero (qeps k)
  obtain ⟨a1, a2, a3, a4⟩ := F.inv h0 h1 n
  have hw := rc_qeps_anti hn
  have en := qeps_nonneg n
  have hs1 : qEq (qsub (F.lo n) (F.hi n)) (qadd (F.lo n) (qneg (F.hi n))) := by unfold qsub; rat_ring
  have hc : qclose (F.lo n) (F.hi n) (qeps (F.ω k)) := ⟨by rat_linarith, by rat_linarith⟩
  have hf := (F.hω k _ _ (F.lo_unit n) (F.hi_unit h0 h1 n) hc).2
  have ek := qeps_nonneg k
  have hs2 : qEq (qsub (F.f (F.lo n)) (F.f (F.hi n))) (qadd (F.f (F.lo n)) (qneg (F.f (F.hi n)))) := by
    unfold qsub; rat_ring
  have hs3 : qEq (qsub (F.f (F.lo n)) qzero) (F.f (F.lo n)) := by unfold qsub; rat_ring
  exact ⟨by rat_linarith, by rat_linarith⟩

end UCFun

/-- **The intermediate value theorem for every uniformly continuous act on [0,1]** (rational values at rationals),
zero-crossing form: `f 0 ≤ 0 ≤ f 1` gives a real `c ∈ [0,1]` with `f c ≈ 0`. -/
theorem ivt (F : UCFun) (h0 : qle (F.f qzero) qzero) (h1 : qle qzero (F.f qone)) :
    ∃ c : RExpr, ∃ hc : ∀ n, inUnit (c.seq n), rEq (F.onR c hc) rzero :=
  ⟨F.root, F.lo_unit, F.root_zero h0 h1⟩

/-- Non-vacuity: `f x = x − 1/2`. -/
def halfShift : UCFun where
  f := fun x => qsub x (qeps 1)
  ω := fun k => k
  hω := fun k x y _ _ h => by
    have s1 : qEq (qsub (qsub x (qeps 1)) (qsub y (qeps 1))) (qsub x y) := by unfold qsub; rat_ring
    exact ⟨by have := h.1; rat_linarith, by have := h.2; rat_linarith⟩

theorem halfShift_root : ∃ c : RExpr, ∃ hc : ∀ n, inUnit (c.seq n), rEq (halfShift.onR c hc) rzero := by
  have e1 : qEq (qadd (qeps 1) (qeps 1)) (qeps 0) := qeps_succ_add 0
  have e0 : qEq (qeps 0) qone := qeps_zero
  have p := qeps_nonneg 1
  have s0 : qEq (qsub qzero (qeps 1)) (qneg (qeps 1)) := by unfold qsub; rat_ring
  have s1 : qEq (qsub qone (qeps 1)) (qadd qone (qneg (qeps 1))) := by unfold qsub; rat_ring
  exact ivt halfShift (by change qle (qsub qzero (qeps 1)) qzero; rat_linarith)
    (by change qle qzero (qsub qone (qeps 1)); rat_linarith)

end VR.Numbers

#print axioms VR.Numbers.UCFun.stp_cases
#print axioms VR.Numbers.UCFun.root
#print axioms VR.Numbers.UCFun.root_zero
#print axioms VR.Numbers.ivt
#print axioms VR.Numbers.halfShift_root
