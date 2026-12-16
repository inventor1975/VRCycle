-- VRCycle/Numbers/RealsUncountable.lean
-- VR's reals are not enumerable (the curator, 2026-12-16 18:14: «Да» — the list given with its rules in hand).
--
-- `Continuum.branches_not_enumerable` is Cantor's diagonal for Boolean rows; this is the same for the REALS themselves.
-- Given a list of reals WITH their moduli (`RSeqM` — the act in hand, as in `RealsComplete`), one explicit act builds a
-- real in [0,1] apart from every member: nested intervals `[a_n, a_n + ε_{ix n}]`, quartered at each step; at step `n`
-- read the n-th real to within an eighth of the interval and keep the RIGHT quarter if the reading is ≤ the midpoint,
-- the LEFT quarter otherwise (one rational comparison).  The gap is a positive rational (`rapart`, not just `≠`).
--
-- Scope (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 7, commit 79697e8):
-- in Lean the moduli are a hypothesis (`RExpr.cauchy` is a Prop `∃`; one function of all of them would be choice).
-- Without them the statement is OPEN here — neither claimed nor refuted.  The Agda twin has it for EVERY sequence of
-- reals, because there the modulus is data.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsComplete

namespace VR.Numbers

open VR

set_option genInjectivity false

/-- A list of reals with their moduli in hand. -/
structure RSeqM where
  x : Nat → RExpr
  μ : Nat → Nat → Nat
  hμ : ∀ i k m n, μ i k ≤ m → μ i k ≤ n → qclose ((x i).seq m) ((x i).seq n) (qeps k)

/-- The width index: the interval at step `n` has width `ε_{ix n} = 4^{-n}`. -/
def ix : Nat → Nat
  | 0 => 0
  | n + 1 => ix n + 2

theorem ix_ge : ∀ n, n ≤ ix n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.succ_le_succ (Nat.le_trans (ix_ge n) (Nat.le_succ _))

/-- One step: keep the right quarter (`a + 3W`) if the reading `q` is ≤ the midpoint `a + 2W`, else the left (`a`). -/
def nextA (a W q : QExpr) : QExpr :=
  match qle.decidable q (qadd a (qadd W W)) with
  | isTrue _ => qadd a (qadd (qadd W W) W)
  | isFalse _ => a

theorem nextA_cases (a W q : QExpr) :
    (qle q (qadd a (qadd W W)) ∧ nextA a W q = qadd a (qadd (qadd W W) W)) ∨
    (¬ qle q (qadd a (qadd W W)) ∧ nextA a W q = a) := by
  unfold nextA
  cases qle.decidable q (qadd a (qadd W W)) with
  | isTrue h => exact Or.inl ⟨h, rfl⟩
  | isFalse h => exact Or.inr ⟨h, rfl⟩

namespace RSeqM

variable (S : RSeqM)

/-- The reading of the n-th real, to within an eighth of the n-th interval. -/
def apx (n : Nat) : QExpr := (S.x n).seq (S.μ n (ix n + 3))

/-- The left ends of the nested intervals. -/
def a (S : RSeqM) : Nat → QExpr
  | 0 => qzero
  | n + 1 => nextA (S.a n) (qeps (ix n + 2)) (S.apx n)

/-- One step of nesting: the left end does not go down, the right end does not go up. -/
theorem step_le (m : Nat) :
    qle (S.a m) (S.a (m + 1)) ∧ qle (qadd (S.a (m + 1)) (qeps (ix (m + 1)))) (qadd (S.a m) (qeps (ix m))) := by
  change qle (S.a m) (nextA (S.a m) (qeps (ix m + 2)) (S.apx m)) ∧
    qle (qadd (nextA (S.a m) (qeps (ix m + 2)) (S.apx m)) (qeps (ix m + 2))) (qadd (S.a m) (qeps (ix m)))
  have h1 : qEq (qadd (qeps (ix m + 2)) (qeps (ix m + 2))) (qeps (ix m + 1)) := qeps_succ_add (ix m + 1)
  have h2 : qEq (qadd (qeps (ix m + 1)) (qeps (ix m + 1))) (qeps (ix m)) := qeps_succ_add (ix m)
  have h0 := qeps_nonneg (ix m + 2)
  rcases nextA_cases (S.a m) (qeps (ix m + 2)) (S.apx m) with ⟨_, he⟩ | ⟨_, he⟩
  · rw [he]; exact ⟨by rat_linarith, by rat_linarith⟩
  · rw [he]; exact ⟨by rat_linarith, by rat_linarith⟩

/-- Nesting: for `n ≤ m`, `[a_m, a_m + w_m] ⊆ [a_n, a_n + w_n]`. -/
theorem nest {n m : Nat} (h : n ≤ m) :
    qle (S.a n) (S.a m) ∧ qle (qadd (S.a m) (qeps (ix m))) (qadd (S.a n) (qeps (ix n))) := by
  induction h with
  | refl => exact ⟨qle_refl _, qle_refl _⟩
  | @step m' _ ih =>
    have hs := S.step_le m'
    exact ⟨qle_trans ih.1 hs.1, qle_trans hs.2 ih.2⟩

/-- Two points of the k-th interval are within `ε_k`. -/
theorem close_in {k m n : Nat} (hm : k ≤ m) (hn : k ≤ n) : qclose (S.a m) (S.a n) (qeps k) := by
  obtain ⟨a1, b1⟩ := S.nest hm
  obtain ⟨a2, b2⟩ := S.nest hn
  have e1 := qeps_nonneg (ix m)
  have e2 := qeps_nonneg (ix n)
  have hk := rc_qeps_anti (ix_ge k)
  have hs : qEq (qsub (S.a m) (S.a n)) (qadd (S.a m) (qneg (S.a n))) := by unfold qsub; rat_ring
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- **The diagonal real.** -/
def lim : RExpr := ⟨S.a, fun k => ⟨k, fun _ _ hm hn => S.close_in hm hn⟩⟩

/-- It lies in `[0,1]`. -/
theorem lim_unit (m : Nat) : qle qzero (S.lim.seq m) ∧ qle (S.lim.seq m) qone := by
  obtain ⟨a1, b1⟩ := S.nest (Nat.zero_le m)
  change qle qzero (S.a m) at a1
  change qle (qadd (S.a m) (qeps (ix m))) (qadd qzero (qeps 0)) at b1
  have e1 := qeps_nonneg (ix m)
  have e0 : qEq (qeps 0) qone := qeps_zero
  exact ⟨a1, by change qle (S.a m) qone; rat_linarith⟩

/-- **It is apart from the n-th real** (`rapart`; the proof uses the rational gap `ε_{ix n + 3}`). -/
theorem lim_apart (n : Nat) : rapart S.lim (S.x n) := by
  have h1 : qEq (qadd (qeps (ix n + 2)) (qeps (ix n + 2))) (qeps (ix n + 1)) := qeps_succ_add (ix n + 1)
  have h2 : qEq (qadd (qeps (ix n + 1)) (qeps (ix n + 1))) (qeps (ix n)) := qeps_succ_add (ix n)
  have h3 : qEq (qadd (qeps (ix n + 3)) (qeps (ix n + 3))) (qeps (ix n + 2)) := qeps_succ_add (ix n + 2)
  have g0 := qeps_nonneg (ix n + 3)
  have hstep : S.a (n + 1) = nextA (S.a n) (qeps (ix n + 2)) (S.apx n) := rfl
  rcases nextA_cases (S.a n) (qeps (ix n + 2)) (S.apx n) with ⟨hq, he⟩ | ⟨hq, he⟩
  · -- right quarter kept: the n-th real stays below, the limit above
    refine Or.inr ⟨ix n + 3, n + 1 + S.μ n (ix n + 3), fun m hm => ?_⟩
    have hm1 : n + 1 ≤ m := Nat.le_trans (Nat.le_add_right (n + 1) _) hm
    have hm2 : S.μ n (ix n + 3) ≤ m := Nat.le_trans (Nat.le_add_left _ (n + 1)) hm
    have ha := (S.nest hm1).1
    rw [hstep, he] at ha
    have hx := (S.hμ n (ix n + 3) m (S.μ n (ix n + 3)) hm2 (Nat.le_refl _)).1
    change qle (qsub ((S.x n).seq m) (S.apx n)) (qeps (ix n + 3)) at hx
    change qle (qeps (ix n + 3)) (qsub (S.a m) ((S.x n).seq m))
    have s1 : qEq (qsub ((S.x n).seq m) (S.apx n)) (qadd ((S.x n).seq m) (qneg (S.apx n))) := by unfold qsub; rat_ring
    have s2 : qEq (qsub (S.a m) ((S.x n).seq m)) (qadd (S.a m) (qneg ((S.x n).seq m))) := by unfold qsub; rat_ring
    rat_linarith
  · -- left quarter kept: the n-th real stays above, the limit below
    have hq' : qle (qadd (S.a n) (qadd (qeps (ix n + 2)) (qeps (ix n + 2)))) (S.apx n) :=
      (qle_total _ _).elim (fun h => (hq h).elim) id
    refine Or.inl ⟨ix n + 3, n + 1 + S.μ n (ix n + 3), fun m hm => ?_⟩
    have hm1 : n + 1 ≤ m := Nat.le_trans (Nat.le_add_right (n + 1) _) hm
    have hm2 : S.μ n (ix n + 3) ≤ m := Nat.le_trans (Nat.le_add_left _ (n + 1)) hm
    have hb := (S.nest hm1).2
    change qle (qadd (S.a m) (qeps (ix m))) (qadd (S.a (n + 1)) (qeps (ix n + 2))) at hb
    rw [hstep, he] at hb
    have em := qeps_nonneg (ix m)
    have hx := (S.hμ n (ix n + 3) m (S.μ n (ix n + 3)) hm2 (Nat.le_refl _)).2
    change qle (qneg (qeps (ix n + 3))) (qsub ((S.x n).seq m) (S.apx n)) at hx
    change qle (qeps (ix n + 3)) (qsub ((S.x n).seq m) (S.a m))
    have s1 : qEq (qsub ((S.x n).seq m) (S.apx n)) (qadd ((S.x n).seq m) (qneg (S.apx n))) := by unfold qsub; rat_ring
    have s2 : qEq (qsub ((S.x n).seq m) (S.a m)) (qadd ((S.x n).seq m) (qneg (S.a m))) := by unfold qsub; rat_ring
    rat_linarith

end RSeqM

/-- Apart is not equal. -/
theorem not_rEq_of_rapart {x y : RExpr} (h : rapart x y) : ¬ rEq x y := fun e =>
  h.elim (fun h' => rlt_irrefl y (rlt_respects e (rEq_refl y) h'))
    (fun h' => rlt_irrefl y (rlt_respects (rEq_refl y) e h'))

/-- **VR's reals are not enumerable**: for every list of reals with its rules in hand, a real in [0,1] apart from
every member — built by one act. -/
theorem reals_not_enumerable (S : RSeqM) :
    ∃ y : RExpr, (∀ n, rapart y (S.x n)) ∧ (∀ n, ¬ rEq y (S.x n)) :=
  ⟨S.lim, S.lim_apart, fun n => not_rEq_of_rapart (S.lim_apart n)⟩

/-- No list with its rules in hand exhausts the reals. -/
theorem no_list_covers (S : RSeqM) : ¬ ∀ z : RExpr, ∃ n, rEq (S.x n) z := fun hall =>
  (hall S.lim).elim fun n hn => not_rEq_of_rapart (S.lim_apart n) (rEq_symm hn)

end VR.Numbers

#print axioms VR.Numbers.nextA_cases
#print axioms VR.Numbers.RSeqM.lim
#print axioms VR.Numbers.RSeqM.lim_unit
#print axioms VR.Numbers.RSeqM.lim_apart
#print axioms VR.Numbers.reals_not_enumerable
#print axioms VR.Numbers.no_list_covers
