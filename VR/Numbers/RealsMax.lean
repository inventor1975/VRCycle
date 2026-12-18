-- VRCycle/Numbers/RealsMax.lean
-- The supremum of every uniformly continuous act on [0,1] — approached, not attained (the curator, 2026-12-16 19:21: «да»).
--
-- Same act as `RealsIVT` (`UCFun`: `f` on rationals, modulus on [0,1] in hand).  `M_n` = the maximum of `f` over the
-- dyadic tree of depth `n` on [0,1] — a finite maximum of rationals, decidable.  Then
--   * `(M_n)` is Cauchy with modulus `ω`: a real `S`                                   (`sup`)
--   * `f(x) ≤ S` for every real `x ∈ [0,1]`                                            (`sup_upper`)
--   * for every `k` a rational `p ∈ [0,1]` with `S ≤ f(p) + ε_k` (least upper bound)   (`sup_approached`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 9, commit 407095d):
-- a point `c` with `f(c) = S` exactly — OPEN here; its cost is bounded below in `RealsAttain` (2026-12-18):
-- attainment for every act implies LLPO.
-- `qmx` is a local maximum of two rationals (ZTL's `ZRootExp.qmax` is the same for ZTL; VR does not import ZTL).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsIVT

namespace VR.Numbers

open VR

set_option genInjectivity false

/-- The larger of two rationals (a decision). -/
def qmx (x y : QExpr) : QExpr :=
  match qle.decidable x y with
  | isTrue _ => y
  | isFalse _ => x

theorem qmx_cases (x y : QExpr) : (qle x y ∧ qmx x y = y) ∨ (¬ qle x y ∧ qmx x y = x) := by
  unfold qmx
  cases qle.decidable x y with
  | isTrue h => exact Or.inl ⟨h, rfl⟩
  | isFalse h => exact Or.inr ⟨h, rfl⟩

theorem qmx_ge_l (x y : QExpr) : qle x (qmx x y) := by
  rcases qmx_cases x y with ⟨h, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact h
  · exact qle_refl x

theorem qmx_ge_r (x y : QExpr) : qle y (qmx x y) := by
  rcases qmx_cases x y with ⟨_, e⟩ | ⟨h, e⟩ <;> rw [e]
  · exact qle_refl y
  · exact (qle_total x y).elim (fun h' => (h h').elim) id

theorem qmx_le {x y z : QExpr} (hx : qle x z) (hy : qle y z) : qle (qmx x y) z := by
  rcases qmx_cases x y with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact hy
  · exact hx

theorem add_succ_eq (d : Nat) : ∀ n, d + (n + 1) = (d + 1) + n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (add_succ_eq d n)

theorem zero_add' : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zero_add' n)

/-- `[a, a + ε_d] ⊆ [0,1]`. -/
def Box (a : QExpr) (d : Nat) : Prop := qle qzero a ∧ qle (qadd a (qeps d)) qone

/-- `p ∈ [a, a + ε_d]`. -/
def In (p a : QExpr) (d : Nat) : Prop := qle a p ∧ qle p (qadd a (qeps d))

theorem in_unit {p a : QExpr} {d : Nat} (hb : Box a d) (hp : In p a d) : inUnit p := by
  obtain ⟨b1, b2⟩ := hb; obtain ⟨p1, p2⟩ := hp
  exact ⟨qle_trans b1 p1, qle_trans p2 b2⟩

theorem box_left {a : QExpr} {d : Nat} (hb : Box a d) : Box a (d + 1) := by
  obtain ⟨b1, b2⟩ := hb
  have h := qeps_succ_le d
  exact ⟨b1, by rat_linarith⟩

theorem box_right {a : QExpr} {d : Nat} (hb : Box a d) : Box (qadd a (qeps (d + 1))) (d + 1) := by
  obtain ⟨b1, b2⟩ := hb
  have h := qeps_succ_add d
  have h0 := qeps_nonneg (d + 1)
  exact ⟨by rat_linarith, by rat_linarith⟩

theorem in_left {p a : QExpr} {d : Nat} (hp : In p a (d + 1)) : In p a d := by
  obtain ⟨p1, p2⟩ := hp
  have h := qeps_succ_le d
  exact ⟨p1, by rat_linarith⟩

theorem in_right {p a : QExpr} {d : Nat} (hp : In p (qadd a (qeps (d + 1))) (d + 1)) : In p a d := by
  obtain ⟨p1, p2⟩ := hp
  have h := qeps_succ_add d
  have h0 := qeps_nonneg (d + 1)
  exact ⟨by rat_linarith, by rat_linarith⟩

theorem in_lo (a : QExpr) (d : Nat) : In a a d := ⟨qle_refl a, by have := qeps_nonneg d; rat_linarith⟩
theorem in_hi (a : QExpr) (d : Nat) : In (qadd a (qeps d)) a d := ⟨by have := qeps_nonneg d; rat_linarith, qle_refl _⟩

namespace UCFun

variable (F : UCFun)

/-- The maximum of `f` over the dyadic tree of depth `n` on `[a, a + ε_d]`. -/
def T (F : UCFun) (a : QExpr) (d : Nat) : Nat → QExpr
  | 0 => qmx (F.f a) (F.f (qadd a (qeps d)))
  | n + 1 => qmx (F.T a (d + 1) n) (F.T (qadd a (qeps (d + 1))) (d + 1) n)

/-- Near points have near values. -/
theorem near {p q : QExpr} (hp : inUnit p) (hq : inUnit q) (k : Nat) (h : qclose p q (qeps (F.ω k))) :
    qle (F.f p) (qadd (F.f q) (qeps k)) := by
  have hf := (F.hω k p q hp hq h).1
  have s : qEq (qsub (F.f p) (F.f q)) (qadd (F.f p) (qneg (F.f q))) := by unfold qsub; rat_ring
  rat_linarith

/-- A bound on the box bounds the tree. -/
theorem bound (m : Nat) : ∀ (a : QExpr) (d : Nat) (c : QExpr), (∀ p, In p a d → qle (F.f p) c) → qle (F.T a d m) c := by
  induction m with
  | zero => intro a d c h; exact qmx_le (h a (in_lo a d)) (h _ (in_hi a d))
  | succ m ih =>
    intro a d c h
    exact qmx_le (ih a (d + 1) c fun p hp => h p (in_left hp))
      (ih (qadd a (qeps (d + 1))) (d + 1) c fun p hp => h p (in_right hp))

/-- Every point of the box is below the tree's maximum, up to `ε_k`, once the mesh is below the modulus. -/
theorem cover (k : Nat) (n : Nat) : ∀ (a : QExpr) (d : Nat), Box a d → ∀ p, In p a d → F.ω k ≤ d + n →
    qle (F.f p) (qadd (F.T a d n) (qeps k)) := by
  induction n with
  | zero =>
    intro a d hb p hp hk
    change F.ω k ≤ d at hk
    obtain ⟨p1, p2⟩ := hp
    have hw := rc_qeps_anti hk
    have hs : qEq (qsub p a) (qadd p (qneg a)) := by unfold qsub; rat_ring
    have hc : qclose p a (qeps (F.ω k)) := ⟨by rat_linarith, by have := qeps_nonneg (F.ω k); rat_linarith⟩
    have h1 := F.near (in_unit hb ⟨p1, p2⟩) (in_unit hb (in_lo a d)) k hc
    have h2 := qmx_ge_l (F.f a) (F.f (qadd a (qeps d)))
    change qle (F.f p) (qadd (qmx (F.f a) (F.f (qadd a (qeps d)))) (qeps k))
    rat_linarith
  | succ n ih =>
    intro a d hb p hp hk
    rw [add_succ_eq] at hk
    change qle (F.f p) (qadd (qmx (F.T a (d + 1) n) (F.T (qadd a (qeps (d + 1))) (d + 1) n)) (qeps k))
    obtain ⟨p1, p2⟩ := hp
    rcases qle_total p (qadd a (qeps (d + 1))) with hl | hr
    · have := ih a (d + 1) (box_left hb) p ⟨p1, hl⟩ hk
      have := qmx_ge_l (F.T a (d + 1) n) (F.T (qadd a (qeps (d + 1))) (d + 1) n)
      rat_linarith
    · have e := qeps_succ_add d
      have hp' : In p (qadd a (qeps (d + 1))) (d + 1) := ⟨hr, by rat_linarith⟩
      have := ih (qadd a (qeps (d + 1))) (d + 1) (box_right hb) p hp' hk
      have := qmx_ge_r (F.T a (d + 1) n) (F.T (qadd a (qeps (d + 1))) (d + 1) n)
      rat_linarith

/-- The two ends of the box are below every refinement, up to any `ε_k`. -/
theorem ends (n : Nat) : ∀ (a : QExpr) (d k : Nat), Box a d →
    qle (F.f a) (qadd (F.T a d n) (qeps k)) ∧ qle (F.f (qadd a (qeps d))) (qadd (F.T a d n) (qeps k)) := by
  induction n with
  | zero =>
    intro a d k _
    have e := qeps_nonneg k
    have h1 := qmx_ge_l (F.f a) (F.f (qadd a (qeps d)))
    have h2 := qmx_ge_r (F.f a) (F.f (qadd a (qeps d)))
    change qle (F.f a) (qadd (qmx (F.f a) (F.f (qadd a (qeps d)))) (qeps k)) ∧
      qle (F.f (qadd a (qeps d))) (qadd (qmx (F.f a) (F.f (qadd a (qeps d)))) (qeps k))
    exact ⟨by rat_linarith, by rat_linarith⟩
  | succ n ih =>
    intro a d k hb
    change qle (F.f a) (qadd (qmx (F.T a (d + 1) n) (F.T (qadd a (qeps (d + 1))) (d + 1) n)) (qeps k)) ∧
      qle (F.f (qadd a (qeps d))) (qadd (qmx (F.T a (d + 1) n) (F.T (qadd a (qeps (d + 1))) (d + 1) n)) (qeps k))
    have l1 := (ih a (d + 1) k (box_left hb)).1
    have r1 := (ih (qadd a (qeps (d + 1))) (d + 1) (k + 1) (box_right hb)).2
    have m1 := qmx_ge_l (F.T a (d + 1) n) (F.T (qadd a (qeps (d + 1))) (d + 1) n)
    have m2 := qmx_ge_r (F.T a (d + 1) n) (F.T (qadd a (qeps (d + 1))) (d + 1) n)
    have e := qeps_succ_add d
    have ek := qeps_succ_add k
    have w0 := qeps_nonneg (F.ω (k + 1))
    have s : qEq (qsub (qadd a (qeps d)) (qadd (qadd a (qeps (d + 1))) (qeps (d + 1))))
        (qadd (qadd a (qeps d)) (qneg (qadd (qadd a (qeps (d + 1))) (qeps (d + 1))))) := by unfold qsub; rat_ring
    have hc : qclose (qadd a (qeps d)) (qadd (qadd a (qeps (d + 1))) (qeps (d + 1))) (qeps (F.ω (k + 1))) :=
      ⟨by rat_linarith, by rat_linarith⟩
    have hu1 := in_unit hb (in_hi a d)
    have hu2 := in_unit (box_right hb) (in_hi (qadd a (qeps (d + 1))) (d + 1))
    have nr := F.near hu1 hu2 (k + 1) hc
    exact ⟨by rat_linarith, by rat_linarith⟩

/-- Refining does not lower the maximum (up to any `ε_k`). -/
theorem mono (n : Nat) : ∀ (m : Nat) (a : QExpr) (d k : Nat), n ≤ m → Box a d →
    qle (F.T a d n) (qadd (F.T a d m) (qeps k)) := by
  induction n with
  | zero =>
    intro m a d k _ hb
    exact qmx_le (F.ends m a d k hb).1 (F.ends m a d k hb).2
  | succ n ih =>
    intro m a d k hnm hb
    cases m with
    | zero => exact absurd hnm (Nat.not_succ_le_zero n)
    | succ m =>
      have hnm' : n ≤ m := Nat.le_of_succ_le_succ hnm
      change qle (qmx (F.T a (d + 1) n) (F.T (qadd a (qeps (d + 1))) (d + 1) n))
        (qadd (qmx (F.T a (d + 1) m) (F.T (qadd a (qeps (d + 1))) (d + 1) m)) (qeps k))
      have l := ih m a (d + 1) k hnm' (box_left hb)
      have r := ih m (qadd a (qeps (d + 1))) (d + 1) k hnm' (box_right hb)
      have m1 := qmx_ge_l (F.T a (d + 1) m) (F.T (qadd a (qeps (d + 1))) (d + 1) m)
      have m2 := qmx_ge_r (F.T a (d + 1) m) (F.T (qadd a (qeps (d + 1))) (d + 1) m)
      exact qmx_le (by rat_linarith) (by rat_linarith)

/-- Refining does not raise the maximum by more than `ε_k`, once the mesh is below the modulus. -/
theorem down (n : Nat) : ∀ (m : Nat) (a : QExpr) (d k : Nat), n ≤ m → Box a d → F.ω k ≤ d + n →
    qle (F.T a d m) (qadd (F.T a d n) (qeps k)) := by
  induction n with
  | zero =>
    intro m a d k _ hb hk
    refine F.bound m a d _ fun p hp => ?_
    have := F.cover k 0 a d hb p hp hk
    exact this
  | succ n ih =>
    intro m a d k hnm hb hk
    rw [add_succ_eq] at hk
    cases m with
    | zero => exact absurd hnm (Nat.not_succ_le_zero n)
    | succ m =>
      have hnm' : n ≤ m := Nat.le_of_succ_le_succ hnm
      change qle (qmx (F.T a (d + 1) m) (F.T (qadd a (qeps (d + 1))) (d + 1) m))
        (qadd (qmx (F.T a (d + 1) n) (F.T (qadd a (qeps (d + 1))) (d + 1) n)) (qeps k))
      have l := ih m a (d + 1) k hnm' (box_left hb) hk
      have r := ih m (qadd a (qeps (d + 1))) (d + 1) k hnm' (box_right hb) hk
      have m1 := qmx_ge_l (F.T a (d + 1) n) (F.T (qadd a (qeps (d + 1))) (d + 1) n)
      have m2 := qmx_ge_r (F.T a (d + 1) n) (F.T (qadd a (qeps (d + 1))) (d + 1) n)
      exact qmx_le (by rat_linarith) (by rat_linarith)

/-- The FINITE tree maximum `T a d n` is one of the values, at a point of the box (not the supremum `S`). -/
theorem attained (n : Nat) : ∀ (a : QExpr) (d : Nat), ∃ p, In p a d ∧ F.T a d n = F.f p := by
  induction n with
  | zero =>
    intro a d
    rcases qmx_cases (F.f a) (F.f (qadd a (qeps d))) with ⟨_, e⟩ | ⟨_, e⟩
    · exact ⟨qadd a (qeps d), in_hi a d, e⟩
    · exact ⟨a, in_lo a d, e⟩
  | succ n ih =>
    intro a d
    rcases qmx_cases (F.T a (d + 1) n) (F.T (qadd a (qeps (d + 1))) (d + 1) n) with ⟨_, e⟩ | ⟨_, e⟩
    · obtain ⟨p, hp, ep⟩ := ih (qadd a (qeps (d + 1))) (d + 1)
      exact ⟨p, in_right hp, e.trans ep⟩
    · obtain ⟨p, hp, ep⟩ := ih a (d + 1)
      exact ⟨p, in_left hp, e.trans ep⟩

theorem box0 : Box qzero 0 := by
  have e0 : qEq (qeps 0) qone := qeps_zero
  exact ⟨qle_refl _, by rat_linarith⟩

/-- **The maximum, one act**: the limit of the tree maxima over [0,1]. -/
def sup : RExpr := ⟨fun n => F.T qzero 0 n, fun k => ⟨F.ω k, fun m n hm hn => by
  have hm' : F.ω k ≤ 0 + m := by rw [zero_add']; exact hm
  have hn' : F.ω k ≤ 0 + n := by rw [zero_add']; exact hn
  have hs : qEq (qsub (F.T qzero 0 m) (F.T qzero 0 n)) (qadd (F.T qzero 0 m) (qneg (F.T qzero 0 n))) := by
    unfold qsub; rat_ring
  rcases Nat.le_total m n with h | h
  · have a1 := F.mono m n qzero 0 k h box0
    have a2 := F.down m n qzero 0 k h box0 hm'
    exact ⟨by rat_linarith, by rat_linarith⟩
  · have a1 := F.mono n m qzero 0 k h box0
    have a2 := F.down n m qzero 0 k h box0 hn'
    exact ⟨by rat_linarith, by rat_linarith⟩⟩⟩

/-- **`f(x) ≤ max f`** for every real `x ∈ [0,1]`. -/
theorem sup_upper (x : RExpr) (hx : ∀ n, inUnit (x.seq n)) : rle (F.onR x hx) F.sup := by
  intro k
  refine ⟨F.ω k, fun j hj => ?_⟩
  change qle (qsub (F.f (x.seq j)) (F.T qzero 0 j)) (qeps k)
  have hj' : F.ω k ≤ 0 + j := by rw [zero_add']; exact hj
  obtain ⟨h1, h2⟩ := hx j
  have e0 : qEq (qeps 0) qone := qeps_zero
  have hp : In (x.seq j) qzero 0 := ⟨h1, by rat_linarith⟩
  have c := F.cover k j qzero 0 box0 (x.seq j) hp hj'
  have s : qEq (qsub (F.f (x.seq j)) (F.T qzero 0 j)) (qadd (F.f (x.seq j)) (qneg (F.T qzero 0 j))) := by
    unfold qsub; rat_ring
  rat_linarith

/-- **The maximum is approached**: for every `k` a rational `p ∈ [0,1]` with `max f ≤ f(p) + ε_k`. -/
theorem sup_approached (k : Nat) : ∃ p, inUnit p ∧ ∃ N, ∀ j, N ≤ j → qle (F.sup.seq j) (qadd (F.f p) (qeps k)) := by
  obtain ⟨p, hp, ep⟩ := F.attained (F.ω k) qzero 0
  refine ⟨p, in_unit box0 hp, F.ω k, fun j hj => ?_⟩
  change qle (F.T qzero 0 j) (qadd (F.f p) (qeps k))
  have h := F.down (F.ω k) j qzero 0 k hj box0 (by rw [zero_add']; exact Nat.le_refl _)
  rw [ep] at h
  exact h

end UCFun

/-- **Every uniformly continuous act on [0,1] has a supremum**: a real `S` above every value and approached within
`ε_k` by values at rationals. Attainment (`f(c) = S` at some `c`) is NOT claimed — it implies LLPO
(`RealsAttain.llpo_of_attain`). -/
theorem max_exists (F : UCFun) : ∃ S : RExpr, (∀ x hx, rle (F.onR x hx) S) ∧
    (∀ k, ∃ p, inUnit p ∧ ∃ N, ∀ j, N ≤ j → qle (S.seq j) (qadd (F.f p) (qeps k))) :=
  ⟨F.sup, F.sup_upper, F.sup_approached⟩

/-- Non-vacuity: `x − 1/2` has a supremum in the sense of `max_exists`. -/
theorem halfShift_max : ∃ S : RExpr, (∀ x hx, rle (halfShift.onR x hx) S) ∧
    (∀ k, ∃ p, inUnit p ∧ ∃ N, ∀ j, N ≤ j → qle (S.seq j) (qadd (halfShift.f p) (qeps k))) := max_exists halfShift

end VR.Numbers

#print axioms VR.Numbers.qmx_cases
#print axioms VR.Numbers.UCFun.sup
#print axioms VR.Numbers.UCFun.sup_upper
#print axioms VR.Numbers.UCFun.sup_approached
#print axioms VR.Numbers.max_exists
#print axioms VR.Numbers.halfShift_max
