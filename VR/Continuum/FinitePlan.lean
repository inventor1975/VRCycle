-- VR/Continuum/FinitePlan.lean
-- The continuum hypothesis for the parts written by a maze with a FINITE PLAN: finitely many rooms, arrows carrying digits, a start,
-- and gates that an endless way has to pass again and again (the omega-regular parts; with every room a gate, simply all the ways).
--   * a finite test on the plan (`big`): "yes" gives room for all the branches by an act (`big_roomy`);
--   * "no" gives a list read off the plan that misses nobody (`misses_nobody`), and room is impossible (`small_not_roomy`);
--   * the PLACE of a member in the list costs LPO, exactly: `plan_price : PlanCH ↔ LPO`.  Two rooms are enough (`two`): zeros, at some
--     moment perhaps a one, then zeros.  So where LPO is refuted that part is neither listed nor roomy (`two_in_between`).
-- NOT CLAIMED: novelty of the dichotomy (known for omega-regular languages).
-- Prediction frozen first: notes_limits/PREDICTION_FINITE_SCHEMES_20261222.md.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Continuum.WrittenPrice

namespace VRCycle.Continuum.ByRule.Plan

open VRCycle.Continuum (Branch walk encodeNode decodeNode decodeNode_encodeNode)
open VRCycle.Continuum.ByRule.Written (sameNat sameNat_refl sameNat_eq)

set_option genInjectivity false

/-! ## A general fact: room escapes every list -/

/-- A choice of the first digits: a branch and how many of its digits are fixed. -/
structure Fixed where
  a : Branch
  L : Nat

def pickDiff (x y : Bool) (a b : Branch) : Branch := match x, y with
  | true, true => b
  | false, false => b
  | true, false => a
  | false, true => a

section
variable (g : Branch → Branch) (reads : Branch → Nat → Nat) (sees : Branch → Branch → Nat → Nat) (e : Nat → Branch)

def spot (s : Fixed) : Nat := sees s.a (turn s.L s.a) s.L

def fixNext (n : Nat) (s : Fixed) : Fixed :=
  let a' := pickDiff (g s.a (spot sees s)) (e n (spot sees s)) s.a (turn s.L s.a)
  ⟨a', s.L + 1 + reads a' (spot sees s)⟩

def fixes : Nat → Fixed
  | 0 => ⟨fun _ => false, 0⟩
  | n + 1 => fixNext g reads sees e n (fixes n)

variable {g reads sees e}

theorem pickDiff_below (x y : Bool) (a : Branch) (L k : Nat) (h : k < L) : pickDiff x y a (turn L a) k = a k := by
  cases x <;> cases y
  · exact turn_below L a k h
  · rfl
  · rfl
  · exact turn_below L a k h

theorem fixes_le (n : Nat) : (fixes g reads sees e n).L < (fixes g reads sees e (n + 1)).L :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)

theorem fixes_big : ∀ n, n ≤ (fixes g reads sees e n).L
  | 0 => Nat.zero_le _
  | n + 1 => Nat.lt_of_le_of_lt (fixes_big n) (fixes_le n)

theorem fixes_stay (n k : Nat) (h : k < (fixes g reads sees e n).L) : ∀ j,
    k < (fixes g reads sees e (n + j)).L ∧ (fixes g reads sees e (n + j)).a k = (fixes g reads sees e n).a k
  | 0 => ⟨h, rfl⟩
  | j + 1 =>
      have ih := fixes_stay n k h j
      ⟨Nat.lt_trans ih.1 (fixes_le (n + j)), (pickDiff_below _ _ _ _ k ih.1).trans ih.2⟩

/-- **Room for all the branches escapes every list.** -/
theorem roomy_escapes {S : Branch → Prop} (e : Nat → Branch) : Roomy S → ∃ a, S a ∧ ∀ n, ¬ Same (e n) a :=
  fun ⟨g, reads, sees, p⟩ => by
    let s := fixes g reads sees e
    let c : Branch := fun k => (s (k + 1)).a k
    have agree : ∀ n k, k < (s n).L → (s n).a k = c k := fun n k h => by
      cases Nat.le_total n (k + 1) with
      | inl l => obtain ⟨j, hj⟩ := Nat.le.dest l
                 show (s n).a k = (s (k + 1)).a k
                 rw [← hj]; exact (fixes_stay n k h j).2.symm
      | inr l => obtain ⟨j, hj⟩ := Nat.le.dest l
                 show (s n).a k = (s (k + 1)).a k
                 rw [← hj]; exact (fixes_stay (k + 1) k (fixes_big (k + 1)) j).2
    refine ⟨g c, p.lands c, fun n same => ?_⟩
    have h1 : g (s (n + 1)).a (spot sees (s n)) = g c (spot sees (s n)) :=
      p.finite _ _ _ fun k hk => agree (n + 1) k (Nat.lt_of_lt_of_le hk (Nat.le_add_left _ _))
    have h2 : g (s (n + 1)).a (spot sees (s n)) = e n (spot sees (s n)) := h1.trans (same _).symm
    have ap := p.apart (s n).a (turn (s n).L (s n).a) (s n).L (turn_at _ _)
    have h3 : g (pickDiff (g (s n).a (spot sees (s n))) (e n (spot sees (s n))) (s n).a (turn (s n).L (s n).a)) (spot sees (s n))
        = e n (spot sees (s n)) := h2
    cases hx : g (s n).a (spot sees (s n)) with
    | true =>
      cases hy : e n (spot sees (s n)) with
      | true => rw [hx, hy] at h3; exact ap (hx.trans h3.symm)
      | false => rw [hx, hy] at h3; exact Bool.noConfusion (hx.symm.trans h3)
    | false =>
      cases hy : e n (spot sees (s n)) with
      | true => rw [hx, hy] at h3; exact Bool.noConfusion (hx.symm.trans h3)
      | false => rw [hx, hy] at h3; exact ap (hx.trans h3.symm)

end

/-! ## Finite search -/

section
variable {X : Type}

def anyL (p : X → Bool) : List X → Bool
  | [] => false
  | x :: l => p x || anyL p l

theorem any_of {p : X → Bool} {x : X} (h : p x = true) : ∀ {l : List X}, x ∈ l → anyL p l = true
  | _, .head _ => or_left h
  | _, .tail _ m => or_right (any_of h m)

theorem any_on {p : X → Bool} : ∀ {l : List X}, anyL p l = true → ∃ x, p x = true
  | [], h => Bool.noConfusion h
  | x :: _, h => (or_split h).elim (fun e => ⟨x, e⟩) any_on

theorem any_off {p : X → Bool} {l : List X} (h : anyL p l = false) {x : X} (m : x ∈ l) : p x = false := by
  cases e : p x with
  | false => rfl
  | true => exact (tf (any_of e m) h).elim

/-- Is there a way of at least one edge from `x` to `y`, all of whose inner stops are in the list? -/
def reach (e : X → X → Bool) : List X → X → X → Bool
  | [], x, y => e x y
  | z :: l, x, y => reach e l x y || (reach e l x z && reach e l z y)

theorem reach_edge {e : X → X → Bool} {x y : X} (h : e x y = true) : ∀ l, reach e l x y = true
  | [] => h
  | _ :: l => or_left (reach_edge h l)

theorem reach_trans {e : X → X → Bool} {z : X} : ∀ {l : List X}, z ∈ l → ∀ {x y}, reach e l x z = true → reach e l z y = true →
    reach e l x y = true
  | _, .head l, _, _, h, h' =>
      or_right (and_both ((or_split h).elim (fun a => a) fun a => (and_split a).1) ((or_split h').elim (fun a => a) fun a => (and_split a).2))
  | _, .tail _ m, _, _, h, h' =>
      match or_split h, or_split h' with
      | .inl a, .inl b => or_left (reach_trans m a b)
      | .inl a, .inr b => or_right (and_both (reach_trans m a (and_split b).1) (and_split b).2)
      | .inr a, .inl b => or_right (and_both (and_split a).1 (reach_trans m (and_split a).2 b))
      | .inr a, .inr b => or_right (and_both (and_split a).1 (and_split b).2)

theorem reach_means {e : X → X → Bool} (T : X → X → Prop) (edge : ∀ x y, e x y = true → T x y)
    (trans : ∀ x y z, T x y → T y z → T x z) : ∀ (l : List X) {x y}, reach e l x y = true → T x y
  | [], _, _, h => edge _ _ h
  | _ :: l, _, _, h => (or_split h).elim (reach_means T edge trans l) fun a =>
      trans _ _ _ (reach_means T edge trans l (and_split a).1) (reach_means T edge trans l (and_split a).2)

def row' (x : X) : List X → List (X × X) → List (X × X)
  | [], r => r
  | y :: l, r => (x, y) :: row' x l r

def square : List X → List X → List (X × X)
  | [], _ => []
  | x :: l, l' => row' x l' (square l l')

theorem mem_row {x y : X} {r : List (X × X)} : ∀ {l : List X}, y ∈ l → (x, y) ∈ row' x l r
  | _, .head _ => .head _
  | _, .tail _ m => .tail _ (mem_row m)

theorem mem_rest {x : X} {z : X × X} {r : List (X × X)} (h : z ∈ r) : ∀ l : List X, z ∈ row' x l r
  | [] => h
  | _ :: l => .tail _ (mem_rest h l)

theorem mem_square {x y : X} {l' : List X} (h' : y ∈ l') : ∀ {l : List X}, x ∈ l → (x, y) ∈ square l l'
  | _, .head _ => mem_row h'
  | _, .tail _ m => mem_rest (mem_square h' m) l'

/-- How many in the list. -/
def size (p : X → Bool) : List X → Nat
  | [] => 0
  | x :: l => match p x with
    | true => size p l + 1
    | false => size p l

theorem size_le {p q : X → Bool} (h : ∀ x, p x = true → q x = true) : ∀ l, size p l ≤ size q l
  | [] => Nat.le_refl 0
  | x :: l => by
      unfold size
      cases hp : p x with
      | true => rw [h x hp]; exact Nat.succ_le_succ (size_le h l)
      | false => cases q x with
        | true => exact Nat.le_succ_of_le (size_le h l)
        | false => exact size_le h l

theorem size_lt {p q : X → Bool} (h : ∀ x, p x = true → q x = true) {z : X} (hp : p z = false) (hq : q z = true) :
    ∀ {l : List X}, z ∈ l → size p l < size q l
  | _, .head l => by unfold size; rw [hp, hq]; exact Nat.lt_succ_of_le (size_le h l)
  | _, .tail x (as := l) m => by
      unfold size
      cases hx : p x with
      | true => rw [h x hx]; exact Nat.succ_lt_succ (size_lt h hp hq m)
      | false => cases q x with
        | true => exact Nat.lt_succ_of_lt (size_lt h hp hq m)
        | false => exact size_lt h hp hq m

end

/-! ## Plans -/

structure Plan (R : Type) where
  all : List R
  full : ∀ x, x ∈ all
  start : R
  arrow : R → Bool → R → Bool
  gate : R → Bool

section
variable {R : Type} (P : Plan R)

/-- `f` is an endless way from `q` that writes `a` and passes gates again and again. -/
structure Runs (q : R) (f : Nat → R) (a : Branch) : Prop where
  origin : f 0 = q
  step : ∀ n, P.arrow (f n) (a n) (f (n + 1)) = true
  gates : ∀ n, ∃ m, P.gate (f (m + n)) = true

/-- The part written by the plan. -/
def Part (a : Branch) : Prop := ∃ f, Runs P P.start f a

def edge (x y : R) : Bool := P.arrow x false y || P.arrow x true y
/-- A way of at least one arrow. -/
def back (x y : R) : Bool := reach (edge P) P.all x y
def twin (x y : R × R) : Bool := (P.arrow x.1 false y.1 && P.arrow x.2 false y.2) || (P.arrow x.1 true y.1 && P.arrow x.2 true y.2)
/-- Two ways that write the same digits. -/
def twins (x y : R × R) : Bool := reach (twin P) (square P.all P.all) x y
/-- From `p` by a zero, from `p'` by a one, and both come back to `q`. -/
def half (q p p' : R) : Bool :=
  anyL (fun r => anyL (fun r' => (P.arrow p false r && P.arrow p' true r') && (back P r q && back P r' q)) P.all) P.all
def forkAt (q p p' : R) : Bool := half P q p p' || half P q p' p
/-- Two loops at `q` that write different digits after the same beginning. -/
def fork (q : R) : Bool := forkAt P q q q || anyL (fun z => twins P (q, q) z && forkAt P q z.1 z.2) (square P.all P.all)
/-- A loop at `q` passes a gate. -/
def gated (q : R) : Bool := anyL (fun g => P.gate g && (back P q g && back P g q)) P.all
def good (q : R) : Bool := fork P q && gated P q
/-- **The finite test on the plan.** -/
def big : Bool := good P P.start || anyL (fun q => back P P.start q && good P q) P.all

variable {P}

theorem edge_of : ∀ {b : Bool} {x y : R}, P.arrow x b y = true → edge P x y = true
  | false, _, _, h => or_left h
  | true, _, _, h => or_right h

theorem edge_on {x y : R} (h : edge P x y = true) : ∃ b, P.arrow x b y = true :=
  (or_split h).elim (fun e => ⟨_, e⟩) fun e => ⟨_, e⟩

theorem back_edge {b : Bool} {x y : R} (h : P.arrow x b y = true) : back P x y = true := reach_edge (edge_of h) _
theorem back_trans {x y z : R} (h : back P x y = true) (h' : back P y z = true) : back P x z = true := reach_trans (P.full y) h h'

theorem twin_of : ∀ {b : Bool} {x x' y y' : R}, P.arrow x b y = true → P.arrow x' b y' = true → twin P (x, x') (y, y') = true
  | false, _, _, _, _, h, h' => or_left (and_both h h')
  | true, _, _, _, _, h, h' => or_right (and_both h h')

/-! ### "Yes": room for all the branches -/

/-- A finite way, with its digits. -/
def Trail (P : Plan R) : R → List (Bool × R) → R → Prop
  | x, [], y => x = y
  | x, d :: t, y => P.arrow x d.1 d.2 = true ∧ Trail P d.2 t y

def word : List (Bool × R) → List Bool
  | [] => []
  | d :: t => d.1 :: word t

theorem word_app : ∀ t t' : List (Bool × R), word (t ++ t') = word t ++ word t'
  | [], _ => rfl
  | d :: t, t' => congrArg (d.1 :: ·) (word_app t t')

theorem trail_app : ∀ {t t' : List (Bool × R)} {x y z : R}, Trail P x t y → Trail P y t' z → Trail P x (t ++ t') z
  | [], _, _, _, _, h, h' => by have e : _ = _ := h; subst e; exact h'
  | _ :: _, _, _, _, _, h, h' => ⟨h.1, trail_app h.2 h'⟩

theorem back_trail {x y : R} (h : back P x y = true) : ∃ d t, Trail P x (d :: t) y :=
  reach_means (fun x y => ∃ d t, Trail P x (d :: t) y)
    (fun _ y h => match edge_on h with | ⟨b, hb⟩ => ⟨(b, y), [], hb, rfl⟩)
    (fun _ _ _ ⟨d, t, h⟩ ⟨d', t', h'⟩ => ⟨d, t ++ d' :: t', trail_app (t := d :: t) h h'⟩) _ h

theorem twins_trail {x y : R × R} (h : twins P x y = true) :
    ∃ t t', Trail P x.1 t y.1 ∧ Trail P x.2 t' y.2 ∧ word t = word t' :=
  reach_means (fun x y : R × R => ∃ t t', Trail P x.1 t y.1 ∧ Trail P x.2 t' y.2 ∧ word t = word t')
    (fun _ y h => (or_split h).elim
      (fun e => ⟨[(false, y.1)], [(false, y.2)], ⟨(and_split e).1, rfl⟩, ⟨(and_split e).2, rfl⟩, rfl⟩)
      (fun e => ⟨[(true, y.1)], [(true, y.2)], ⟨(and_split e).1, rfl⟩, ⟨(and_split e).2, rfl⟩, rfl⟩))
    (fun _ _ _ ⟨t, t', a, b, e⟩ ⟨s, s', a', b', e'⟩ => ⟨t ++ s, t' ++ s', trail_app a a', trail_app b b', by
      rw [word_app, word_app, e, e']⟩) _ h

theorem half_on {q p p' : R} (h : half P q p p' = true) :
    ∃ r r', P.arrow p false r = true ∧ P.arrow p' true r' = true ∧ back P r q = true ∧ back P r' q = true :=
  match any_on h with
  | ⟨r, h⟩ => match any_on h with
    | ⟨r', h⟩ => ⟨r, r', (and_split (and_split h).1).1, (and_split (and_split h).1).2, (and_split (and_split h).2).1, (and_split (and_split h).2).2⟩

theorem half_of {q p p' r r' : R} (h : P.arrow p false r = true) (h' : P.arrow p' true r' = true) (b : back P r q = true)
    (b' : back P r' q = true) : half P q p p' = true :=
  any_of (x := r) (any_of (x := r') (and_both (and_both h h') (and_both b b')) (P.full r')) (P.full r)

/-- What a fork at `q` gives: for each digit a loop, the loops with one beginning `w` before that digit. -/
structure Loops (P : Plan R) (q : R) (w : List Bool) (X Y : Bool → List (Bool × R)) (at' to : Bool → R) : Prop where
  pre : ∀ b, Trail P q (X b) (at' b)
  same : ∀ b, word (X b) = w
  turnOff : ∀ b, P.arrow (at' b) b (to b) = true
  post : ∀ b, Trail P (to b) (Y b) q
  gate : ∀ b, anyL (fun d : Bool × R => P.gate d.2) (Y b) = true

theorem ends_gate : ∀ (t : List (Bool × R)) (d : Bool × R) {x y : R}, Trail P x (d :: t) y → P.gate y = true →
    anyL (fun d : Bool × R => P.gate d.2) (d :: t) = true
  | [], d, _, y, h, g => or_left (by have e : d.2 = y := h.2; show P.gate d.2 = true; rw [e]; exact g)
  | d' :: t, _, _, _, h, g => or_right (ends_gate t d' h.2 g)

theorem any_app_left {X : Type} {p : X → Bool} {l' : List X} : ∀ {l : List X}, anyL p l = true → anyL p (l ++ l') = true
  | [], h => Bool.noConfusion h
  | _ :: _, h => (or_split h).elim or_left fun e => or_right (any_app_left e)

theorem any_app_right {X : Type} {p : X → Bool} {l' : List X} (h : anyL p l' = true) : ∀ l : List X, anyL p (l ++ l') = true
  | [] => h
  | _ :: l => or_right (any_app_right h l)

theorem loops_of {q p p' : R} {t t' : List (Bool × R)} (h : Trail P q t p) (h' : Trail P q t' p') (e : word t = word t')
    (f : half P q p p' = true) (g : gated P q = true) : ∃ w X Y at' to, Loops P q w X Y at' to := by
  obtain ⟨r, r', a, a', b, b'⟩ := half_on f
  obtain ⟨z, hz⟩ := any_on g
  obtain ⟨d, s, hs⟩ := back_trail b
  obtain ⟨d', s', hs'⟩ := back_trail b'
  obtain ⟨c, u, hu⟩ := back_trail (and_split (and_split hz).2).1
  obtain ⟨c', u', hu'⟩ := back_trail (and_split (and_split hz).2).2
  have hg := any_app_left (l' := c' :: u') (ends_gate u c hu (and_split hz).1)
  have round := trail_app hu hu'
  exact ⟨word t, fun b => cond b t' t, fun b => cond b ((d' :: s') ++ ((c :: u) ++ (c' :: u'))) ((d :: s) ++ ((c :: u) ++ (c' :: u'))),
    fun b => cond b p' p, fun b => cond b r' r,
    { pre := fun b => match b with | false => h | true => h'
      same := fun b => match b with | false => rfl | true => e.symm
      turnOff := fun b => match b with | false => a | true => a'
      post := fun b => match b with | false => trail_app hs round | true => trail_app hs' round
      gate := fun b => match b with
        | false => any_app_right hg (d :: s)
        | true => any_app_right hg (d' :: s') }⟩

theorem good_loops {q : R} (h : good P q = true) : ∃ w X Y at' to, Loops P q w X Y at' to := by
  have g := (and_split h).2
  have either : ∀ {p p' : R} {t t' : List (Bool × R)}, Trail P q t p → Trail P q t' p' → word t = word t' → forkAt P q p p' = true →
      ∃ w X Y at' to, Loops P q w X Y at' to := fun a b e f =>
    (or_split f).elim (fun f => loops_of a b e f g) fun f => loops_of b a e.symm f g
  cases or_split (and_split h).1 with
  | inl f => exact either (t := []) (t' := []) rfl rfl rfl f
  | inr f =>
    obtain ⟨z, hz⟩ := any_on f
    obtain ⟨t, t', a, b, e⟩ := twins_trail (and_split hz).1
    exact either a b e (and_split hz).2

section
variable (X Y : Bool → List (Bool × R)) (to : Bool → R)

/-- The endless way that turns at the fork as `c` says; the beginning before a turn already knows the turn. -/
def run : List (Bool × R) → Branch → Nat → Bool × R
  | [], c, 0 => (c 0, to (c 0))
  | [], c, n + 1 => run (Y (c 0) ++ X (c 1)) (fun k => c (k + 1)) n
  | d :: _, _, 0 => d
  | _ :: cur, c, n + 1 => run cur c n

def rooms (p : R) (D : Nat → Bool × R) : Nat → R
  | 0 => p
  | n + 1 => (D n).2

theorem rooms_next (p : R) (D : Nat → Bool × R) : ∀ n, rooms p D (n + 1) = rooms (D 0).2 (fun k => D (k + 1)) n
  | 0 => rfl
  | _ + 1 => rfl

/-- The forced digits: first `u`, then after each turn the way back and the beginning before the next turn. -/
def forced (u w : List Bool) : List Bool → List Bool
  | [] => u ++ w
  | b :: _ => word (Y b) ++ w

variable {X Y to} {q : R} {w : List Bool} {at' : Bool → R}

theorem run_walk (L : Loops P q w X Y at' to) (u : List Bool) : ∀ (n : Nat) (s : List Bool) (cur : List (Bool × R)) (c : Branch),
    walk (forced Y u w) s (word cur) c n = (run X Y to cur c n).1
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, _ => rfl
  | n + 1, s, _ :: cur, c => run_walk L u n s cur c
  | n + 1, s, [], c => by
      have ih := run_walk L u n (c 0 :: s) (Y (c 0) ++ X (c 1)) fun k => c (k + 1)
      rw [word_app, L.same] at ih; exact ih

theorem run_arrows (L : Loops P q w X Y at' to) : ∀ (n : Nat) (cur : List (Bool × R)) (p : R) (c : Branch), Trail P p cur (at' (c 0)) →
    P.arrow (rooms p (run X Y to cur c) n) (run X Y to cur c n).1 (run X Y to cur c n).2 = true
  | 0, [], p, c, h => by
      have e : p = at' (c 0) := h
      show P.arrow p (c 0) (to (c 0)) = true
      rw [e]; exact L.turnOff _
  | 0, _ :: _, _, _, h => h.1
  | n + 1, d :: cur, p, c, h => by rw [rooms_next]; exact run_arrows L n cur d.2 c h.2
  | n + 1, [], p, c, _ => by
      rw [rooms_next]
      exact run_arrows L n (Y (c 0) ++ X (c 1)) (to (c 0)) (fun k => c (k + 1)) (trail_app (L.post _) (L.pre _))

theorem run_gate_in : ∀ (cur : List (Bool × R)) (c : Branch), anyL (fun d : Bool × R => P.gate d.2) cur = true →
    ∃ m, P.gate (run X Y to cur c m).2 = true
  | [], _, h => Bool.noConfusion h
  | _ :: cur, c, h => (or_split h).elim (fun e => ⟨0, e⟩) fun e => match run_gate_in cur c e with
    | ⟨m, hm⟩ => ⟨m + 1, hm⟩

theorem run_gate (L : Loops P q w X Y at' to) : ∀ (cur : List (Bool × R)) (c : Branch), ∃ m, P.gate (run X Y to cur c m).2 = true
  | [], c => match run_gate_in (X := X) (Y := Y) (to := to) (Y (c 0) ++ X (c 1)) (fun k => c (k + 1)) (any_app_left (L.gate _)) with
    | ⟨m, hm⟩ => ⟨m + 1, hm⟩
  | _ :: cur, c => match run_gate L cur c with
    | ⟨m, hm⟩ => ⟨m + 1, hm⟩

theorem run_gates (L : Loops P q w X Y at' to) : ∀ (n : Nat) (cur : List (Bool × R)) (c : Branch),
    ∃ m, P.gate (run X Y to cur c (m + n)).2 = true
  | 0, cur, c => run_gate L cur c
  | n + 1, [], c => run_gates L n (Y (c 0) ++ X (c 1)) fun k => c (k + 1)
  | n + 1, _ :: cur, c => run_gates L n cur c

theorem loops_roomy (L : Loops P q w X Y at' to) {U : List (Bool × R)} (hU : Trail P P.start U q) : Roomy (Part P) :=
  (perfect_roomy (forced Y (word U) w)).mono fun a ⟨c, hc⟩ => by
    have digits : ∀ n, (run X Y to (U ++ X (c 0)) c n).1 = a n := fun n => by
      have h := run_walk L (word U) n [] (U ++ X (c 0)) c
      rw [word_app, L.same] at h; exact h.symm.trans (hc n)
    refine ⟨rooms P.start (run X Y to (U ++ X (c 0)) c), rfl, fun n => ?_, fun n => ?_⟩
    · rw [← digits n]; exact run_arrows L n _ _ c (trail_app hU (L.pre _))
    · obtain ⟨m, hm⟩ := run_gates L n (U ++ X (c 0)) c
      exact ⟨m + 1, by rw [Nat.succ_add]; exact hm⟩

end

/-- **"Yes" gives room for all the branches, by an act.** -/
theorem big_roomy (h : big P = true) : Roomy (Part P) := by
  cases or_split h with
  | inl g =>
    obtain ⟨_, _, _, _, _, L⟩ := good_loops g
    exact loops_roomy L (U := []) rfl
  | inr g =>
    obtain ⟨q, hq⟩ := any_on g
    obtain ⟨_, _, _, _, _, L⟩ := good_loops (and_split hq).2
    obtain ⟨_, _, hU⟩ := back_trail (and_split hq).1
    exact loops_roomy L hU

/-! ### "No": a list that misses nobody -/

/-- Can one write a one at digit `n`, starting from `p`, and come back to `q`? -/
def one (P : Plan R) (q : R) : Nat → R → Bool
  | 0, p => anyL (fun r => P.arrow p true r && back P r q) P.all
  | n + 1, p => anyL (fun r => edge P p r && one P q n r) P.all

/-- The branch named by the room `q`. -/
def named (P : Plan R) (q : R) : Branch := fun n => one P q n q

theorem one_back {q : R} : ∀ (n : Nat) {p : R}, one P q n p = true → back P p q = true
  | 0, _, h => match any_on h with
    | ⟨_, h⟩ => back_trans (back_edge (and_split h).1) (and_split h).2
  | n + 1, _, h => match any_on h with
    | ⟨_, h⟩ => match edge_on (and_split h).1 with
      | ⟨_, a⟩ => back_trans (back_edge a) (one_back n (and_split h).2)

/-- Two rooms reached from `q` by the same digits. -/
def Linked (P : Plan R) (q p p' : R) : Prop := (p = q ∧ p' = q) ∨ twins P (q, q) (p, p') = true

theorem link_step {q p p' r r' : R} {b : Bool} (h : Linked P q p p') (a : P.arrow p b r = true) (a' : P.arrow p' b r' = true) :
    Linked P q r r' := .inr (match h with
  | .inl ⟨e, e'⟩ => reach_edge (twin_of (by rw [← e]; exact a) (by rw [← e']; exact a')) _
  | .inr t => reach_trans (mem_square (P.full p') (P.full p)) t (reach_edge (twin_of a a') _))

theorem no_fork {q p p' : R} (h : fork P q = false) (l : Linked P q p p') : forkAt P q p p' = false := by
  cases e : forkAt P q p p' with
  | false => rfl
  | true =>
    refine (tf ?_ h).elim
    cases l with
    | inl k => exact or_left (by rw [k.1, k.2] at e; exact e)
    | inr t => exact or_right (any_of (x := (p, p')) (and_both t e) (mem_square (P.full p') (P.full p)))

theorem same_digit {q p p' r r' : R} (h : fork P q = false) (l : Linked P q p p') (hr : back P r q = true) (hr' : back P r' q = true) :
    ∀ {b b' : Bool}, P.arrow p b r = true → P.arrow p' b' r' = true → b = b'
  | false, false, _, _ => rfl
  | true, true, _, _ => rfl
  | false, true, a, a' => (tf (or_left (half_of a a' hr hr')) (no_fork h l)).elim
  | true, false, a, a' => (tf (or_right (half_of a' a hr' hr)) (no_fork h l)).elim

theorem one_right {q : R} (h : fork P q = false) : ∀ (n : Nat) (f : Nat → R) (a : Branch) (p' : R), Linked P q (f 0) p' →
    (∀ k, P.arrow (f k) (a k) (f (k + 1)) = true) → (∀ k, back P (f k) q = true) → one P q n p' = true → a n = true
  | 0, f, a, p', l, st, bk, o => match any_on o with
    | ⟨_, o⟩ => same_digit h l (bk 1) (and_split o).2 (st 0) (and_split o).1
  | n + 1, f, a, p', l, st, bk, o => match any_on o with
    | ⟨r, o⟩ => match edge_on (and_split o).1 with
      | ⟨b, hb⟩ => by
          have e : a 0 = b := same_digit h l (bk 1) (one_back n (and_split o).2) (st 0) hb
          have st0 := st 0
          rw [e] at st0
          exact one_right h n (fun k => f (k + 1)) (fun k => a (k + 1)) r (link_step l st0 hb) (fun k => st (k + 1))
            (fun k => bk (k + 1)) (and_split o).2

theorem one_there {q : R} : ∀ (n : Nat) (f : Nat → R) (a : Branch), (∀ k, P.arrow (f k) (a k) (f (k + 1)) = true) →
    (∀ k, back P (f k) q = true) → a n = true → one P q n (f 0) = true
  | 0, f, a, st, bk, e => any_of (x := f 1) (and_both (by have s := st 0; rw [e] at s; exact s) (bk 1)) (P.full _)
  | n + 1, f, a, st, bk, e => any_of (x := f 1) (and_both (edge_of (st 0))
      (one_there n (fun k => f (k + 1)) (fun k => a (k + 1)) (fun k => st (k + 1)) (fun k => bk (k + 1)) e)) (P.full _)

/-- **A way that can always come back to a room without a fork writes the branch named by the room.** -/
theorem named_same {q : R} {f : Nat → R} {a : Branch} (h : fork P q = false) (r : Runs P q f a) (bk : ∀ k, back P (f k) q = true) :
    Same (named P q) a := fun n => by
  cases e : a n with
  | true =>
    have o := one_there n f a r.step bk e
    rw [r.origin] at o; exact o
  | false =>
    cases o : named P q n with
    | false => rfl
    | true => exact (tf (one_right h n f a q (.inl ⟨r.origin, rfl⟩) r.step bk o) e).elim

theorem runs_later {q : R} {f : Nat → R} {a : Branch} (r : Runs P q f a) (n : Nat) :
    Runs P (f n) (fun k => f (k + n)) fun k => a (k + n) where
  origin := congrArg f (Nat.zero_add n)
  step k := by
    show P.arrow (f (k + n)) (a (k + n)) (f (k + 1 + n)) = true
    rw [Nat.succ_add]; exact r.step (k + n)
  gates k := match r.gates (k + n) with
    | ⟨m, hm⟩ => ⟨m, by show P.gate (f (m + k + n)) = true; rw [Nat.add_assoc]; exact hm⟩

theorem runs_reach {q : R} {f : Nat → R} {a : Branch} (r : Runs P q f a) : ∀ n, back P q (f (n + 1)) = true
  | 0 => by have s := r.step 0; rw [r.origin] at s; exact back_edge s
  | n + 1 => back_trans (runs_reach r n) (back_edge (r.step (n + 1)))

def join : List Bool → Branch → Branch
  | [], x, n => x n
  | d :: _, _, 0 => d
  | _ :: u, x, n + 1 => join u x n

theorem join_pre (x : Branch) : ∀ (m : Nat) (a : Branch), Same x (fun k => a (k + m)) → Same (join (pre a m) x) a
  | 0, _, h => h
  | m + 1, a, h => fun
    | 0 => rfl
    | n + 1 => join_pre x m (fun k => a (k + 1)) h n

theorem join_app (x : Branch) : ∀ (u v : List Bool) (n : Nat), join (u ++ v) x n = join u (join v x) n
  | [], _, _ => rfl
  | _ :: _, _, 0 => rfl
  | _ :: u, v, n + 1 => join_app x u v n

/-- `a` is on the list: some digits, then a named branch. -/
def OnList (P : Plan R) (a : Branch) : Prop := ∃ u r, Same (join u (named P r)) a

theorem onList_later {a : Branch} (n : Nat) : OnList P (fun k => a (k + n)) → OnList P a :=
  fun ⟨u, r, h⟩ => ⟨pre a n ++ u, r, fun k => (join_app _ _ _ k).trans (join_pre _ n a h k)⟩

/-- No good room from `q` on. -/
def Clean (P : Plan R) (q : R) : Prop := good P q = false ∧ ∀ r, back P q r = true → good P r = false

theorem clean_step {q r : R} (h : Clean P q) (b : back P q r = true) : Clean P r := ⟨h.2 r b, fun s hs => h.2 s (back_trans b hs)⟩

/-- The search for the place in the list; `ask` answers finitely many lamp questions on the way to the goal `C`. -/
theorem search {C : Prop} (ask : ∀ b : Nat → Bool, ((∃ n, b n = true) ∨ (∀ n, b n = false) → C) → C) :
    ∀ (N : Nat) (q : R) (f : Nat → R) (a : Branch), size (back P q) P.all < N → Runs P q f a → Clean P q → (OnList P a → C) → C
  | 0, _, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, q, f, a, h, r, cl, k => by
      have loop : ∀ (q : R) (f : Nat → R) (a : Branch), back P q q = true → size (back P q) P.all < N + 1 → Runs P q f a →
          Clean P q → (OnList P a → C) → C := fun q f a hq h r cl k => ask (fun n => !back P (f n) q) fun d => by
        cases d with
        | inr stays =>
          have bk : ∀ n, back P (f n) q = true := fun n => by
            have s : (!back P (f n) q) = false := stays n
            cases e : back P (f n) q with
            | true => rfl
            | false => rw [e] at s; exact Bool.noConfusion s
          refine k ⟨[], q, named_same ?_ r bk⟩
          obtain ⟨m, hm⟩ := r.gates 1
          have g : gated P q = true := any_of (x := f (m + 1)) (and_both hm (and_both (runs_reach r m) (bk _))) (P.full _)
          cases e : fork P q with
          | false => rfl
          | true => exact (tf (and_both e g) cl.1).elim
        | inl leaves =>
          obtain ⟨n, hn⟩ := leaves
          have off := not_true hn
          cases n with
          | zero => rw [r.origin] at off; exact (tf hq off).elim
          | succ n =>
            have there := runs_reach r n
            exact search ask N _ _ _ (Nat.lt_of_lt_of_le (size_lt (p := back P (f (n + 1))) (q := back P q) (fun x hx => back_trans there hx) off hq (P.full q)) (Nat.le_of_lt_succ h))
              (runs_later r (n + 1)) (clean_step cl there) fun o => k (onList_later (n + 1) o)
      cases hq : back P q q with
      | true => exact loop q f a hq h r cl k
      | false =>
        have there := runs_reach r 0
        have sub : ∀ x, back P (f 1) x = true → back P q x = true := fun x hx => back_trans there hx
        cases h1 : back P (f 1) (f 1) with
        | true => exact loop _ _ _ h1 (Nat.lt_of_le_of_lt (size_le sub _) h) (runs_later r 1) (clean_step cl there) fun o => k (onList_later 1 o)
        | false =>
          exact search ask N _ _ _ (Nat.lt_of_lt_of_le (size_lt (p := back P (f 1)) (q := back P q) sub h1 there (P.full _)) (Nat.le_of_lt_succ h))
            (runs_later r 1) (clean_step cl there) fun o => k (onList_later 1 o)

def nth (d : R) : List R → Nat → R
  | [], _ => d
  | x :: _, 0 => x
  | _ :: l, n + 1 => nth d l n

theorem nth_has (d : R) {x : R} : ∀ {l : List R}, x ∈ l → ∃ n, nth d l n = x
  | _, .head _ => ⟨0, rfl⟩
  | _, .tail _ m => match nth_has d m with
    | ⟨n, h⟩ => ⟨n + 1, h⟩

/-- **The list read off the plan.** -/
def list (P : Plan R) (m : Nat) : Branch := join (decodeNode (pair m).1) (named P (nth P.start P.all (pair m).2))

theorem list_has {a : Branch} : OnList P a → ∃ m, Same (list P m) a := fun ⟨u, r, h⟩ =>
  match nth_has P.start (P.full r) with
  | ⟨i, hi⟩ => ⟨num (encodeNode u) i, fun k => by unfold list; rw [pair_num, decodeNode_encodeNode, hi]; exact h k⟩

theorem small_clean (h : big P = false) : Clean P P.start := by
  have h1 : good P P.start = false := by
    cases e : good P P.start with
    | false => rfl
    | true => exact (tf (or_left e) h).elim
  refine ⟨h1, fun r hr => ?_⟩
  cases e : good P r with
  | false => rfl
  | true => exact (tf (or_right (any_of (x := r) (and_both hr e) (P.full r))) h).elim

/-- **"No": the list misses nobody.**  Of no member can it be shown that it is absent. -/
theorem misses_nobody (h : big P = false) (a : Branch) : Part P a → ¬ ∀ m, ¬ Same (list P m) a := fun ⟨f, r⟩ no =>
  search (C := False) (fun b k => k (.inr fun n => by
      cases e : b n with
      | false => rfl
      | true => exact (k (.inl ⟨n, e⟩)).elim))
    _ _ f a (Nat.lt_succ_self _) r (small_clean h) fun o => match list_has o with
      | ⟨m, hm⟩ => no m hm

/-- And room for all the branches is impossible. -/
theorem small_not_roomy (h : big P = false) : ¬ Roomy (Part P) := fun r => match roomy_escapes (list P) r with
  | ⟨a, ha, no⟩ => misses_nobody h a ha no

/-- The finite test tells exactly whether there is room. -/
theorem big_iff_roomy : big P = true ↔ Roomy (Part P) := ⟨big_roomy, fun r => by
  cases e : big P with
  | true => rfl
  | false => exact (small_not_roomy e r).elim⟩

/-- With LPO each member has its place in the list. -/
theorem small_listed (lpo : LPO) (h : big P = false) : ListedBy (Part P) (list P) := fun a ⟨f, r⟩ =>
  search (fun b k => k (lpo b)) _ _ f a (Nat.lt_succ_self _) r (small_clean h) list_has

end

/-- The strict dichotomy for all finite plans. -/
def PlanCH : Prop := ∀ (R : Type) (P : Plan R), Listed (Part P) ∨ Roomy (Part P)

theorem plan_from_lpo (lpo : LPO) : PlanCH := fun _ P => by
  cases e : big P with
  | true => exact .inr (big_roomy e)
  | false => exact .inl ⟨_, small_listed lpo e⟩

/-! ## Two rooms already cost LPO -/

/-- Zeros, at some moment perhaps a one, then zeros. -/
def two : Plan Bool where
  all := [false, true]
  full := fun
    | false => .head _
    | true => .tail _ (.head _)
  start := false
  arrow := fun
    | false, false, y => !y
    | false, true, y => y
    | true, false, y => y
    | true, true, _ => false
  gate := fun _ => true

theorem two_small : big two = false := rfl

def anyBelow (b : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => b n || anyBelow b n

theorem below_on (b : Nat → Bool) : ∀ {n : Nat}, anyBelow b n = true → ∃ k, k < n ∧ b k = true
  | 0, h => Bool.noConfusion h
  | n + 1, h => (or_split h).elim (fun e => ⟨n, Nat.lt_succ_self n, e⟩) fun e => match below_on b e with
    | ⟨k, l, hk⟩ => ⟨k, Nat.lt_succ_of_lt l, hk⟩

theorem below_of (b : Nat → Bool) {k : Nat} (h : b k = true) : ∀ {n : Nat}, k < n → anyBelow b n = true
  | 0, l => absurd l (Nat.not_lt_zero _)
  | _ + 1, l => match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with
    | .inl l' => or_right (below_of b h l')
    | .inr e => or_left (e ▸ h)

/-- The first one of `x` stands at `p`. -/
def first (x : Nat → Bool) (p : Nat) : Bool := x p && !anyBelow x p

theorem first_same {x y : Nat → Bool} (h : ∀ n, x n = y n) (p : Nat) : first x p = first y p := by
  have b : ∀ n, anyBelow x n = anyBelow y n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => show (x n || anyBelow x n) = (y n || anyBelow y n); rw [h, ih]
  unfold first; rw [h, b]

theorem first_not_after {x : Nat → Bool} {p p' : Nat} (h : first x p = true) (l : p < p') : first x p' = false := by
  cases e : first x p' with
  | false => rfl
  | true => exact (tf (below_of x (and_split h).1 l) (not_true (and_split e).2)).elim

theorem first_unique {x : Nat → Bool} {p p' : Nat} (h : first x p = true) (h' : first x p' = true) : p = p' :=
  match Nat.lt_or_ge p p' with
  | .inl l => (tf h' (first_not_after h l)).elim
  | .inr g => match Nat.lt_or_eq_of_le g with
    | .inl l => (tf h (first_not_after h' l)).elim
    | .inr e => e.symm

theorem first_exists (x : Nat → Bool) : ∀ {n : Nat}, anyBelow x n = true → ∃ p, first x p = true
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
      cases e : anyBelow x n with
      | true => exact first_exists x e
      | false => exact ⟨n, and_both ((or_split h).elim (fun a => a) fun a => (tf a e).elim) (not_false' e)⟩

section
variable (e : Nat → Branch)

/-- A place from `p` on that is the first one of none of `e 0, …, e (J - 1)`. -/
def avoid : Nat → Nat → Nat
  | 0, p => p
  | J + 1, p => match first (e J) (avoid J p) with
    | true => avoid J (avoid J p + 1)
    | false => avoid J p

theorem avoid_ge : ∀ J p, p ≤ avoid e J p
  | 0, _ => Nat.le_refl _
  | J + 1, p => by
      unfold avoid
      cases first (e J) (avoid e J p) with
      | true => exact Nat.le_trans (avoid_ge J p) (Nat.le_trans (Nat.le_succ _) (avoid_ge J _))
      | false => exact avoid_ge J p

theorem avoid_ok : ∀ J p j, j < J → first (e j) (avoid e J p) = false
  | 0, _, _, l => absurd l (Nat.not_lt_zero _)
  | J + 1, p, j, l => by
      unfold avoid
      cases h : first (e J) (avoid e J p) with
      | true => cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with
        | inl l' => exact avoid_ok J _ j l'
        | inr q => rw [q]; exact first_not_after h (avoid_ge e J _)
      | false => cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with
        | inl l' => exact avoid_ok J _ j l'
        | inr q => rw [q]; exact h

variable (b : Nat → Bool)

/-- If the first lamp of `b` is `k`, a single one at a place that `e 0, …, e k` avoid; otherwise zeros. -/
def dodge : Branch := fun m => anyBelow (fun k => first b k && sameNat (avoid e (k + 1) k) m) (m + 1)

theorem dodge_on {m : Nat} (h : dodge e b m = true) : ∃ k, first b k = true ∧ avoid e (k + 1) k = m :=
  match below_on _ h with
  | ⟨k, _, hk⟩ => ⟨k, (and_split hk).1, sameNat_eq (and_split hk).2⟩

theorem dodge_of {k : Nat} (h : first b k = true) : dodge e b (avoid e (k + 1) k) = true :=
  below_of _ (k := k) (and_both h (sameNat_refl _)) (Nat.lt_succ_of_le (avoid_ge e _ _))

theorem dodge_unique {m m' : Nat} (h : dodge e b m = true) (h' : dodge e b m' = true) : m = m' :=
  match dodge_on e b h, dodge_on e b h' with
  | ⟨_, hk, q⟩, ⟨_, hk', q'⟩ => by rw [← q, ← q', first_unique hk hk']

theorem dodge_member : Part two (dodge e b) := ⟨anyBelow (dodge e b), rfl, fun n => by
    show two.arrow (anyBelow (dodge e b) n) (dodge e b n) (dodge e b n || anyBelow (dodge e b) n) = true
    cases h : anyBelow (dodge e b) n with
    | false => cases dodge e b n <;> rfl
    | true =>
      cases h' : dodge e b n with
      | false => rfl
      | true =>
        obtain ⟨k, l, hk⟩ := below_on _ h
        exact absurd (dodge_unique e b hk h' ▸ l) (Nat.lt_irrefl _), fun _ => ⟨0, rfl⟩⟩

end

/-- **Listing the two-room part answers every lamp question.** -/
theorem two_listed_gives_lpo : Listed (Part two) → LPO := fun ⟨e, he⟩ b => by
  obtain ⟨n, hn⟩ := he _ (dodge_member e b)
  cases h : anyBelow b (n + 1) with
  | true => exact .inl (match below_on b h with | ⟨k, _, hk⟩ => ⟨k, hk⟩)
  | false =>
    refine .inr fun k => ?_
    cases hk : b k with
    | false => rfl
    | true =>
      obtain ⟨k0, h0⟩ := first_exists b (below_of b hk (Nat.lt_succ_self k))
      have far : n < k0 + 1 := match Nat.lt_or_ge k0 (n + 1) with
        | .inl l => (tf (below_of b (and_split h0).1 l) h).elim
        | .inr g => Nat.lt_succ_of_lt g
      have on := dodge_of e b h0
      have alone : first (dodge e b) (avoid e (k0 + 1) k0) = true := and_both on (not_false' (by
        cases q : anyBelow (dodge e b) (avoid e (k0 + 1) k0) with
        | false => rfl
        | true =>
          obtain ⟨j, l, hj⟩ := below_on _ q
          exact absurd (dodge_unique e b hj on ▸ l) (Nat.lt_irrefl _)))
      exact (tf ((first_same hn _).trans alone) (avoid_ok e _ _ n far)).elim

theorem plan_gives_lpo (ch : PlanCH) : LPO := match ch Bool two with
  | .inl l => two_listed_gives_lpo l
  | .inr r => (small_not_roomy two_small r).elim

/-- **The price of the finite plans, with the strict word "listed", is exactly LPO.** -/
theorem plan_price : PlanCH ↔ LPO := ⟨plan_gives_lpo, plan_from_lpo⟩

/-- Where LPO is refuted, the two-room part is neither listed nor roomy — and still its list misses nobody. -/
theorem two_in_between (h : ¬ LPO) : ¬ Listed (Part two) ∧ ¬ Roomy (Part two) ∧ ∀ a, Part two a → ¬ ∀ m, ¬ Same (list two m) a :=
  ⟨fun l => h (two_listed_gives_lpo l), small_not_roomy two_small, misses_nobody two_small⟩

#print axioms roomy_escapes
#print axioms big_roomy
#print axioms misses_nobody
#print axioms small_not_roomy
#print axioms big_iff_roomy
#print axioms small_listed
#print axioms two_listed_gives_lpo
#print axioms plan_price
#print axioms two_in_between

end VRCycle.Continuum.ByRule.Plan
