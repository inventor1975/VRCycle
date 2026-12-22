-- VR/Continuum/WrittenPrice.lean
-- The continuum hypothesis for the parts WRITTEN by a maze: every door carries a digit (`rd`), and the part is all the branches that
-- some endless way writes.  CITED: these are the analytic parts, and every Borel part is among them.
--   * `written_from_guide`: an act that answers every maze gives "listed or roomy" for every written part;
--   * `written_decides_mazes`: and the dichotomy for them decides every maze (a carved part is written: `carved_is_written`).
-- So the trickier rules cost no more than the carved ones: the price is the maze question.
-- THE NEXT RUNG IS THE DEAD END (cited, not proved here): for the branches that NO endless way writes, ZFC proves neither that
-- nothing lies in between nor that something does (Gödel 1938, Solovay 1969).
-- The proof follows `CarvedPrice.lean`, with forks between finite ways of one length whose last doors carry different digits.
-- NOT CLAIMED: novelty (the perfect set theorem for analytic sets is Souslin's; the effective form is standard).
-- Prediction frozen first: notes_limits/PREDICTION_CH_BY_RULE_20261222.md, the third round.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Continuum.CarvedPrice

namespace VRCycle.Continuum.ByRule.Written

open VRCycle.Continuum (Branch)

set_option genInjectivity false

/-! ## Two games of forks compared -/

/-- Places, forks above them, and the two sides of a fork; places and forks are numbered. -/
structure Game where
  X : Type
  Z : Type
  numX : X → Nat
  ofX : Nat → X
  backX : ∀ x, ofX (numX x) = x
  numZ : Z → Nat
  ofZ : Nat → Z
  backZ : ∀ z, ofZ (numZ z) = z
  fork : X → Z → Bool
  kid : X → Z → Bool → X

section
variable (G H : Game)

def ans (R : G.X → H.X → Bool) (t : G.X) (u : H.X) (v : G.Z) (w : H.Z) : Bool :=
  H.fork u w && ((R (G.kid t v false) (H.kid u w false) || R (G.kid t v true) (H.kid u w false)) &&
    (R (G.kid t v false) (H.kid u w true) || R (G.kid t v true) (H.kid u w true)))

variable {G H}

theorem ans_elim {R : G.X → H.X → Bool} {t : G.X} {u : H.X} {v : G.Z} {w : H.Z} (h : ans G H R t u v w = true) :
    H.fork u w = true ∧ ∀ j, ∃ i, R (G.kid t v i) (H.kid u w j) = true := by
  have h1 := and_split h
  have h2 := and_split h1.2
  refine ⟨h1.1, fun j => ?_⟩
  cases j with
  | false => exact (or_split h2.1).elim (fun e => ⟨_, e⟩) fun e => ⟨_, e⟩
  | true => exact (or_split h2.2).elim (fun e => ⟨_, e⟩) fun e => ⟨_, e⟩

theorem ans_intro {R : G.X → H.X → Bool} {t : G.X} {u : H.X} {v : G.Z} {w : H.Z} (h : H.fork u w = true)
    (h' : ∀ j, ∃ i, R (G.kid t v i) (H.kid u w j) = true) : ans G H R t u v w = true := by
  have side : ∀ j, (R (G.kid t v false) (H.kid u w j) || R (G.kid t v true) (H.kid u w j)) = true := fun j =>
    match h' j with
    | ⟨false, e⟩ => or_left e
    | ⟨true, e⟩ => or_right e
  exact and_both h (and_both (side false) (side true))

theorem ans_congr {R R' : G.X → H.X → Bool} (h : ∀ a b, R a b = R' a b) (t : G.X) (u : H.X) (v : G.Z) (w : H.Z) :
    ans G H R t u v w = ans G H R' t u v w := by
  unfold ans; rw [h, h, h, h]

variable (G H)

def Keep (R : G.X → H.X → Bool) (f : G.X → H.X → G.Z → H.Z) : Prop :=
  ∀ t u v, (R t u && G.fork t v) = true → ans G H R t u v (f t u v) = true

/-- `u` can answer every fork above `t`, for ever. -/
def Holds (t : G.X) (u : H.X) : Prop := ∃ R f, Keep G H R f ∧ R t u = true

/-! ### It is a maze question -/

def at' (t : G.X) (u : H.X) (k : Nat) : Nat := num (num (G.numX t) (H.numX u)) k
def fstOf (n : Nat) : G.X := G.ofX (pair (pair n).1).1
def sndOf (n : Nat) : H.X := H.ofX (pair (pair n).1).2

theorem fstOf_at (t : G.X) (u : H.X) (k : Nat) : fstOf G (at' G H t u k) = t := by
  unfold fstOf at'; rw [pair_num]; show G.ofX (pair (num _ _)).1 = t; rw [pair_num]; exact G.backX t
theorem sndOf_at (t : G.X) (u : H.X) (k : Nat) : sndOf H (at' G H t u k) = u := by
  unfold sndOf at'; rw [pair_num]; show H.ofX (pair (num _ _)).2 = u; rw [pair_num]; exact H.backX u
theorem unK_at (t : G.X) (u : H.X) (k : Nat) : unK (at' G H t u k) = k := by unfold unK at'; rw [pair_num]

def check (t : G.X) (u : H.X) (k : Nat) : Ask :=
  .ask (at' G H t u 0) fun x => when (nz x && G.fork t (G.ofZ k)) <|
    .ask (at' G H t u (k + 1)) fun l =>
    .ask (at' G H (G.kid t (G.ofZ k) false) (H.kid u (H.ofZ l) false) 0) fun a =>
    .ask (at' G H (G.kid t (G.ofZ k) true) (H.kid u (H.ofZ l) false) 0) fun b =>
    .ask (at' G H (G.kid t (G.ofZ k) false) (H.kid u (H.ofZ l) true) 0) fun c =>
    .ask (at' G H (G.kid t (G.ofZ k) true) (H.kid u (H.ofZ l) true) 0) fun d =>
    .say (H.fork u (H.ofZ l) && ((nz a || nz b) && (nz c || nz d)))

theorem check_run (F : Nat → Nat) (t : G.X) (u : H.X) (k : Nat) :
    (check G H t u k).run F = imp (nz (F (at' G H t u 0)) && G.fork t (G.ofZ k))
      (ans G H (fun a b => nz (F (at' G H a b 0))) t u (G.ofZ k) (H.ofZ (F (at' G H t u (k + 1))))) :=
  run_when F _ _

def allChecks (t : G.X) (u : H.X) : Nat → Ask
  | 0 => .ask (at' G H t u 0) fun x => .say (nz x)
  | n + 1 => check G H (fstOf G n) (sndOf H n) (unK n)

def tab (R : G.X → H.X → Bool) (f : G.X → H.X → G.Z → H.Z) (t : G.X) (u : H.X) : Nat → Nat
  | 0 => match R t u with
    | true => 1
    | false => 0
  | k + 1 => H.numZ (f t u (G.ofZ k))

theorem nz_tab (R : G.X → H.X → Bool) (f : G.X → H.X → G.Z → H.Z) (t : G.X) (u : H.X) : nz (tab G H R f t u 0) = R t u := by
  unfold tab; cases R t u <;> rfl

theorem holds_maze (t : G.X) (u : H.X) : Endless (checks (allChecks G H t u)) ↔ Holds G H t u :=
  (checks_maze _).trans
    ⟨fun ⟨F, h⟩ => ⟨fun a b => nz (F (at' G H a b 0)), fun a b v => H.ofZ (F (at' G H a b (G.numZ v + 1))), fun a b v hv => by
        have e : (check G H (fstOf G (at' G H a b (G.numZ v))) (sndOf H (at' G H a b (G.numZ v))) (unK (at' G H a b (G.numZ v)))).run F
          = true := h (at' G H a b (G.numZ v) + 1)
        rw [fstOf_at, sndOf_at, unK_at, check_run, G.backZ] at e
        exact imp_elim e hv, h 0⟩,
     fun ⟨R, f, hK, h0⟩ => ⟨fun n => tab G H R f (fstOf G n) (sndOf H n) (unK n), fun n => by
        have same : ∀ a b k, tab G H R f (fstOf G (at' G H a b k)) (sndOf H (at' G H a b k)) (unK (at' G H a b k)) = tab G H R f a b k :=
          fun a b k => by rw [fstOf_at, sndOf_at, unK_at]
        have r : ∀ a b, nz (tab G H R f (fstOf G (at' G H a b 0)) (sndOf H (at' G H a b 0)) (unK (at' G H a b 0))) = R a b := fun a b =>
          (congrArg nz (same a b 0)).trans (nz_tab G H R f a b)
        cases n with
        | zero => exact (r t u).trans h0
        | succ n =>
          show (check G H (fstOf G n) (sndOf H n) (unK n)).run _ = true
          rw [check_run]
          refine imp_intro fun hv => ?_
          have hv' : (R (fstOf G n) (sndOf H n) && G.fork (fstOf G n) (G.ofZ (unK n))) = true := by
            rw [← r (fstOf G n) (sndOf H n)]; exact hv
          have w : H.ofZ (tab G H R f (fstOf G (at' G H (fstOf G n) (sndOf H n) (unK n + 1)))
              (sndOf H (at' G H (fstOf G n) (sndOf H n) (unK n + 1))) (unK (at' G H (fstOf G n) (sndOf H n) (unK n + 1))))
              = f (fstOf G n) (sndOf H n) (G.ofZ (unK n)) := by
            rw [same]; exact H.backZ _
          exact (ans_congr r _ _ _ _).trans ((congrArg _ w).trans (hK _ _ _ hv'))⟩⟩

variable {G H}

theorem holds_step {t : G.X} {u : H.X} : Holds G H t u → ∀ v, G.fork t v = true →
    ∃ w, H.fork u w = true ∧ ∀ j, ∃ i, Holds G H (G.kid t v i) (H.kid u w j) :=
  fun ⟨R, f, hK, h0⟩ v hv =>
    have a := ans_elim (hK t u v (and_both h0 hv))
    ⟨_, a.1, fun j => match a.2 j with
      | ⟨i, hi⟩ => ⟨i, R, f, hK, hi⟩⟩

variable {o : (List Nat → Bool) → Bool} (ho : Guides o)
include ho

theorem holds_by (R : G.X → H.X → Bool)
    (h : ∀ t u v, R t u = true → G.fork t v = true → ∃ w, ans G H R t u v w = true) {t : G.X} {u : H.X} (h0 : R t u = true) :
    Holds G H t u :=
  match choices ho (fun (x : G.X × H.X × G.Z) n => ans G H R x.1 x.2.1 x.2.2 (H.ofZ n)) with
  | ⟨f, hf⟩ => ⟨R, fun t u v => H.ofZ (f (t, u, v)), fun t u v hv =>
      match h t u v (and_split hv).1 (and_split hv).2 with
      | ⟨w, hw⟩ => hf (t, u, v) ⟨H.numZ w, by
          show ans G H R t u v (H.ofZ (H.numZ w)) = true
          rw [H.backZ]; exact hw⟩, h0⟩

end

/-! ## The strength of places in one game -/

def sameNat (m n : Nat) : Bool := match Nat.decEq m n with
  | isTrue _ => true
  | isFalse _ => false

theorem sameNat_refl (n : Nat) : sameNat n n = true := by
  unfold sameNat; split
  · rfl
  · next h _ => exact (h rfl).elim

theorem sameNat_eq {m n : Nat} : sameNat m n = true → m = n := by
  unfold sameNat; split
  · next h _ => exact fun _ => h
  · exact fun h => Bool.noConfusion h

section
variable (o : (List Nat → Bool) → Bool) (G : Game)

/-- "`u` is as strong as `t`", answered. -/
def weak (t u : G.X) : Bool := o (checks (allChecks G G t u))

/-- Above `t` there is a fork both of whose sides are as strong as `s`. -/
def splits (s t : G.X) : Bool :=
  lit o fun n => G.fork t (G.ofZ n) && (weak o G s (G.kid t (G.ofZ n) false) && weak o G s (G.kid t (G.ofZ n) true))

variable {o G} (ho : Guides o)
include ho

theorem weak_on {t u : G.X} (h : weak o G t u = true) : Holds G G t u := (holds_maze G G _ _).1 ((ho _).1 h)

theorem weak_of {t u : G.X} (h : Holds G G t u) : weak o G t u = true := by
  cases e : weak o G t u with
  | true => rfl
  | false => exact ((ho _).2 e ((holds_maze G G _ _).2 h)).elim

omit ho in
def samePlace (a b : G.X) : Bool := sameNat (G.numX a) (G.numX b)

omit ho in
theorem samePlace_eq {a b : G.X} (h : samePlace a b = true) : a = b :=
  (G.backX a).symm.trans ((congrArg G.ofX (sameNat_eq h)).trans (G.backX b))

theorem holds_refl (t : G.X) : Holds G G t t :=
  holds_by ho samePlace (fun t u v h hv => by
    have e := samePlace_eq h
    subst e
    exact ⟨v, ans_intro hv fun j => ⟨j, sameNat_refl _⟩⟩) (sameNat_refl _)

theorem holds_trans {t u z : G.X} (h : Holds G G t u) (h' : Holds G G u z) : Holds G G t z := by
  have mk : ∀ {t u z}, Holds G G t u → Holds G G u z →
      lit o (fun n => weak o G t (G.ofX n) && weak o G (G.ofX n) z) = true := fun {t u z} h h' =>
    lit_of ho (G.numX u) (by
      show (weak o G t (G.ofX (G.numX u)) && weak o G (G.ofX (G.numX u)) z) = true
      rw [G.backX]; exact and_both (weak_of ho h) (weak_of ho h'))
  refine holds_by ho (fun t z => lit o fun n => weak o G t (G.ofX n) && weak o G (G.ofX n) z) (fun t z v h hv => ?_) (mk h h')
  obtain ⟨n, hn⟩ := lit_on ho h
  obtain ⟨w, hw, a⟩ := holds_step (weak_on ho (and_split hn).1) v hv
  obtain ⟨w', hw', a'⟩ := holds_step (weak_on ho (and_split hn).2) w hw
  exact ⟨w', ans_intro hw' fun k => match a' k with
    | ⟨j, hj⟩ => match a j with
      | ⟨i, hi⟩ => ⟨i, mk hi hj⟩⟩

theorem holds_fold {t u : G.X}
    (h : ∀ v, G.fork t v = true → ∃ w, G.fork u w = true ∧ ∀ j, ∃ i, Holds G G (G.kid t v i) (G.kid u w j)) : Holds G G t u := by
  refine holds_by ho (fun a b => weak o G a b || (samePlace a t && samePlace b u)) (fun a b v hab hv => ?_)
    (or_right (and_both (sameNat_refl _) (sameNat_refl _)))
  have go : ∃ w, G.fork b w = true ∧ ∀ j, ∃ i, Holds G G (G.kid a v i) (G.kid b w j) := by
    cases or_split hab with
    | inl s => exact holds_step (weak_on ho s) v hv
    | inr e =>
      have ea := samePlace_eq (and_split e).1
      have eb := samePlace_eq (and_split e).2
      subst ea; subst eb; exact h v hv
  obtain ⟨w, hw, a⟩ := go
  exact ⟨w, ans_intro hw fun j => match a j with
    | ⟨i, hi⟩ => ⟨i, or_left (weak_of ho hi)⟩⟩

theorem splits_of {s t : G.X} {v : G.Z} (h : G.fork t v = true) (h' : ∀ i, Holds G G s (G.kid t v i)) : splits o G s t = true :=
  lit_of ho (G.numZ v) (by
    show (G.fork t (G.ofZ (G.numZ v)) && (weak o G s (G.kid t (G.ofZ (G.numZ v)) false) &&
      weak o G s (G.kid t (G.ofZ (G.numZ v)) true))) = true
    rw [G.backZ]; exact and_both h (and_both (weak_of ho (h' false)) (weak_of ho (h' true))))

theorem splits_on {s t : G.X} (h : splits o G s t = true) : ∃ v, G.fork t v = true ∧ ∀ i, Holds G G s (G.kid t v i) :=
  match lit_on ho h with
  | ⟨n, hn⟩ => ⟨G.ofZ n, (and_split hn).1, fun i => weak_on ho (match i with
      | false => (and_split (and_split hn).2).1
      | true => (and_split (and_split hn).2).2)⟩

/-- Where `x` cannot answer `u`, some fork above `u` has no answer above `x`. -/
theorem unanswered {u x : G.X} (h : weak o G u x = false) :
    ∃ w, G.fork u w = true ∧ ∀ y, G.fork x y = true → (∀ j, ∃ i, Holds G G (G.kid u w i) (G.kid x y j)) → False := by
  cases e : lit o (fun n => G.fork u (G.ofZ n) && !lit o fun m => ans G G (weak o G) u x (G.ofZ n) (G.ofZ m)) with
  | true =>
    obtain ⟨n, hn⟩ := lit_on ho e
    refine ⟨G.ofZ n, (and_split hn).1, fun y hy a => ?_⟩
    have off := lit_off ho (not_true (and_split hn).2) (G.numZ y)
    rw [G.backZ] at off
    exact tf (ans_intro hy fun j => match a j with
      | ⟨i, hi⟩ => ⟨i, weak_of ho hi⟩) off
  | false =>
    refine (tf (weak_of ho (holds_fold ho fun w hw => ?_)) h).elim
    have off := lit_off ho e (G.numZ w)
    rw [G.backZ, hw] at off
    cases c : lit o (fun m => ans G G (weak o G) u x w (G.ofZ m)) with
    | false => rw [c] at off; exact Bool.noConfusion off
    | true =>
      obtain ⟨m, hm⟩ := lit_on ho c
      have a := ans_elim hm
      exact ⟨G.ofZ m, a.1, fun j => match a.2 j with
        | ⟨i, hi⟩ => ⟨i, weak_on ho hi⟩⟩

/-- **Strictly stronger means a fork with both sides as strong.** -/
theorem stronger_splits {s u : G.X} (h : weak o G s u = false) : splits o G u s = true := by
  cases e : splits o G u s with
  | true => rfl
  | false =>
    refine (tf (weak_of ho (holds_by ho (fun s u => !splits o G u s) (fun s u v hs hv => ?_) (not_false' e))) h).elim
    -- one side of `v` is weaker than `u`
    have side : ∃ i, weak o G u (G.kid s v i) = false := by
      cases c0 : weak o G u (G.kid s v false) with
      | false => exact ⟨false, c0⟩
      | true =>
        cases c1 : weak o G u (G.kid s v true) with
        | false => exact ⟨true, c1⟩
        | true =>
          exact (tf (splits_of ho hv fun i => match i with
            | false => weak_on ho c0
            | true => weak_on ho c1) (not_true hs)).elim
    obtain ⟨i, hi⟩ := side
    obtain ⟨w, hw, no⟩ := unanswered ho hi
    refine ⟨w, ans_intro hw fun j => ⟨i, ?_⟩⟩
    cases c : splits o G (G.kid u w j) (G.kid s v i) with
    | false => rfl
    | true =>
      obtain ⟨y, hy, b⟩ := splits_on ho c
      exact (no y hy fun j' => ⟨j, b j'⟩).elim

omit ho in
/-- One place, and always a fork. -/
def one : Game := ⟨Unit, Unit, fun _ => 0, fun _ => (), fun _ => rfl, fun _ => 0, fun _ => (), fun _ => rfl, fun _ _ => true, fun _ _ _ => ()⟩

/-- If the splitting never stops, a perfect tree grows. -/
theorem grows {q : Nat → G.X} (h : ∀ n, ∃ m, splits o G (q m) (q n) = true) : Holds one G () (q 0) := by
  refine holds_by ho (fun _ t => lit o fun n => weak o G (q n) t) (fun _ t v hx _ => ?_) (lit_of ho 0 (weak_of ho (holds_refl ho _)))
  obtain ⟨n, hn⟩ := lit_on ho hx
  obtain ⟨m, hm⟩ := h n
  obtain ⟨v', hv', b⟩ := splits_on ho hm
  obtain ⟨w, hw, c⟩ := holds_step (weak_on ho hn) v' hv'
  exact ⟨w, ans_intro hw fun j => match c j with
    | ⟨i, hi⟩ => ⟨false, lit_of ho m (weak_of ho (holds_trans ho (b i) hi))⟩⟩

end

/-! ## The game of a maze with digits on its doors -/

/-- The branches written by the endless ways. -/
def Writes (maze : List Nat → Bool) (rd : Nat → Bool) (a : Branch) : Prop :=
  ∃ f, (∀ n, maze (way f (n + 1)) = true) ∧ ∀ n, rd (f n) = a n

/-- The dichotomy for all written parts. -/
def WrittenCH : Prop := ∀ maze rd, Listed (Writes maze rd) ∨ Roomy (Writes maze rd)

def body : List Nat → Nat
  | [] => 0
  | x :: p => num x (body p)

def unbody : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, m => (pair m).1 :: unbody k (pair m).2

theorem unbody_body : ∀ p : List Nat, unbody p.length (body p) = p
  | [] => rfl
  | x :: p => by
      show (pair (num x (body p))).1 :: unbody p.length (pair (num x (body p))).2 = x :: p
      rw [pair_num]; exact congrArg _ (unbody_body p)

def numL (p : List Nat) : Nat := num p.length (body p)
def ofL (n : Nat) : List Nat := unbody (pair n).1 (pair n).2

theorem backL (p : List Nat) : ofL (numL p) = p := by unfold ofL numL; rw [pair_num]; exact unbody_body p

/-- A way all of whose beginnings are open. -/
def isOpen (maze : List Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: p => maze (x :: p) && isOpen maze p

/-- The last door carries the digit `false` / `true`. -/
def ends0 (rd : Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: _ => !rd x
def ends1 (rd : Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: _ => rd x

def sideOf (z : List Nat × List Nat) : Bool → List Nat
  | false => z.1
  | true => z.2

/-- Places: finite ways.  Forks: two continuations of one length whose last doors carry different digits. -/
def game (maze : List Nat → Bool) (rd : Nat → Bool) : Game where
  X := List Nat
  Z := List Nat × List Nat
  numX := numL
  ofX := ofL
  backX := backL
  numZ z := num (numL z.1) (numL z.2)
  ofZ n := (ofL (pair n).1, ofL (pair n).2)
  backZ z := by rw [pair_num]; show (ofL (numL z.1), ofL (numL z.2)) = z; rw [backL, backL]
  fork := fun (t : List Nat) z => (isOpen maze (z.1 ++ t) && isOpen maze (z.2 ++ t)) && ((ends0 rd z.1 && ends1 rd z.2) && sameNat z.1.length z.2.length)
  kid := fun (t : List Nat) z i => sideOf z i ++ t

theorem app_length : ∀ (z t : List Nat), (z ++ t).length = z.length + t.length
  | [], t => (Nat.zero_add _).symm
  | _ :: z, t => (congrArg Nat.succ (app_length z t)).trans (Nat.succ_add _ _).symm

theorem way_open {maze : List Nat → Bool} {f : Nat → Nat} (h : ∀ n, maze (way f (n + 1)) = true) : ∀ n, isOpen maze (way f n) = true
  | 0 => rfl
  | n + 1 => and_both (h n) (way_open h n)

theorem way_above (f : Nat → Nat) (n : Nat) : ∀ j, ∃ v : List Nat, v.length = j ∧ way f (j + n) = v ++ way f n
  | 0 => ⟨[], rfl, by rw [Nat.zero_add]; rfl⟩
  | j + 1 => match way_above f n j with
    | ⟨v, l, h⟩ => ⟨f (j + n) :: v, congrArg Nat.succ l, by rw [Nat.succ_add]; exact congrArg _ h⟩

theorem look_none : ∀ (p : List Nat) (i : Nat), p.length ≤ i → look p i = none
  | [], _, _ => rfl
  | v :: p, i, h => by
      show (if i = p.length then some v else look p i) = none
      rw [if_neg fun e : i = p.length => Nat.lt_irrefl p.length (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans h (Nat.le_of_eq e)))]
      exact look_none p i (Nat.le_trans (Nat.le_succ _) h)

theorem cancel : ∀ {n a b : Nat}, a + n = b + n → a = b
  | 0, _, _, h => h
  | _ + 1, _, _, h => cancel (Nat.succ.inj h)

section
variable (o : (List Nat → Bool) → Bool) (maze : List Nat → Bool) (rd : Nat → Bool)

/-- The branch named by the finite way `t`: past `t`, digit `k` is one when some continuation as strong as `t` ends there on a one. -/
def named (t : List Nat) : Branch := fun k => match look t k with
  | some x => rd x
  | none => lit o fun n => (isOpen maze (ofL n ++ t) && ends1 rd (ofL n)) &&
      (sameNat ((ofL n).length + t.length) (k + 1) && weak o (game maze rd) t (ofL n ++ t))

variable {o maze rd} (ho : Guides o)
include ho

/-- **A way that keeps its strength from `t` on, with no fork that strong above `t`, writes the branch named by `t`.** -/
theorem named_right {f : Nat → Nat} (hf : ∀ n, maze (way f (n + 1)) = true) {n : Nat}
    (strong : ∀ m, weak o (game maze rd) (way f n) (way f m) = true) (no : splits o (game maze rd) (way f n) (way f n) = false) :
    Same (named o maze rd (way f n)) fun k => rd (f k) := fun k => by
  show named o maze rd (way f n) k = rd (f k)
  cases Nat.lt_or_ge k n with
  | inl l => unfold named; rw [look_way f k n l]
  | inr g =>
    have ek : k - n + n = k := sub_back g
    generalize k - n = j at ek
    subst ek
    obtain ⟨v, lv, hv⟩ := way_above f n j
    have opn : isOpen maze ((f (j + n) :: v) ++ way f n) = true := by
      show isOpen maze (f (j + n) :: (v ++ way f n)) = true
      rw [← hv]; exact way_open hf (j + n + 1)
    have str : weak o (game maze rd) (way f n) ((f (j + n) :: v) ++ way f n) = true := by
      show weak o (game maze rd) (way f n) (f (j + n) :: (v ++ way f n)) = true
      rw [← hv]; exact strong (j + n + 1)
    have len : (f (j + n) :: v).length + (way f n).length = j + n + 1 := by
      rw [way_length]; show v.length + 1 + n = j + n + 1; rw [lv]; exact Nat.succ_add j n
    unfold named
    rw [look_none (way f n) (j + n) (by rw [way_length]; exact Nat.le_add_left _ _)]
    show lit o _ = rd (f (j + n))
    cases e : rd (f (j + n)) with
    | true =>
      refine lit_of ho (numL (f (j + n) :: v)) ?_
      show ((isOpen maze (ofL (numL (f (j + n) :: v)) ++ way f n) && ends1 rd (ofL (numL (f (j + n) :: v)))) &&
        (sameNat ((ofL (numL (f (j + n) :: v))).length + (way f n).length) (j + n + 1) &&
          weak o (game maze rd) (way f n) (ofL (numL (f (j + n) :: v)) ++ way f n))) = true
      rw [backL]
      exact and_both (and_both opn e) (and_both (by rw [len]; exact sameNat_refl _) str)
    | false =>
      cases c : lit o (fun m => (isOpen maze (ofL m ++ way f n) && ends1 rd (ofL m)) &&
        (sameNat ((ofL m).length + (way f n).length) (j + n + 1) && weak o (game maze rd) (way f n) (ofL m ++ way f n))) with
      | false => rfl
      | true =>
        obtain ⟨m, hm⟩ := lit_on ho c
        have h1 := and_split (and_split hm).1
        have h2 := and_split (and_split hm).2
        have same : (f (j + n) :: v).length = (ofL m).length := cancel (len.trans (sameNat_eq h2.1).symm)
        refine (tf (splits_of ho (G := game maze rd) (v := (f (j + n) :: v, ofL m)) ?_ fun i => ?_) no).elim
        · exact and_both (and_both opn h1.1) (and_both (and_both (not_false' e) h1.2) (by
            show sameNat (f (j + n) :: v).length (ofL m).length = true
            rw [same]; exact sameNat_refl _))
        · cases i with
          | false => exact weak_on ho str
          | true => exact weak_on ho h2.2

/-- Each endless way writes a named branch, or a perfect tree grows from an open place. -/
theorem named_or_grows {f : Nat → Nat} (hf : ∀ n, maze (way f (n + 1)) = true) :
    (∃ t, Same (named o maze rd t) fun k => rd (f k)) ∨ ∃ t : List Nat, isOpen maze t = true ∧ Holds one (game maze rd) () t := by
  cases e : lit o (fun n => !lit o fun m => !weak o (game maze rd) (way f n) (way f m)) with
  | true =>
    obtain ⟨n, hn⟩ := lit_on ho e
    have strong : ∀ m, weak o (game maze rd) (way f n) (way f m) = true := fun m => by
      have off : (!weak o (game maze rd) (way f n) (way f m)) = false := lit_off ho (not_true hn) m
      cases c : weak o (game maze rd) (way f n) (way f m) with
      | true => rfl
      | false => rw [c] at off; exact Bool.noConfusion off
    cases s : splits o (game maze rd) (way f n) (way f n) with
    | false => exact .inl ⟨way f n, named_right ho hf strong s⟩
    | true => exact .inr ⟨way f n, way_open hf n, grows ho (G := game maze rd) (q := fun _ => way f n) fun _ => ⟨0, s⟩⟩
  | false =>
    refine .inr ⟨[], rfl, grows ho (G := game maze rd) (q := way f) fun n => ?_⟩
    cases c : lit o (fun m => !weak o (game maze rd) (way f n) (way f m)) with
    | true =>
      obtain ⟨m, hm⟩ := lit_on ho c
      exact ⟨m, stronger_splits ho (G := game maze rd) (not_true hm)⟩
    | false => exact (tf (not_false' c) (lit_off ho e n)).elim

end

/-! ## A perfect tree of ways is room for all the branches -/

theorem look_some : ∀ (p : List Nat) (k : Nat), k < p.length → ∃ v, look p k = some v
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | v :: p, k, h => by
      show ∃ x, (if k = p.length then some v else look p k) = some x
      by_cases e : k = p.length
      · rw [if_pos e]; exact ⟨v, rfl⟩
      · rw [if_neg e]; exact look_some p k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e)

theorem look_top (v : Nat) (p : List Nat) : look (v :: p) p.length = some v := by
  show (if p.length = p.length then some v else look p p.length) = some v
  rw [if_pos rfl]

theorem look_under (v : Nat) (p : List Nat) (k : Nat) (h : k < p.length) : look (v :: p) k = look p k := by
  show (if k = p.length then some v else look p k) = look p k
  rw [if_neg (Nat.ne_of_lt h)]

theorem look_app : ∀ (z t : List Nat) (k : Nat), k < t.length → look (z ++ t) k = look t k
  | [], _, _, _ => rfl
  | v :: z, t, k, h => (look_under v (z ++ t) k (by
      rw [app_length]; exact Nat.lt_of_lt_of_le h (Nat.le_add_left _ _))).trans (look_app z t k h)

/-- Door `k` of a finite way. -/
def doorOf (p : List Nat) (k : Nat) : Nat := match look p k with
  | some v => v
  | none => 0

theorem doorOf_eq {p : List Nat} {k v : Nat} (h : look p k = some v) : doorOf p k = v := by unfold doorOf; rw [h]

theorem look_doorOf {p : List Nat} {k : Nat} (h : k < p.length) : look p k = some (doorOf p k) :=
  match look_some p k h with
  | ⟨_, e⟩ => e.trans (congrArg some (doorOf_eq e).symm)

theorem way_of_look (F : Nat → Nat) : ∀ p : List Nat, (∀ k, k < p.length → look p k = some (F k)) → p = way F p.length
  | [], _ => rfl
  | v :: p, h => by
      have e : v = F p.length := Option.some.inj ((look_top v p).symm.trans (h p.length (Nat.lt_succ_self _)))
      have r := way_of_look F p fun k hk => (look_under v p k hk).symm.trans (h k (Nat.lt_succ_of_lt hk))
      show v :: p = F p.length :: way F p.length
      rw [← r, ← e]

theorem open_below (maze : List Nat → Bool) (F : Nat → Nat) : ∀ p : List Nat, isOpen maze p = true →
    (∀ k, k < p.length → look p k = some (F k)) → ∀ m, m ≤ p.length → isOpen maze (way F m) = true
  | [], _, _, m, hm => by
      cases m with
      | zero => rfl
      | succ m => exact absurd hm (Nat.not_succ_le_zero _)
  | v :: p, ho, h, m, hm => match Nat.lt_or_eq_of_le hm with
    | .inl l => open_below maze F p (and_split ho).2 (fun k hk => (look_under v p k hk).symm.trans (h k (Nat.lt_succ_of_lt hk))) m
        (Nat.le_of_lt_succ l)
    | .inr e => by rw [e, ← way_of_look F (v :: p) h]; exact ho

section
variable {maze : List Nat → Bool} {rd : Nat → Bool} {A : List Nat → Bool} {w : List Nat → List Nat × List Nat} {t0 : List Nat}

/-- Where the growing stands after `n` choices of `c`. -/
def stand (w : List Nat → List Nat × List Nat) (t0 : List Nat) (c : Branch) : Nat → List Nat
  | 0 => t0
  | n + 1 => sideOf (w (stand w t0 c n)) (c n) ++ stand w t0 c n

/-- What a fork is made of. -/
theorem fork_shape {t : List Nat} : ∀ {z : List Nat × List Nat}, (game maze rd).fork t z = true →
    ∃ x p y q, z = (x :: p, y :: q) ∧ rd x = false ∧ rd y = true ∧ p.length = q.length
  | ([], _), h => Bool.noConfusion (and_split (and_split (and_split h).2).1).1
  | (_ :: _, []), h => Bool.noConfusion (and_split (and_split (and_split h).2).1).2
  | (x :: p, y :: q), h =>
      have e := and_split (and_split h).2
      ⟨x, p, y, q, rfl, not_true (and_split e.1).1, (and_split e.1).2, Nat.succ.inj (sameNat_eq e.2)⟩

variable (hA : ∀ t, A t = true → (game maze rd).fork t (w t) = true ∧ ∀ i, A (sideOf (w t) i ++ t) = true)
  (h0 : A t0 = true) (open0 : isOpen maze t0 = true)
include hA h0

theorem stand_in (c : Branch) : ∀ n, A (stand w t0 c n) = true
  | 0 => h0
  | n + 1 => (hA _ (stand_in c n)).2 (c n)

omit h0 in
theorem side_length {t : List Nat} (h : A t = true) (i : Bool) : t.length < (sideOf (w t) i ++ t).length := by
  obtain ⟨x, p, y, q, e, _⟩ := fork_shape (hA t h).1
  rw [e, app_length]
  cases i with
  | false => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by
      show t.length + 1 ≤ p.length + 1 + t.length
      rw [Nat.add_comm (p.length + 1)]; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _)
  | true => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by
      show t.length + 1 ≤ q.length + 1 + t.length
      rw [Nat.add_comm (q.length + 1)]; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _)

theorem stand_length (c : Branch) : ∀ n, n ≤ (stand w t0 c n).length
  | 0 => Nat.zero_le _
  | n + 1 => Nat.lt_of_le_of_lt (stand_length c n) (side_length hA (stand_in hA h0 c n) (c n))

include open0 in
theorem stand_open (c : Branch) : ∀ n, isOpen maze (stand w t0 c n) = true
  | 0 => open0
  | n + 1 => by
      have h := and_split (and_split (hA _ (stand_in hA h0 c n)).1).1
      show isOpen maze (sideOf (w (stand w t0 c n)) (c n) ++ stand w t0 c n) = true
      cases c n with
      | false => exact h.1
      | true => exact h.2

theorem stand_look (c : Branch) (n k : Nat) (h : k < (stand w t0 c n).length) :
    ∀ i, k < (stand w t0 c (i + n)).length ∧ look (stand w t0 c (i + n)) k = look (stand w t0 c n) k
  | 0 => by rw [Nat.zero_add]; exact ⟨h, rfl⟩
  | i + 1 => by
      have ih := stand_look c n k h i
      rw [Nat.succ_add]
      exact ⟨Nat.lt_trans ih.1 (side_length hA (stand_in hA h0 c (i + n)) (c (i + n))), (look_app _ _ k ih.1).trans ih.2⟩

omit hA h0 in
/-- The endless way that the choices `c` lead along. -/
def lead (w : List Nat → List Nat × List Nat) (t0 : List Nat) (c : Branch) (k : Nat) : Nat := doorOf (stand w t0 c (k + 1)) k

theorem stand_lead (c : Branch) (n k : Nat) (h : k < (stand w t0 c n).length) : look (stand w t0 c n) k = some (lead w t0 c k) := by
  have l : k < (stand w t0 c (k + 1)).length := stand_length hA h0 c (k + 1)
  have e := (stand_look hA h0 c n k h (k + 1)).2
  rw [Nat.add_comm (k + 1) n] at e
  exact e.symm.trans ((stand_look hA h0 c (k + 1) k l n).2.trans (look_doorOf l))

include open0 in
theorem lead_open (c : Branch) (n : Nat) : maze (way (lead w t0 c) (n + 1)) = true :=
  (and_split (open_below maze (lead w t0 c) (stand w t0 c (n + 1)) (stand_open hA h0 open0 c (n + 1))
    (fun k hk => stand_lead hA h0 c (n + 1) k hk) (n + 1) (stand_length hA h0 c (n + 1)))).1

omit hA h0 in
theorem stand_same {c d : Branch} : ∀ n, (∀ k, k < n → c k = d k) → stand w t0 c n = stand w t0 d n
  | 0, _ => rfl
  | n + 1, h => by
      show sideOf (w (stand w t0 c n)) (c n) ++ stand w t0 c n = sideOf (w (stand w t0 d n)) (d n) ++ stand w t0 d n
      rw [stand_same n fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)]

omit hA h0 in
def differ : Bool → Bool → Bool
  | true, true => false
  | false, false => false
  | true, false => true
  | false, true => true

omit hA h0 in
theorem differ_of : ∀ {x y : Bool}, x ≠ y → differ x y = true
  | true, true, h => (h rfl).elim
  | false, false, h => (h rfl).elim
  | true, false, _ => rfl
  | false, true, _ => rfl

omit hA h0 in
theorem differ_off : ∀ {x y : Bool}, differ x y = false → x = y
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h

omit hA h0 in
/-- The place where the difference of the choices shows. -/
def shows (w : List Nat → List Nat × List Nat) (t0 : List Nat) (c d : Branch) (k : Nat) : Nat :=
  (stand w t0 c (seek (fun j => differ (c j) (d j)) k + 1)).length - 1

theorem lead_apart (c d : Branch) (k : Nat) (h : c k ≠ d k) :
    rd (lead w t0 c (shows w t0 c d k)) ≠ rd (lead w t0 d (shows w t0 c d k)) := by
  have s := seek_spec k (fun j => differ (c j) (d j)) (differ_of h)
  unfold shows
  generalize seek (fun j => differ (c j) (d j)) k = j at s ⊢
  have same : stand w t0 c j = stand w t0 d j := stand_same j fun i hi => differ_off (s.2 i hi)
  have inn := stand_in hA h0 c j
  obtain ⟨x, p, y, q, e, hx, hy, hl⟩ := fork_shape (hA _ inn).1
  -- both ways go on from one place, by two words of one length
  have ec : stand w t0 c (j + 1) = sideOf (x :: p, y :: q) (c j) ++ stand w t0 c j := by
    show sideOf (w (stand w t0 c j)) (c j) ++ stand w t0 c j = _
    rw [e]
  have ed : stand w t0 d (j + 1) = sideOf (x :: p, y :: q) (d j) ++ stand w t0 c j := by
    show sideOf (w (stand w t0 d j)) (d j) ++ stand w t0 d j = _
    rw [← same, e]
  have lens : (p ++ stand w t0 c j).length = (q ++ stand w t0 c j).length := by rw [app_length, app_length, hl]
  have top : ∀ (b : Branch) (v : Nat) (r : List Nat), stand w t0 b (j + 1) = v :: r → lead w t0 b r.length = v := fun b v r eb => by
    have l := stand_lead hA h0 b (j + 1) r.length (by rw [eb]; exact Nat.lt_succ_self _)
    rw [eb, look_top] at l
    exact (Option.some.inj l).symm
  have dj : differ (c j) (d j) = true := s.1
  cases hc : c j with
  | false =>
    cases hd : d j with
    | false => rw [hc, hd] at dj; exact Bool.noConfusion dj
    | true =>
      rw [hc] at ec; rw [hd] at ed
      rw [ec]
      show rd (lead w t0 c (p ++ stand w t0 c j).length) ≠ rd (lead w t0 d (p ++ stand w t0 c j).length)
      have tc : lead w t0 c (p ++ stand w t0 c j).length = x := top c x _ ec
      have td : lead w t0 d (q ++ stand w t0 c j).length = y := top d y _ ed
      rw [tc, lens, td, hx, hy]
      exact fun h => Bool.noConfusion h
  | true =>
    cases hd : d j with
    | true => rw [hc, hd] at dj; exact Bool.noConfusion dj
    | false =>
      rw [hc] at ec; rw [hd] at ed
      rw [ec]
      show rd (lead w t0 c (q ++ stand w t0 c j).length) ≠ rd (lead w t0 d (q ++ stand w t0 c j).length)
      have tc : lead w t0 c (q ++ stand w t0 c j).length = y := top c y _ ec
      have td : lead w t0 d (p ++ stand w t0 c j).length = x := top d x _ ed
      rw [tc, ← lens, td, hx, hy]
      exact fun h => Bool.noConfusion h

end

theorem grown_room {maze : List Nat → Bool} {rd : Nat → Bool} {t0 : List Nat} (open0 : isOpen maze t0 = true) :
    Holds one (game maze rd) () t0 → Roomy (Writes maze rd) := fun ⟨R, f, hK, h0⟩ => by
  have hA : ∀ t : List Nat, R () t = true → (game maze rd).fork t (f () t ()) = true ∧ ∀ i, R () (sideOf (f () t ()) i ++ t) = true := fun t ht =>
    have a := ans_elim (hK () t () (and_both ht rfl))
    ⟨a.1, fun i => match a.2 i with | ⟨_, h⟩ => h⟩
  exact ⟨fun c k => rd (lead (fun t => f () t ()) t0 c k), fun _ n => n + 1, shows (fun t => f () t ()) t0,
    fun c => ⟨lead (fun t => f () t ()) t0 c, lead_open (A := R ()) hA h0 open0 c, fun _ => rfl⟩,
    fun c d n h => congrArg (fun p => rd (doorOf p n)) (stand_same (n + 1) h),
    fun c d k h => lead_apart (A := R ()) hA h0 c d k h⟩

/-- **An act that answers every maze gives the dichotomy for every written part.** -/
theorem written_from_guide {o : (List Nat → Bool) → Bool} (ho : Guides o) : WrittenCH := fun maze rd => by
  cases e : lit o (fun n => isOpen maze (ofL n) && o (checks (allChecks one (game maze rd) () (ofL n)))) with
  | true =>
    obtain ⟨n, hn⟩ := lit_on ho e
    exact .inr (grown_room (and_split hn).1 ((holds_maze one (game maze rd) _ _).1 ((ho _).1 (and_split hn).2)))
  | false =>
    refine .inl ⟨fun n => named o maze rd (ofL n), fun a ⟨f, hf, ha⟩ => ?_⟩
    cases named_or_grows (rd := rd) ho hf with
    | inl l => exact match l with
      | ⟨t, ht⟩ => ⟨numL t, fun k => by
          show named o maze rd (ofL (numL t)) k = a k
          rw [backL]; exact (ht k).trans (ha k)⟩
    | inr g =>
      obtain ⟨t, ot, ht⟩ := g
      have off := lit_off ho e (numL t)
      rw [backL, ot] at off
      exact ((ho _).2 off ((holds_maze one (game maze rd) _ _).2 ht)).elim

/-! ## A carved part is written -/

def bits : List Nat → List Bool
  | [] => []
  | x :: p => nz x :: bits p

theorem bits_way (f : Nat → Nat) : ∀ n, bits (way f n) = trace (fun k => nz (f k)) n
  | 0 => rfl
  | n + 1 => congrArg _ (bits_way f n)

/-- The maze of a rule for beginnings: door 0 writes a zero, every other door a one. -/
def ruleMaze (ok : List Bool → Bool) (p : List Nat) : Bool := ok [] && ok (onto (bits p) [])

theorem rule_way (ok : List Bool → Bool) (f : Nat → Nat) (n : Nat) : ok (onto (bits (way f n)) []) = ok (pre (fun k => nz (f k)) n) := by
  have e := onto_trace (fun k => nz (f k)) n 0
  rw [Nat.zero_add] at e
  rw [bits_way]; exact congrArg ok e

def asDoor : Bool → Nat
  | true => 1
  | false => 0

theorem nz_asDoor : ∀ b, nz (asDoor b) = b
  | true => rfl
  | false => rfl

theorem carved_is_written (ok : List Bool → Bool) (a : Branch) : Carved ok a ↔ Writes (ruleMaze ok) nz a :=
  ⟨fun h => ⟨fun k => asDoor (a k), fun n => and_both (h 0) ((rule_way ok _ (n + 1)).trans
      ((congrArg ok (pre_same (n + 1) fun k => nz_asDoor (a k))).trans (h (n + 1)))), fun k => nz_asDoor (a k)⟩,
   fun ⟨f, hf, ha⟩ n => match n with
    | 0 => (and_split (hf 0)).1
    | n + 1 => (congrArg ok (pre_same (n + 1) fun k => (ha k).symm)).trans ((rule_way ok f (n + 1)).symm.trans (and_split (hf n)).2)⟩

theorem written_gives_carved (ch : WrittenCH) : CarvedCH := fun ok =>
  match ch (ruleMaze ok) nz with
  | .inl ⟨e, he⟩ => .inl ⟨e, fun a ha => he a ((carved_is_written ok a).1 ha)⟩
  | .inr r => .inr (r.mono fun a => (carved_is_written ok a).2)

/-- **… and the dichotomy for the written parts decides every maze.** -/
theorem written_decides_mazes (ch : WrittenCH) : MazesDecided := carved_decides_mazes (written_gives_carved ch)

#print axioms stronger_splits
#print axioms written_from_guide
#print axioms carved_is_written
#print axioms written_decides_mazes

end VRCycle.Continuum.ByRule.Written
