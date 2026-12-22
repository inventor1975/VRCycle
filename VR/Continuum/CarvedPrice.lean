-- VR/Continuum/CarvedPrice.lean
-- The other half of the price of the continuum hypothesis for the CARVED (closed) parts: an act that answers every maze is enough.
--   `ByRule.carved_decides_mazes`: the dichotomy decides every maze.    `carved_from_guide` (here): deciding mazes gives the dichotomy.
-- The proof has no ordinals.  Nodes are compared by how long forks can be kept above them: `Sim t u` says that `u` can answer every
-- fork above `t`, for ever.  This is a maze question; the comparison is reflexive, transitive and total.  Either a perfect tree
-- grows inside the part, or every branch from some node on turns to the side that keeps forks longer — and then the nodes list it.
-- NOT CLAIMED: novelty (perfect set theorem and the hyperjump are standard); the road without ordinals was not searched for elsewhere.
-- Prediction frozen first: notes_limits/PREDICTION_CH_BY_RULE_20261222.md, the addendum.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Continuum.ByRule
import VR.Continuum.Spread

namespace VRCycle.Continuum.ByRule

open VRCycle.Continuum (Branch walk encodeNode decodeNode decodeNode_encodeNode)

set_option genInjectivity false

/-- An act that answers every maze. -/
def Guides (o : (List Nat → Bool) → Bool) : Prop := ∀ m, (o m = true → Endless m) ∧ (o m = false → ¬ Endless m)

/-! ## Small things about `Bool` -/

theorem and_split : ∀ {x y : Bool}, (x && y) = true → x = true ∧ y = true
  | true, _, h => ⟨rfl, h⟩
  | false, _, h => Bool.noConfusion h

theorem and_both : ∀ {x y : Bool}, x = true → y = true → (x && y) = true
  | true, _, _, h => h
  | false, _, h, _ => Bool.noConfusion h

theorem or_split : ∀ {x y : Bool}, (x || y) = true → x = true ∨ y = true
  | true, _, _ => .inl rfl
  | false, _, h => .inr h

theorem or_left : ∀ {x y : Bool}, x = true → (x || y) = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem or_right : ∀ {x y : Bool}, y = true → (x || y) = true
  | true, _, _ => rfl
  | false, _, h => h

theorem not_true : ∀ {x : Bool}, (!x) = true → x = false
  | true, h => Bool.noConfusion h
  | false, _ => rfl

theorem not_false' : ∀ {x : Bool}, x = false → (!x) = true
  | true, h => Bool.noConfusion h
  | false, _ => rfl

theorem tf {x : Bool} (h : x = true) (h' : x = false) : False := Bool.noConfusion (h.symm.trans h')

/-- If `c` then `x`. -/
def imp : Bool → Bool → Bool
  | true, x => x
  | false, _ => true

theorem imp_elim : ∀ {c x : Bool}, imp c x = true → c = true → x = true
  | true, _, h, _ => h
  | false, _, _, h => Bool.noConfusion h

theorem imp_intro : ∀ {c x : Bool}, (c = true → x = true) → imp c x = true
  | true, _, h => h rfl
  | false, _, _ => rfl

/-! ## "There is an `F` passing every check" is a maze

A check reads finitely many values of `F`, each question depending on the answers before. -/

inductive Ask where
  | say : Bool → Ask
  | ask : Nat → (Nat → Ask) → Ask

def Ask.run (F : Nat → Nat) : Ask → Bool
  | say b => b
  | ask i k => (k (F i)).run F

/-- Entry `i` of a finite way (newest first), if it is there. -/
def look : List Nat → Nat → Option Nat
  | [], _ => none
  | v :: p, i => if i = p.length then some v else look p i

/-- The check on a finite way; a question with no answer yet passes. -/
def Ask.runOn (p : List Nat) : Ask → Bool
  | say b => b
  | ask i k => match look p i with
    | none => true
    | some v => (k v).runOn p

def allBelow (b : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => b n && allBelow b n

def checks (c : Nat → Ask) (p : List Nat) : Bool := allBelow (fun n => (c n).runOn p) p.length

theorem allBelow_of (b : Nat → Bool) (h : ∀ n, b n = true) : ∀ n, allBelow b n = true
  | 0 => rfl
  | n + 1 => and_both (h n) (allBelow_of b h n)

theorem allBelow_at (b : Nat → Bool) : ∀ n, allBelow b n = true → ∀ k, k < n → b k = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | .inl l => allBelow_at b n (and_split h).2 k l
    | .inr e => by rw [e]; exact (and_split h).1

theorem way_length (F : Nat → Nat) : ∀ n, (way F n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (way_length F n)

theorem look_way (F : Nat → Nat) (i : Nat) : ∀ n, i < n → look (way F n) i = some (F i)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
      show (if i = (way F n).length then some (F n) else look (way F n) i) = some (F i)
      rw [way_length F n]
      by_cases e : i = n
      · rw [if_pos e, e]
      · rw [if_neg e]; exact look_way F i n (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e)

theorem look_way_or (F : Nat → Nat) (i : Nat) : ∀ n, look (way F n) i = none ∨ look (way F n) i = some (F i)
  | 0 => .inl rfl
  | n + 1 => by
      show (if i = (way F n).length then some (F n) else look (way F n) i) = none ∨
        (if i = (way F n).length then some (F n) else look (way F n) i) = some (F i)
      rw [way_length F n]
      by_cases e : i = n
      · rw [if_pos e, e]; exact .inr rfl
      · rw [if_neg e]; exact look_way_or F i n

theorem runOn_way (F : Nat → Nat) (n : Nat) : ∀ q : Ask, q.run F = true → q.runOn (way F n) = true
  | .say _, h => h
  | .ask i k, h => by
      unfold Ask.runOn
      cases look_way_or F i n with
      | inl e => rw [e]
      | inr e => rw [e]; exact runOn_way F n (k (F i)) h

theorem run_of_way (F : Nat → Nat) : ∀ q : Ask, ∃ N, ∀ n, N ≤ n → q.runOn (way F n) = true → q.run F = true
  | .say _ => ⟨0, fun _ _ h => h⟩
  | .ask i k => match run_of_way F (k (F i)) with
    | ⟨N, hN⟩ => ⟨N + (i + 1), fun n hn h => hN n (Nat.le_trans (Nat.le_add_right _ _) hn) (by
        unfold Ask.runOn at h
        rw [look_way F i n (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_trans (Nat.le_add_left _ _) hn))] at h
        exact h)⟩

/-- **The question is a maze.** -/
theorem checks_maze (c : Nat → Ask) : Endless (checks c) ↔ ∃ F, ∀ n, (c n).run F = true :=
  ⟨fun ⟨F, h⟩ => ⟨F, fun n => match run_of_way F (c n) with
      | ⟨N, hN⟩ => hN (N + n + 1) (Nat.le_trans (Nat.le_add_right N n) (Nat.le_succ _))
          (allBelow_at _ _ (h (N + n)) n (by rw [way_length]; exact Nat.lt_succ_of_le (Nat.le_add_left n N)))⟩,
   fun ⟨F, h⟩ => ⟨F, fun n => allBelow_of _ (fun k => runOn_way F (n + 1) (c k) (h k)) _⟩⟩

/-! ## Numbers for pairs, and for places in the comparison -/

def down : Nat → Nat → Nat → Nat
  | 0, _, n => n
  | j + 1, i, n => down j (i + 1) n + 1

def row : Nat → Nat
  | 0 => 0
  | i + 1 => down i 0 (row i) + 1

theorem down_spec : ∀ (j i n : Nat), pair n = (i + j, 0) → pair (down j i n) = (i, j)
  | 0, _, _, h => h
  | j + 1, i, n, h => congrArg next (down_spec j (i + 1) n (h.trans (congrArg (·, 0) (Nat.succ_add i j).symm)))

theorem row_spec : ∀ i, pair (row i) = (i, 0)
  | 0 => rfl
  | i + 1 => congrArg next (down_spec i 0 (row i) ((row_spec i).trans (congrArg (·, 0) (Nat.zero_add i).symm)))

/-- The number of the pair `(i, j)`. -/
def num (i j : Nat) : Nat := down j i (row (i + j))

theorem pair_num (i j : Nat) : pair (num i j) = (i, j) := down_spec j i _ (row_spec (i + j))

/-- A node: its digits, newest first. -/
abbrev Node := List Bool

def ix (t u : Node) (k : Nat) : Nat := num (num (encodeNode t) (encodeNode u)) k
def unL (n : Nat) : Node := decodeNode (pair (pair n).1).1
def unR (n : Nat) : Node := decodeNode (pair (pair n).1).2
def unK (n : Nat) : Nat := (pair n).2

theorem unL_ix (t u : Node) (k : Nat) : unL (ix t u k) = t := by
  unfold unL ix; rw [pair_num]; show decodeNode (pair (num _ _)).1 = t; rw [pair_num]; exact decodeNode_encodeNode t
theorem unR_ix (t u : Node) (k : Nat) : unR (ix t u k) = u := by
  unfold unR ix; rw [pair_num]; show decodeNode (pair (num _ _)).2 = u; rw [pair_num]; exact decodeNode_encodeNode u
theorem unK_ix (t u : Node) (k : Nat) : unK (ix t u k) = k := by unfold unK ix; rw [pair_num]

/-! ## Keeping forks -/

/-- The side `i` of the fork that stands `v` above `t`. -/
def kid (t v : Node) (i : Bool) : Node := i :: (v ++ t)

/-- `v` above `t` there is a fork with both sides alive. -/
def fork' (al : Node → Bool) (t v : Node) : Bool := al (kid t v false) && al (kid t v true)

/-- `w` answers the fork `v`: it is a fork above `u`, and each of its sides is related to some side of `v`. -/
def answer (al : Node → Bool) (R : Node → Node → Bool) (t u v w : Node) : Bool :=
  fork' al u w && ((R (kid t v false) (kid u w false) || R (kid t v true) (kid u w false)) &&
    (R (kid t v false) (kid u w true) || R (kid t v true) (kid u w true)))

theorem answer_elim {al : Node → Bool} {R : Node → Node → Bool} {t u v w : Node} (h : answer al R t u v w = true) :
    fork' al u w = true ∧ ∀ j, ∃ i, R (kid t v i) (kid u w j) = true := by
  have h1 := and_split h
  have h2 := and_split h1.2
  refine ⟨h1.1, fun j => ?_⟩
  cases j with
  | false => exact (or_split h2.1).elim (fun e => ⟨_, e⟩) fun e => ⟨_, e⟩
  | true => exact (or_split h2.2).elim (fun e => ⟨_, e⟩) fun e => ⟨_, e⟩

theorem answer_intro {al : Node → Bool} {R : Node → Node → Bool} {t u v w : Node} (h : fork' al u w = true)
    (h' : ∀ j, ∃ i, R (kid t v i) (kid u w j) = true) : answer al R t u v w = true := by
  have side : ∀ j, (R (kid t v false) (kid u w j) || R (kid t v true) (kid u w j)) = true := fun j =>
    match h' j with
    | ⟨false, e⟩ => or_left e
    | ⟨true, e⟩ => or_right e
  exact and_both h (and_both (side false) (side true))

theorem answer_congr {al : Node → Bool} {R R' : Node → Node → Bool} (h : ∀ a b, R a b = R' a b) (t u v w : Node) :
    answer al R t u v w = answer al R' t u v w := by
  unfold answer; rw [h, h, h, h]

/-- `f` answers every fork, and the answers stay inside `R`. -/
def Keeps (al al' : Node → Bool) (R : Node → Node → Bool) (f : Node → Node → Node → Node) : Prop :=
  ∀ t u v, (R t u && fork' al t v) = true → answer al' R t u v (f t u v) = true

/-- **`u` can answer every fork above `t`, for ever.** -/
def Sim (al al' : Node → Bool) (t u : Node) : Prop := ∃ R f, Keeps al al' R f ∧ R t u = true

/-! ### `Sim` is a maze question -/

def nz : Nat → Bool
  | 0 => false
  | _ + 1 => true

def when : Bool → Ask → Ask
  | true, q => q
  | false, _ => .say true

theorem run_when (F : Nat → Nat) (q : Ask) : ∀ c, (when c q).run F = imp c (q.run F)
  | true => rfl
  | false => rfl

def simCheck (al al' : Node → Bool) (t u : Node) (k : Nat) : Ask :=
  .ask (ix t u 0) fun x => when (nz x && fork' al t (decodeNode k)) <|
    .ask (ix t u (k + 1)) fun l =>
    .ask (ix (kid t (decodeNode k) false) (kid u (decodeNode l) false) 0) fun a =>
    .ask (ix (kid t (decodeNode k) true) (kid u (decodeNode l) false) 0) fun b =>
    .ask (ix (kid t (decodeNode k) false) (kid u (decodeNode l) true) 0) fun c =>
    .ask (ix (kid t (decodeNode k) true) (kid u (decodeNode l) true) 0) fun d =>
    .say (fork' al' u (decodeNode l) && ((nz a || nz b) && (nz c || nz d)))

theorem simCheck_run (al al' : Node → Bool) (F : Nat → Nat) (t u : Node) (k : Nat) :
    (simCheck al al' t u k).run F = imp (nz (F (ix t u 0)) && fork' al t (decodeNode k))
      (answer al' (fun a b => nz (F (ix a b 0))) t u (decodeNode k) (decodeNode (F (ix t u (k + 1))))) :=
  run_when F _ _

def simChecks (al al' : Node → Bool) (t u : Node) : Nat → Ask
  | 0 => .ask (ix t u 0) fun x => .say (nz x)
  | n + 1 => simCheck al al' (unL n) (unR n) (unK n)

/-- The table of a relation and its answers. -/
def table (R : Node → Node → Bool) (f : Node → Node → Node → Node) (t u : Node) : Nat → Nat
  | 0 => match R t u with
    | true => 1
    | false => 0
  | k + 1 => encodeNode (f t u (decodeNode k))

theorem nz_table (R : Node → Node → Bool) (f : Node → Node → Node → Node) (t u : Node) : nz (table R f t u 0) = R t u := by
  unfold table; cases R t u <;> rfl

theorem sim_maze (al al' : Node → Bool) (t u : Node) : Endless (checks (simChecks al al' t u)) ↔ Sim al al' t u :=
  (checks_maze _).trans
    ⟨fun ⟨F, h⟩ => ⟨fun a b => nz (F (ix a b 0)), fun a b v => decodeNode (F (ix a b (encodeNode v + 1))), fun a b v hv => by
        have e : (simCheck al al' (unL (ix a b (encodeNode v))) (unR (ix a b (encodeNode v))) (unK (ix a b (encodeNode v)))).run F
          = true := h (ix a b (encodeNode v) + 1)
        rw [unL_ix, unR_ix, unK_ix, simCheck_run, decodeNode_encodeNode] at e
        exact imp_elim e hv, h 0⟩,
     fun ⟨R, f, hK, h0⟩ => ⟨fun n => table R f (unL n) (unR n) (unK n), fun n => by
        have at' : ∀ a b k, table R f (unL (ix a b k)) (unR (ix a b k)) (unK (ix a b k)) = table R f a b k := fun a b k => by
          rw [unL_ix, unR_ix, unK_ix]
        have r : ∀ a b, nz (table R f (unL (ix a b 0)) (unR (ix a b 0)) (unK (ix a b 0))) = R a b := fun a b =>
          (congrArg nz (at' a b 0)).trans (nz_table R f a b)
        cases n with
        | zero => exact (r t u).trans h0
        | succ n =>
          show (simCheck al al' (unL n) (unR n) (unK n)).run _ = true
          rw [simCheck_run]
          refine imp_intro fun hv => ?_
          have hv' : (R (unL n) (unR n) && fork' al (unL n) (decodeNode (unK n))) = true := by rw [← r (unL n) (unR n)]; exact hv
          have w : decodeNode (table R f (unL (ix (unL n) (unR n) (unK n + 1))) (unR (ix (unL n) (unR n) (unK n + 1)))
              (unK (ix (unL n) (unR n) (unK n + 1)))) = f (unL n) (unR n) (decodeNode (unK n)) := by
            rw [at']; exact decodeNode_encodeNode _
          exact (answer_congr r _ _ _ _).trans ((congrArg _ w).trans (hK _ _ _ hv'))⟩⟩

/-! ## What an act answering mazes can do -/

/-- One step of the search: past `i`, where the lamp is off. -/
def Off (b : Nat → Bool) (j i : Nat) : Prop := j = i + 1 ∧ b i = false

theorem off_acc (b : Nat → Bool) : ∀ n, Acc (Off b) n → Acc (Off b) 0
  | 0, h => h
  | n + 1, h => off_acc b n (.intro n fun j e => by rw [e.1]; exact h)

noncomputable def searchFrom (b : Nat → Bool) (i : Nat) (h : Acc (Off b) i) : {n // b n = true} :=
  Acc.rec (motive := fun _ _ => {n // b n = true})
    (fun i _ ih => match e : b i with
      | true => ⟨i, e⟩
      | false => ih (i + 1) ⟨rfl, e⟩) h

theorem lit_acc {b : Nat → Bool} : (∃ n, b n = true) → Acc (Off b) 0 :=
  fun ⟨n, h⟩ => off_acc b n (.intro n fun _ e => (tf h e.2).elim)

section
variable (o : (List Nat → Bool) → Bool)

/-- Is some lamp on? -/
def lit (b : Nat → Bool) : Bool := o (lampMaze b)

variable {o} (ho : Guides o)
include ho

theorem lit_on {b : Nat → Bool} (h : lit o b = true) : ∃ n, b n = true := match (ho _).1 h with
  | ⟨f, hf⟩ => ⟨f 0, hf 0⟩

theorem lit_of {b : Nat → Bool} (n : Nat) (h : b n = true) : lit o b = true := by
  cases e : lit o b with
  | true => rfl
  | false => exact ((ho _).2 e ⟨fun _ => n, lampMaze_const b n h⟩).elim

theorem lit_off {b : Nat → Bool} (h : lit o b = false) (n : Nat) : b n = false := by
  cases e : b n with
  | false => rfl
  | true => exact (tf (lit_of ho n e) h).elim

/-- The first lamp that is on, if some lamp is on. -/
theorem choices {X : Type} (b : X → Nat → Bool) : ∃ f : X → Nat, ∀ x, (∃ n, b x n = true) → b x (f x) = true :=
  ⟨fun x => match e : lit o (b x) with
      | true => (searchFrom (b x) 0 (lit_acc (lit_on ho e))).1
      | false => 0,
   fun x ⟨n, h⟩ => by
      show b x (match e : lit o (b x) with
        | true => (searchFrom (b x) 0 (lit_acc (lit_on ho e))).1
        | false => 0) = true
      split
      · exact (searchFrom (b x) 0 _).2
      · next e => exact (tf (lit_of ho n h) e).elim⟩

/-- To show `Sim`, it is enough to be able to answer each fork once inside a decidable relation. -/
theorem sim_by {al al' : Node → Bool} (R : Node → Node → Bool)
    (h : ∀ t u v, R t u = true → fork' al t v = true → ∃ w, answer al' R t u v w = true) {t u : Node} (h0 : R t u = true) :
    Sim al al' t u :=
  match choices ho (fun (x : Node × Node × Node) n => answer al' R x.1 x.2.1 x.2.2 (decodeNode n)) with
  | ⟨f, hf⟩ => ⟨R, fun t u v => decodeNode (f (t, u, v)), fun t u v hv =>
      match h t u v (and_split hv).1 (and_split hv).2 with
      | ⟨w, hw⟩ => hf (t, u, v) ⟨encodeNode w, by
          show answer al' R t u v (decodeNode (encodeNode w)) = true
          rw [decodeNode_encodeNode]; exact hw⟩, h0⟩

omit ho in
theorem sim_step {al al' : Node → Bool} {t u : Node} : Sim al al' t u → ∀ v, fork' al t v = true →
    ∃ w, fork' al' u w = true ∧ ∀ j, ∃ i, Sim al al' (kid t v i) (kid u w j) :=
  fun ⟨R, f, hK, h0⟩ v hv =>
    have a := answer_elim (hK t u v (and_both h0 hv))
    ⟨_, a.1, fun j => match a.2 j with
      | ⟨i, hi⟩ => ⟨i, R, f, hK, hi⟩⟩

variable (o) in
omit ho in
/-- The comparison, answered. -/
def cmp (al : Node → Bool) (t u : Node) : Bool := o (checks (simChecks al al t u))

variable {al : Node → Bool}

theorem cmp_on {t u : Node} (h : cmp o al t u = true) : Sim al al t u := (sim_maze _ _ _ _).1 ((ho _).1 h)

theorem cmp_of {t u : Node} (h : Sim al al t u) : cmp o al t u = true := by
  cases e : cmp o al t u with
  | true => rfl
  | false => exact ((ho _).2 e ((sim_maze _ _ _ _).2 h)).elim

omit ho in
def sameNode : Node → Node → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | true :: t, true :: u => sameNode t u
  | false :: t, false :: u => sameNode t u
  | true :: _, false :: _ => false
  | false :: _, true :: _ => false

omit ho in
theorem sameNode_refl : ∀ t, sameNode t t = true
  | [] => rfl
  | true :: t => sameNode_refl t
  | false :: t => sameNode_refl t

omit ho in
theorem sameNode_eq : ∀ t u, sameNode t u = true → t = u
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | true :: t, true :: u, h => congrArg _ (sameNode_eq t u h)
  | false :: t, false :: u, h => congrArg _ (sameNode_eq t u h)
  | true :: _, false :: _, h => Bool.noConfusion h
  | false :: _, true :: _, h => Bool.noConfusion h

theorem sim_refl (t : Node) : Sim al al t t :=
  sim_by ho sameNode (fun t u v h hv => by
    have e := sameNode_eq t u h
    subst e
    exact ⟨v, answer_intro hv fun j => ⟨j, sameNode_refl _⟩⟩) (sameNode_refl t)

theorem sim_trans {t u z : Node} (h : Sim al al t u) (h' : Sim al al u z) : Sim al al t z := by
  have mk : ∀ {t u z}, Sim al al t u → Sim al al u z →
      lit o (fun n => cmp o al t (decodeNode n) && cmp o al (decodeNode n) z) = true := fun {t u z} h h' =>
    lit_of ho (encodeNode u) (by
      show (cmp o al t (decodeNode (encodeNode u)) && cmp o al (decodeNode (encodeNode u)) z) = true
      rw [decodeNode_encodeNode]; exact and_both (cmp_of ho h) (cmp_of ho h'))
  refine sim_by ho (fun t z => lit o fun n => cmp o al t (decodeNode n) && cmp o al (decodeNode n) z) (fun t z v h hv => ?_) (mk h h')
  obtain ⟨n, hn⟩ := lit_on ho h
  obtain ⟨w, hw, a⟩ := sim_step (cmp_on ho (and_split hn).1) v hv
  obtain ⟨w', hw', a'⟩ := sim_step (cmp_on ho (and_split hn).2) w hw
  exact ⟨w', answer_intro hw' fun k => match a' k with
    | ⟨j, hj⟩ => match a j with
      | ⟨i, hi⟩ => ⟨i, mk hi hj⟩⟩

/-- Answering each fork once by `Sim` is `Sim`. -/
theorem sim_fold {t u : Node} (h : ∀ v, fork' al t v = true → ∃ w, fork' al u w = true ∧ ∀ j, ∃ i, Sim al al (kid t v i) (kid u w j)) :
    Sim al al t u := by
  refine sim_by ho (fun a b => cmp o al a b || (sameNode a t && sameNode b u)) (fun a b v hab hv => ?_)
    (or_right (and_both (sameNode_refl t) (sameNode_refl u)))
  have go : ∃ w, fork' al b w = true ∧ ∀ j, ∃ i, Sim al al (kid a v i) (kid b w j) := by
    cases or_split hab with
    | inl s => exact sim_step (cmp_on ho s) v hv
    | inr e =>
      have ea := sameNode_eq _ _ (and_split e).1
      have eb := sameNode_eq _ _ (and_split e).2
      subst ea; subst eb; exact h v hv
  obtain ⟨w, hw, a⟩ := go
  exact ⟨w, answer_intro hw fun j => match a j with
    | ⟨i, hi⟩ => ⟨i, or_left (cmp_of ho hi)⟩⟩

/-- **The comparison is total.** -/
theorem sim_total {t u : Node} (h : cmp o al t u = false) : Sim al al u t := by
  refine sim_by ho (fun a b => !cmp o al b a) (fun a b v hab hv => ?_) (not_false' h)
  -- `b` against `a` failed; the fork `v` above `a` has to be answered above `b`
  cases e : lit o (fun n => answer al (fun a b => !cmp o al b a) a b v (decodeNode n)) with
  | true => exact match lit_on ho e with | ⟨n, hn⟩ => ⟨_, hn⟩
  | false =>
    refine (tf (cmp_of ho (sim_fold ho fun w hw => ⟨v, hv, fun j => ?_⟩)) (not_true hab)).elim
    -- else some side of every fork `w` above `b` is under both sides of `v`
    have no : answer al (fun a b => !cmp o al b a) a b v w = false := by
      have := lit_off ho e (encodeNode w)
      rw [decodeNode_encodeNode] at this; exact this
    cases c0 : cmp o al (kid b w false) (kid a v j) with
    | true => exact ⟨false, cmp_on ho c0⟩
    | false =>
      cases c1 : cmp o al (kid b w true) (kid a v j) with
      | true => exact ⟨true, cmp_on ho c1⟩
      | false =>
        exact (tf (answer_intro hw fun i => ⟨j, by cases i with
          | false => exact not_false' c0
          | true => exact not_false' c1⟩) no).elim

/-! ## The list, when no perfect tree grows -/

variable (o) in
omit ho in
/-- Which side keeps forks longer. -/
def side (al : Node → Bool) (t : Node) : Bool :=
  match al (true :: t), al (false :: t) with
  | false, _ => false
  | true, false => true
  | true, true => !cmp o al (true :: t) (false :: t)

variable (o) in
omit ho in
def grow (al : Node → Bool) (t : Node) : Nat → Node
  | 0 => t
  | n + 1 => side o al (grow al t n) :: grow al t n

omit ho in
/-- Digit `k` of a node, oldest first. -/
def digit : Node → Nat → Bool
  | [], _ => false
  | b :: t, k => if k = t.length then b else digit t k

variable (o) in
omit ho in
/-- From the node `t` on, always to the side that keeps forks longer. -/
def follow (al : Node → Bool) (t : Node) : Branch := fun k => digit (grow o al t (k + 1)) k

omit ho in
/-- The first `n` digits of `a`, newest first. -/
def trace (a : Branch) : Nat → Node
  | 0 => []
  | n + 1 => a n :: trace a n

omit ho in
theorem trace_length (a : Branch) : ∀ n, (trace a n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (trace_length a n)

omit ho in
theorem digit_trace (a : Branch) (k : Nat) : ∀ n, k < n → digit (trace a n) k = a k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
      show (if k = (trace a n).length then a n else digit (trace a n) k) = a k
      rw [trace_length a n]
      by_cases e : k = n
      · rw [if_pos e, e]
      · rw [if_neg e]; exact digit_trace a k n (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e)

omit ho in
theorem trace_above (a : Branch) (n : Nat) : ∀ j, ∃ v, trace a (j + n) = v ++ trace a n
  | 0 => ⟨[], by rw [Nat.zero_add]; rfl⟩
  | j + 1 => match trace_above a n j with
    | ⟨v, h⟩ => ⟨a (j + n) :: v, by rw [Nat.succ_add]; exact congrArg _ h⟩

variable (o) in
omit ho in
/-- Above `t` there is a fork both of whose sides keep forks as long as `s`. -/
def over (al : Node → Bool) (s t : Node) : Bool :=
  lit o fun n => fork' al t (decodeNode n) && (cmp o al s (kid t (decodeNode n) false) && cmp o al s (kid t (decodeNode n) true))

theorem over_of {s t v : Node} (h : fork' al t v = true) (h' : ∀ i, Sim al al s (kid t v i)) : over o al s t = true :=
  lit_of ho (encodeNode v) (by
    show (fork' al t (decodeNode (encodeNode v)) && (cmp o al s (kid t (decodeNode (encodeNode v)) false) &&
      cmp o al s (kid t (decodeNode (encodeNode v)) true))) = true
    rw [decodeNode_encodeNode]; exact and_both h (and_both (cmp_of ho (h' false)) (cmp_of ho (h' true))))

theorem over_on {s t : Node} (h : over o al s t = true) : ∃ v, fork' al t v = true ∧ ∀ i, Sim al al s (kid t v i) :=
  match lit_on ho h with
  | ⟨n, hn⟩ => ⟨decodeNode n, (and_split hn).1, fun i => cmp_on ho (match i with
      | false => (and_split (and_split hn).2).1
      | true => (and_split (and_split hn).2).2)⟩

/-- Where nothing on the way is over by a fork, the branch turns to the longer side. -/
theorem side_right {a : Branch} (alive : ∀ n, al (trace a n) = true) {n : Nat}
    (h : ∀ m, over o al (trace a m) (trace a n) = false) (j : Nat) : side o al (trace a (j + n)) = a (j + n) := by
  obtain ⟨v, hv⟩ := trace_above a n j
  have here : al (a (j + n) :: trace a (j + n)) = true := alive (j + n + 1)
  -- the other side does not keep forks as long
  have less : ∀ d, d = !(a (j + n)) → al (d :: trace a (j + n)) = true →
      cmp o al (a (j + n) :: trace a (j + n)) (d :: trace a (j + n)) = false := fun d hd ad => by
    cases c : cmp o al (a (j + n) :: trace a (j + n)) (d :: trace a (j + n)) with
    | false => rfl
    | true =>
      refine (tf (over_of ho (s := trace a (j + n + 1)) (v := v) ?_ fun i => ?_) (h (j + n + 1))).elim
      · unfold fork' kid; rw [← hv]
        cases ea : a (j + n) with
        | true => rw [ea] at hd here; rw [hd] at ad; exact and_both ad here
        | false => rw [ea] at hd here; rw [hd] at ad; exact and_both here ad
      · show Sim al al (a (j + n) :: trace a (j + n)) (kid (trace a n) v i)
        unfold kid; rw [← hv]
        by_cases ei : i = a (j + n)
        · rw [ei]; exact sim_refl ho _
        · have ed : i = d := by
            rw [hd]
            cases i <;> cases ea : a (j + n)
            · exact (ei ea.symm).elim
            · rfl
            · rfl
            · exact (ei ea.symm).elim
          rw [ed]; exact cmp_on ho c
  generalize a (j + n) = x at here less ⊢
  generalize trace a (j + n) = t at here less ⊢
  unfold side
  cases x with
  | true =>
    rw [here]
    cases e : al (false :: t) with
    | false => rfl
    | true => exact not_false' (less false rfl e)
  | false =>
    rw [here]
    cases e : al (true :: t) with
    | false => rfl
    | true =>
      show (!cmp o al (true :: t) (false :: t)) = false
      rw [cmp_of ho (sim_total ho (less true rfl e))]; rfl

theorem follow_right {a : Branch} (alive : ∀ n, al (trace a n) = true) {n : Nat}
    (h : ∀ m, over o al (trace a m) (trace a n) = false) : Same (follow o al (trace a n)) a := fun k => by
  have g : ∀ j, grow o al (trace a n) j = trace a (j + n) := fun j => by
    induction j with
    | zero => rw [Nat.zero_add]; rfl
    | succ j ih =>
      show side o al (grow o al (trace a n) j) :: grow o al (trace a n) j = _
      rw [ih, side_right ho alive h j, Nat.succ_add]; rfl
  show digit (grow o al (trace a n) (k + 1)) k = a k
  rw [g]; exact digit_trace a k _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right _ _))

omit ho in
/-- Everywhere alive. -/
def full : Node → Bool := fun _ => true

/-- If the overtaking never stops along a branch, a perfect tree grows. -/
theorem perfect_grows {a : Branch} (h : ∀ n, ∃ m, over o al (trace a m) (trace a n) = true) : Sim full al [] [] := by
  refine sim_by ho (fun _ t => lit o fun n => cmp o al (trace a n) t) (fun x t v hx _ => ?_) (lit_of ho 0 (cmp_of ho (sim_refl ho [])))
  obtain ⟨n, hn⟩ := lit_on ho hx
  obtain ⟨m, hm⟩ := h n
  obtain ⟨v', hv', b⟩ := over_on ho hm
  obtain ⟨w, hw, c⟩ := sim_step (cmp_on ho hn) v' hv'
  exact ⟨w, answer_intro hw fun j => match c j with
    | ⟨i, hi⟩ => ⟨false, lit_of ho m (cmp_of ho (sim_trans ho (b i) hi))⟩⟩

/-- **With no perfect tree, the nodes list every branch that stays alive.** -/
theorem listed_or_grows (a : Branch) (alive : ∀ n, al (trace a n) = true) :
    (∃ t, Same (follow o al t) a) ∨ Sim full al [] [] := by
  cases e : lit o (fun n => !lit o fun m => over o al (trace a m) (trace a n)) with
  | true =>
    obtain ⟨n, hn⟩ := lit_on ho e
    exact .inl ⟨trace a n, follow_right ho alive fun m => lit_off ho (not_true hn) m⟩
  | false =>
    refine .inr (perfect_grows ho (a := a) fun n => ?_)
    cases c : lit o (fun m => over o al (trace a m) (trace a n)) with
    | true => exact lit_on ho c
    | false => exact (tf (not_false' c) (lit_off ho e n)).elim

end

/-! ## A perfect tree that grows is room for all the branches -/

/-- `r` turned over onto `l`. -/
def onto : List Bool → List Bool → List Bool
  | [], l => l
  | b :: r, l => onto r (b :: l)

/-- The rule read on nodes (newest digit first), with all the beginnings asked. -/
def alive (ok : List Bool → Bool) : Node → Bool
  | [] => ok []
  | b :: t => ok (onto (b :: t) []) && alive ok t

theorem alive_ok (ok : List Bool → Bool) : ∀ t, alive ok t = true → ok (onto t []) = true
  | [], h => h
  | _ :: _, h => (and_split h).1

theorem alive_below (ok : List Bool → Bool) : ∀ cur r, alive ok (onto cur r) = true → alive ok r = true
  | [], _, h => h
  | _ :: cur, _, h => (and_split (alive_below ok cur _ h)).2

theorem onto_onto (t : List Bool) : ∀ w l, onto (onto w l) t = onto l (w ++ t)
  | [], _ => rfl
  | b :: w, l => onto_onto t w (b :: l)

def shift (a : Branch) : Nat → Branch
  | 0 => a
  | n + 1 => fun k => shift a n (k + 1)

theorem shift_at (a : Branch) : ∀ n k, shift a n k = a (k + n)
  | 0, _ => rfl
  | n + 1, k => (shift_at a n (k + 1)).trans (congrArg a (Nat.succ_add k n))

theorem onto_trace (a : Branch) : ∀ n m, onto (trace a n) (pre (shift a n) m) = pre a (m + n)
  | 0, _ => rfl
  | n + 1, m => by
      have e : a n = shift a n 0 := ((shift_at a n 0).trans (congrArg a (Nat.zero_add n))).symm
      show onto (trace a n) (a n :: pre (shift a (n + 1)) m) = _
      rw [e]
      exact (onto_trace a n (m + 1)).trans (congrArg (pre a) (Nat.succ_add m n))

theorem carved_alive {ok : List Bool → Bool} {a : Branch} (h : Carved ok a) : ∀ n, alive ok (trace a n) = true
  | 0 => h 0
  | n + 1 => and_both (by
      have e := onto_trace a (n + 1) 0
      rw [Nat.zero_add] at e
      exact (congrArg ok e).trans (h (n + 1))) (carved_alive h n)

/-- `r` and then the first `n` digits of `b`. -/
def run (b : Branch) : Nat → Node → Node
  | 0, r => r
  | n + 1, r => run (fun k => b (k + 1)) n (b 0 :: r)

theorem onto_run : ∀ (n : Nat) (b : Branch) (r : Node), onto (run b n r) [] = onto r (pre b n)
  | 0, _, _ => rfl
  | n + 1, b, r => onto_run n (fun k => b (k + 1)) (b 0 :: r)

/-- Where the growing stands after the choices `s`. -/
def spot (R : Node → Node → Bool) (f : Node → Node → Node → Node) : List Bool → Node × Node
  | [] => ([], [])
  | c :: s =>
    let p := spot R f s
    let u := kid p.2 (f p.1 p.2 []) c
    (match R (kid p.1 [] false) u with
      | true => kid p.1 [] false
      | false => kid p.1 [] true, u)

section
variable {ok : List Bool → Bool} {R : Node → Node → Bool} {f : Node → Node → Node → Node}

theorem spot_in (h : Keeps full (alive ok) R f) (h0 : R [] [] = true) : ∀ s, R (spot R f s).1 (spot R f s).2 = true
  | [] => h0
  | c :: s => by
      have a := (answer_elim (h _ _ [] (and_both (spot_in h h0 s) rfl))).2 c
      show R (match R (kid (spot R f s).1 [] false) (kid (spot R f s).2 (f (spot R f s).1 (spot R f s).2 []) c) with
        | true => kid (spot R f s).1 [] false
        | false => kid (spot R f s).1 [] true) (kid (spot R f s).2 (f (spot R f s).1 (spot R f s).2 []) c) = true
      cases e : R (kid (spot R f s).1 [] false) (kid (spot R f s).2 (f (spot R f s).1 (spot R f s).2 []) c) with
      | true => exact e
      | false => exact match a with
        | ⟨false, x⟩ => (tf x e).elim
        | ⟨true, x⟩ => x

/-- The forced segment after the choices `s`. -/
def segment (R : Node → Node → Bool) (f : Node → Node → Node → Node) (s : List Bool) : List Bool :=
  onto (f (spot R f s).1 (spot R f s).2 []) []

theorem walk_alive (h : Keeps full (alive ok) R f) (h0 : R [] [] = true) : ∀ (n : Nat) (s cur : List Bool) (r : Node) (a : Branch),
    onto cur r = f (spot R f s).1 (spot R f s).2 [] ++ (spot R f s).2 →
    alive ok (run (walk (segment R f) s cur a) n r) = true
  | 0, s, cur, r, _, e => by
      have k := (answer_elim (h _ _ [] (and_both (spot_in h h0 s) rfl))).1
      exact alive_below ok cur r (by rw [e]; exact (and_split (and_split k).1).2)
  | n + 1, s, _ :: cur, r, a, e => walk_alive h h0 n s cur (_ :: r) a e
  | n + 1, s, [], r, a, e =>
      walk_alive h h0 n (a 0 :: s) (segment R f (a 0 :: s)) (a 0 :: r) (fun k => a (k + 1)) (by
        have e' : r = f (spot R f s).1 (spot R f s).2 [] ++ (spot R f s).2 := e
        unfold segment
        rw [onto_onto]
        show _ ++ (a 0 :: r) = _ ++ kid (spot R f s).2 (f (spot R f s).1 (spot R f s).2 []) (a 0)
        rw [e']; rfl)

theorem grown_roomy (ok : List Bool → Bool) : Sim full (alive ok) [] [] → Roomy (Carved ok) := fun ⟨R, f, h, h0⟩ =>
  (perfect_roomy (segment R f)).mono fun a ⟨c, hc⟩ n => by
    have w := alive_ok ok _ (walk_alive h h0 n [] (segment R f []) [] c (onto_onto _ _ _))
    rw [onto_run] at w
    exact (congrArg ok (pre_same n hc)).symm.trans w

end

/-- **An act that answers every maze gives the dichotomy for every carved part.** -/
theorem carved_from_guide {o : (List Nat → Bool) → Bool} (ho : Guides o) : CarvedCH := fun ok => by
  cases e : o (checks (simChecks full (alive ok) [] [])) with
  | true => exact .inr (grown_roomy ok ((sim_maze _ _ _ _).1 ((ho _).1 e)))
  | false =>
    refine .inl ⟨fun n => follow o (alive ok) (decodeNode n), fun a ha => ?_⟩
    cases listed_or_grows ho a (carved_alive ha) with
    | inl l => exact match l with
      | ⟨t, ht⟩ => ⟨encodeNode t, by
          show Same (follow o (alive ok) (decodeNode (encodeNode t))) a
          rw [decodeNode_encodeNode]; exact ht⟩
    | inr s => exact ((ho _).2 e ((sim_maze _ _ _ _).2 s)).elim

#print axioms checks_maze
#print axioms sim_maze
#print axioms sim_total
#print axioms carved_from_guide

end VRCycle.Continuum.ByRule
