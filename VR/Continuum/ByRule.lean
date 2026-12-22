-- VR/Continuum/ByRule.lean
-- The continuum hypothesis for the parts of the continuum given by a rule: what it costs depends on HOW the rule gives the part.
--
-- BUILT UP by acts (`Code`): nothing, one branch, a perfect tree by a rule, two parts together, infinitely many parts together.
--   * with finitely many acts "listed or roomy" is EARNED (`finite_dichotomy`);
--   * with infinitely many parts together it gives LPO (`built_gives_lpo`), and an act answering LPO's questions gives it back
--     (`built_from_oracle`): the price is LPO.
-- CARVED OUT by a rule that forbids beginnings (`Carved`, the closed parts):
--   * the dichotomy decides every maze with infinitely many doors at each turn: there is an endless way, or there is none
--     (`carved_decides_mazes`).  That gives LPO (`mazes_give_lpo`).  CITED: it is far above LPO.
--   * with choice the dichotomy is a theorem (Cantor–Bendixson): `VRClassical/Continuum/ByRule.lean`.
-- ARBITRARY parts: the excluded middle (`ch_gives_em` in `Hypothesis.lean`), and ZFC decides nothing (Gödel, Cohen; cited).
-- Deciding mazes is also ENOUGH for the carved dichotomy: `CarvedPrice.lean`.
-- NOT CLAIMED: novelty; the strength of the perfect set theorem is known in reverse mathematics.
-- Prediction frozen first: notes_limits/PREDICTION_CH_BY_RULE_20261222.md.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Continuum.Hypothesis

namespace VRCycle.Continuum.ByRule

open VRCycle.Continuum (Branch walk)

set_option genInjectivity false

/-! ## Listed, and roomy by an act -/

/-- The same branch, digit by digit. -/
def Same (a b : Branch) : Prop := ∀ n, a n = b n

/-- Some sequence passes through every member. -/
def ListedBy (S : Branch → Prop) (e : Nat → Branch) : Prop := ∀ a, S a → ∃ n, Same (e n) a
def Listed (S : Branch → Prop) : Prop := ∃ e, ListedBy S e

/-- An act putting all the branches into `S`: `reads a n` digits are enough for digit `n` of the image, and `sees a b k` is a place
where the images differ when the choices differ at `k`. -/
structure Puts (S : Branch → Prop) (g : Branch → Branch) (reads : Branch → Nat → Nat) (sees : Branch → Branch → Nat → Nat) :
    Prop where
  lands : ∀ a, S (g a)
  finite : ∀ a b n, (∀ k, k < reads a n → a k = b k) → g a n = g b n
  apart : ∀ a b k, a k ≠ b k → g a (sees a b k) ≠ g b (sees a b k)

def Roomy (S : Branch → Prop) : Prop := ∃ g reads sees, Puts S g reads sees

theorem Roomy.mono {S S' : Branch → Prop} (h : ∀ a, S a → S' a) : Roomy S → Roomy S' :=
  fun ⟨g, r, s, p⟩ => ⟨g, r, s, ⟨fun a => h _ (p.lands a), p.finite, p.apart⟩⟩

theorem ne_not : ∀ b : Bool, b = !b → False
  | true, h => Bool.noConfusion h
  | false, h => Bool.noConfusion h

/-- No sequence passes through all the branches. -/
theorem missed (e : Nat → Branch) : ∃ a : Branch, ∀ n, ¬ Same (e n) a := ⟨fun n => !(e n n), fun n h => ne_not _ (h n)⟩

/-! ## The perfect tree by a rule is roomy by an act -/

theorem walk_skip (seg : List Bool → List Bool) (s : List Bool) (a : Branch) :
    ∀ (cur : List Bool) (n : Nat), walk seg s cur a (n + cur.length) = walk seg s [] a n
  | [], _ => rfl
  | _ :: cur, n => walk_skip seg s a cur n

theorem walk_reads (seg : List Bool → List Bool) : ∀ (n : Nat) (s cur : List Bool) (a b : Branch),
    (∀ k, k < n + 1 → a k = b k) → walk seg s cur a n = walk seg s cur b n
  | 0, _, [], _, _, h => h 0 (Nat.succ_pos 0)
  | 0, _, _ :: _, _, _, _ => rfl
  | n + 1, s, [], a, b, h => by
      have h0 : a 0 = b 0 := h 0 (Nat.succ_pos _)
      show walk seg (a 0 :: s) (seg (a 0 :: s)) (fun k => a (k + 1)) n = walk seg (b 0 :: s) (seg (b 0 :: s)) (fun k => b (k + 1)) n
      rw [← h0]
      exact walk_reads seg n _ _ _ _ fun k hk => h (k + 1) (Nat.succ_lt_succ hk)
  | n + 1, s, _ :: cur, a, b, h => walk_reads seg n s cur a b fun k hk => h k (Nat.lt_succ_of_lt hk)

/-- Where the walks of `a` and `b` show a difference of the choices at `k`. -/
def walkSees (seg : List Bool → List Bool) : Nat → List Bool → List Bool → Branch → Branch → Nat
  | 0, _, cur, _, _ => cur.length
  | k + 1, s, cur, a, b => match a 0, b 0 with
    | true, true => walkSees seg k (true :: s) (seg (true :: s)) (fun n => a (n + 1)) (fun n => b (n + 1)) + 1 + cur.length
    | false, false => walkSees seg k (false :: s) (seg (false :: s)) (fun n => a (n + 1)) (fun n => b (n + 1)) + 1 + cur.length
    | true, false => cur.length
    | false, true => cur.length

theorem walk_at_fork (seg : List Bool → List Bool) (s cur : List Bool) (a : Branch) : walk seg s cur a cur.length = a 0 := by
  have h := walk_skip seg s a cur 0
  rw [Nat.zero_add] at h; exact h

theorem walk_past_fork (seg : List Bool → List Bool) (s cur : List Bool) (a : Branch) (n : Nat) (c : Bool) (h : a 0 = c) :
    walk seg s cur a (n + 1 + cur.length) = walk seg (c :: s) (seg (c :: s)) (fun k => a (k + 1)) n := by
  subst h; exact walk_skip seg s a cur (n + 1)

theorem walk_apart (seg : List Bool → List Bool) : ∀ (k : Nat) (s cur : List Bool) (a b : Branch), a k ≠ b k →
    walk seg s cur a (walkSees seg k s cur a b) ≠ walk seg s cur b (walkSees seg k s cur a b)
  | 0, s, cur, a, b, h => fun e => h ((walk_at_fork seg s cur a).symm.trans (e.trans (walk_at_fork seg s cur b)))
  | k + 1, s, cur, a, b, h => by
      have same : ∀ c, a 0 = c → b 0 = c →
          walk seg s cur a (walkSees seg k (c :: s) (seg (c :: s)) (fun n => a (n + 1)) (fun n => b (n + 1)) + 1 + cur.length) ≠
          walk seg s cur b (walkSees seg k (c :: s) (seg (c :: s)) (fun n => a (n + 1)) (fun n => b (n + 1)) + 1 + cur.length) :=
        fun c ha hb e => walk_apart seg k (c :: s) (seg (c :: s)) (fun n => a (n + 1)) (fun n => b (n + 1)) h
          ((walk_past_fork seg s cur a _ c ha).symm.trans (e.trans (walk_past_fork seg s cur b _ c hb)))
      have diff : a 0 ≠ b 0 → walk seg s cur a cur.length ≠ walk seg s cur b cur.length :=
        fun d e => d ((walk_at_fork seg s cur a).symm.trans (e.trans (walk_at_fork seg s cur b)))
      unfold walkSees
      cases ha : a 0 <;> cases hb : b 0
      · exact same false ha hb
      · exact diff fun e => Bool.noConfusion (ha.symm.trans (e.trans hb))
      · exact diff fun e => Bool.noConfusion (ha.symm.trans (e.trans hb))
      · exact same true ha hb

/-- The branches of the perfect tree of the rule `seg`. -/
def Perfect (seg : List Bool → List Bool) (a : Branch) : Prop := ∃ c, Same (walk seg [] (seg []) c) a

theorem perfect_roomy (seg : List Bool → List Bool) : Roomy (Perfect seg) :=
  ⟨walk seg [] (seg []), fun _ n => n + 1, fun a b k => walkSees seg k [] (seg []) a b,
    fun a => ⟨a, fun _ => rfl⟩, fun a b n h => walk_reads seg n _ _ a b h, fun a b k h => walk_apart seg k _ _ a b h⟩

theorem whole_walk : ∀ (n : Nat) (s : List Bool) (a : Branch), walk (fun _ => []) s [] a n = a n
  | 0, _, _ => rfl
  | n + 1, _, a => whole_walk n _ fun k => a (k + 1)

/-! ## Two sequences and infinitely many sequences in one -/

/-- The next pair along the diagonals. -/
def next : Nat × Nat → Nat × Nat
  | (0, j) => (j + 1, 0)
  | (i + 1, j) => (i, j + 1)

def pair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => next (pair n)

theorem pair_down : ∀ (j i : Nat), (∃ n, pair n = (i + j, 0)) → ∃ n, pair n = (i, j)
  | 0, _, h => h
  | j + 1, i, ⟨n, h⟩ =>
      match pair_down j (i + 1) ⟨n, h.trans (congrArg (·, 0) (Nat.succ_add i j).symm)⟩ with
      | ⟨m, e⟩ => ⟨m + 1, congrArg next e⟩

theorem pair_row : ∀ i : Nat, ∃ n, pair n = (i, 0)
  | 0 => ⟨0, rfl⟩
  | i + 1 =>
      match pair_row i with
      | ⟨n, h⟩ => match pair_down i 0 ⟨n, h.trans (congrArg (·, 0) (Nat.zero_add i).symm)⟩ with
        | ⟨m, e⟩ => ⟨m + 1, congrArg next e⟩

/-- Every pair is met. -/
theorem pair_all (i j : Nat) : ∃ n, pair n = (i, j) := pair_down j i (pair_row (i + j))

def merge (e : Nat → Nat → Branch) (n : Nat) : Branch := e (pair n).1 (pair n).2

theorem merge_lists {S : Nat → Branch → Prop} {e : Nat → Nat → Branch} (h : ∀ i, ListedBy (S i) (e i)) :
    ListedBy (fun a => ∃ i, S i a) (merge e) := fun a ⟨i, s⟩ =>
  match h i a s with
  | ⟨j, hj⟩ => match pair_all i j with
    | ⟨n, hn⟩ => ⟨n, by unfold merge; rw [hn]; exact hj⟩

/-! ## Built up by acts -/

/-- A part built by acts. -/
inductive Code where
  | nothing : Code
  | one : Branch → Code
  | perfect : (List Bool → List Bool) → Code
  | two : Code → Code → Code
  | many : (Nat → Code) → Code

def Code.Part : Code → Branch → Prop
  | nothing, _ => False
  | one b, a => Same b a
  | perfect seg, a => Perfect seg a
  | two c d, a => c.Part a ∨ d.Part a
  | many c, a => ∃ n, (c n).Part a

/-- Built without "infinitely many together". -/
def Code.Finite : Code → Prop
  | nothing => True
  | one _ => True
  | perfect _ => True
  | two c d => c.Finite ∧ d.Finite
  | many _ => False

/-- The sequence that a code offers for listing its part. -/
def Code.list : Code → Nat → Branch
  | nothing => fun _ _ => false
  | one b => fun _ => b
  | perfect _ => fun _ _ => false
  | two c d => merge fun i => match i with
    | 0 => c.list
    | _ + 1 => d.list
  | many c => merge fun i => (c i).list

theorem list_two {c d : Code} (hc : ListedBy c.Part c.list) (hd : ListedBy d.Part d.list) :
    ListedBy (c.two d).Part (c.two d).list := fun a s =>
  merge_lists (S := fun i => match i with | 0 => c.Part | _ + 1 => d.Part)
    (fun i => match i with | 0 => hc | _ + 1 => hd) a
    (s.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩)

/-- **Earned**: a part built by finitely many acts is listed or roomy. -/
theorem finite_dichotomy : ∀ c : Code, c.Finite → ListedBy c.Part c.list ∨ Roomy c.Part
  | .nothing, _ => .inl fun _ h => False.elim h
  | .one _, _ => .inl fun _ h => ⟨0, h⟩
  | .perfect seg, _ => .inr (perfect_roomy seg)
  | .two c d, h =>
      match finite_dichotomy c h.1, finite_dichotomy d h.2 with
      | .inr r, _ => .inr (r.mono fun _ => .inl)
      | .inl _, .inr r => .inr (r.mono fun _ => .inr)
      | .inl l, .inl l' => .inl (list_two l l')

/-- The dichotomy for all built parts. -/
def BuiltCH : Prop := ∀ c : Code, Listed c.Part ∨ Roomy c.Part

/-- The limited principle of omniscience. -/
def LPO : Prop := ∀ b : Nat → Bool, (∃ n, b n = true) ∨ ∀ n, b n = false

/-- Everything where the lamp is on, nothing where it is off. -/
def lamp : Bool → Code
  | true => .perfect fun _ => []
  | false => .nothing

theorem lamp_on : ∀ {x : Bool} {a : Branch}, (lamp x).Part a → x = true
  | true, _, _ => rfl
  | false, _, h => False.elim h

/-- **Infinitely many parts together cost LPO.** -/
theorem built_gives_lpo (ch : BuiltCH) : LPO := fun b =>
  match ch (.many fun n => lamp (b n)) with
  | .inr ⟨g, _, _, p⟩ => match p.lands (g fun _ => false) with
    | ⟨n, h⟩ => .inl ⟨n, lamp_on h⟩
  | .inl ⟨e, he⟩ => .inr fun n => by
      cases hb : b n with
      | false => rfl
      | true =>
        obtain ⟨a, ha⟩ := missed e
        obtain ⟨m, hm⟩ := he a ⟨n, by
          show (lamp (b n)).Part a
          rw [hb]; exact ⟨a, fun k => whole_walk k [] a⟩⟩
        exact False.elim (ha m hm)

/-- An act that answers LPO's questions. -/
def Answers (o : (Nat → Bool) → Bool) : Prop :=
  ∀ b, (o b = true → ∃ n, b n = true) ∧ (o b = false → ∀ n, b n = false)

/-- With such an act at hand: is the part big? -/
def Code.big (o : (Nat → Bool) → Bool) : Code → Bool
  | nothing => false
  | one _ => false
  | perfect _ => true
  | two c d => match c.big o with
    | true => true
    | false => d.big o
  | many c => o fun n => (c n).big o

theorem big_or_listed {o : (Nat → Bool) → Bool} (h : Answers o) : ∀ c : Code,
    (c.big o = true → Roomy c.Part) ∧ (c.big o = false → ListedBy c.Part c.list)
  | .nothing => ⟨fun e => Bool.noConfusion e, fun _ _ s => False.elim s⟩
  | .one _ => ⟨fun e => Bool.noConfusion e, fun _ _ s => ⟨0, s⟩⟩
  | .perfect seg => ⟨fun _ => perfect_roomy seg, fun e => Bool.noConfusion e⟩
  | .two c d => by
      have hc := big_or_listed h c
      have hd := big_or_listed h d
      unfold Code.big
      cases e : c.big o with
      | true => exact ⟨fun _ => (hc.1 e).mono fun _ => .inl, fun e => Bool.noConfusion e⟩
      | false => exact ⟨fun e' => (hd.1 e').mono fun _ => .inr, fun e' => list_two (hc.2 e) (hd.2 e')⟩
  | .many c =>
      ⟨fun e => match (h _).1 e with
        | ⟨n, hn⟩ => ((big_or_listed h (c n)).1 hn).mono fun _ s => ⟨n, s⟩,
       fun e => merge_lists fun n => (big_or_listed h (c n)).2 ((h _).2 e n)⟩

/-- **… and LPO's answers pay for it**: the price of the built parts is LPO. -/
theorem built_from_oracle {o : (Nat → Bool) → Bool} (h : Answers o) : BuiltCH := fun c => by
  cases e : c.big o with
  | true => exact .inr ((big_or_listed h c).1 e)
  | false => exact .inl ⟨_, (big_or_listed h c).2 e⟩

/-! ## Carved out by a rule, and the maze -/

/-- The first `n` digits, oldest first. -/
def pre (a : Branch) : Nat → List Bool
  | 0 => []
  | n + 1 => a 0 :: pre (fun k => a (k + 1)) n

/-- The part carved out by a rule: every beginning is allowed. -/
def Carved (ok : List Bool → Bool) (a : Branch) : Prop := ∀ n, ok (pre a n) = true

/-- The dichotomy for all carved parts. -/
def CarvedCH : Prop := ∀ ok : List Bool → Bool, Listed (Carved ok) ∨ Roomy (Carved ok)

/-- The doors taken in the first `n` turns, newest first. -/
def way (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => f n :: way f n

/-- A maze is a rule telling which finite ways are open; an endless way has all its beginnings open. -/
def Endless (maze : List Nat → Bool) : Prop := ∃ f, ∀ n, maze (way f (n + 1)) = true

/-- Every maze, with infinitely many doors at each turn, is decided. -/
def MazesDecided : Prop := ∀ maze : List Nat → Bool, Endless maze ∨ ¬ Endless maze

/-- The rule that carves out the maze: door `d` is written as `d` zeros and a one; then comes one free digit. -/
def carve (maze : List Nat → Bool) : List Nat → Nat → List Bool → Bool
  | _, _, [] => true
  | p, d, false :: w => carve maze p (d + 1) w
  | p, d, [true] => maze (d :: p)
  | p, d, true :: _ :: w => match maze (d :: p) with
    | true => carve maze (d :: p) 0 w
    | false => false

/-! ### An endless way makes the part too big for a list -/

/-- The way `f` from turn `i` on, `r` zeros still to write, with the free digits `x`. -/
def write (f : Nat → Nat) (x : Branch) : Nat → Nat → Nat → Bool
  | _, _ + 1, 0 => false
  | i, r + 1, n + 1 => write f x i r n
  | _, 0, 0 => true
  | i, 0, 1 => x i
  | i, 0, n + 2 => write f x (i + 1) (f (i + 1)) n

theorem write_allowed (maze : List Nat → Bool) (f : Nat → Nat) (x : Branch) (h : ∀ n, maze (way f (n + 1)) = true) :
    ∀ (n i r d : Nat), d + r = f i → carve maze (way f i) d (pre (write f x i r) n) = true
  | 0, _, _, _, _ => rfl
  | n + 1, i, r + 1, d, e => write_allowed maze f x h n i r (d + 1) ((Nat.succ_add d r).trans e)
  | 1, i, 0, d, e => by
      have e' : d = f i := e
      show maze (d :: way f i) = true
      rw [e']; exact h i
  | n + 2, i, 0, d, e => by
      have e' : d = f i := e
      have hm : maze (d :: way f i) = true := by rw [e']; exact h i
      show (match maze (d :: way f i) with
        | true => carve maze (d :: way f i) 0 (pre (write f x (i + 1) (f (i + 1))) n)
        | false => false) = true
      rw [hm]
      show carve maze (d :: way f i) 0 (pre (write f x (i + 1) (f (i + 1))) n) = true
      rw [e']; exact write_allowed maze f x h n (i + 1) (f (i + 1)) 0 (Nat.zero_add _)

/-- Where the free digit of turn `k` later stands. -/
def place (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | _, r, 0 => 1 + r
  | i, r, k + 1 => place f (i + 1) (f (i + 1)) k + 2 + r

theorem write_skip (f : Nat → Nat) (x : Branch) (i m : Nat) : ∀ r, write f x i r (m + r) = write f x i 0 m
  | 0 => rfl
  | r + 1 => write_skip f x i m r

theorem write_place (f : Nat → Nat) (x : Branch) : ∀ (k i r : Nat), write f x i r (place f i r k) = x (k + i)
  | 0, i, r => (write_skip f x i 1 r).trans (congrArg x (Nat.zero_add i).symm)
  | k + 1, i, r => (write_skip f x i (place f (i + 1) (f (i + 1)) k + 2) r).trans
      ((write_place f x k (i + 1) (f (i + 1))).trans (congrArg x (Nat.succ_add k i).symm))

theorem endless_not_listed (maze : List Nat → Bool) : Endless maze → ¬ Listed (Carved (carve maze [] 0)) :=
  fun ⟨f, hf⟩ ⟨e, he⟩ => by
    obtain ⟨x, hx⟩ := missed fun n k => e n (place f 0 (f 0) k)
    obtain ⟨n, hn⟩ := he (write f x 0 (f 0)) fun n => write_allowed maze f x hf n 0 (f 0) 0 (Nat.zero_add _)
    exact hx n fun k => (hn _).trans (write_place f x k 0 (f 0))

/-! ### Room for all the branches gives an endless way -/

/-- `a` with digit `L` turned over. -/
def turn : Nat → Branch → Branch
  | 0, a, 0 => !(a 0)
  | 0, a, k + 1 => a (k + 1)
  | _ + 1, a, 0 => a 0
  | L + 1, a, k + 1 => turn L (fun n => a (n + 1)) k

theorem turn_below : ∀ (L : Nat) (a : Branch) (k : Nat), k < L → turn L a k = a k
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | L + 1, a, k + 1, h => turn_below L (fun n => a (n + 1)) k (Nat.lt_of_succ_lt_succ h)

theorem turn_at : ∀ (L : Nat) (a : Branch), a L ≠ turn L a L
  | 0, a => fun h => ne_not (a 0) h
  | L + 1, a => turn_at L fun n => a (n + 1)

section
variable {S : Branch → Prop} {g : Branch → Branch} {reads : Branch → Nat → Nat} {sees : Branch → Branch → Nat → Nat}

/-- Two branches that agree with `a` below `L`, and a place from `q` on where their images differ. -/
def fork (g : Branch → Branch) (reads : Branch → Nat → Nat) (sees : Branch → Branch → Nat → Nat) :
    Nat → Branch → Nat → Branch × Branch × Nat
  | 0, a, L => (a, turn L a, sees a (turn L a) L)
  | q + 1, a, L =>
    let t := fork g reads sees q a L
    if t.2.2 = q then fork g reads sees q t.1 (L + reads t.1 q) else t

theorem fork_spec (p : Puts S g reads sees) : ∀ (q : Nat) (a : Branch) (L : Nat),
    let t := fork g reads sees q a L
    (∀ k, k < L → t.1 k = a k) ∧ (∀ k, k < L → t.2.1 k = a k) ∧ q ≤ t.2.2 ∧ g t.1 t.2.2 ≠ g t.2.1 t.2.2
  | 0, a, L => ⟨fun _ _ => rfl, turn_below L a, Nat.zero_le _, p.apart _ _ _ (turn_at L a)⟩
  | q + 1, a, L => by
      have h := fork_spec p q a L
      show let t := if (fork g reads sees q a L).2.2 = q then fork g reads sees q (fork g reads sees q a L).1
            (L + reads (fork g reads sees q a L).1 q) else fork g reads sees q a L
        (∀ k, k < L → t.1 k = a k) ∧ (∀ k, k < L → t.2.1 k = a k) ∧ q + 1 ≤ t.2.2 ∧ g t.1 t.2.2 ≠ g t.2.1 t.2.2
      generalize fork g reads sees q a L = t at h ⊢
      by_cases e : t.2.2 = q
      · rw [if_pos e]
        have h' := fork_spec p q t.1 (L + reads t.1 q)
        generalize fork g reads sees q t.1 (L + reads t.1 q) = u at h' ⊢
        have low : ∀ {k}, k < L → k < L + reads t.1 q := fun hk => Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
        have high : ∀ {k}, k < reads t.1 q → k < L + reads t.1 q := fun hk => Nat.lt_of_lt_of_le hk (Nat.le_add_left _ _)
        refine ⟨fun k hk => (h'.1 k (low hk)).trans (h.1 k hk), fun k hk => (h'.2.1 k (low hk)).trans (h.1 k hk), ?_, h'.2.2.2⟩
        have e1 : g t.1 q = g u.1 q := p.finite _ _ _ fun k hk => (h'.1 k (high hk)).symm
        have e2 : g t.1 q = g u.2.1 q := p.finite _ _ _ fun k hk => (h'.2.1 k (high hk)).symm
        refine Nat.lt_of_le_of_ne h'.2.2.1 fun c => h'.2.2.2 ?_
        rw [← c]; exact e1.symm.trans e2
      · rw [if_neg e]
        exact ⟨h.1, h.2.1, Nat.lt_of_le_of_ne h.2.2.1 fun c => e c.symm, h.2.2.2⟩

def choose : Bool → Branch → Branch → Branch
  | true, a, _ => a
  | false, _, b => b

/-- A branch that agrees with `a` below `L` and whose image has a one from `q` on; and the place of that one. -/
def later (g : Branch → Branch) (reads : Branch → Nat → Nat) (sees : Branch → Branch → Nat → Nat) (q : Nat) (a : Branch)
    (L : Nat) : Branch × Nat :=
  let t := fork g reads sees q a L
  (choose (g t.1 t.2.2) t.1 t.2.1, t.2.2)

theorem true_of_ne {x : Bool} : false ≠ x → x = true := fun h => by
  cases x with
  | true => rfl
  | false => exact False.elim (h rfl)

theorem later_spec (p : Puts S g reads sees) (q : Nat) (a : Branch) (L : Nat) :
    let t := later g reads sees q a L
    (∀ k, k < L → t.1 k = a k) ∧ q ≤ t.2 ∧ g t.1 t.2 = true := by
  have h := fork_spec p q a L
  unfold later
  generalize fork g reads sees q a L = t at h ⊢
  show (∀ k, k < L → choose (g t.1 t.2.2) t.1 t.2.1 k = a k) ∧ q ≤ t.2.2 ∧ g (choose (g t.1 t.2.2) t.1 t.2.1) t.2.2 = true
  cases e : g t.1 t.2.2 with
  | true => exact ⟨h.1, h.2.2.1, e⟩
  | false => exact ⟨h.2.1, h.2.2.1, true_of_ne fun c => h.2.2.2 (e.trans c)⟩

/-- The first one of `z`, looking at `m` places. -/
def seek (z : Branch) : Nat → Nat
  | 0 => 0
  | m + 1 => match z 0 with
    | true => 0
    | false => seek (fun k => z (k + 1)) m + 1

theorem seek_spec : ∀ (m : Nat) (z : Branch), z m = true → z (seek z m) = true ∧ ∀ k, k < seek z m → z k = false
  | 0, _, h => ⟨h, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | m + 1, z, h => by
      show z (match z 0 with | true => 0 | false => seek (fun k => z (k + 1)) m + 1) = true ∧
        ∀ k, k < (match z 0 with | true => 0 | false => seek (fun k => z (k + 1)) m + 1) → z k = false
      cases e : z 0 with
      | true => exact ⟨e, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
      | false =>
        have ih := seek_spec m (fun k => z (k + 1)) h
        exact ⟨ih.1, fun k => match k with
          | 0 => fun _ => e
          | k + 1 => fun hk => ih.2 k (Nat.lt_of_succ_lt_succ hk)⟩

theorem sub_back : ∀ {q n : Nat}, q ≤ n → n - q + q = n
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | q + 1, n + 1, h =>
      (congrArg (· + (q + 1)) (Nat.succ_sub_succ_eq_sub n q)).trans (congrArg Nat.succ (sub_back (Nat.le_of_succ_le_succ h)))

/-- Reading one whole turn of the maze: `d` more zeros, a one, a free digit. -/
theorem read_turn (maze : List Nat → Bool) : ∀ (d : Nat) (p : List Nat) (c : Nat) (y : Branch), (∀ k, k < d → y k = false) →
    y d = true → (∀ n, carve maze p c (pre y n) = true) →
    maze ((c + d) :: p) = true ∧ ∀ n, carve maze ((c + d) :: p) 0 (pre (fun k => y (k + (d + 2))) n) = true
  | 0, p, c, y, _, h1, h => by
      have hm : maze (c :: p) = true := by
        have := h 1
        unfold pre pre at this; rw [h1] at this; exact this
      refine ⟨hm, fun n => ?_⟩
      have := h (n + 2)
      unfold pre pre at this; rw [h1] at this
      unfold carve at this; rw [hm] at this; exact this
  | d + 1, p, c, y, h0, h1, h => by
      have r := read_turn maze d p (c + 1) (fun k => y (k + 1)) (fun k hk => h0 (k + 1) (Nat.succ_lt_succ hk)) h1 fun n => by
        have := h (n + 1)
        unfold pre at this; rw [h0 0 (Nat.succ_pos d)] at this; exact this
      rw [Nat.succ_add c d] at r; exact r

/-- How far `a` must be kept for the first `q` digits of its image. -/
def keep (reads : Branch → Nat → Nat) (a : Branch) : Nat → Nat
  | 0 => 0
  | q + 1 => keep reads a q + reads a q

theorem keep_spec (p : Puts S g reads sees) (a b : Branch) : ∀ q, (∀ k, k < keep reads a q → b k = a k) →
    ∀ j, j < q → g b j = g a j
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | q + 1, h, j, hj => by
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl l => exact keep_spec p a b q (fun k hk => h k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _))) j l
      | inr e =>
        rw [e]
        exact (p.finite a b q fun k hk => (h k (Nat.lt_of_lt_of_le hk (Nat.le_add_left _ _))).symm).symm

/-- Where the reading stands: the branch, how much of it is kept, how many digits of the image are read, the way so far. -/
structure Stage where
  a : Branch
  kept : Nat
  read : Nat
  doors : List Nat

/-- The next door. -/
def door (g : Branch → Branch) (reads : Branch → Nat → Nat) (sees : Branch → Branch → Nat → Nat) (s : Stage) : Nat :=
  let t := later g reads sees s.read s.a s.kept
  seek (fun k => g t.1 (k + s.read)) (t.2 - s.read)

def Stage.next (g : Branch → Branch) (reads : Branch → Nat → Nat) (sees : Branch → Branch → Nat → Nat) (s : Stage) : Stage :=
  let t := later g reads sees s.read s.a s.kept
  let d := door g reads sees s
  ⟨t.1, s.kept + keep reads t.1 (d + 2 + s.read), d + 2 + s.read, d :: s.doors⟩

/-- Whatever keeps the kept part is still read rightly from here on. -/
def Stage.Good (g : Branch → Branch) (maze : List Nat → Bool) (s : Stage) : Prop :=
  ∀ b : Branch, (∀ k, k < s.kept → b k = s.a k) → ∀ n, carve maze s.doors 0 (pre (fun k => g b (k + s.read)) n) = true

theorem pre_same {a b : Branch} : ∀ n, (∀ k, a k = b k) → pre a n = pre b n
  | 0, _ => rfl
  | n + 1, h => by unfold pre; rw [h 0, pre_same n fun k => h (k + 1)]

theorem next_good {maze : List Nat → Bool} (p : Puts S g reads sees) {s : Stage} (h : s.Good g maze) :
    maze (s.next g reads sees).doors = true ∧ (s.next g reads sees).Good g maze := by
  have t := later_spec p s.read s.a s.kept
  have hd : door g reads sees s = seek (fun k => g (later g reads sees s.read s.a s.kept).1 (k + s.read))
    ((later g reads sees s.read s.a s.kept).2 - s.read) := rfl
  unfold Stage.next Stage.Good
  show maze (door g reads sees s :: s.doors) = true ∧ ∀ b : Branch,
    (∀ k, k < s.kept + keep reads (later g reads sees s.read s.a s.kept).1 (door g reads sees s + 2 + s.read) →
      b k = (later g reads sees s.read s.a s.kept).1 k) →
    ∀ n, carve maze (door g reads sees s :: s.doors) 0 (pre (fun k => g b (k + (door g reads sees s + 2 + s.read))) n) = true
  generalize later g reads sees s.read s.a s.kept = u at t hd ⊢
  generalize door g reads sees s = d at hd ⊢
  have sk := seek_spec (u.2 - s.read) (fun k => g u.1 (k + s.read))
    ((congrArg (g u.1) (sub_back t.2.1)).trans t.2.2)
  rw [← hd] at sk
  have go : ∀ b : Branch, (∀ k, k < s.kept + keep reads u.1 (d + 2 + s.read) → b k = u.1 k) →
      maze ((0 + d) :: s.doors) = true ∧
      ∀ n, carve maze ((0 + d) :: s.doors) 0 (pre (fun k => g b (k + (d + 2) + s.read)) n) = true := fun b hb => by
    have same := keep_spec p u.1 b (d + 2 + s.read) fun k hk => hb k (Nat.lt_of_lt_of_le hk (Nat.le_add_left _ _))
    have near : ∀ k, k < d + 1 → g b (k + s.read) = g u.1 (k + s.read) := fun k hk =>
      same _ (Nat.add_lt_add_right (Nat.lt_succ_of_lt hk) _)
    exact read_turn maze d s.doors 0 (fun k => g b (k + s.read))
      (fun k hk => (near k (Nat.lt_succ_of_lt hk)).trans (sk.2 k hk))
      ((near d (Nat.lt_succ_self d)).trans sk.1)
      (h b fun k hk => (hb k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _))).trans (t.1 k hk))
  rw [Nat.zero_add] at go
  refine ⟨(go u.1 fun _ _ => rfl).1, fun b hb n => ?_⟩
  exact (congrArg _ (pre_same n fun k => congrArg (g b) (Nat.add_assoc k (d + 2) s.read).symm)).trans ((go b hb).2 n)

def stage (g : Branch → Branch) (reads : Branch → Nat → Nat) (sees : Branch → Branch → Nat → Nat) : Nat → Stage
  | 0 => ⟨fun _ => false, 0, 0, []⟩
  | n + 1 => (stage g reads sees n).next g reads sees

theorem stage_good {maze : List Nat → Bool} (p : Puts (Carved (carve maze [] 0)) g reads sees) :
    ∀ n, (stage g reads sees n).Good g maze
  | 0 => fun b _ n => p.lands b n
  | n + 1 => (next_good p (stage_good p n)).2

theorem stage_way : ∀ n, (stage g reads sees n).doors = way (fun i => door g reads sees (stage g reads sees i)) n
  | 0 => rfl
  | n + 1 => congrArg (door g reads sees (stage g reads sees n) :: ·) (stage_way n)

end

/-- Room for all the branches inside the carved maze shows an endless way through it. -/
theorem roomy_endless (maze : List Nat → Bool) : Roomy (Carved (carve maze [] 0)) → Endless maze :=
  fun ⟨g, reads, sees, p⟩ => ⟨fun i => door g reads sees (stage g reads sees i), fun n => by
    rw [← stage_way (n + 1)]; exact (next_good p (stage_good p n)).1⟩

/-- **The carved parts cost the maze**: the dichotomy for them decides, for every maze with infinitely many doors at each turn,
whether there is an endless way. -/
theorem carved_decides_mazes (ch : CarvedCH) : MazesDecided := fun maze =>
  match ch (carve maze [] 0) with
  | .inr r => .inl (roomy_endless maze r)
  | .inl l => .inr fun e => endless_not_listed maze e l

/-- The maze whose first door must have its lamp on; after it every door is open. -/
def lampMaze (b : Nat → Bool) : List Nat → Bool
  | [] => true
  | [d] => b d
  | _ :: e :: p => lampMaze b (e :: p)

theorem lampMaze_const (b : Nat → Bool) (n : Nat) (h : b n = true) : ∀ k, lampMaze b (way (fun _ => n) (k + 1)) = true
  | 0 => h
  | k + 1 => lampMaze_const b n h k

/-- Deciding mazes gives LPO. -/
theorem mazes_give_lpo (m : MazesDecided) : LPO := fun b =>
  match m (lampMaze b) with
  | .inl ⟨f, hf⟩ => .inl ⟨f 0, hf 0⟩
  | .inr no => .inr fun n => by
      cases h : b n with
      | false => rfl
      | true => exact False.elim (no ⟨fun _ => n, lampMaze_const b n h⟩)

#print axioms finite_dichotomy
#print axioms built_gives_lpo
#print axioms built_from_oracle
#print axioms endless_not_listed
#print axioms roomy_endless
#print axioms carved_decides_mazes
#print axioms mazes_give_lpo

end VRCycle.Continuum.ByRule
