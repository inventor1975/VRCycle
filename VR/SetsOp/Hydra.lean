-- VR/SetsOp/Hydra.lean
-- The hydra of Kirby and Paris (1982): what the way out of the box buys.
--
-- A hydra is a finite tree.  Cut a head: if it grew from the root it is gone; otherwise what is left of its parent is copied, as
-- many times as one likes, at the grandparent.  The question is wholly about finite things, and the hydra may grow enormously;
-- yet every battle ends, however one cuts (`no_endless_battle`, `battle_ends`).
-- The proof leaves the box of finite things: each hydra has its place among the tree-ordinals (`place`), and every cut moves it
-- strictly down (`cut_goes_down`); descent there stops (`Ord.lt_wf`).
-- CITED, NOT PROVED: Kirby and Paris showed that Peano arithmetic cannot prove that every battle ends.
-- NOT CLAIMED: novelty (formal proofs exist elsewhere); that these places are the classical ordinals below ε₀, or the least possible.
-- Prediction frozen first: notes_limits/PREDICTION_HYDRA_20261222.md.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.SetsOp.Ordinal

namespace VRCycle.SetsOp

set_option genInjectivity false

namespace Ord

/-! ## A function growing strictly in both places

`place` of a hydra with a first child `c` and the rest `r` will be `grow c r`.  It has to go down when either goes down, and to stay
above any number of copies of a smaller child: `grow c' (… (grow c' r))` is below `grow c r` when `c'` is below `c`. -/

def iter (f : Ord → Ord) : Nat → Ord → Ord
  | 0, z => z
  | n + 1, z => f (iter f n z)

/-- Everything `h` gives strictly below `x`, and one more. -/
def above (h : Ord → Ord) : Ord → Ord
  | zero => zero
  | succ x => succ (h (above h x))
  | lim f => lim fun n => above h (f n)

/-- One more; any number of rounds of the previous one; the limit of the previous ones. -/
def power : Ord → Ord → Ord
  | zero => succ
  | succ c => fun z => lim fun n => iter (fun x => power c (above (power c) x)) n z
  | lim g => fun z => lim fun n => power (g n) z

def grow (c x : Ord) : Ord := power c (above (power c) x)

def Mono (h : Ord → Ord) : Prop := ∀ {a b}, Le a b → Le (h a) (h b)

theorem iter_mono {f : Ord → Ord} (hf : Mono f) : ∀ n, Mono (iter f n)
  | 0, _, _, h => h
  | n + 1, _, _, h => hf (iter_mono hf n h)

theorem iter_le {f g : Ord → Ord} (hg : Mono g) (h : ∀ x, Le (f x) (g x)) (z : Ord) : ∀ n, Le (iter f n z) (iter g n z)
  | 0 => le_refl z
  | n + 1 => le_trans (h _) (hg (iter_le hg h z n))

theorem above_succ_le {h : Ord → Ord} {a : Ord} : ∀ {b : Ord}, (∀ x, Le a x → Le (above h a) (above h x)) → Mono h →
    Under (Le a) b → Le (succ (h (above h a))) (above h b)
  | succ b, ih, hm, u => succ_le_succ (hm (ih b u))
  | lim f, ih, hm, ⟨n, u⟩ => le_trans (above_succ_le (b := f n) ih hm u) (le_lim (fun k => above h (f k)) n)

theorem above_mono {h : Ord → Ord} (hm : Mono h) : ∀ (a b : Ord), Le a b → Le (above h a) (above h b)
  | zero, _, _ => True.intro
  | succ a, _, l => above_succ_le (fun x lx => above_mono hm a x lx) hm l
  | lim f, b, l => fun n => above_mono hm (f n) b (l n)

theorem le_above {h : Ord → Ord} (he : ∀ z, Lt z (h z)) : ∀ x : Ord, Le x (above h x)
  | zero => True.intro
  | succ x => succ_le_succ (le_trans (le_above he x) (le_of_lt (he _)))
  | lim f => fun n => le_trans (le_above he (f n)) (le_lim (fun k => above h (f k)) n)

theorem above_le {h g : Ord → Ord} (hg : Mono g) (l : ∀ z, Le (h z) (g z)) : ∀ x : Ord, Le (above h x) (above g x)
  | zero => True.intro
  | succ x => succ_le_succ (le_trans (l _) (hg (above_le hg l x)))
  | lim f => fun n => le_trans (above_le hg l (f n)) (le_lim (fun k => above g (f k)) n)

theorem power_mono : ∀ c : Ord, Mono (power c)
  | zero, _, _, h => h
  | succ c, _, _, h => fun n =>
      le_trans (iter_mono (fun l => power_mono c (above_mono (power_mono c) _ _ l)) n h) (le_lim (fun k => iter (grow c) k _) n)
  | lim g, _, _, h => fun n => le_trans (power_mono (g n) h) (le_lim (fun k => power (g k) _) n)

theorem grow_mono (c : Ord) : Mono (grow c) := fun l => power_mono c (above_mono (power_mono c) _ _ l)

theorem lt_power : ∀ (c z : Ord), Lt z (power c z)
  | zero, z => le_refl z
  | succ c, z => ⟨1, le_trans (a := succ z) (succ_le_succ (le_above (lt_power c) z)) (lt_power c _)⟩
  | lim g, z => ⟨0, lt_power (g 0) z⟩

theorem lt_grow (c x : Ord) : Lt x (grow c x) := le_trans (a := succ x) (succ_le_succ (le_above (lt_power c) x)) (lt_power c _)

theorem power_succ_le {c : Ord} (z : Ord) (ih : ∀ d, Le c d → ∀ z, Le (power c z) (power d z)) :
    ∀ {d : Ord}, Under (Le c) d → Le (power (succ c) z) (power d z)
  | succ d, u => fun n => le_trans
      (iter_le (grow_mono d) (fun x => le_trans (ih d u _) (power_mono d (above_le (power_mono d) (ih d u) x))) z n)
      (le_lim (fun k => iter (grow d) k z) n)
  | lim g, ⟨n, u⟩ => le_trans (power_succ_le z ih (d := g n) u) (le_lim (fun k => power (g k) z) n)

theorem power_le : ∀ (c d : Ord), Le c d → ∀ z, Le (power c z) (power d z)
  | zero, d, _, z => lt_power d z
  | succ c, _, l, z => power_succ_le z (fun d ld => power_le c d ld) l
  | lim g, d, l, z => fun n => power_le (g n) d (l n) z

/-- Strictly growing in the second place. -/
theorem grow_lt {c x y : Ord} (l : Lt x y) : Lt (grow c x) (grow c y) :=
  le_trans (a := succ (grow c x)) (above_mono (power_mono c) (succ x) y l) (le_of_lt (lt_power c _))

/-- **Any number of rounds with a smaller first place stays below.** -/
theorem rounds_lt {c d : Ord} (l : Lt c d) (n : Nat) (x : Ord) : Lt (iter (grow c) n x) (grow d x) :=
  have up : Le (iter (grow c) n x) (iter (grow c) n (above (power d) x)) := iter_mono (grow_mono c) n (le_above (lt_power d) x)
  have one : Lt (iter (grow c) n (above (power d) x)) (power (succ c) (above (power d) x)) := ⟨n + 1, lt_grow c _⟩
  le_trans (a := succ _) (le_trans (a := succ _) (succ_le_succ up) one) (power_le (succ c) d l _)

end Ord

/-! ## The hydra -/

/-- A hydra by its first child and the rest: `dead` has no children, so as a child it is a head. -/
inductive Hydra where
  | dead : Hydra
  | grown : Hydra → Hydra → Hydra

namespace Hydra
open Ord

/-- `n` copies of the child `c` in front of `r`. -/
def copies (c : Hydra) : Nat → Hydra → Hydra
  | 0, r => r
  | n + 1, r => grown c (copies c n r)

/-- A head growing from the root is cut: it is gone. -/
inductive Chop : Hydra → Hydra → Prop where
  | here (r : Hydra) : Chop (grown dead r) r
  | later (c : Hydra) {r r' : Hydra} : Chop r r' → Chop (grown c r) (grown c r')

/-- A head higher up is cut: what is left of its parent stands there `n + 1` times. -/
inductive Regrow (n : Nat) : Hydra → Hydra → Prop where
  | here {c c' : Hydra} (r : Hydra) : Chop c c' → Regrow n (grown c r) (copies c' (n + 1) r)
  | inside {c c' : Hydra} (r : Hydra) : Regrow n c c' → Regrow n (grown c r) (grown c' r)
  | later (c : Hydra) {r r' : Hydra} : Regrow n r r' → Regrow n (grown c r) (grown c r')

/-- One cut, with any number of copies. -/
def Cut (h h' : Hydra) : Prop := Chop h h' ∨ ∃ n, Regrow n h h'

/-- The place of a hydra among the tree-ordinals. -/
def place : Hydra → Ord
  | dead => Ord.zero
  | grown c r => grow (place c) (place r)

theorem place_copies (c r : Hydra) : ∀ n, place (copies c n r) = iter (grow (place c)) n (place r)
  | 0 => rfl
  | n + 1 => congrArg (grow (place c)) (place_copies c r n)

theorem chop_down {h h' : Hydra} (s : Chop h h') : Lt (place h') (place h) := by
  induction s with
  | here r => exact lt_grow Ord.zero (place r)
  | later c _ ih => exact grow_lt ih

theorem regrow_down {n : Nat} {h h' : Hydra} (s : Regrow n h h') : Lt (place h') (place h) := by
  induction s with
  | here r s => exact (place_copies _ r (n + 1)).symm ▸ rounds_lt (chop_down s) (n + 1) (place r)
  | inside r _ ih => exact rounds_lt ih 1 (place r)
  | later c _ ih => exact grow_lt ih

/-- **Every cut goes strictly down**, whatever head is cut and however many copies grow. -/
theorem cut_goes_down {h h' : Hydra} : Cut h h' → Lt (place h') (place h)
  | .inl s => chop_down s
  | .inr ⟨_, s⟩ => regrow_down s

theorem ends_from (f : Nat → Hydra) (step : ∀ i, f i = dead ∨ Cut (f i) (f (i + 1))) :
    ∀ a : Ord, Acc Lt a → ∀ i, place (f i) = a → ∃ n, f n = dead := fun _ ac => by
  induction ac with
  | intro a _ ih =>
    intro i e
    cases step i with
    | inl d => exact ⟨i, d⟩
    | inr s => exact ih _ (e ▸ cut_goes_down s) (i + 1) rfl

/-- **Every battle ends**: any sequence that cuts while the hydra lives reaches the dead hydra. -/
theorem battle_ends (f : Nat → Hydra) (step : ∀ i, f i = dead ∨ Cut (f i) (f (i + 1))) : ∃ n, f n = dead :=
  ends_from f step _ (lt_wf.apply _) 0 rfl

theorem dead_no_cut {h : Hydra} (s : Cut dead h) : False := by
  cases s with
  | inl s => cases s
  | inr s => cases s with | intro _ s => cases s

/-- **There is no endless battle.** -/
theorem no_endless_battle (f : Nat → Hydra) : ¬ ∀ i, Cut (f i) (f (i + 1)) := fun h =>
  match battle_ends f fun i => .inr (h i) with
  | ⟨n, e⟩ => dead_no_cut (e ▸ h n : Cut dead (f (n + 1)))

/-! ## A living hydra can always be cut, and small battles counted by the kernel -/

/-- Always the first head, with `n` new copies. -/
def first (n : Nat) : Hydra → Hydra
  | dead => dead
  | grown dead r => r
  | grown (grown dead e) r => copies e (n + 1) r
  | grown (grown (grown a b) e) r => grown (first n (grown (grown a b) e)) r

theorem first_regrows (n : Nat) : ∀ a b r : Hydra, Regrow n (grown (grown a b) r) (first n (grown (grown a b) r))
  | dead, b, r => .here r (.here b)
  | grown a a', b, r => .inside r (first_regrows n a a' b)

theorem first_cuts (n : Nat) : ∀ h : Hydra, h = dead ∨ Cut h (first n h)
  | dead => .inl rfl
  | grown dead r => .inr (.inl (.here r))
  | grown (grown a b) r => .inr (.inr ⟨n, first_regrows n a b r⟩)

/-- The battle "first head, `t` copies at move `t`". -/
def battle (h : Hydra) : Nat → Hydra
  | 0 => h
  | t + 1 => first (t + 1) (battle h t)

/-- The standard battle ends for every hydra. -/
theorem standard_battle_ends (h : Hydra) : ∃ n, battle h n = dead := battle_ends (battle h) fun i => first_cuts (i + 1) _

/-- A single neck of the given height. -/
def neck : Nat → Hydra
  | 0 => dead
  | k + 1 => grown (neck k) dead

def alive : Hydra → Bool
  | dead => false
  | grown _ _ => true

/-- Height 1 dies at move 1, height 2 at move 3, height 3 at move 37, and not before. -/
theorem neck_one : alive (battle (neck 1) 0) = true ∧ alive (battle (neck 1) 1) = false := ⟨rfl, rfl⟩
theorem neck_two : alive (battle (neck 2) 2) = true ∧ alive (battle (neck 2) 3) = false := ⟨rfl, rfl⟩
theorem neck_three : alive (battle (neck 3) 36) = true ∧ alive (battle (neck 3) 37) = false := ⟨rfl, rfl⟩

#print axioms cut_goes_down
#print axioms battle_ends
#print axioms no_endless_battle
#print axioms standard_battle_ends
#print axioms neck_three

end Hydra
end VRCycle.SetsOp
