-- VR/Continuum/Hypothesis.lean
-- The continuum hypothesis over VR's branches: it can be stated without ordinals, and stated it is credit.
--
-- `CH`: every part of the branches is either listed by naturals, or has room for all the branches.
-- On the empty axiom list `CH` gives the excluded middle for EVERY proposition (`ch_gives_em`): so in VR it is not merely
-- undecided, it is a law one would have to take on credit even before asking about sizes.  Its independence of ZFC (Gödel,
-- Cohen) is a different and much deeper fact, cited, not proved here.  Be exact about how little `ch_gives_em` uses: only parts
-- of the form "all branches if P, none otherwise", never a part of an intermediate size.
-- The word "either" is not what costs: `CHWeak` ("a part that is not listed is roomy") has no "either" and still gives
-- `¬¬P → P` for every P (`ch_weak_gives_dne`).  What costs is getting a map out of a mere "it cannot be listed".
-- EARNED instead: a part that contains a whole cone (every branch through one node) is roomy (`cone_roomy`); a perfect part
-- given by a rule is roomy bit by bit (`perfect_roomy`).
-- Predictions frozen first: notes_limits/PREDICTION_20261222.md, P5.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Continuum.Cardinal

namespace VRCycle.Continuum

/-- The part `S` is listed: some sequence passes through every member (it may leave gaps). -/
def Listed (S : Branch → Prop) : Prop := ∃ e : Nat → Branch, ∀ a, S a → ∃ n, e n = a

/-- The part `S` has room for all the branches. -/
def Roomy (S : Branch → Prop) : Prop := ∃ g : Branch → Branch, (∀ a, S (g a)) ∧ Function.Injective g

/-- The continuum hypothesis, with no ordinals: nothing between "listed" and "as large as all". -/
def CH : Prop := ∀ S : Branch → Prop, Listed S ∨ Roomy S

/-- **The continuum hypothesis is credit**: it decides every proposition. -/
theorem ch_gives_em (ch : CH) (P : Prop) : P ∨ ¬ P :=
  match ch (fun _ => P) with
  | .inl ⟨e, he⟩ => .inr fun p => branches_not_enumerable ⟨e, fun a => he a p⟩
  | .inr ⟨_, hg, _⟩ => .inl (hg fun _ => false)

/-- The continuum hypothesis without "either": a part that cannot be listed is as large as all. -/
def CHWeak : Prop := ∀ S : Branch → Prop, ¬ Listed S → Roomy S

/-- **It costs the same**: `¬¬P → P` for every proposition. -/
theorem ch_weak_gives_dne (ch : CHWeak) (P : Prop) (nn : ¬ ¬ P) : P :=
  match ch (fun _ => P) (fun ⟨e, he⟩ => nn fun p => branches_not_enumerable ⟨e, fun a => he a p⟩) with
  | ⟨_, hg, _⟩ => hg fun _ => false

/-- The two answers exclude each other on the whole: all the branches are roomy and not listed. -/
theorem whole_is_roomy : Roomy (fun _ => True) ∧ ¬ Listed (fun _ => True) :=
  ⟨⟨fun a => a, fun _ => True.intro, fun _ _ h => h⟩, fun ⟨e, he⟩ => branches_not_enumerable ⟨e, fun a => he a True.intro⟩⟩

/-- `s` and then `a`. -/
def after : List Bool → Branch → Branch
  | [], a => a
  | b :: s, a => fun n => match n with
    | 0 => b
    | n + 1 => after s a n

theorem after_inj : ∀ (s : List Bool) {a b : Branch}, after s a = after s b → a = b
  | [], _, _, h => h
  | _ :: s, _, _, h => after_inj s (congrArg (fun (c : Branch) n => c (n + 1)) h)

/-- **Earned**: a part containing every branch through some node has room for all the branches. -/
theorem cone_roomy (S : Branch → Prop) (s : List Bool) (h : ∀ a, S (after s a)) : Roomy S :=
  ⟨after s, h, fun _ _ e => after_inj s e⟩

/-! ## A perfect part given by a rule

`seg s` is the forced segment that follows the free choices `s` (newest first); after it comes one free fork, and so on.
Identity of branches is read bit by bit: Lean's `=` on functions would need function extensionality. -/

/-- The branch of the perfect tree chosen by `a`: `cur` is what is left of the forced segment. -/
def walk (seg : List Bool → List Bool) : List Bool → List Bool → Branch → Branch
  | s, [], a, 0 => let _ := s; a 0
  | s, [], a, n + 1 => walk seg (a 0 :: s) (seg (a 0 :: s)) (fun k => a (k + 1)) n
  | _, c :: _, _, 0 => c
  | s, _ :: cur, a, n + 1 => walk seg s cur a n

/-- Past the forced segment, the walks agree too. -/
theorem walk_drop (seg : List Bool → List Bool) (s : List Bool) (a b : Branch) : ∀ cur,
    (∀ n, walk seg s cur a n = walk seg s cur b n) → ∀ n, walk seg s [] a n = walk seg s [] b n
  | [], h => h
  | _ :: cur, h => walk_drop seg s a b cur fun n => h (n + 1)

/-- **Different choices, different branches**: the walk gives back every choice. -/
theorem walk_inj (seg : List Bool → List Bool) : ∀ (k : Nat) (s cur : List Bool) (a b : Branch),
    (∀ n, walk seg s cur a n = walk seg s cur b n) → a k = b k
  | 0, s, cur, a, b, h => walk_drop seg s a b cur h 0
  | k + 1, s, cur, a, b, h => by
      have h' := walk_drop seg s a b cur h
      have h0 : a 0 = b 0 := h' 0
      refine walk_inj seg k (a 0 :: s) (seg (a 0 :: s)) (fun n => a (n + 1)) (fun n => b (n + 1)) fun n => ?_
      have hn : walk seg (a 0 :: s) (seg (a 0 :: s)) (fun k => a (k + 1)) n
          = walk seg (b 0 :: s) (seg (b 0 :: s)) (fun k => b (k + 1)) n := h' (n + 1)
      rw [← h0] at hn; exact hn

/-- Room for all the branches, with identity of branches read bit by bit. -/
def RoomyBits (S : Branch → Prop) : Prop :=
  ∃ g : Branch → Branch, (∀ a, S (g a)) ∧ ∀ a b, (∀ n, g a n = g b n) → ∀ n, a n = b n

/-- **Earned**: a part containing a perfect tree given by a rule has room for all the branches. -/
theorem perfect_roomy (S : Branch → Prop) (seg : List Bool → List Bool) (h : ∀ a, S (walk seg [] (seg []) a)) :
    RoomyBits S :=
  ⟨walk seg [] (seg []), h, fun a b e n => walk_inj seg n [] (seg []) a b e⟩

#print axioms perfect_roomy
#print axioms ch_weak_gives_dne
#print axioms cone_roomy
#print axioms ch_gives_em
#print axioms whole_is_roomy

end VRCycle.Continuum
