-- VR-Sets: the two statements of Conjectures.lean, read exactly as written in Lean.
--
-- Both are FALSE as formalised (found 2027-01-01 by an adversarial review, checked here).  This does not touch the
-- questions of the preprint (§IX.1): the formalisation asked for more than they do.
--
-- * IV.1 asks a COUNTABLE M to satisfy replacement for every Lean function `M → M`, not only for the definable ones.  With
--   infinity that gives every subset of ω a name in M, and M is uncountable.
-- * IV.2 asks a type U in `Type` to decorate every graph on every `V : Type`, hence on U itself: Russell's graph.
--   With U one universe higher the same statement is a theorem: `conjecture_IV_2_sized`, `SetsZFA/ConjectureSized.lean`.
import VRClassical.Sets.Conjectures

namespace VR.Sets

/-- **Conjecture IV.2, as formalised, is false**: a universe of sets cannot decorate every graph on types of its own
size.  Add one vertex to the universe's own membership graph, pointing at whatever is not a member of itself. -/
theorem not_Conjecture_IV_2_Statement : ¬ Conjecture_IV_2_Statement := by
  rintro ⟨U, mem, _, _, afa⟩
  obtain ⟨d, _, hu⟩ := afa U (fun v w => mem w v)
  have idd : (id : U → U) = d :=
    hu id (fun v x => ⟨fun h => ⟨x, h, rfl⟩, by rintro ⟨w, h, rfl⟩; exact h⟩)
  obtain ⟨f, hf, _⟩ := afa (Option U) (fun v w => match v, w with
    | some v, some w => mem w v
    | none, some w => ¬ mem w w
    | _, none => False)
  have hs : (fun u => f (some u)) = d := hu _ (fun v x => by
    refine (hf (some v) x).trans ⟨?_, ?_⟩
    · rintro ⟨w, h, e⟩
      cases w with
      | none => exact h.elim
      | some w => exact ⟨w, h, e⟩
    · rintro ⟨w, h, e⟩; exact ⟨some w, h, e⟩)
  have hid : ∀ u, f (some u) = u := fun u => (congrFun hs u).trans (congrFun idd u).symm
  have law : ∀ x, mem x (f none) ↔ ¬ mem x x := fun x => by
    refine (hf none x).trans ⟨?_, fun h => ⟨some x, h, hid x⟩⟩
    rintro ⟨w, h, e⟩
    cases w with
    | none => exact h.elim
    | some w =>
      have : w = x := (hid w).symm.trans e
      subst this; exact h
  exact (iff_not_self (law (f none))).elim

/-- **Conjecture IV.1, as formalised, is false**: replacement for ALL functions `M → M`, with infinity, gives every
subset of ω a name in M, so M is not countable. -/
theorem not_Conjecture_IV_1_Statement : ¬ Conjecture_IV_1_Statement := by
  classical
  rintro ⟨M, hM, emb, _, _, _, _, _, _, ⟨om, ⟨e, he, _⟩, hsucc⟩, repl, _⟩
  choose! sn h1 h2 using hsucc
  let s : ℕ → M := fun k => Nat.rec e (fun _ m => sn m) k
  have hs : ∀ k, emb (s k) ∈ emb om := fun k => by
    induction k with
    | zero => exact he
    | succ k ih => exact h1 _ ih
  have step : ∀ k, emb (s k) ∈ emb (s (k + 1)) := fun k => (h2 _ (hs k) (s k)).2 (.inr rfl)
  have mono : StrictMono fun k => (emb (s k)).rank :=
    strictMono_nat_of_lt_succ fun k => ZFSet.rank_lt_of_mem (step k)
  have inj : Function.Injective s := fun a b h =>
    mono.injective (by show (emb (s a)).rank = _; rw [h])
  have key : ∀ S : Set ℕ, ∃ b : M, ∀ k, emb (s (k + 1)) ∈ emb b ↔ k ∈ S := by
    intro S
    obtain ⟨b, hb⟩ := repl (fun m => if ∃ k ∈ S, m = s (k + 1) then m else s 0) om
    refine ⟨b, fun k => (hb _).trans ⟨?_, fun h => ⟨s (k + 1), hs (k + 1), if_pos ⟨k, h, rfl⟩⟩⟩⟩
    rintro ⟨y, _, hy⟩
    by_cases c : ∃ j ∈ S, y = s (j + 1)
    · rw [if_pos c] at hy
      obtain ⟨j, hj, e1⟩ := c
      have q : j + 1 = k + 1 := @inj (j + 1) (k + 1) (e1.symm.trans hy)
      have q' : j = k := Nat.succ_injective q
      rwa [← q']
    · rw [if_neg c] at hy
      exact absurd (@inj 0 (k + 1) hy) (Nat.succ_ne_zero k).symm
  choose g hg using key
  have gi : Function.Injective g := fun A B h => Set.ext fun k => by rw [← hg A k, ← hg B k, h]
  have : Countable (Set ℕ) := gi.countable
  obtain ⟨f, hf⟩ := this.exists_injective_nat
  exact Function.cantor_injective f hf

#print axioms not_Conjecture_IV_2_Statement
#print axioms not_Conjecture_IV_1_Statement

end VR.Sets
