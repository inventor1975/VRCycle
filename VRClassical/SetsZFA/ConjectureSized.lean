-- VR-Sets-ZFA: Conjecture IV.2 with the sizes put right.
--
-- As written in `Sets/Conjectures.lean` the statement is false (`Sets/ConjecturesAsStated.lean`): it wants a universe U in
-- `Type` that decorates every graph on a type in `Type`.  `OSetZFA.{0}` lives in `Type 1` and decorates every graph on a type
-- in `Type`; that is what VR-Sets-ZFA proves, and what its texts meant by "answers Conjecture IV.2".
import VRClassical.Sets.Conjectures
import VRClassical.SetsZFA.Examples

namespace VR.SetsZFA

/-- **Conjecture IV.2, sized**: some universe with a self-member and extensionality decorates every graph, in exactly one
way, as long as the graph lives one universe below. -/
theorem conjecture_IV_2_sized :
    ∃ (U : Type 1) (mem : U → U → Prop),
      (∃ q : U, mem q q) ∧
      (∀ a b : U, (∀ x : U, mem x a ↔ mem x b) → a = b) ∧
      (∀ (V : Type) (E : V → V → Prop),
        ∃! f : V → U, ∀ v : V, ∀ x : U, mem x (f v) ↔ ∃ w : V, E v w ∧ f w = x) :=
  ⟨OSetZFA.{0}, fun x a => x ∈ a, ⟨quineAtom, quineAtom_self_mem⟩, fun _ _ h => OSetZFA.ext h, fun V E => by
    have turn : ∀ f : V → OSetZFA.{0}, isDecoration E f ↔ ∀ v : V, ∀ x, x ∈ f v ↔ ∃ w : V, E v w ∧ f w = x := fun f =>
      ⟨fun h v x => (h v x).trans ⟨fun ⟨w, e, q⟩ => ⟨w, e, q.symm⟩, fun ⟨w, e, q⟩ => ⟨w, e, q.symm⟩⟩,
        fun h v x => (h v x).trans ⟨fun ⟨w, e, q⟩ => ⟨w, e, q.symm⟩, fun ⟨w, e, q⟩ => ⟨w, e, q.symm⟩⟩⟩
    obtain ⟨f, hf, only⟩ := AFA_in_OSetZFA E
    exact ⟨f, (turn f).1 hf, fun g hg => only g ((turn g).2 hg)⟩⟩

#print axioms conjecture_IV_2_sized

end VR.SetsZFA
