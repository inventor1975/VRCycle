-- VRClassical/Continuum/ByRule.lean
-- The other side of VR/Continuum/ByRule.lean: with choice the dichotomy for the carved parts is a THEOREM (Cantor–Bendixson, here
-- from Mathlib's perfect set theorem).  So for these parts ZFC is ahead of VR by credit, and the core says what the credit buys:
-- the answer for every maze with infinitely many doors at each turn (`carved_decides_mazes`).
import VR.Continuum.ByRule
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.MetricSpace.Polish

namespace VRCycle.Continuum.ByRule

theorem pre_eq_of_agree : ∀ (n : Nat) {a b : Branch}, (∀ k, k < n → a k = b k) → pre a n = pre b n
  | 0, _, _, _ => rfl
  | n + 1, a, b, h => by
      show a 0 :: _ = b 0 :: _
      rw [h 0 (Nat.succ_pos n), pre_eq_of_agree n fun k hk => h (k + 1) (Nat.succ_lt_succ hk)]

/-- Around every branch, `f` reads finitely many digits for each digit of its value. -/
theorem reads_finitely {f : (Nat → Bool) → (Nat → Bool)} (hf : Continuous f) (a : Nat → Bool) (n : Nat) :
    ∃ m, ∀ b : Nat → Bool, (∀ k, k < m → a k = b k) → f a n = f b n := by
  have open' : IsOpen {b | f b n = f a n} := (isOpen_discrete {f a n}).preimage ((continuous_apply n).comp hf)
  obtain ⟨m, hm⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ : Nat => Bool)).mem_nhds_iff.1 (open'.mem_nhds rfl) |>
    fun ⟨t, ⟨x, m, ht⟩, hat, hsub⟩ => (⟨m, fun b hb => by
      have hb' : b ∈ t := by
        rw [ht] at hat ⊢
        exact fun k hk => (hb k hk).symm.trans (hat k hk)
      exact (hsub hb').symm⟩ : ∃ m, ∀ b : Nat → Bool, (∀ k, k < m → a k = b k) → f a n = f b n)
  exact ⟨m, hm⟩

theorem carved_closed (ok : List Bool → Bool) : IsClosed {a : Nat → Bool | Carved ok a} := by
  have : {a : Nat → Bool | Carved ok a} = ⋂ n, {a | ok (pre a n) = true} := by
    ext a
    exact (Set.mem_iInter (s := fun n => {a : Nat → Bool | ok (pre a n) = true})).symm
  rw [this]
  refine isClosed_iInter fun n => ?_
  have cont : Continuous fun a : Nat → Bool => ok (pre a n) := by
    rw [continuous_discrete_rng]
    intro v
    rw [(PiNat.isTopologicalBasis_cylinders (fun _ : Nat => Bool)).isOpen_iff]
    intro a ha
    refine ⟨PiNat.cylinder a n, ⟨a, n, rfl⟩, PiNat.self_mem_cylinder a n, fun b hb => ?_⟩
    have e : pre b n = pre a n := pre_eq_of_agree n fun k hk => hb k hk
    show ok (pre b n) = v
    rw [e]; exact ha
  exact isClosed_eq cont continuous_const

/-- **With choice the carved dichotomy holds**: the perfect set theorem. -/
theorem carvedCH_by_choice : CarvedCH := fun ok => by
  classical
  by_cases hc : {a : Nat → Bool | Carved ok a}.Countable
  · left
    rcases Set.eq_empty_or_nonempty {a : Nat → Bool | Carved ok a} with h | h
    · exact ⟨fun _ _ => false, fun a ha => absurd (show a ∈ {a : Nat → Bool | Carved ok a} from ha) (h ▸ Set.notMem_empty a)⟩
    · obtain ⟨e, he⟩ := hc.exists_eq_range h
      refine ⟨e, fun a ha => ?_⟩
      have : a ∈ Set.range e := he ▸ (show a ∈ {a : Nat → Bool | Carved ok a} from ha)
      obtain ⟨n, hn⟩ := this
      exact ⟨n, fun k => congrFun hn k⟩
  · right
    haveI : PolishSpace Bool := { }
    haveI : PolishSpace (Nat → Bool) := inferInstance
    obtain ⟨f, hr, hf, hi⟩ := (carved_closed ok).exists_nat_bool_injection_of_not_countable hc
    choose reads hreads using reads_finitely hf
    have diff : ∀ a b : Nat → Bool, a ≠ b → ∃ n, f a n ≠ f b n := fun a b h => Function.ne_iff.1 (hi.ne h)
    refine ⟨f, reads, fun a b _ => if h : a ≠ b then (diff a b h).choose else 0, fun a => hr ⟨a, rfl⟩,
      fun a b n h => hreads a n b h, fun a b k h => ?_⟩
    have ne : a ≠ b := fun e => h (congrFun e k)
    simpa only [dif_pos ne] using (diff a b ne).choose_spec

#print axioms carvedCH_by_choice

end VRCycle.Continuum.ByRule
