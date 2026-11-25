-- VR/SetsNaive/IntensionalStrong.lean
-- VR-Sets, naive edition — Stage N18b: Hinnion's COARSER identity rule, tried — and where it stops.  (2026-11-25)
--
-- N18 identified sets by the SAME CONSTRUCTION.  Hinnion's next step identifies {x : φ} and {x : ψ} when φ and ψ
-- are STRONGLY equivalent (the same status, both ways); with the whole theory as the prover this brings his
-- contradiction back (RML 42, p. 52).  The curator (2026-11-25): "все равно надо попробовать — мы не знаем, на чём
-- именно мы зависнем, а это важно".  The rule is a LADDER, by what the equivalence may consult:
--
--   STEP 1 — PURE LOGIC.  φ and ψ have the same strong-Kleene status under EVERY valuation of their atoms
--            (`StrEq`; membership, identity and ∀-formulas are atoms).  It consults nothing in the model.
--            Measured here: the rule is a positive inductive clause, consistency is proved, comprehension still a
--            law, earned identity transports membership (`transport2`), and it identifies what N18 could not —
--            {x : ¬⊤} ≡ {x : ¬(⊤ ∧ ⊤)} (`zero_strong`: N18's `intensional_cost` removed), x∈a ∧ x∈b against
--            x∈b ∧ x∈a, ¬¬φ against φ.  Russell stays Z; Hinnion's τ* ∈ τ* is still grounded neither way
--            (`taustar2_quarantine`): t∈x ∧ x∈φ is not strongly equivalent to t∈x in pure logic.
--   STEP 2 — THE MODEL.  "the same memberships as established so far".  It STOPS here: the identity clause is not
--            monotone in the information (`model_identity_not_monotone`): with nothing established, {x : ⊤} and
--            {x : ¬⊤} agree everywhere and would be identified; establishing ⊤ alone separates them.  A clause that
--            withdraws what it granted when more is known has no least fixed point (Kleene/Kripke need monotone):
--            the same wall as N12's revoked levels and the 05.11 bisimulation of a growing graph.
--   STEP 3 — THE THEORY (Hinnion's Γ = PST⁺): beyond step 2; his contradiction (not formalised here).
--
-- WHERE WE HANG, then: not at a contradiction, but one step earlier — at the moment identity is allowed to look
-- at the model's own memberships.  Pure-logic intensional identity is safe and strictly stronger than N18.
--
-- Consistency keeps the structural proof of N18 by the same device: a difference may be witnessed only between
-- definitions that are NOT strongly equivalent (`¬ StrEqT a b`) — semantically no loss, since strongly
-- equivalent definitions have the same memberships (`transport2`).

import VR.SetsNaive.Intensional

namespace VRCycle.SetsNaive.Intensional

set_option genInjectivity false

/-! ### Strong-Kleene status of a formula under a valuation of its atoms (every constructor listed: no overlap) -/

def bsel : Bool → Prop → Prop → Prop
  | true, p, _ => p
  | false, _, q => q

/-- `Sk vt vf b φ`: φ has status `b` when the atoms that are `vt` are true and those that are `vf` are false. -/
def Sk (vt vf : IFm → Prop) : Bool → IFm → Prop
  | true, .top => True
  | false, .top => False
  | b, .mem a c => bsel b (vt (.mem a c)) (vf (.mem a c))
  | b, .idt a c => bsel b (vt (.idt a c)) (vf (.idt a c))
  | b, .all φ => bsel b (vt (.all φ)) (vf (.all φ))
  | b, .neg φ => Sk vt vf (!b) φ
  | true, .and φ ψ => Sk vt vf true φ ∧ Sk vt vf true ψ
  | false, .and φ ψ => Sk vt vf false φ ∨ Sk vt vf false ψ

/-- STRONG equivalence in pure logic: the same status, both ways, under every valuation of the atoms. -/
def StrEq (φ ψ : IFm) : Prop := ∀ (vt vf : IFm → Prop) (b : Bool), Sk vt vf b φ ↔ Sk vt vf b ψ

/-- Two closed abstracts with strongly equivalent definitions (at every closed instance). -/
def StrEqT : ITm → ITm → Prop
  | .abs φ, .abs ψ => ∀ c, ICl c → StrEq (φ.inst c) (ψ.inst c)
  | .abs _, .var _ => False
  | .var _, .abs _ => False
  | .var _, .var _ => False

theorem strEq_refl (φ : IFm) : StrEq φ φ := fun _ _ _ => Iff.rfl

theorem strEqT_refl_abs (φ : IFm) : StrEqT (.abs φ) (.abs φ) := fun c _ => strEq_refl (φ.inst c)

/-- The grounded register with STEP-1 identity: earned by strongly equivalent definitions, refuted by a witness
between definitions that are not. -/
inductive IVal2 : Bool → IFm → Prop where
  | top : IVal2 true .top
  | memT {a φ} : IVal2 true (φ.inst a) → IVal2 true (.mem a (.abs φ))
  | memF {a φ} : IVal2 false (φ.inst a) → IVal2 false (.mem a (.abs φ))
  | idS {a b} : StrEqT a b → IVal2 true (.idt a b)
  | idFl {a b} (c : ITm) : ICl c → ¬ StrEqT a b → IVal2 true (.mem c a) → IVal2 false (.mem c b) →
      IVal2 false (.idt a b)
  | idFr {a b} (c : ITm) : ICl c → ¬ StrEqT a b → IVal2 false (.mem c a) → IVal2 true (.mem c b) →
      IVal2 false (.idt a b)
  | negT {φ} : IVal2 false φ → IVal2 true (.neg φ)
  | negF {φ} : IVal2 true φ → IVal2 false (.neg φ)
  | andT {φ ψ} : IVal2 true φ → IVal2 true ψ → IVal2 true (.and φ ψ)
  | andFl {φ ψ} : IVal2 false φ → IVal2 false (.and φ ψ)
  | andFr {φ ψ} : IVal2 false ψ → IVal2 false (.and φ ψ)
  | allT {φ} : (∀ c, ICl c → IVal2 true (φ.inst c)) → IVal2 true (.all φ)
  | allF {φ} (c : ITm) : ICl c → IVal2 false (φ.inst c) → IVal2 false (.all φ)

/-- Consistency, with step-1 identity. -/
theorem iconsistent2 : ∀ {b φ}, IVal2 b φ → IVal2 (!b) φ → False := by
  intro b φ h
  induction h with
  | top => intro h'; cases h'
  | memT _ ih => intro h'; cases h' with | memF h'' => exact ih h''
  | memF _ ih => intro h'; cases h' with | memT h'' => exact ih h''
  | idS hs => intro h'; cases h' with
      | idFl _ _ hn _ _ => exact hn hs
      | idFr _ _ hn _ _ => exact hn hs
  | idFl _ _ hn _ _ _ _ => intro h'; cases h' with | idS hs => exact hn hs
  | idFr _ _ hn _ _ _ _ => intro h'; cases h' with | idS hs => exact hn hs
  | negT _ ih => intro h'; cases h' with | negF h'' => exact ih h''
  | negF _ ih => intro h'; cases h' with | negT h'' => exact ih h''
  | andT _ _ ih1 ih2 => intro h'; cases h' with
      | andFl h'' => exact ih1 h''
      | andFr h'' => exact ih2 h''
  | andFl _ ih => intro h'; cases h' with | andT h'' _ => exact ih h''
  | andFr _ ih => intro h'; cases h' with | andT _ h'' => exact ih h''
  | allT _ ih => intro h'; cases h' with | allF c hc h'' => exact ih c hc h''
  | allF c hc _ ih => intro h'; cases h' with | allT h'' => exact ih (h'' c hc)

theorem icomprehension2 (b : Bool) (a : ITm) (φ : IFm) :
    IVal2 b (.mem a (.abs φ)) ↔ IVal2 b (φ.inst a) := by
  constructor
  · intro h
    cases b with
    | true => cases h with | memT h => exact h
    | false => cases h with | memF h => exact h
  · intro h
    cases b with
    | true => exact .memT h
    | false => exact .memF h

theorem neg2 (b : Bool) (φ : IFm) : IVal2 b (.neg φ) ↔ IVal2 (!b) φ := by
  cases b with
  | true => exact ⟨fun h => by cases h with | negT h => exact h, fun h => .negT h⟩
  | false => exact ⟨fun h => by cases h with | negF h => exact h, fun h => .negF h⟩

/-- **The register is strong-Kleene compositional over the atoms**: a formula's status is `Sk` of its atoms'. -/
theorem comp2 : ∀ (φ : IFm) (b : Bool), IVal2 b φ ↔ Sk (IVal2 true) (IVal2 false) b φ
  | .top, true => ⟨fun _ => trivial, fun _ => .top⟩
  | .top, false => ⟨(fun h => by cases h), (fun h => False.elim h)⟩
  | .mem _ _, true => Iff.rfl
  | .mem _ _, false => Iff.rfl
  | .idt _ _, true => Iff.rfl
  | .idt _ _, false => Iff.rfl
  | .all _, true => Iff.rfl
  | .all _, false => Iff.rfl
  | .neg φ, true => (neg2 true φ).trans (comp2 φ false)
  | .neg φ, false => (neg2 false φ).trans (comp2 φ true)
  | .and φ ψ, true =>
    ⟨fun h => by cases h with | andT h1 h2 => exact ⟨(comp2 φ true).mp h1, (comp2 ψ true).mp h2⟩,
     fun h => .andT ((comp2 φ true).mpr h.1) ((comp2 ψ true).mpr h.2)⟩
  | .and φ ψ, false =>
    ⟨fun h => by cases h with
       | andFl h => exact .inl ((comp2 φ false).mp h)
       | andFr h => exact .inr ((comp2 ψ false).mp h),
     fun h => match h with
       | .inl h => .andFl ((comp2 φ false).mpr h)
       | .inr h => .andFr ((comp2 ψ false).mpr h)⟩

/-- **Earned step-1 identity transports membership**, both ways, every status. -/
theorem transport2 {φ ψ : IFm} (hs : StrEqT (.abs φ) (.abs ψ)) {c : ITm} (hc : ICl c) (b : Bool) :
    IVal2 b (.mem c (.abs φ)) ↔ IVal2 b (.mem c (.abs ψ)) :=
  (icomprehension2 b c φ).trans ((comp2 _ b).trans (((hs c hc) _ _ b).trans
    ((comp2 _ b).symm.trans (icomprehension2 b c ψ).symm)))

/-! ### What step 1 identifies that N18 could not -/

/-- {x : ¬⊤} ≡ {x : ¬(⊤ ∧ ⊤)} — N18's `intensional_cost` removed. -/
theorem zero_strong : IVal2 true (.idt izero izero') :=
  .idS (fun _ _ vt vf b => by
    cases b with
    | true => exact ⟨fun h => False.elim h, fun h => h.elim id id⟩
    | false => exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩)

/-- {x : x∈a ∧ x∈b} ≡ {x : x∈b ∧ x∈a}. -/
theorem and_comm_strong (a b : ITm) (ha : ICl a) (hb : ICl b) :
    IVal2 true (.idt (.abs (.and (.mem (.var 0) a) (.mem (.var 0) b)))
                     (.abs (.and (.mem (.var 0) b) (.mem (.var 0) a)))) :=
  .idS (fun c _ vt vf bb => by
    show Sk vt vf bb (.and (.mem c (ITm.subst 0 c a)) (.mem c (ITm.subst 0 c b)))
      ↔ Sk vt vf bb (.and (.mem c (ITm.subst 0 c b)) (.mem c (ITm.subst 0 c a)))
    rw [ICl.subst ha, ICl.subst hb]
    cases bb with
    | true => exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    | false => exact ⟨fun h => h.elim .inr .inl, fun h => h.elim .inr .inl⟩)

/-- {x : ¬¬φ} ≡ {x : φ}, for every body. -/
theorem dneg_strong (φ : IFm) : IVal2 true (.idt (.abs (.neg (.neg φ))) (.abs φ)) :=
  .idS (fun c _ vt vf b => by cases b <;> exact Iff.rfl)

/-! ### Russell and Hinnion's τ*, under step 1 -/

theorem iruss2_aux : ∀ {b φ}, IVal2 b φ → φ ≠ .mem IR IR ∧ φ ≠ .neg (.mem IR IR) := by
  intro b φ h
  induction h with
  | memT _ ih => exact ⟨(by intro e; cases e; exact ih.2 IR_inst), (by intro e; cases e)⟩
  | memF _ ih => exact ⟨(by intro e; cases e; exact ih.2 IR_inst), (by intro e; cases e)⟩
  | negT _ ih => exact ⟨(by intro e; cases e), (by intro e; cases e; exact ih.1 rfl)⟩
  | negF _ ih => exact ⟨(by intro e; cases e), (by intro e; cases e; exact ih.1 rfl)⟩
  | _ => exact ⟨(by intro e; cases e), (by intro e; cases e)⟩

theorem russell2_quarantined (b : Bool) : ¬ IVal2 b (.mem IR IR) := fun h => (iruss2_aux h).1 rfl

theorem no_member_phi2 (c : ITm) (b : Bool) : ¬ IVal2 b (.mem c iphi) := by
  intro h
  cases b with
  | true => cases h with | memT h => exact russell2_quarantined true h
  | false => cases h with | memF h => exact russell2_quarantined false h

/-- τ(t) ∩ φ and τ(t) are NOT strongly equivalent in pure logic: value the atom `t∈0` true and `0∈φ` not. -/
theorem meet_tau_not_strEq {t : ITm} (ht : ICl t) : ¬ StrEqT (imeet t) (itau t) := by
  intro hs
  have h := hs izero izero_closed (fun χ => χ = .mem t izero) (fun _ => False) true
  rw [imeet_inst ht, itau_inst ht] at h
  have hl := h.mpr rfl
  have e : IFm.mem izero iphi = IFm.mem t izero := hl.2
  have e2 : iphi = izero := congrArg (fun χ => match χ with
    | .mem _ y => y | .top => izero | .idt _ _ => izero | .neg _ => izero | .and _ _ => izero
    | .all _ => izero) e
  have e3 : IFm.mem IR IR = IFm.neg .top := congrArg ITm.body e2
  cases e3

theorem meet_tau_quarantine2 {t : ITm} (ht : ICl t) :
    ¬ IVal2 true (.idt (imeet t) (itau t)) ∧ ¬ IVal2 false (.idt (imeet t) (itau t)) := by
  constructor
  · intro h; cases h with | idS hs => exact meet_tau_not_strEq ht hs
  · intro h
    cases h with
    | idFl c _ _ h1 _ =>
        cases h1 with
        | memT h1 =>
          rw [imeet_inst ht] at h1
          cases h1 with | andT _ h1 => exact no_member_phi2 c true h1
    | idFr c _ _ h1 h2 =>
        cases h2 with
        | memT h2 =>
          rw [itau_inst ht] at h2
          cases h1 with
          | memF h1 =>
            rw [imeet_inst ht] at h1
            cases h1 with
            | andFl h1 => exact iconsistent2 h2 h1
            | andFr h1 => exact no_member_phi2 c false h1

/-- **Hinnion's τ* ∈ τ*, under step-1 identity, is still grounded neither way.** -/
theorem taustar2_quarantine (b : Bool) : ¬ IVal2 b (.mem itaustar itaustar) := by
  intro h
  have h' := (icomprehension2 b itaustar _).mp h
  rw [itaustar_inst itaustar] at h'
  cases b with
  | true => exact (meet_tau_quarantine2 itaustar_closed).1 h'
  | false => exact (meet_tau_quarantine2 itaustar_closed).2 h'

/-! ### Step 2 — where it stops: identity that consults the model is not monotone -/

/-- Identity "by the memberships established so far" in an assignment `P` (both statuses, every closed probe). -/
def ModelId (P : Bool → IFm → Prop) (φ ψ : IFm) : Prop :=
  ∀ c, ICl c → ((P true (φ.inst c) ↔ P true (ψ.inst c)) ∧ (P false (φ.inst c) ↔ P false (ψ.inst c)))

/-- **Not monotone.** With nothing established, V = {x : ⊤} and ∅ = {x : ¬⊤} agree at every probe and would be
identified; establishing ⊤ alone — more information — separates them.  A clause that withdraws what it granted
has no least fixed point: here the coarse rule stops, before any contradiction. -/
theorem model_identity_not_monotone :
    (∀ b φ, (fun _ _ => False : Bool → IFm → Prop) b φ → (fun b φ => b = true ∧ φ = .top) b φ) ∧
    ModelId (fun _ _ => False) .top (.neg .top) ∧
    ¬ ModelId (fun b φ => b = true ∧ φ = .top) .top (.neg .top) := by
  refine ⟨fun _ _ h => False.elim h, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, ?_⟩
  intro h
  have hc := ((h izero izero_closed).1).mp ⟨rfl, rfl⟩
  cases hc.2

end VRCycle.SetsNaive.Intensional

#print axioms VRCycle.SetsNaive.Intensional.iconsistent2
#print axioms VRCycle.SetsNaive.Intensional.icomprehension2
#print axioms VRCycle.SetsNaive.Intensional.comp2
#print axioms VRCycle.SetsNaive.Intensional.transport2
#print axioms VRCycle.SetsNaive.Intensional.zero_strong
#print axioms VRCycle.SetsNaive.Intensional.and_comm_strong
#print axioms VRCycle.SetsNaive.Intensional.dneg_strong
#print axioms VRCycle.SetsNaive.Intensional.russell2_quarantined
#print axioms VRCycle.SetsNaive.Intensional.meet_tau_not_strEq
#print axioms VRCycle.SetsNaive.Intensional.taustar2_quarantine
#print axioms VRCycle.SetsNaive.Intensional.model_identity_not_monotone
