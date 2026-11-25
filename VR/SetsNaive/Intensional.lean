-- VR/SetsNaive/Intensional.lean
-- VR-Sets, naive edition — Stage N18: INTENSIONAL identity, after Hinnion.  (2026-11-25)
--
-- THE WALL OF N10. Identity by extension, `a ≐ b := ∀z (z∈a ↔ z∈b)`, runs an UNBOUNDED ∀ over every
-- closed term, the dirty probe D = {x : R∈R} included; so an earned identity forces both sides to be
-- trivial (`earned_identity_trivial`), X ≐ X is quarantined for every nontrivial X, and the von Neumann
-- 2 loses its member 1 (`vn_two_breaks`).  N11 went round it with the carrier's identity (names only);
-- N12's levels counted Z against Z as agreement — identity THROUGH the mark — and were revoked.
--
-- THE MOVE (R. Hinnion, "Intensional solutions to the identity problem for partial sets", Reports on
-- Mathematical Logic 42 (2007), 47–69; the curator's "да", 2026-11-25).  In Gilmore's partial set theory
-- EXTENSIONALITY as an identification of objects is refuted (Hinnion 1987: ρ, φ, τ, τ*), and Hinnion
-- identifies sets INTENSIONALLY instead — by the defining formulas, not by surveying members — and
-- differentiates them by a witness.  Here, in its most operational form ("делание, не бытие"):
--
--   * identity is EARNED by the SAME CONSTRUCTION: `a ≡ a` for every closed term (`idT`);
--   * it is REFUTED by a WITNESSED DIFFERENCE between two distinct constructions: some closed c is an earned
--     member of one and an earned non-member of the other (`idFl`, `idFr`) — apartness, as VR reads ≠;
--   * otherwise it stays Z: two different constructions with no separating witness are NOT identified
--     (`intensional_cost`: {x : ¬⊤} and {x : ¬(⊤ ∧ ⊤)} — same members, none — are neither ≡ nor ≢).
--
-- The atom never runs a ∀ over the universe, so D never enters it: the wall of N10 is gone.  Machine-
-- checked, on the empty axiom list:
--   * `iconsistent`, `icomprehension` — the naive laws survive the new atom;
--   * `self_identity` — X ≡ X is EARNED for every closed X (N10: quarantined for every nontrivial X);
--   * `zero_in_one`, `zero_in_two`, `one_in_two` — the von Neumann 2 has BOTH members: 1 ∈ 2 is EARNED
--     (N10: `vn_two_breaks`);
--   * `one_ne_zero`, `two_ne_zero`, `two_ne_one`, `two_not_in_two`, `one_not_in_one` — differences earned by
--     witnesses;
--   * `russell_still_quarantined` — the new atom does not touch Russell: R∈R stays Z;
--   * `intensional_cost` — the price, stated: coextensive but differently written sets are not identified;
--   * `ivn_mem`, `ivn_not_mem`, `ivn_mem_decided` — EVERY von Neumann numeral n = {x : x ≡ 0 ∨ … ∨ x ≡ n−1}:
--     k ∈ m is EARNED for k < m and REFUTED for k ≥ m — all decided; `ivn_idt_self`, `ivn_idt_ne` — identity
--     between numerals is earned for the same one and refuted, by a witness, for different ones.  The naive
--     layer carries ℕ's order and identity by itself (N10: impossible for `≐`; N11: borrowed from the carrier);
--   * `meet_tau_quarantine`, `taustar_quarantine` — Hinnion's refutation of EXT (ρ, φ, τ, τ*), read here: the
--     identity τ(t) ∩ φ ≡ τ(t) is Z for every t (φ's cells are all Russell's), so τ* ∈ τ* is grounded neither
--     way — the contradiction needs an identification that this atom never makes.
--
-- NOT CLAIMED: that this is extensionality.  Extensionality as an identification of objects contradicts
-- naive comprehension (Hinnion 1987); this is the intensional route Hinnion proposes, at its finest grain
-- (the same construction).  Coarser intensional rules (identity by PROVABLE strong equivalence of the
-- defining formulas) are Hinnion's next step and are not taken here: with the full theory as the prover
-- they bring the contradiction back (his p. 52), which is why he restricts to predicative terms.
--
-- Self-contained over `Syntax.lean` (its helper lemmas), its own language: the N1 terms plus the atom `≡`.

import VR.SetsNaive.Syntax

namespace VRCycle.SetsNaive.Intensional

set_option genInjectivity false

mutual
/-- Terms of the intensional language: variables and set abstracts (no names, no carrier). -/
inductive ITm where
  | var : Nat → ITm
  | abs : IFm → ITm
/-- Formulas: N1's, plus the identity atom `idt a b` (read `a ≡ b`). -/
inductive IFm where
  | top : IFm
  | mem : ITm → ITm → IFm
  | idt : ITm → ITm → IFm
  | neg : IFm → IFm
  | and : IFm → IFm → IFm
  | all : IFm → IFm
end

mutual
def ITm.subst (k : Nat) (c : ITm) : ITm → ITm
  | .var n => if n = k then c else .var n
  | .abs φ => .abs (IFm.subst (k + 1) c φ)
def IFm.subst (k : Nat) (c : ITm) : IFm → IFm
  | .top => .top
  | .mem a b => .mem (ITm.subst k c a) (ITm.subst k c b)
  | .idt a b => .idt (ITm.subst k c a) (ITm.subst k c b)
  | .neg φ => .neg (IFm.subst k c φ)
  | .and φ ψ => .and (IFm.subst k c φ) (IFm.subst k c ψ)
  | .all φ => .all (IFm.subst (k + 1) c φ)
end

abbrev IFm.inst (φ : IFm) (c : ITm) : IFm := φ.subst 0 c

mutual
def ITm.closedAt (d : Nat) : ITm → Bool
  | .var n => Nat.blt n d
  | .abs φ => IFm.closedAt (d + 1) φ
def IFm.closedAt (d : Nat) : IFm → Bool
  | .top => true
  | .mem a b => ITm.closedAt d a && ITm.closedAt d b
  | .idt a b => ITm.closedAt d a && ITm.closedAt d b
  | .neg φ => IFm.closedAt d φ
  | .and φ ψ => IFm.closedAt d φ && IFm.closedAt d ψ
  | .all φ => IFm.closedAt (d + 1) φ
end

/-- A closed term: an object of the universe. -/
def ICl (t : ITm) : Prop := ITm.closedAt 0 t = true

mutual
theorem ITm.subst_closed (c : ITm) : ∀ (t : ITm) (d k : Nat),
    ITm.closedAt d t = true → Nat.ble d k = true → ITm.subst k c t = t
  | .var n, d, k, h, hk => by
      show (if n = k then c else .var n) = .var n
      have hne : ¬ (n = k) := fun e => by subst e; exact blt_ble_absurd n d h hk
      rw [if_neg hne]
  | .abs φ, d, k, h, hk => by
      show ITm.abs (IFm.subst (k + 1) c φ) = .abs φ
      rw [IFm.subst_closed c φ (d + 1) (k + 1) h hk]
theorem IFm.subst_closed (c : ITm) : ∀ (φ : IFm) (d k : Nat),
    IFm.closedAt d φ = true → Nat.ble d k = true → IFm.subst k c φ = φ
  | .top, _, _, _, _ => rfl
  | .mem a b, d, k, h, hk => by
      show IFm.mem (ITm.subst k c a) (ITm.subst k c b) = .mem a b
      rw [ITm.subst_closed c a d k (band_l h) hk, ITm.subst_closed c b d k (band_r h) hk]
  | .idt a b, d, k, h, hk => by
      show IFm.idt (ITm.subst k c a) (ITm.subst k c b) = .idt a b
      rw [ITm.subst_closed c a d k (band_l h) hk, ITm.subst_closed c b d k (band_r h) hk]
  | .neg φ, d, k, h, hk => by
      show IFm.neg (IFm.subst k c φ) = .neg φ
      rw [IFm.subst_closed c φ d k h hk]
  | .and φ ψ, d, k, h, hk => by
      show IFm.and (IFm.subst k c φ) (IFm.subst k c ψ) = .and φ ψ
      rw [IFm.subst_closed c φ d k (band_l h) hk, IFm.subst_closed c ψ d k (band_r h) hk]
  | .all φ, d, k, h, hk => by
      show IFm.all (IFm.subst (k + 1) c φ) = .all φ
      rw [IFm.subst_closed c φ (d + 1) (k + 1) h hk]
end

theorem ICl.subst {t : ITm} (h : ICl t) (k : Nat) (c : ITm) : ITm.subst k c t = t :=
  ITm.subst_closed c t 0 k h (ble_zero k)

/-- The grounded register of the intensional language: N2's rules, plus the identity atom —
EARNED by the same construction, REFUTED by a witness separating two distinct constructions. -/
inductive IVal : Bool → IFm → Prop where
  | top : IVal true .top
  | memT {a φ} : IVal true (φ.inst a) → IVal true (.mem a (.abs φ))
  | memF {a φ} : IVal false (φ.inst a) → IVal false (.mem a (.abs φ))
  | idT {a} : ICl a → IVal true (.idt a a)
  | idFl {a b} (c : ITm) : ICl c → a ≠ b → IVal true (.mem c a) → IVal false (.mem c b) → IVal false (.idt a b)
  | idFr {a b} (c : ITm) : ICl c → a ≠ b → IVal false (.mem c a) → IVal true (.mem c b) → IVal false (.idt a b)
  | negT {φ} : IVal false φ → IVal true (.neg φ)
  | negF {φ} : IVal true φ → IVal false (.neg φ)
  | andT {φ ψ} : IVal true φ → IVal true ψ → IVal true (.and φ ψ)
  | andFl {φ ψ} : IVal false φ → IVal false (.and φ ψ)
  | andFr {φ ψ} : IVal false ψ → IVal false (.and φ ψ)
  | allT {φ} : (∀ c, ICl c → IVal true (φ.inst c)) → IVal true (.all φ)
  | allF {φ} (c : ITm) : ICl c → IVal false (φ.inst c) → IVal false (.all φ)

/-- Consistency survives the identity atom: nothing is grounded both ways. -/
theorem iconsistent : ∀ {b φ}, IVal b φ → IVal (!b) φ → False := by
  intro b φ h
  induction h with
  | top => intro h'; cases h'
  | memT _ ih => intro h'; cases h' with | memF h'' => exact ih h''
  | memF _ ih => intro h'; cases h' with | memT h'' => exact ih h''
  | idT _ => intro h'; cases h' with
      | idFl _ _ hne _ _ => exact hne rfl
      | idFr _ _ hne _ _ => exact hne rfl
  | idFl _ _ hne _ _ _ _ => intro h'; cases h' with | idT _ => exact hne rfl
  | idFr _ _ hne _ _ _ _ => intro h'; cases h' with | idT _ => exact hne rfl
  | negT _ ih => intro h'; cases h' with | negF h'' => exact ih h''
  | negF _ ih => intro h'; cases h' with | negT h'' => exact ih h''
  | andT _ _ ih1 ih2 => intro h'; cases h' with
      | andFl h'' => exact ih1 h''
      | andFr h'' => exact ih2 h''
  | andFl _ ih => intro h'; cases h' with | andT h'' _ => exact ih h''
  | andFr _ ih => intro h'; cases h' with | andT _ h'' => exact ih h''
  | allT _ ih => intro h'; cases h' with | allF c hc h'' => exact ih c hc h''
  | allF c hc _ ih => intro h'; cases h' with | allT h'' => exact ih (h'' c hc)

/-- Naive comprehension is still a law in every cell. -/
theorem icomprehension (b : Bool) (a : ITm) (φ : IFm) :
    IVal b (.mem a (.abs φ)) ↔ IVal b (φ.inst a) := by
  constructor
  · intro h
    cases b with
    | true => cases h with | memT h => exact h
    | false => cases h with | memF h => exact h
  · intro h
    cases b with
    | true => exact .memT h
    | false => exact .memF h

/-- **Self-identity is earned for every closed term** — N10 had it quarantined for every nontrivial set. -/
theorem self_identity {X : ITm} (hX : ICl X) : IVal true (.idt X X) := .idT hX

/-! ### The von Neumann numerals, intensionally -/

/-- `φ ∨ ψ` as `¬(¬φ ∧ ¬ψ)`. -/
def IFm.or (φ ψ : IFm) : IFm := .neg (.and (.neg φ) (.neg ψ))

/-- 0 = {x : ¬⊤}, 1 = {x : x ≡ 0}, 2 = {x : x ≡ 0 ∨ x ≡ 1}. -/
def izero : ITm := .abs (.neg .top)
def ione : ITm := .abs (.idt (.var 0) izero)
def itwo : ITm := .abs (IFm.or (.idt (.var 0) izero) (.idt (.var 0) ione))

theorem izero_closed : ICl izero := rfl
theorem ione_closed : ICl ione := rfl
theorem itwo_closed : ICl itwo := rfl

theorem zero_ne_one : izero ≠ ione := fun h => by cases h
theorem one_ne_zero' : ione ≠ izero := fun h => by cases h
theorem two_ne_zero' : itwo ≠ izero := fun h => by cases h
theorem two_ne_one' : itwo ≠ ione := fun h => by cases h

/-- Nothing is a member of 0. -/
theorem not_in_zero (c : ITm) : IVal false (.mem c izero) := .memF (.negF .top)

theorem zero_in_one : IVal true (.mem izero ione) := .memT (.idT izero_closed)

/-- 1 ≢ 0: the witness 0 — an earned member of 1, an earned non-member of 0. -/
theorem one_ne_zero : IVal false (.idt ione izero) :=
  .idFl izero izero_closed one_ne_zero' zero_in_one (not_in_zero izero)

theorem one_not_in_one : IVal false (.mem ione ione) := .memF one_ne_zero

theorem zero_in_two : IVal true (.mem izero itwo) :=
  .memT (.negT (.andFl (.negF (.idT izero_closed))))

/-- **1 ∈ 2 is EARNED** — the von Neumann 2 has both its members (N10: `vn_two_breaks`). -/
theorem one_in_two : IVal true (.mem ione itwo) :=
  .memT (.negT (.andFr (.negF (.idT ione_closed))))

/-- 2 ≢ 0 (witness 0) and 2 ≢ 1 (witness 1). -/
theorem two_ne_zero : IVal false (.idt itwo izero) :=
  .idFl izero izero_closed two_ne_zero' zero_in_two (not_in_zero izero)

theorem two_ne_one : IVal false (.idt itwo ione) :=
  .idFl ione ione_closed two_ne_one' one_in_two one_not_in_one

/-- 2 ∉ 2: neither 2 ≡ 0 nor 2 ≡ 1. -/
theorem two_not_in_two : IVal false (.mem itwo itwo) :=
  .memF (.negF (.andT (.negT two_ne_zero) (.negT two_ne_one)))

/-! ### Russell is untouched -/

/-- R = {x : ¬ x∈x}. -/
def IR : ITm := .abs (.neg (.mem (.var 0) (.var 0)))

theorem IR_inst : (IFm.neg (.mem (.var 0) (.var 0))).inst IR = .neg (.mem IR IR) := rfl

theorem iruss_aux : ∀ {b φ}, IVal b φ → φ ≠ .mem IR IR ∧ φ ≠ .neg (.mem IR IR) := by
  intro b φ h
  induction h with
  | memT _ ih => exact ⟨(by intro e; cases e; exact ih.2 IR_inst), (by intro e; cases e)⟩
  | memF _ ih => exact ⟨(by intro e; cases e; exact ih.2 IR_inst), (by intro e; cases e)⟩
  | negT _ ih => exact ⟨(by intro e; cases e), (by intro e; cases e; exact ih.1 rfl)⟩
  | negF _ ih => exact ⟨(by intro e; cases e), (by intro e; cases e; exact ih.1 rfl)⟩
  | _ => exact ⟨(by intro e; cases e), (by intro e; cases e)⟩

/-- The identity atom does not touch Russell: R∈R is grounded neither way. -/
theorem russell_still_quarantined (b : Bool) : ¬ IVal b (.mem IR IR) :=
  fun h => (iruss_aux h).1 rfl

/-! ### The price, stated -/

/-- A second empty set, written differently: {x : ¬(⊤ ∧ ⊤)}. -/
def izero' : ITm := .abs (.neg (.and .top .top))

theorem no_member_zero (c : ITm) : ¬ IVal true (.mem c izero) := by
  intro h; cases h with | memT h => cases h with | negT h => cases h

theorem no_member_zero' (c : ITm) : ¬ IVal true (.mem c izero') := by
  intro h
  cases h with
  | memT h => cases h with
    | negT h => cases h with
      | andFl h => cases h
      | andFr h => cases h

/-- **The intensional cost**: two coextensive sets (both empty) written differently are NOT identified —
not earned (different constructions), not refuted (no witness can separate them): the atom stays Z. -/
theorem intensional_cost : ¬ IVal true (.idt izero izero') ∧ ¬ IVal false (.idt izero izero') := by
  constructor
  · intro h; cases h
  · intro h
    cases h with
    | idFl c _ _ h1 _ => exact no_member_zero c h1
    | idFr c _ _ _ h2 => exact no_member_zero' c h2

/-! ### Hinnion's construction, read here: the identity atom over a dirty set is Z, and τ* ∈ τ* with it -/

/-- φ = {x : R∈R} — Hinnion's "double empty" set (every cell dirty). -/
def iphi : ITm := .abs (.mem IR IR)
theorem iphi_closed : ICl iphi := rfl

/-- τ(t) = {x : t ∈ x} and τ(t) ∩ φ = {x : t ∈ x ∧ x ∈ φ}, for a closed t. -/
def itau (t : ITm) : ITm := .abs (.mem t (.var 0))
def imeet (t : ITm) : ITm := .abs (.and (.mem t (.var 0)) (.mem (.var 0) iphi))

theorem itau_inst {t : ITm} (ht : ICl t) (c : ITm) : (IFm.mem t (.var 0)).inst c = .mem t c := by
  show IFm.mem (ITm.subst 0 c t) (ITm.subst 0 c (.var 0)) = .mem t c
  rw [ICl.subst ht]; rfl

theorem imeet_inst {t : ITm} (ht : ICl t) (c : ITm) :
    (IFm.and (.mem t (.var 0)) (.mem (.var 0) iphi)).inst c = .and (.mem t c) (.mem c iphi) := by
  show IFm.and (.mem (ITm.subst 0 c t) (ITm.subst 0 c (.var 0))) (.mem (ITm.subst 0 c (.var 0)) (ITm.subst 0 c iphi))
    = .and (.mem t c) (.mem c iphi)
  rw [ICl.subst ht, ICl.subst iphi_closed]; rfl

theorem no_member_phi (c : ITm) (b : Bool) : ¬ IVal b (.mem c iphi) := by
  intro h
  cases b with
  | true => cases h with | memT h => exact russell_still_quarantined true h
  | false => cases h with | memF h => exact russell_still_quarantined false h

/-- **τ(t) ∩ φ ≡ τ(t) is Z for every closed t**: not earned (two different constructions), not refuted (a
witness would need a decided cell of φ — and every cell of φ is Russell's). -/
theorem meet_tau_quarantine {t : ITm} (ht : ICl t) :
    ¬ IVal true (.idt (imeet t) (itau t)) ∧ ¬ IVal false (.idt (imeet t) (itau t)) := by
  constructor
  · intro h; cases h
  · intro h
    cases h with
    | idFl c _ _ h1 _ =>
        cases h1 with
        | memT h1 =>
          rw [imeet_inst ht] at h1
          cases h1 with | andT _ h1 => exact no_member_phi c true h1
    | idFr c _ _ h1 h2 =>
        cases h2 with
        | memT h2 =>
          rw [itau_inst ht] at h2
          cases h1 with
          | memF h1 =>
            rw [imeet_inst ht] at h1
            cases h1 with
            | andFl h1 => exact iconsistent h2 h1
            | andFr h1 => exact no_member_phi c false h1

/-- τ* = {t : τ(t) ∩ φ ≡ τ(t)} (the outer t is index 1 inside the inner abstracts). -/
def itaustar : ITm :=
  .abs (.idt (.abs (.and (.mem (.var 1) (.var 0)) (.mem (.var 0) iphi))) (.abs (.mem (.var 1) (.var 0))))
theorem itaustar_closed : ICl itaustar := rfl

theorem itaustar_inst (t : ITm) :
    (IFm.idt (.abs (.and (.mem (.var 1) (.var 0)) (.mem (.var 0) iphi))) (.abs (.mem (.var 1) (.var 0)))).inst t
      = .idt (imeet t) (itau t) := by
  show IFm.idt (.abs (.and (.mem (ITm.subst 1 t (.var 1)) (ITm.subst 1 t (.var 0)))
        (.mem (ITm.subst 1 t (.var 0)) (ITm.subst 1 t iphi))))
      (.abs (.mem (ITm.subst 1 t (.var 1)) (ITm.subst 1 t (.var 0)))) = .idt (imeet t) (itau t)
  rw [ICl.subst iphi_closed]; rfl

/-- **Hinnion's τ* ∈ τ*, read here, is grounded neither way**: the step "τ(τ*) ∩ φ = τ(τ*)" that EXT supplies
in Gilmore's theory is not supplied here — the identity atom over φ is Z — and no contradiction follows. -/
theorem taustar_quarantine (b : Bool) : ¬ IVal b (.mem itaustar itaustar) := by
  intro h
  have h' := (icomprehension b itaustar _).mp h
  rw [itaustar_inst itaustar] at h'
  cases b with
  | true => exact (meet_tau_quarantine itaustar_closed).1 h'
  | false => exact (meet_tau_quarantine itaustar_closed).2 h'

/-! ### Every von Neumann numeral, intensionally (the general case)

`n = {x : x ≡ 0 ∨ … ∨ x ≡ n−1}`, built by recursion.  Membership between numerals is DECIDED for all k, m
(`ivn_mem`, `ivn_not_mem`), and so is identity (`ivn_idt_ne`): the naive layer now carries ℕ's order and
identity by itself — what N10 measured impossible for `≐`, and N11 had to borrow from the carrier. -/

/-- Natural-number facts on `Nat.ble`/`Nat.blt` (hand-rolled: the library's carry `propext`). -/
theorem ible_refl : ∀ k : Nat, Nat.ble k k = true
  | 0 => rfl
  | k + 1 => ible_refl k

theorem iblt_zero_false (k : Nat) : ¬ Nat.blt k 0 = true := fun h => Bool.noConfusion h

theorem iblt_irrefl : ∀ m : Nat, Nat.blt m m = false
  | 0 => rfl
  | m + 1 => iblt_irrefl m

theorem ible_cases : ∀ k n : Nat, Nat.ble k n = true → Nat.ble (k + 1) n = true ∨ k = n
  | 0, 0, _ => .inr rfl
  | 0, _ + 1, _ => .inl rfl
  | _ + 1, 0, h => absurd h (fun h => Bool.noConfusion h)
  | k + 1, n + 1, h => match ible_cases k n h with
    | .inl h' => .inl h'
    | .inr e => .inr (congrArg (· + 1) e)

theorem iblt_succ_cases (k n : Nat) (h : Nat.blt k (n + 1) = true) : Nat.blt k n = true ∨ k = n :=
  ible_cases k n h

theorem ible_of_succ : ∀ k n : Nat, Nat.ble (k + 1) n = true → Nat.ble k n = true
  | _, 0, h => absurd h (fun h => Bool.noConfusion h)
  | 0, _ + 1, _ => rfl
  | k + 1, n + 1, h => ible_of_succ k n h

theorem iflip : ∀ a b : Nat, Nat.ble a b = false → Nat.ble (b + 1) a = true
  | 0, _, h => absurd h (fun h => Bool.noConfusion h)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => iflip a b h

theorem ible_succ_of_ne : ∀ n d : Nat, Nat.ble n d = true → n ≠ d → Nat.ble (n + 1) d = true
  | 0, 0, _, hne => absurd rfl hne
  | 0, _ + 1, _, _ => rfl
  | _ + 1, 0, h, _ => absurd h (fun h => Bool.noConfusion h)
  | n + 1, d + 1, h, hne => ible_succ_of_ne n d h (fun e => hne (congrArg (· + 1) e))

/-- The body of `n`: `x ≡ 0 ∨ … ∨ x ≡ n−1` (the empty disjunction is `¬⊤`). -/
def ibody : Nat → IFm
  | 0 => .neg .top
  | n + 1 => IFm.or (ibody n) (.idt (.var 0) (.abs (ibody n)))

/-- The von Neumann numeral `n`. -/
def ivn (n : Nat) : ITm := .abs (ibody n)

theorem ibody_closed : ∀ (n d : Nat), IFm.closedAt (d + 1) (ibody n) = true
  | 0, _ => rfl
  | n + 1, d => by
    show (IFm.closedAt (d + 1) (ibody n) && (Nat.blt 0 (d + 1) && IFm.closedAt (d + 2) (ibody n))) = true
    rw [ibody_closed n d, ibody_closed n (d + 1)]; rfl

theorem ivn_closed (n : Nat) : ICl (ivn n) := ibody_closed n 0

theorem ibody_inst (m : Nat) (c : ITm) :
    (ibody (m + 1)).inst c = IFm.or ((ibody m).inst c) (.idt c (ivn m)) := by
  show IFm.neg (.and (.neg (IFm.subst 0 c (ibody m))) (.neg (.idt (ITm.subst 0 c (.var 0)) (ITm.subst 0 c (ivn m)))))
    = IFm.or ((ibody m).inst c) (.idt c (ivn m))
  rw [ICl.subst (ivn_closed m)]; rfl

/-- Distinct numerals are distinct constructions. -/
def ITm.body : ITm → IFm
  | .abs φ => φ
  | .var _ => .top

/-- Projections with EVERY constructor listed (an overlapping wildcard match compiles to a matcher that
carries `propext` — MEASURED 2026-11-25 on a counting function; the guard would reject it). -/
def IFm.negArg : IFm → IFm
  | .neg φ => φ
  | .top => .top
  | .mem _ _ => .top
  | .idt _ _ => .top
  | .and _ _ => .top
  | .all _ => .top

def IFm.andL : IFm → IFm
  | .and φ _ => φ
  | .top => .top
  | .mem _ _ => .top
  | .idt _ _ => .top
  | .neg _ => .top
  | .all _ => .top

def IFm.isTop : IFm → Bool
  | .top => true
  | .mem _ _ => false
  | .idt _ _ => false
  | .neg _ => false
  | .and _ _ => false
  | .all _ => false

theorem ibody_inj : ∀ k m : Nat, ibody k = ibody m → k = m
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd (congrArg (fun φ => IFm.isTop (IFm.negArg φ)) h) (fun e => Bool.noConfusion e)
  | _ + 1, 0, h => absurd (congrArg (fun φ => IFm.isTop (IFm.negArg φ)) h) (fun e => Bool.noConfusion e)
  | k + 1, m + 1, h =>
    congrArg (· + 1) (ibody_inj k m (congrArg (fun φ => IFm.negArg (IFm.andL (IFm.negArg φ))) h))

theorem ivn_inj {k m : Nat} (h : ivn k = ivn m) : k = m := ibody_inj k m (congrArg ITm.body h)

theorem or_left {φ ψ : IFm} (h : IVal true φ) : IVal true (IFm.or φ ψ) := .negT (.andFl (.negF h))
theorem or_right {φ ψ : IFm} (h : IVal true ψ) : IVal true (IFm.or φ ψ) := .negT (.andFr (.negF h))
theorem or_false {φ ψ : IFm} (h1 : IVal false φ) (h2 : IVal false ψ) : IVal false (IFm.or φ ψ) :=
  .negF (.andT (.negT h1) (.negT h2))

/-- **k ∈ m is EARNED whenever k < m** — every numeral, not only 2. -/
theorem ivn_mem : ∀ (m k : Nat), Nat.blt k m = true → IVal true (.mem (ivn k) (ivn m))
  | 0, k, h => absurd h (iblt_zero_false k)
  | m + 1, k, h => by
    show IVal true (.mem (ivn k) (.abs (ibody (m + 1))))
    apply IVal.memT
    rw [ibody_inst m (ivn k)]
    cases iblt_succ_cases k m h with
    | inl hl =>
      have hm := ivn_mem m k hl
      cases hm with | memT hb => exact or_left hb
    | inr he =>
      rw [he]
      exact or_right (.idT (ivn_closed m))

/-- **k ∈ m is REFUTED whenever k ≥ m** — by witnesses, all the way down. -/
theorem ivn_not_mem : ∀ (m k : Nat), Nat.blt k m = false → IVal false (.mem (ivn k) (ivn m))
  | 0, _, _ => .memF (.negF .top)
  | m + 1, k, h => by
    show IVal false (.mem (ivn k) (.abs (ibody (m + 1))))
    apply IVal.memF
    rw [ibody_inst m (ivn k)]
    have h' : Nat.ble k m = false := h
    have hkm : Nat.blt k m = false := by
      cases hb : Nat.blt k m with
      | false => rfl
      | true =>
        have := ible_of_succ k m hb
        rw [this] at h'
        exact absurd h' (fun e => Bool.noConfusion e)
    have hmk : Nat.blt m k = true := iflip k m h'
    have hne : ivn k ≠ ivn m := fun e => by
      have ekm := ivn_inj e
      rw [ekm, iblt_irrefl m] at hmk
      exact Bool.noConfusion hmk
    refine or_false ?_ ?_
    · have hb := ivn_not_mem m k hkm
      cases hb with | memF hb => exact hb
    · exact .idFl (ivn m) (ivn_closed m) hne (ivn_mem k m hmk) (ivn_not_mem m m (iblt_irrefl m))

/-- Every membership between numerals is DECIDED: the numerals are clean in the naive layer. -/
theorem ivn_mem_decided (k m : Nat) :
    IVal true (.mem (ivn k) (ivn m)) ∨ IVal false (.mem (ivn k) (ivn m)) := by
  cases hb : Nat.blt k m with
  | true => exact .inl (ivn_mem m k hb)
  | false => exact .inr (ivn_not_mem m k hb)

/-- Identity between numerals: earned for the same numeral … -/
theorem ivn_idt_self (n : Nat) : IVal true (.idt (ivn n) (ivn n)) := .idT (ivn_closed n)

/-- … and REFUTED, by a witness, for different ones. -/
theorem ivn_idt_ne {k m : Nat} (hne : k ≠ m) : IVal false (.idt (ivn k) (ivn m)) := by
  have hne' : ivn k ≠ ivn m := fun e => hne (ivn_inj e)
  cases hb : Nat.blt m k with
  | true => exact .idFl (ivn m) (ivn_closed m) hne' (ivn_mem k m hb) (ivn_not_mem m m (iblt_irrefl m))
  | false =>
    have hle : Nat.ble k m = true := iflip (m + 1) k hb
    have hkm : Nat.blt k m = true := ible_succ_of_ne k m hle hne
    exact .idFr (ivn k) (ivn_closed k) hne' (ivn_not_mem k k (iblt_irrefl k)) (ivn_mem m k hkm)

end VRCycle.SetsNaive.Intensional

#print axioms VRCycle.SetsNaive.Intensional.iconsistent
#print axioms VRCycle.SetsNaive.Intensional.icomprehension
#print axioms VRCycle.SetsNaive.Intensional.self_identity
#print axioms VRCycle.SetsNaive.Intensional.zero_in_one
#print axioms VRCycle.SetsNaive.Intensional.one_ne_zero
#print axioms VRCycle.SetsNaive.Intensional.one_not_in_one
#print axioms VRCycle.SetsNaive.Intensional.zero_in_two
#print axioms VRCycle.SetsNaive.Intensional.one_in_two
#print axioms VRCycle.SetsNaive.Intensional.two_ne_zero
#print axioms VRCycle.SetsNaive.Intensional.two_ne_one
#print axioms VRCycle.SetsNaive.Intensional.two_not_in_two
#print axioms VRCycle.SetsNaive.Intensional.russell_still_quarantined
#print axioms VRCycle.SetsNaive.Intensional.intensional_cost
#print axioms VRCycle.SetsNaive.Intensional.meet_tau_quarantine
#print axioms VRCycle.SetsNaive.Intensional.taustar_quarantine
#print axioms VRCycle.SetsNaive.Intensional.ivn_mem
#print axioms VRCycle.SetsNaive.Intensional.ivn_not_mem
#print axioms VRCycle.SetsNaive.Intensional.ivn_mem_decided
#print axioms VRCycle.SetsNaive.Intensional.ivn_idt_self
#print axioms VRCycle.SetsNaive.Intensional.ivn_idt_ne
