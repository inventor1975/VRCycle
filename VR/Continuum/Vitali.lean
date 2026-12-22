-- VR/Continuum/Vitali.lean
-- Vitali's selection, read on VR's branches: where exactly the credit is taken.
--
-- Two branches are in one class when they differ in finitely many places (`Tail`); a Vitali selection picks one member
-- of every class.  (The classical set is this selection for the reals modulo the rationals.  There is no measure in VR,
-- and nothing here speaks of measure.)
--
-- MEASURED (predictions frozen first: notes_limits/PREDICTION_20261222.md, P1):
--   * `no_selection`      — no selection whose every digit is read off finitely many digits;
--   * `no_pair_selection` — already for TWO branches, one of them fixed.  So the obstacle is not the infinity of
--                           choices: it is that "the same class" is not decided.  (Frozen prediction for finite lists: MISSED.)
--   * `pair_selection`    — where "the same class or not" IS decided, the pair is selected by a rule;
--   * `tail_decided_lpo`  — deciding it for every branch gives LPO, the limited principle of omniscience.
-- Boundary: that no selection exists AT ALL is not provable here: with choice one exists (`VRClassical/Continuum/Vitali.lean`).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Continuum.Branch

namespace VRCycle.Continuum.Vitali

open VRCycle.Continuum (Branch)

set_option genInjectivity false

/-- One class: the branches agree from some place on. -/
def Tail (a b : Branch) : Prop := ∃ n, ∀ k, n ≤ k → a k = b k

theorem Tail.refl (a : Branch) : Tail a a := ⟨0, fun _ _ => rfl⟩

theorem Tail.symm {a b : Branch} : Tail a b → Tail b a := fun ⟨n, h⟩ => ⟨n, fun k hk => (h k hk).symm⟩

theorem Tail.trans {a b c : Branch} : Tail a b → Tail b c → Tail a c := fun ⟨n, h⟩ ⟨m, g⟩ =>
  ⟨n + m, fun k hk => (h k (Nat.le_trans (Nat.le_add_right n m) hk)).trans
    (g k (Nat.le_trans (Nat.le_add_left m n) hk))⟩

/-- Each digit of the answer is read off finitely many digits of the input. -/
def FiniteInfo (s : Branch → Branch) : Prop :=
  ∀ a k, ∃ n, ∀ b : Branch, (∀ i, i < n → a i = b i) → s a k = s b k

def zero : Branch := fun _ => false
def ones : Branch := fun _ => true

/-- `a` up to place `m`, then zeros. -/
def cut (m : Nat) (a : Branch) : Branch := fun i => bif Nat.ble m i then false else a i

theorem cut_tail (m : Nat) (a : Branch) : Tail (cut m a) zero :=
  ⟨m, fun k hk => by
    show (bif Nat.ble m k then false else a k) = false
    rw [Nat.ble_eq_true_of_le hk]; rfl⟩

theorem cut_low (m : Nat) (a : Branch) (i : Nat) (hi : i < m) : a i = cut m a i := by
  show a i = (bif Nat.ble m i then false else a i)
  cases h : Nat.ble m i with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true h) (Nat.not_le_of_gt hi)

theorem ones_not_zero : ¬ Tail ones zero := fun ⟨n, h⟩ => Bool.noConfusion (h n (Nat.le_refl n))

/-- **Two branches are enough.**  One branch is fixed (`zero`), the other is given.  Picking a member of each class, the
same member when the classes are the same, cannot be done digit by digit from finitely many digits. -/
theorem no_pair_selection (pa pb : Branch → Branch) (ha : ∀ a, Tail a (pa a)) (hb : ∀ a, Tail zero (pb a))
    (same : ∀ a, Tail a zero → ∀ k, pa a k = pb a k) (fa : FiniteInfo pa) (fb : FiniteInfo pb) : False := by
  have agree : ∀ a k, pa a k = pb a k := fun a k => by
    obtain ⟨n, hn⟩ := fa a k
    obtain ⟨m, hm⟩ := fb a k
    have e1 := hn (cut (n + m) a) fun i hi => cut_low (n + m) a i (Nat.lt_of_lt_of_le hi (Nat.le_add_right n m))
    have e2 := hm (cut (n + m) a) fun i hi => cut_low (n + m) a i (Nat.lt_of_lt_of_le hi (Nat.le_add_left m n))
    exact (e1.trans (same _ (cut_tail (n + m) a) k)).trans e2.symm
  have h1 : Tail (pa ones) (pb ones) := ⟨0, fun k _ => agree ones k⟩
  exact ones_not_zero (((ha ones).trans h1).trans (hb ones).symm)

/-- A Vitali selection: a member of every class, one for the whole class. -/
structure Selection where
  s : Branch → Branch
  inClass : ∀ a, Tail a (s a)
  same : ∀ a b, Tail a b → ∀ k, s a k = s b k

/-- **No Vitali selection works by finite information.** -/
theorem no_selection (V : Selection) : ¬ FiniteInfo V.s := fun h =>
  no_pair_selection V.s (fun _ => V.s zero) V.inClass (fun _ => V.inClass zero) (fun a t => V.same a zero t) h
    (fun _ _ => ⟨0, fun _ _ => rfl⟩)

/-- **Where identity is decided, the pair is selected** — by a rule: the same class, then one pick for both; otherwise
each branch stands for itself. -/
theorem pair_selection (a b : Branch) (d : Tail a b ∨ ¬ Tail a b) :
    ∃ pa pb : Branch, Tail a pa ∧ Tail b pb ∧ (Tail a b → ∀ k, pa k = pb k) :=
  match d with
  | .inl t => ⟨b, b, t, Tail.refl b, fun _ _ => rfl⟩
  | .inr n => ⟨a, b, Tail.refl a, Tail.refl b, fun t => absurd t n⟩

/-- Has a `true` been met up to place `k`? -/
def met (b : Branch) : Nat → Bool
  | 0 => b 0
  | k + 1 => bif met b k then true else b (k + 1)

theorem met_keep (b : Branch) (n : Nat) (h : met b n = true) : ∀ d, met b (n + d) = true
  | 0 => h
  | d + 1 => by
      show (bif met b (n + d) then true else b (n + d + 1)) = true
      rw [met_keep b n h d]; rfl

theorem met_of (b : Branch) : ∀ n, b n = true → met b n = true
  | 0, h => h
  | n + 1, h => by
      show (bif met b n then true else b (n + 1)) = true
      cases met b n with
      | true => rfl
      | false => exact h

theorem met_found (b : Branch) : ∀ n, met b n = true → ∃ i, b i = true
  | 0, h => ⟨0, h⟩
  | n + 1, h => by
      cases hm : met b n with
      | true => exact met_found b n hm
      | false =>
        have h' : (bif met b n then true else b (n + 1)) = true := h
        rw [hm] at h'
        exact ⟨n + 1, h'⟩

/-- The limited principle of omniscience, for branches. -/
def LPO : Prop := ∀ b : Branch, (∃ n, b n = true) ∨ ∀ n, b n = false

/-- **The price of deciding the classes.**  If "in the class of zero or not" is decided for every branch, LPO holds. -/
theorem tail_decided_lpo (d : ∀ a : Branch, Tail a zero ∨ ¬ Tail a zero) : LPO := fun b =>
  match d (fun k => !(met b k)) with
  | .inl ⟨n, h⟩ => .inl (met_found b n (by
      have hn : (!(met b n)) = false := h n (Nat.le_refl n)
      cases hm : met b n with
      | true => rfl
      | false => rw [hm] at hn; exact Bool.noConfusion hn))
  | .inr no => .inr fun n => by
      cases hb : b n with
      | false => rfl
      | true => exact absurd (⟨n, fun k hk => by
          obtain ⟨e, rfl⟩ := Nat.le.dest hk
          show (!(met b (n + e))) = false
          rw [met_keep b n (met_of b n hb) e]; rfl⟩ : Tail (fun k => !(met b k)) zero) no

#print axioms no_pair_selection
#print axioms no_selection
#print axioms pair_selection
#print axioms tail_decided_lpo

end VRCycle.Continuum.Vitali
