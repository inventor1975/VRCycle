-- VR/Continuum/Bernstein.lean
-- Sizes: "each fits into the other" is not "equal in size" for free.
--
-- Cantor–Bernstein in ZFC: injections both ways give a bijection.  Here identity is carried as a relation (as everywhere
-- in VR), maps respect it, and the statement for all such pairs gives the excluded middle for EVERY proposition
-- (`bernstein_gives_em`).  The argument is Pradic and Brown's (2019), through Escardó's theorem that the one-point
-- compactification of the naturals is searchable (`search`); neither is claimed as new.
-- EARNED: where a rule tells on which side each back-and-forth chain began, the bijection is there (`bernstein_earned`).
-- Predictions frozen first: notes_limits/PREDICTION_20261222.md, P4.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).

namespace VRCycle.Continuum.Bernstein

set_option genInjectivity false

/-! ## Naturals with infinity: a run of `true`, possibly endless -/

structure NInf where
  dig : Nat → Bool
  down : ∀ n, dig n = false → dig (n + 1) = false

def Same (x y : NInf) : Prop := ∀ n, x.dig n = y.dig n

theorem down_add (x : NInf) (n : Nat) (h : x.dig n = false) : ∀ d, x.dig (n + d) = false
  | 0 => h
  | d + 1 => x.down (n + d) (down_add x n h d)

/-- The finite number `k`: `true` exactly below `k`. -/
def fin (k : Nat) : NInf where
  dig i := Nat.ble (i + 1) k
  down n h := by
    cases h' : Nat.ble (n + 1 + 1) k with
    | false => rfl
    | true =>
      rw [Nat.ble_eq_true_of_le (Nat.le_of_succ_le (Nat.le_of_ble_eq_true h'))] at h
      exact Bool.noConfusion h

def inf : NInf := ⟨fun _ => true, fun _ h => h⟩

/-- `true` below `k` and `false` at `k` is the number `k`. -/
theorem same_fin (x : NInf) (k : Nat) (lo : ∀ i, i < k → x.dig i = true) (hi : x.dig k = false) : Same x (fin k) := by
  intro n
  show x.dig n = Nat.ble (n + 1) k
  cases h : Nat.ble (n + 1) k with
  | true => exact lo n (Nat.le_of_ble_eq_true h)
  | false =>
    have hk : k ≤ n := Nat.le_of_not_lt fun hlt => by
      rw [Nat.ble_eq_true_of_le hlt] at h; exact Bool.noConfusion h
    obtain ⟨d, rfl⟩ := Nat.le.dest hk
    exact down_add x k hi d

/-- No `true` answer among the numbers `0 … n`. -/
def quiet (p : NInf → Bool) : Nat → Bool
  | 0 => !(p (fin 0))
  | n + 1 => bif quiet p n then !(p (fin (n + 1))) else false

def probe (p : NInf → Bool) : NInf where
  dig := quiet p
  down n h := by
    show (bif quiet p n then !(p (fin (n + 1))) else false) = false
    rw [h]; rfl

theorem quiet_at (p : NInf → Bool) : ∀ n, quiet p n = true → p (fin n) = false
  | 0, h => by
      cases hp : p (fin 0) with
      | false => rfl
      | true => have h' : (!(p (fin 0))) = true := h; rw [hp] at h'; exact Bool.noConfusion h'
  | n + 1, h => by
      have h' : (bif quiet p n then !(p (fin (n + 1))) else false) = true := h
      cases hq : quiet p n with
      | false => rw [hq] at h'; exact Bool.noConfusion h'
      | true =>
        rw [hq] at h'
        cases hp : p (fin (n + 1)) with
        | false => rfl
        | true => rw [hp] at h'; exact Bool.noConfusion h'

/-- If the numbers below `n` are quiet and `n` is not, then `n` answers `true`. -/
theorem loud_at (p : NInf → Bool) : ∀ n, (∀ i, i < n → quiet p i = true) → quiet p n = false → p (fin n) = true
  | 0, _, h => by
      cases hp : p (fin 0) with
      | true => rfl
      | false => have h' : (!(p (fin 0))) = false := h; rw [hp] at h'; exact Bool.noConfusion h'
  | n + 1, lo, h => by
      have h' : (bif quiet p n then !(p (fin (n + 1))) else false) = false := h
      rw [lo n (Nat.lt_succ_self n)] at h'
      cases hp : p (fin (n + 1)) with
      | true => rfl
      | false => rw [hp] at h'; exact Bool.noConfusion h'

/-- **Search (Escardó).**  A yes/no question that respects identity is settled over ALL of `NInf`, infinity included. -/
theorem search (p : NInf → Bool) (resp : ∀ x y, Same x y → p x = p y) : (∃ x, p x = true) ∨ ∀ x, p x = false := by
  cases hp : p (probe p) with
  | true => exact .inl ⟨_, hp⟩
  | false =>
    refine .inr ?_
    have step : ∀ n, (∀ i, i < n → quiet p i = true) → quiet p n = true := fun n lo => by
      cases hq : quiet p n with
      | true => rfl
      | false =>
        have e := resp (probe p) (fin n) (same_fin (probe p) n lo hq)
        rw [hp, loud_at p n lo hq] at e; exact Bool.noConfusion e
    have below : ∀ n i, i < n → quiet p i = true := fun n => by
      induction n with
      | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
      | succ n ih =>
        intro i hi
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl h => exact ih i h
        | inr h => rw [h]; exact step n ih
    have all : ∀ n, quiet p n = true := fun n => below (n + 1) n (Nat.lt_succ_self n)
    intro x
    cases hx : p x with
    | false => rfl
    | true =>
      have run : ∀ n, (∀ i, i < n → x.dig i = true) → x.dig n = true := fun n lo => by
        cases hd : x.dig n with
        | true => rfl
        | false =>
          have e := resp x (fin n) (same_fin x n lo hd)
          rw [hx, quiet_at p n (all n)] at e; exact Bool.noConfusion e
      have xb : ∀ n i, i < n → x.dig i = true := fun n => by
        induction n with
        | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
        | succ n ih =>
          intro i hi
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
          | inl h => exact ih i h
          | inr h => rw [h]; exact run n ih
      have e := resp x (probe p) fun n => (xb (n + 1) n (Nat.lt_succ_self n)).trans (all n).symm
      rw [hx, hp] at e; exact Bool.noConfusion e

/-! ## Sizes, with identity carried as a relation -/

/-- A map that keeps identity and never merges what is distinct. -/
structure Fits {A B : Type} (ra : A → A → Prop) (rb : B → B → Prop) (f : A → B) : Prop where
  keep : ∀ x y, ra x y → rb (f x) (f y)
  apart : ∀ x y, rb (f x) (f y) → ra x y

/-- Cantor–Bernstein, for carriers with an identity relation. -/
def CantorBernstein : Prop :=
  ∀ (A B : Type) (ra : A → A → Prop) (rb : B → B → Prop), Equivalence ra → Equivalence rb →
    (∃ f : A → B, Fits ra rb f) → (∃ g : B → A, Fits rb ra g) → ∃ h : A → B, Fits ra rb h ∧ ∀ b, ∃ a, rb (h a) b

/-- `NInf` with one more element, which is there exactly when `P` holds. -/
inductive Plus (P : Prop) where
  | extra : P → Plus P
  | old : NInf → Plus P

def PlusSame (P : Prop) : Plus P → Plus P → Prop
  | .extra _, .extra _ => True
  | .old x, .old y => Same x y
  | .extra _, .old _ => False
  | .old _, .extra _ => False

theorem same_equiv : Equivalence Same :=
  ⟨fun _ _ => rfl, fun h n => (h n).symm, fun h g n => (h n).trans (g n)⟩

theorem plus_equiv (P : Prop) : Equivalence (PlusSame P) where
  refl x := match x with
    | .extra _ => True.intro
    | .old _ => fun _ => rfl
  symm {x y} h := match x, y, h with
    | .extra _, .extra _, _ => True.intro
    | .old _, .old _, h => fun n => (h n).symm
  trans {x y z} h g := match x, y, z, h, g with
    | .extra _, .extra _, .extra _, _, _ => True.intro
    | .old _, .old _, .old _, h, g => fun n => (h n).trans (g n)

/-- One more. -/
def up (x : NInf) : NInf where
  dig n := match n with
    | 0 => true
    | n + 1 => x.dig n
  down n h := match n, h with
    | n + 1, h => x.down n h

def back (P : Prop) : Plus P → NInf
  | .extra _ => fin 0
  | .old x => up x

def isExtra (P : Prop) : Plus P → Bool
  | .extra _ => true
  | .old _ => false

/-- **Cantor–Bernstein is credit**: assumed for every pair of carriers, it decides every proposition. -/
theorem bernstein_gives_em (cb : CantorBernstein) (P : Prop) : P ∨ ¬ P := by
  obtain ⟨h, hf, onto⟩ := cb NInf (Plus P) Same (PlusSame P) same_equiv (plus_equiv P)
    ⟨Plus.old, fun _ _ e => e, fun _ _ e => e⟩
    ⟨back P,
      fun x y e => match x, y, e with
        | .extra _, .extra _, _ => fun _ => rfl
        | .old _, .old _, e => fun n => match n with
          | 0 => rfl
          | n + 1 => e n,
      fun x y e => match x, y, e with
        | .extra _, .extra _, _ => True.intro
        | .old _, .old _, e => fun n => e (n + 1)
        | .extra _, .old _, e => Bool.noConfusion (e 0)
        | .old _, .extra _, e => Bool.noConfusion (e 0)⟩
  have resp : ∀ x y, Same x y → isExtra P (h x) = isExtra P (h y) := fun x y e => by
    have k := hf.keep x y e
    cases hx : h x with
    | extra p => cases hy : h y with
      | extra q => rfl
      | old v => rw [hx, hy] at k; exact False.elim k
    | old u => cases hy : h y with
      | extra q => rw [hx, hy] at k; exact False.elim k
      | old v => rfl
  cases search (fun x => isExtra P (h x)) resp with
  | inl e =>
    obtain ⟨x, hx⟩ := e
    cases hh : h x with
    | extra p => exact .inl p
    | old u => have hx' : isExtra P (h x) = true := hx; rw [hh] at hx'; exact Bool.noConfusion hx'
  | inr none =>
    refine .inr fun p => ?_
    obtain ⟨x, hx⟩ := onto (.extra p)
    have n : isExtra P (h x) = false := none x
    cases hh : h x with
    | extra q => rw [hh] at n; exact Bool.noConfusion n
    | old u => rw [hh] at hx; exact hx

/-! ## Where it is earned -/

/-- What Cantor and Bernstein's proof needs to know: a rule telling on which side each back-and-forth chain began. -/
structure Origin {A B : Type} (f : A → B) (g : B → A) where
  fromB : A → Bool
  prevB : ∀ a, fromB a = true → {b : B // g b = a}
  chain : ∀ a, fromB (g (f a)) = fromB a
  prevA : ∀ b, fromB (g b) = false → {a : A // f a = b}

/-- **Cantor–Bernstein where the origin is known**: then the two injections do give a bijection, by a rule. -/
theorem bernstein_earned {A B : Type} (f : A → B) (g : B → A) (hf : ∀ x y, f x = f y → x = y)
    (hg : ∀ x y, g x = g y → x = y) (o : Origin f g) :
    ∃ h : A → B, (∀ x y, h x = h y → x = y) ∧ ∀ b, ∃ a, h a = b := by
  let pick : (a : A) → (t : Bool) → o.fromB a = t → B := fun a t => match t with
    | true => fun e => (o.prevB a e).1
    | false => fun _ => f a
  have onT : ∀ a (t : Bool) (e : o.fromB a = t), t = true → g (pick a t e) = a := fun a t e ht => by
    cases t with
    | true => exact (o.prevB a e).2
    | false => exact Bool.noConfusion ht
  have onF : ∀ a (t : Bool) (e : o.fromB a = t), t = false → pick a t e = f a := fun a t e ht => by
    cases t with
    | true => exact Bool.noConfusion ht
    | false => rfl
  have mixed : ∀ x y, o.fromB x = true → o.fromB y = false → pick x _ rfl = pick y _ rfl → False := fun x y hx hy e => by
    have h1 := onT x _ rfl hx
    rw [e, onF y _ rfl hy] at h1
    have h2 := o.chain y
    rw [h1, hx, hy] at h2; exact Bool.noConfusion h2
  refine ⟨fun a => pick a _ rfl, fun x y e => ?_, fun b => ?_⟩
  · have e' : pick x _ rfl = pick y _ rfl := e
    cases hx : o.fromB x with
    | true => cases hy : o.fromB y with
      | true => exact ((onT x _ rfl hx).symm.trans (congrArg g e')).trans (onT y _ rfl hy)
      | false => exact False.elim (mixed x y hx hy e')
    | false => cases hy : o.fromB y with
      | true => exact False.elim (mixed y x hy hx e'.symm)
      | false => exact hf x y (((onF x _ rfl hx).symm.trans e').trans (onF y _ rfl hy))
  · cases hb : o.fromB (g b) with
    | true => exact ⟨g b, hg _ _ (onT (g b) _ rfl hb)⟩
    | false =>
      obtain ⟨a, ha⟩ := o.prevA b hb
      have h2 := o.chain a
      rw [ha, hb] at h2
      exact ⟨a, (onF a _ rfl h2.symm).trans ha⟩

#print axioms search
#print axioms bernstein_earned
#print axioms bernstein_gives_em

end VRCycle.Continuum.Bernstein
