-- VR/SetsOp/Ordinal.lean
-- Ordinals by acts: start, one more, and the limit of a sequence given by a rule (Brouwer's trees).
--
-- What ZFC has here for free and what is earned (predictions frozen first: notes_limits/PREDICTION_20261222.md, P2, P3).
-- EARNED: the order (`le_refl`, `le_trans`, `lt_irrefl`), descent stops (`lt_wf`: transfinite induction), limits are
--   least upper bounds (`le_lim`, `lim_le`), ω < ω + ω < ω·ω, and no list of these ordinals reaches them all
--   (`above_every_list`, `ord_not_enumerable`) — the ordinals of this kind go beyond every sequence of them.
-- CREDIT: "of two ordinals one is below the other, or they are equal" gives LPO (`compare_gives_lpo`); "every inhabited
--   collection of ordinals has a least member" gives the excluded middle for every proposition (`least_gives_em`).
-- NOT CLAIMED: that these are all the countable ordinals of ZFC, or that their collection is "the next size" (ℵ₁).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).

namespace VRCycle.SetsOp

set_option genInjectivity false

/-- An ordinal as a principle of acts: start, one more, the limit of a sequence. -/
inductive Ord where
  | zero : Ord
  | succ : Ord → Ord
  | lim : (Nat → Ord) → Ord

namespace Ord

/-- "Something with property `p` is reached strictly inside": the strict order, by recursion on the larger side. -/
def Under (p : Ord → Prop) : Ord → Prop
  | zero => False
  | succ b => p b
  | lim f => ∃ n, Under p (f n)

/-- `a ≤ b`, by recursion on the smaller side. -/
def Le : Ord → Ord → Prop
  | zero, _ => True
  | succ a, b => Under (Le a) b
  | lim f, b => ∀ n, Le (f n) b

/-- `a < b`: one more than `a` still fits. -/
def Lt (a b : Ord) : Prop := Le (succ a) b

/-- The same ordinal: each fits in the other. -/
def Eqv (a b : Ord) : Prop := Le a b ∧ Le b a

theorem le_lim_of {f : Nat → Ord} (n : Nat) : ∀ {a : Ord}, Le a (f n) → Le a (lim f)
  | zero, _ => True.intro
  | succ _, h => ⟨n, h⟩
  | lim _, h => fun m => le_lim_of n (h m)

theorem le_refl : ∀ a : Ord, Le a a
  | zero => True.intro
  | succ a => le_refl a
  | lim f => fun n => le_lim_of n (le_refl (f n))

theorem under_mono {p q : Ord → Prop} (h : ∀ x, p x → q x) : ∀ {b : Ord}, Under p b → Under q b
  | succ _, hb => h _ hb
  | lim _, ⟨n, hn⟩ => ⟨n, under_mono h hn⟩

theorem under_le {a : Ord} (ih : ∀ b c, Le a b → Le b c → Le a c) : ∀ (b c : Ord), Under (Le a) b → Le b c → Under (Le a) c
  | succ b, _, hab, hbc => under_mono (fun x hx => ih b x hab hx) hbc
  | lim g, c, ⟨n, hn⟩, hbc => under_le ih (g n) c hn (hbc n)

theorem le_trans' : ∀ (a b c : Ord), Le a b → Le b c → Le a c
  | zero, _, _, _, _ => True.intro
  | succ a, b, c, hab, hbc => under_le (fun b c => le_trans' a b c) b c hab hbc
  | lim f, b, c, hab, hbc => fun n => le_trans' (f n) b c (hab n) hbc

theorem le_trans {a b c : Ord} (h : Le a b) (g : Le b c) : Le a c := le_trans' a b c h g

/-- A limit is an upper bound of its sequence … -/
theorem le_lim (f : Nat → Ord) (n : Nat) : Le (f n) (lim f) := le_lim_of n (le_refl (f n))

/-- … and the least one. -/
theorem lim_le {f : Nat → Ord} {b : Ord} (h : ∀ n, Le (f n) b) : Le (lim f) b := h

theorem succ_le_succ {a b : Ord} (h : Le a b) : Le (succ a) (succ b) := h

theorem le_succ : ∀ a : Ord, Le a (succ a)
  | zero => True.intro
  | succ a => le_succ a
  | lim f => fun n => le_trans (le_succ (f n)) (succ_le_succ (le_lim f n))

theorem lt_succ (a : Ord) : Lt a (succ a) := le_refl a

theorem le_of_lt {a b : Ord} (h : Lt a b) : Le a b := le_trans (le_succ a) h

theorem lt_irrefl : ∀ a : Ord, ¬ Lt a a
  | zero, h => h
  | succ a, h => lt_irrefl a h
  | lim f, ⟨n, hn⟩ => lt_irrefl (f n) (le_trans (succ_le_succ (le_lim f n)) hn)

theorem acc_below : ∀ (b a : Ord), Le a b → Acc Lt a
  | zero, _, h => ⟨_, fun _ hc => False.elim (le_trans (a := succ _) hc h)⟩
  | succ b, _, h => ⟨_, fun c hc => acc_below b c (le_trans (a := succ c) hc h)⟩
  | lim f, _, h => ⟨_, fun c hc =>
      match (le_trans (a := succ c) hc h : Under (Le c) (lim f)) with
      | ⟨n, hn⟩ => acc_below (f n) c (le_of_lt hn)⟩

/-- **Descent stops**: the strict order is well founded, so transfinite induction holds. -/
theorem lt_wf : WellFounded Lt := ⟨fun a => acc_below a a (le_refl a)⟩

/-! ## Arithmetic, and the first infinite ordinals -/

def num : Nat → Ord
  | 0 => zero
  | n + 1 => succ (num n)

def omega : Ord := lim num

def add (a : Ord) : Ord → Ord
  | zero => a
  | succ b => succ (add a b)
  | lim f => lim fun n => add a (f n)

def mul (a : Ord) : Ord → Ord
  | zero => zero
  | succ b => add (mul a b) a
  | lim f => lim fun n => mul a (f n)

theorem num_lt_omega (n : Nat) : Lt (num n) omega := ⟨n + 1, le_refl (num n)⟩

theorem omega_lt_double : Lt omega (add omega omega) := ⟨1, le_refl omega⟩

theorem zero_add_ge : ∀ b : Ord, Le b (add zero b)
  | zero => True.intro
  | succ b => zero_add_ge b
  | lim f => fun n => le_lim_of n (zero_add_ge (f n))

theorem add_mono_left {a a' : Ord} (h : Le a a') : ∀ b : Ord, Le (add a b) (add a' b)
  | zero => h
  | succ b => add_mono_left h b
  | lim f => fun n => le_lim_of n (add_mono_left h (f n))

theorem double_lt_square : Lt (add omega omega) (mul omega omega) := by
  have h1 : Le omega (mul omega (num 1)) := zero_add_ge omega
  have h2 : Le (add omega omega) (mul omega (num 2)) := add_mono_left h1 omega
  have h3 : Lt (mul omega (num 2)) (mul omega (num 3)) := ⟨1, le_refl _⟩
  exact ⟨3, le_trans (succ_le_succ h2) h3⟩

/-- **Earned comparison**: of two finite ordinals either the first is strictly below, or the second fits in it. -/
theorem num_compare : ∀ m n : Nat, Lt (num m) (num n) ∨ Le (num n) (num m)
  | _, 0 => .inr True.intro
  | 0, _ + 1 => .inl True.intro
  | m + 1, n + 1 => num_compare m n

/-! ## No list reaches them all -/

/-- **Above every list**: one more than the limit is above every member of the sequence. -/
theorem above_every_list (e : Nat → Ord) : ∀ n, Lt (e n) (succ (lim e)) := fun n => le_lim e n

/-- **Not enumerable**: every sequence of these ordinals misses one, even up to `Eqv`. -/
theorem ord_not_enumerable (e : Nat → Ord) : ∃ a, ∀ n, ¬ Eqv (e n) a :=
  ⟨succ (lim e), fun n h => lt_irrefl (e n) (le_trans (above_every_list e n) h.2)⟩

/-! ## What ZFC takes on credit -/

/-- The ordinal of a question: `1` when some digit is `true`, else `0`. -/
def ask (b : Nat → Bool) : Ord := lim fun n => bif b n then succ zero else zero

/-- **Comparing any two ordinals costs LPO.** -/
theorem compare_gives_lpo (h : ∀ a b : Ord, Lt a b ∨ Le b a) (b : Nat → Bool) :
    (∃ n, b n = true) ∨ ∀ n, b n = false :=
  match h zero (ask b) with
  | .inl ⟨n, hn⟩ => .inl ⟨n, by
      cases hb : b n with
      | true => rfl
      | false =>
        have hn' : Under (Le zero) (bif b n then succ zero else zero) := hn
        rw [hb] at hn'; exact False.elim hn'⟩
  | .inr hle => .inr fun n => by
      cases hb : b n with
      | false => rfl
      | true =>
        have hn : Le (bif b n then succ zero else zero) zero := hle n
        rw [hb] at hn; exact False.elim hn

/-- **A least member of every inhabited collection costs the excluded middle.** -/
theorem least_gives_em (h : ∀ S : Ord → Prop, (∃ a, S a) → ∃ m, S m ∧ ∀ a, S a → Le m a) (P : Prop) : P ∨ ¬ P :=
  match h (fun a => a = succ zero ∨ (a = zero ∧ P)) ⟨succ zero, .inl rfl⟩ with
  | ⟨_, .inr ⟨_, p⟩, _⟩ => .inl p
  | ⟨_, .inl e, low⟩ => .inr fun p => by
      have hm := low zero (.inr ⟨rfl, p⟩)
      rw [e] at hm; exact hm

#print axioms le_trans
#print axioms lt_wf
#print axioms double_lt_square
#print axioms ord_not_enumerable
#print axioms num_compare
#print axioms compare_gives_lpo
#print axioms least_gives_em

end Ord
end VRCycle.SetsOp
