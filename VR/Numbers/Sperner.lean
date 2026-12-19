-- VRCycle/Numbers/Sperner.lean
-- Sperner's lemma on the square grid, by parity, with the triangle FOUND by a search (2026-12-19, the curator's «да»
-- to Brouwer on the square; stage S1 of addendum 49).
--
-- The grid 0..n × 0..n; each cell (i, j) is cut by its diagonal into a LOWER triangle (i,j), (i+1,j), (i+1,j+1) and an
-- UPPER triangle (i,j), (i,j+1), (i+1,j+1). Labels are 0, 1, 2. A door is an edge labelled {0,1}.
--   * the xor of a triangle's three doors is "fully labelled"                                       (`tri_parity`)
--   * per cell the diagonal cancels: cell = h(i,j) ⊕ h(i,j+1) ⊕ v(i,j) ⊕ v(i+1,j)                     (`cell_eq`)
--   * over the grid the inner edges cancel by telescoping and a xor-Fubini: only the boundary is left  (`total`)
--   * with bottom row in {0,1}, L(0,0) = 0, L(n,0) = 1; left column ≠ 1; right column ≠ 0; top row = 2, the xor of
--     "fully labelled" over all triangles is TRUE, and `findI`, `findJ` return a fully labelled triangle  (`sperner`)
-- Booleans only; every case table is written out in full (a wildcard `_` over an overlap brings `propext` —
-- MEASURED 2026-12-19); no LEM, no `decide` on propositions, no `omega`, no `simp`, no `funext`.
-- Prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 49 (72b864c).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).

namespace VR.Numbers.Sperner

set_option genInjectivity false

/-- Three labels. -/
inductive Lab : Type where
  | l0 | l1 | l2

open Lab

/-- Exclusive or, by cases. -/
def bx : Bool → Bool → Bool
  | true, true => false
  | true, false => true
  | false, b => b

theorem bx_false (a : Bool) : bx a false = a := by cases a <;> rfl
theorem bx_self (a : Bool) : bx a a = false := by cases a <;> rfl
theorem bx_swap4 (a b c d : Bool) : bx (bx a b) (bx c d) = bx (bx a c) (bx b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
theorem bx_tele (a b c : Bool) : bx (bx a b) (bx b c) = bx a c := by
  cases a <;> cases b <;> cases c <;> rfl
theorem cell_alg (a b c e f : Bool) : bx (bx (bx a b) c) (bx (bx e f) c) = bx (bx a f) (bx e b) := by
  cases a <;> cases b <;> cases c <;> cases e <;> cases f <;> rfl
theorem bx_true {a b : Bool} (h : bx a b = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

/-- A door: an edge labelled {0,1}. -/
def door : Lab → Lab → Bool
  | l0, l0 => false
  | l0, l1 => true
  | l0, l2 => false
  | l1, l0 => true
  | l1, l1 => false
  | l1, l2 => false
  | l2, l0 => false
  | l2, l1 => false
  | l2, l2 => false

/-- A fully labelled triangle: its labels are 0, 1, 2 in some order. -/
def full : Lab → Lab → Lab → Bool
  | l0, l0, l0 => false
  | l0, l0, l1 => false
  | l0, l0, l2 => false
  | l0, l1, l0 => false
  | l0, l1, l1 => false
  | l0, l1, l2 => true
  | l0, l2, l0 => false
  | l0, l2, l1 => true
  | l0, l2, l2 => false
  | l1, l0, l0 => false
  | l1, l0, l1 => false
  | l1, l0, l2 => true
  | l1, l1, l0 => false
  | l1, l1, l1 => false
  | l1, l1, l2 => false
  | l1, l2, l0 => true
  | l1, l2, l1 => false
  | l1, l2, l2 => false
  | l2, l0, l0 => false
  | l2, l0, l1 => true
  | l2, l0, l2 => false
  | l2, l1, l0 => true
  | l2, l1, l1 => false
  | l2, l1, l2 => false
  | l2, l2, l0 => false
  | l2, l2, l1 => false
  | l2, l2, l2 => false

/-- **The triangle's parity**: the xor of its three doors is "fully labelled". -/
theorem tri_parity (a b c : Lab) : full a b c = bx (bx (door a b) (door b c)) (door a c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Is the label 1. -/
def is1 : Lab → Bool
  | l0 => false
  | l1 => true
  | l2 => false

theorem door_01 {a b : Lab} (ha : a ≠ l2) (hb : b ≠ l2) : door a b = bx (is1 a) (is1 b) := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl ha | exact absurd rfl hb

theorem door_no1 {a b : Lab} (ha : a ≠ l1) (hb : b ≠ l1) : door a b = false := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl ha | exact absurd rfl hb

theorem door_no0 {a b : Lab} (ha : a ≠ l0) (hb : b ≠ l0) : door a b = false := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl ha | exact absurd rfl hb

-- ── xor over 0..n−1 ───────────────────────────────────────────────────────────────────────────────────────────────

/-- `xs g n = g 0 ⊕ … ⊕ g (n−1)`. -/
def xs (g : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => bx (xs g n) (g n)

theorem xs_zero : ∀ n, xs (fun _ => false) n = false
  | 0 => rfl
  | n + 1 => by
    show bx (xs (fun _ => false) n) false = false
    rw [xs_zero n]; rfl

theorem xs_bx (g h : Nat → Bool) : ∀ n, xs (fun i => bx (g i) (h i)) n = bx (xs g n) (xs h n)
  | 0 => rfl
  | n + 1 => by
    show bx (xs (fun i => bx (g i) (h i)) n) (bx (g n) (h n)) = bx (bx (xs g n) (g n)) (bx (xs h n) (h n))
    rw [xs_bx g h n]
    exact bx_swap4 _ _ _ _

theorem xs_tele (h : Nat → Bool) : ∀ n, xs (fun j => bx (h j) (h (j + 1))) n = bx (h 0) (h n)
  | 0 => (bx_self (h 0)).symm
  | n + 1 => by
    show bx (xs (fun j => bx (h j) (h (j + 1))) n) (bx (h n) (h (n + 1))) = bx (h 0) (h (n + 1))
    rw [xs_tele h n]
    exact bx_tele _ _ _

theorem xs_congr {g h : Nat → Bool} : ∀ n, (∀ i, i < n → g i = h i) → xs g n = xs h n
  | 0, _ => rfl
  | n + 1, H => by
    show bx (xs g n) (g n) = bx (xs h n) (h n)
    rw [xs_congr n (fun i hi => H i (Nat.lt_succ_of_lt hi)), H n (Nat.lt_succ_self n)]

theorem xs_false {g : Nat → Bool} (n : Nat) (H : ∀ i, i < n → g i = false) : xs g n = false :=
  (xs_congr n H).trans (xs_zero n)

/-- xor-Fubini. -/
theorem xs_comm (g : Nat → Nat → Bool) (m : Nat) :
    ∀ n, xs (fun i => xs (fun j => g i j) m) n = xs (fun j => xs (fun i => g i j) n) m
  | 0 => (xs_zero m).symm
  | n + 1 => by
    show bx (xs (fun i => xs (fun j => g i j) m) n) (xs (fun j => g n j) m) =
      xs (fun j => bx (xs (fun i => g i j) n) (g n j)) m
    rw [xs_comm g m n]
    exact (xs_bx (fun j => xs (fun i => g i j) n) (fun j => g n j) m).symm

/-- The last index below `n` where `g` is true (0 if none). -/
def search (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cond (g n) n (search g n)

/-- **The search succeeds** when the xor is true. -/
theorem search_spec (g : Nat → Bool) : ∀ n, xs g n = true → search g n < n ∧ g (search g n) = true
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
    have h' : bx (xs g n) (g n) = true := h
    show cond (g n) n (search g n) < n + 1 ∧ g (cond (g n) n (search g n)) = true
    cases hg : g n with
    | true => exact ⟨Nat.lt_succ_self n, hg⟩
    | false =>
      rw [hg, bx_false] at h'
      obtain ⟨a, b⟩ := search_spec g n h'
      exact ⟨Nat.lt_succ_of_lt a, b⟩

-- ── the grid ──────────────────────────────────────────────────────────────────────────────────────────────────────

variable (L : Nat → Nat → Lab)

/-- The horizontal edge (i,j)–(i+1,j) is a door. -/
def hE (i j : Nat) : Bool := door (L i j) (L (i + 1) j)
/-- The vertical edge (i,j)–(i,j+1) is a door. -/
def vE (i j : Nat) : Bool := door (L i j) (L i (j + 1))
/-- The lower triangle of cell (i,j) is fully labelled. -/
def fullLo (i j : Nat) : Bool := full (L i j) (L (i + 1) j) (L (i + 1) (j + 1))
/-- The upper triangle of cell (i,j) is fully labelled. -/
def fullUp (i j : Nat) : Bool := full (L i j) (L i (j + 1)) (L (i + 1) (j + 1))
/-- The parity of fully labelled triangles in cell (i,j). -/
def cell (i j : Nat) : Bool := bx (fullLo L i j) (fullUp L i j)

/-- **Per cell the diagonal cancels.** -/
theorem cell_eq (i j : Nat) :
    cell L i j = bx (bx (hE L i j) (hE L i (j + 1))) (bx (vE L i j) (vE L (i + 1) j)) := by
  unfold cell fullLo fullUp
  rw [tri_parity (L i j) (L (i + 1) j) (L (i + 1) (j + 1)), tri_parity (L i j) (L i (j + 1)) (L (i + 1) (j + 1))]
  exact cell_alg _ _ _ _ _

theorem row_eq (n i : Nat) :
    xs (fun j => cell L i j) n = bx (bx (hE L i 0) (hE L i n)) (xs (fun j => bx (vE L i j) (vE L (i + 1) j)) n) := by
  have a := xs_congr n (fun j (_ : j < n) => cell_eq L i j)
  have b := xs_bx (fun j => bx (hE L i j) (hE L i (j + 1))) (fun j => bx (vE L i j) (vE L (i + 1) j)) n
  have c := xs_tele (fun j => hE L i j) n
  rw [a, b, c]

/-- **Only the boundary is left.** -/
theorem total (n : Nat) :
    xs (fun i => xs (fun j => cell L i j) n) n =
      bx (bx (xs (fun i => hE L i 0) n) (xs (fun i => hE L i n) n))
        (bx (xs (fun j => vE L 0 j) n) (xs (fun j => vE L n j) n)) := by
  have a := xs_congr n (fun i (_ : i < n) => row_eq L n i)
  have b := xs_bx (fun i => bx (hE L i 0) (hE L i n)) (fun i => xs (fun j => bx (vE L i j) (vE L (i + 1) j)) n) n
  have c := xs_bx (fun i => hE L i 0) (fun i => hE L i n) n
  have d := xs_comm (fun i j => bx (vE L i j) (vE L (i + 1) j)) n n
  have e := xs_congr n (fun j (_ : j < n) => xs_tele (fun i => vE L i j) n)
  have f := xs_bx (fun j => vE L 0 j) (fun j => vE L n j) n
  rw [a, b, c, d, e, f]

/-- The boundary conditions of Sperner's lemma on the square. -/
structure Boundary (n : Nat) : Prop where
  bottom : ∀ i, i ≤ n → L i 0 ≠ l2
  corner0 : L 0 0 = l0
  corner1 : L n 0 = l1
  left : ∀ j, j ≤ n → L 0 j ≠ l1
  right : ∀ j, j ≤ n → L n j ≠ l0
  top : ∀ i, i ≤ n → L i n = l2

theorem bottom_true {n : Nat} (hB : Boundary L n) : xs (fun i => hE L i 0) n = true := by
  have a := xs_congr (g := fun i => hE L i 0) (h := fun i => bx (is1 (L i 0)) (is1 (L (i + 1) 0))) n
    (fun i hi => door_01 (hB.bottom i (Nat.le_of_lt hi)) (hB.bottom (i + 1) hi))
  have b := xs_tele (fun i => is1 (L i 0)) n
  rw [a, b, hB.corner0, hB.corner1]
  rfl

theorem top_false {n : Nat} (hB : Boundary L n) : xs (fun i => hE L i n) n = false :=
  xs_false n fun i hi => by
    show door (L i n) (L (i + 1) n) = false
    rw [hB.top i (Nat.le_of_lt hi), hB.top (i + 1) hi]
    rfl

theorem left_false {n : Nat} (hB : Boundary L n) : xs (fun j => vE L 0 j) n = false :=
  xs_false n fun j hj => door_no1 (hB.left j (Nat.le_of_lt hj)) (hB.left (j + 1) hj)

theorem right_false {n : Nat} (hB : Boundary L n) : xs (fun j => vE L n j) n = false :=
  xs_false n fun j hj => door_no0 (hB.right j (Nat.le_of_lt hj)) (hB.right (j + 1) hj)

/-- **The parity of fully labelled triangles is odd.** -/
theorem odd_full {n : Nat} (hB : Boundary L n) : xs (fun i => xs (fun j => cell L i j) n) n = true := by
  rw [total L n, bottom_true L hB, top_false L hB, left_false L hB, right_false L hB]
  rfl

/-- The column of the found triangle. -/
def findI (n : Nat) : Nat := search (fun i => xs (fun j => cell L i j) n) n
/-- The row of the found triangle. -/
def findJ (n : Nat) : Nat := search (fun j => cell L (findI L n) j) n

/-- **Sperner's lemma on the square, with the triangle computed**: cell `(findI, findJ)` lies in the grid and one of
its two triangles is fully labelled. -/
theorem sperner {n : Nat} (hB : Boundary L n) :
    findI L n < n ∧ findJ L n < n ∧
      (fullLo L (findI L n) (findJ L n) = true ∨ fullUp L (findI L n) (findJ L n) = true) := by
  obtain ⟨i1, i2⟩ := search_spec _ n (odd_full L hB)
  obtain ⟨j1, j2⟩ := search_spec _ n i2
  exact ⟨i1, j1, bx_true j2⟩

end VR.Numbers.Sperner

#print axioms VR.Numbers.Sperner.tri_parity
#print axioms VR.Numbers.Sperner.xs_comm
#print axioms VR.Numbers.Sperner.search_spec
#print axioms VR.Numbers.Sperner.cell_eq
#print axioms VR.Numbers.Sperner.total
#print axioms VR.Numbers.Sperner.odd_full
#print axioms VR.Numbers.Sperner.sperner
