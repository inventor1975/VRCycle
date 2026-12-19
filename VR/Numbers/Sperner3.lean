-- VRCycle/Numbers/Sperner3.lean
-- Sperner's lemma on the CUBE grid, by parity, with the tetrahedron FOUND by a search (2026-12-19, the curator's
-- «Да делай все своим темпом» to Brouwer on the cube; stage S1 of addendum 52).
--
-- The grid 0..n³; each cube (i,j,k) is cut into the 6 Kuhn tetrahedra v, v+e_a, v+e_a+e_b, v+(1,1,1) over the orders
-- (a,b,c) of the axes. They sit around the main diagonal: the faces that contain it are inner and shared by two
-- consecutive tetrahedra; the other two faces of each lie on the cube's square faces, every square cut by its
-- (0,0)→(1,1) diagonal — the same cut seen from both cubes that share the square. Labels 0..3; a DOOR FACE is a
-- triangle labelled exactly 0, 1, 2.
--   * the xor of a tetrahedron's four door faces is "fully labelled"                              (`tetra_parity`)
--   * per cube the six inner faces cancel in a cycle: cube = the xor over its six squares          (`cube_eq`)
--   * over the grid the squares cancel by telescoping in x, y, z (xor-Fubini); under the boundary conditions
--     (x=0: no 1; x=n: no 0; y=0: no 2; y=n: no 0, 1; z=0: no 3; z=n: only 3) every face but the bottom
--     contributes nothing, and the bottom IS the square grid of `Sperner` (same diagonals), whose xor is TRUE (`odd_full3`)
--   * `find3I`, `find3J`, `find3K` return a cube one of whose six tetrahedra is fully labelled                (`sperner3`)
-- Booleans only; label tables written out (no wildcard over an overlap — it brings `propext`, MEASURED 2026-12-19);
-- no LEM, no `decide` on propositions, no `omega`, no `simp`, no `funext`.
-- Prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 52 (3e411c9).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.Sperner

namespace VR.Numbers.Sperner3

open VR.Numbers.Sperner
open VR.Numbers.Sperner.Lab

set_option genInjectivity false

/-- Four labels. -/
inductive L4 : Type where
  | a0 | a1 | a2 | a3

open L4

/-- And, by the first argument. -/
def ba : Bool → Bool → Bool
  | true, b => b
  | false, _ => false

/-- Or, by the first argument. -/
def bo : Bool → Bool → Bool
  | true, _ => true
  | false, b => b

/-- The label as one of three (3 is sent to 2; used only where 3 does not occur). -/
def cv : L4 → Lab
  | a0 => l0
  | a1 => l1
  | a2 => l2
  | a3 => l2

/-- Not 3. -/
def n3 : L4 → Bool
  | a0 => true
  | a1 => true
  | a2 => true
  | a3 => false

/-- A door face: labelled exactly 0, 1, 2. -/
def f3 (x y z : L4) : Bool := ba (ba (n3 x) (n3 y)) (ba (n3 z) (full (cv x) (cv y) (cv z)))

/-- Equality of labels, as a table. -/
def eq4 : L4 → L4 → Bool
  | a0, a0 => true
  | a0, a1 => false
  | a0, a2 => false
  | a0, a3 => false
  | a1, a0 => false
  | a1, a1 => true
  | a1, a2 => false
  | a1, a3 => false
  | a2, a0 => false
  | a2, a1 => false
  | a2, a2 => true
  | a2, a3 => false
  | a3, a0 => false
  | a3, a1 => false
  | a3, a2 => false
  | a3, a3 => true

/-- The label `t` occurs among four. -/
def occ (t a b c d : L4) : Bool := bo (bo (eq4 t a) (eq4 t b)) (bo (eq4 t c) (eq4 t d))

/-- A fully labelled tetrahedron: its labels are 0, 1, 2, 3. -/
def full4 (a b c d : L4) : Bool := ba (ba (occ a0 a b c d) (occ a1 a b c d)) (ba (occ a2 a b c d) (occ a3 a b c d))

/-- **The tetrahedron's parity**: the xor of its four door faces is "fully labelled". -/
theorem tetra_parity (a b c d : L4) :
    full4 a b c d = bx (bx (bx (f3 a b c) (f3 a b d)) (f3 a c d)) (f3 b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

-- ── the cube's algebra ────────────────────────────────────────────────────────────────────────────────────────────

theorem tet4 (b i j b' : Bool) : bx (bx (bx b i) j) b' = bx (bx b b') (bx i j) := by
  cases b <;> cases i <;> cases j <;> cases b' <;> rfl

theorem six (p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 p6 q6 : Bool) :
    bx (bx (bx (bx p1 q1) (bx p2 q2)) (bx (bx p3 q3) (bx p4 q4))) (bx (bx p5 q5) (bx p6 q6)) =
    bx (bx (bx (bx p1 p2) (bx p3 p4)) (bx p5 p6)) (bx (bx (bx q1 q2) (bx q3 q4)) (bx q5 q6)) := by
  cases p1 <;> cases q1 <;> cases p2 <;> cases q2 <;> cases p3 <;> cases q3 <;> cases p4 <;> cases q4 <;>
    cases p5 <;> cases q5 <;> cases p6 <;> cases q6 <;> rfl

/-- The six inner faces, each met twice around the main diagonal, cancel. -/
theorem cyc (ix ixy ixz iy iyz iz : Bool) :
    bx (bx (bx (bx ix ixy) (bx ix ixz)) (bx (bx iy ixy) (bx iy iyz))) (bx (bx iz ixz) (bx iz iyz)) = false := by
  cases ix <;> cases ixy <;> cases ixz <;> cases iy <;> cases iyz <;> cases iz <;> rfl

theorem perm12 (zl Xh1 Y1 Xh2 zu Yh1 Xi1 Yh2 Y2 Zh1 Xi2 Zh2 : Bool) :
    bx (bx (bx (bx zl Xh1) (bx Y1 Xh2)) (bx (bx zu Yh1) (bx Xi1 Yh2))) (bx (bx Y2 Zh1) (bx Xi2 Zh2)) =
    bx (bx (bx Xi1 Xi2) (bx Xh1 Xh2)) (bx (bx (bx Y1 Y2) (bx Yh1 Yh2)) (bx (bx zl zu) (bx Zh1 Zh2))) := by
  cases zl <;> cases Xh1 <;> cases Y1 <;> cases Xh2 <;> cases zu <;> cases Yh1 <;> cases Xi1 <;> cases Yh2 <;>
    cases Y2 <;> cases Zh1 <;> cases Xi2 <;> cases Zh2 <;> rfl

/-- The cube's xor of six tetrahedra (each written by its parity) is the xor of its twelve outer faces. -/
theorem cube_alg (zl zu Xi1 Xi2 Xh1 Xh2 Y1 Y2 Yh1 Yh2 Zh1 Zh2 ix ixy ixz iy iyz iz : Bool) :
    bx (bx (bx (bx (bx (bx zl ix) ixy) Xh1) (bx (bx (bx Y1 ix) ixz) Xh2))
           (bx (bx (bx (bx zu iy) ixy) Yh1) (bx (bx (bx Xi1 iy) iyz) Yh2)))
       (bx (bx (bx (bx Y2 iz) ixz) Zh1) (bx (bx (bx Xi2 iz) iyz) Zh2)) =
    bx (bx (bx Xi1 Xi2) (bx Xh1 Xh2)) (bx (bx (bx Y1 Y2) (bx Yh1 Yh2)) (bx (bx zl zu) (bx Zh1 Zh2))) := by
  rw [tet4 zl ix ixy Xh1, tet4 Y1 ix ixz Xh2, tet4 zu iy ixy Yh1, tet4 Xi1 iy iyz Yh2, tet4 Y2 iz ixz Zh1,
    tet4 Xi2 iz iyz Zh2, six, cyc, bx_false]
  exact perm12 zl Xh1 Y1 Xh2 zu Yh1 Xi1 Yh2 Y2 Zh1 Xi2 Zh2

-- ── the grid ──────────────────────────────────────────────────────────────────────────────────────────────────────

variable (L : Nat → Nat → Nat → L4)

/-- The six Kuhn tetrahedra of cube (i,j,k), by the order of the axes. -/
def tXYZ (i j k : Nat) : Bool := full4 (L i j k) (L (i + 1) j k) (L (i + 1) (j + 1) k) (L (i + 1) (j + 1) (k + 1))
def tXZY (i j k : Nat) : Bool := full4 (L i j k) (L (i + 1) j k) (L (i + 1) j (k + 1)) (L (i + 1) (j + 1) (k + 1))
def tYXZ (i j k : Nat) : Bool := full4 (L i j k) (L i (j + 1) k) (L (i + 1) (j + 1) k) (L (i + 1) (j + 1) (k + 1))
def tYZX (i j k : Nat) : Bool := full4 (L i j k) (L i (j + 1) k) (L i (j + 1) (k + 1)) (L (i + 1) (j + 1) (k + 1))
def tZXY (i j k : Nat) : Bool := full4 (L i j k) (L i j (k + 1)) (L (i + 1) j (k + 1)) (L (i + 1) (j + 1) (k + 1))
def tZYX (i j k : Nat) : Bool := full4 (L i j k) (L i j (k + 1)) (L i (j + 1) (k + 1)) (L (i + 1) (j + 1) (k + 1))

/-- The parity of fully labelled tetrahedra in cube (i,j,k). -/
def cube (i j k : Nat) : Bool :=
  bx (bx (bx (tXYZ L i j k) (tXZY L i j k)) (bx (tYXZ L i j k) (tYZX L i j k))) (bx (tZXY L i j k) (tZYX L i j k))

/-- The square in the plane x = i at (j,k): its two door faces. -/
def Xf (i j k : Nat) : Bool :=
  bx (f3 (L i j k) (L i (j + 1) k) (L i (j + 1) (k + 1))) (f3 (L i j k) (L i j (k + 1)) (L i (j + 1) (k + 1)))
/-- The square in the plane y = j at (i,k). -/
def Yf (i j k : Nat) : Bool :=
  bx (f3 (L i j k) (L (i + 1) j k) (L (i + 1) j (k + 1))) (f3 (L i j k) (L i j (k + 1)) (L (i + 1) j (k + 1)))
/-- The square in the plane z = k at (i,j). -/
def Zf (i j k : Nat) : Bool :=
  bx (f3 (L i j k) (L (i + 1) j k) (L (i + 1) (j + 1) k)) (f3 (L i j k) (L i (j + 1) k) (L (i + 1) (j + 1) k))

/-- **Per cube the inner faces cancel**: the cube's parity is the xor of its six squares. -/
theorem cube_eq (i j k : Nat) :
    cube L i j k = bx (bx (Xf L i j k) (Xf L (i + 1) j k))
      (bx (bx (Yf L i j k) (Yf L i (j + 1) k)) (bx (Zf L i j k) (Zf L i j (k + 1)))) := by
  unfold cube tXYZ tXZY tYXZ tYZX tZXY tZYX Xf Yf Zf
  rw [tetra_parity (L i j k) (L (i + 1) j k) (L (i + 1) (j + 1) k) (L (i + 1) (j + 1) (k + 1)),
    tetra_parity (L i j k) (L (i + 1) j k) (L (i + 1) j (k + 1)) (L (i + 1) (j + 1) (k + 1)),
    tetra_parity (L i j k) (L i (j + 1) k) (L (i + 1) (j + 1) k) (L (i + 1) (j + 1) (k + 1)),
    tetra_parity (L i j k) (L i (j + 1) k) (L i (j + 1) (k + 1)) (L (i + 1) (j + 1) (k + 1)),
    tetra_parity (L i j k) (L i j (k + 1)) (L (i + 1) j (k + 1)) (L (i + 1) (j + 1) (k + 1)),
    tetra_parity (L i j k) (L i j (k + 1)) (L i (j + 1) (k + 1)) (L (i + 1) (j + 1) (k + 1))]
  exact cube_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

-- ── sums over the grid ────────────────────────────────────────────────────────────────────────────────────────────

/-- The xor over the whole grid 0..n−1 in each axis. -/
def xs3 (g : Nat → Nat → Nat → Bool) (n : Nat) : Bool := xs (fun i => xs (fun j => xs (fun k => g i j k) n) n) n

theorem xs3_bx (g h : Nat → Nat → Nat → Bool) (n : Nat) :
    xs3 (fun i j k => bx (g i j k) (h i j k)) n = bx (xs3 g n) (xs3 h n) := by
  unfold xs3
  have a : ∀ i j, xs (fun k => bx (g i j k) (h i j k)) n = bx (xs (fun k => g i j k) n) (xs (fun k => h i j k) n) :=
    fun i j => xs_bx (fun k => g i j k) (fun k => h i j k) n
  have b : ∀ i, xs (fun j => xs (fun k => bx (g i j k) (h i j k)) n) n =
      bx (xs (fun j => xs (fun k => g i j k) n) n) (xs (fun j => xs (fun k => h i j k) n) n) := fun i => by
    rw [xs_congr n (fun j (_ : j < n) => a i j)]
    exact xs_bx (fun j => xs (fun k => g i j k) n) (fun j => xs (fun k => h i j k) n) n
  rw [xs_congr n (fun i (_ : i < n) => b i)]
  exact xs_bx (fun i => xs (fun j => xs (fun k => g i j k) n) n) (fun i => xs (fun j => xs (fun k => h i j k) n) n) n

/-- The z-telescope: only the bottom and the top squares are left. -/
theorem sumZ (n : Nat) :
    xs3 (fun i j k => bx (Zf L i j k) (Zf L i j (k + 1))) n =
      xs (fun i => xs (fun j => bx (Zf L i j 0) (Zf L i j n)) n) n := by
  unfold xs3
  exact xs_congr n fun i _ => xs_congr n fun j _ => xs_tele (fun k => Zf L i j k) n

/-- The y-telescope (j moved inside). -/
theorem sumY (n : Nat) :
    xs3 (fun i j k => bx (Yf L i j k) (Yf L i (j + 1) k)) n =
      xs (fun i => xs (fun k => bx (Yf L i 0 k) (Yf L i n k)) n) n := by
  unfold xs3
  refine xs_congr n fun i _ => ?_
  rw [xs_comm (fun j k => bx (Yf L i j k) (Yf L i (j + 1) k)) n n]
  exact xs_congr n fun k _ => xs_tele (fun j => Yf L i j k) n

/-- The x-telescope (i moved inside, twice). -/
theorem sumX (n : Nat) :
    xs3 (fun i j k => bx (Xf L i j k) (Xf L (i + 1) j k)) n =
      xs (fun j => xs (fun k => bx (Xf L 0 j k) (Xf L n j k)) n) n := by
  unfold xs3
  rw [xs_comm (fun i j => xs (fun k => bx (Xf L i j k) (Xf L (i + 1) j k)) n) n n]
  refine xs_congr n fun j _ => ?_
  rw [xs_comm (fun i k => bx (Xf L i j k) (Xf L (i + 1) j k)) n n]
  exact xs_congr n fun k _ => xs_tele (fun i => Xf L i j k) n

/-- **Only the six faces of the big cube are left.** -/
theorem total3 (n : Nat) :
    xs3 (cube L) n =
      bx (xs (fun j => xs (fun k => bx (Xf L 0 j k) (Xf L n j k)) n) n)
        (bx (xs (fun i => xs (fun k => bx (Yf L i 0 k) (Yf L i n k)) n) n)
          (xs (fun i => xs (fun j => bx (Zf L i j 0) (Zf L i j n)) n) n)) := by
  have e : xs3 (cube L) n = xs3 (fun i j k => bx (bx (Xf L i j k) (Xf L (i + 1) j k))
      (bx (bx (Yf L i j k) (Yf L i (j + 1) k)) (bx (Zf L i j k) (Zf L i j (k + 1))))) n := by
    unfold xs3
    exact xs_congr n fun i _ => xs_congr n fun j _ => xs_congr n fun k _ => cube_eq L i j k
  rw [e, xs3_bx (fun i j k => bx (Xf L i j k) (Xf L (i + 1) j k))
      (fun i j k => bx (bx (Yf L i j k) (Yf L i (j + 1) k)) (bx (Zf L i j k) (Zf L i j (k + 1)))) n,
    xs3_bx (fun i j k => bx (Yf L i j k) (Yf L i (j + 1) k)) (fun i j k => bx (Zf L i j k) (Zf L i j (k + 1))) n,
    sumX, sumY, sumZ]

-- ── the boundary ──────────────────────────────────────────────────────────────────────────────────────────────────

/-- The boundary conditions of Sperner's lemma on the cube. -/
structure Boundary3 (n : Nat) : Prop where
  x0 : ∀ j k, j ≤ n → k ≤ n → L 0 j k ≠ a1
  xn : ∀ j k, j ≤ n → k ≤ n → L n j k ≠ a0
  y0 : ∀ i k, i ≤ n → k ≤ n → L i 0 k ≠ a2
  yn0 : ∀ i k, i ≤ n → k ≤ n → L i n k ≠ a0
  yn1 : ∀ i k, i ≤ n → k ≤ n → L i n k ≠ a1
  z0 : ∀ i j, i ≤ n → j ≤ n → L i j 0 ≠ a3
  zn : ∀ i j, i ≤ n → j ≤ n → L i j n = a3

theorem f3_no1 {x y z : L4} (hx : x ≠ a1) (hy : y ≠ a1) (hz : z ≠ a1) : f3 x y z = false := by
  cases x <;> cases y <;> cases z <;> first | rfl | exact absurd rfl hx | exact absurd rfl hy | exact absurd rfl hz
theorem f3_no0 {x y z : L4} (hx : x ≠ a0) (hy : y ≠ a0) (hz : z ≠ a0) : f3 x y z = false := by
  cases x <;> cases y <;> cases z <;> first | rfl | exact absurd rfl hx | exact absurd rfl hy | exact absurd rfl hz
theorem f3_no2 {x y z : L4} (hx : x ≠ a2) (hy : y ≠ a2) (hz : z ≠ a2) : f3 x y z = false := by
  cases x <;> cases y <;> cases z <;> first | rfl | exact absurd rfl hx | exact absurd rfl hy | exact absurd rfl hz
theorem f3_a3 {x y z : L4} (hx : x = a3) : f3 x y z = false := by
  subst hx; rfl
theorem f3_full {x y z : L4} (hx : x ≠ a3) (hy : y ≠ a3) (hz : z ≠ a3) : f3 x y z = full (cv x) (cv y) (cv z) := by
  cases x <;> cases y <;> cases z <;> first | rfl | exact absurd rfl hx | exact absurd rfl hy | exact absurd rfl hz

theorem lt_le {a n : Nat} (h : a < n) : a ≤ n := Nat.le_of_lt h

variable {L}

theorem faceX0 {n : Nat} (hB : Boundary3 L n) {j k : Nat} (hj : j < n) (hk : k < n) : Xf L 0 j k = false := by
  unfold Xf
  rw [f3_no1 (hB.x0 j k (lt_le hj) (lt_le hk)) (hB.x0 (j + 1) k hj (lt_le hk)) (hB.x0 (j + 1) (k + 1) hj hk),
    f3_no1 (hB.x0 j k (lt_le hj) (lt_le hk)) (hB.x0 j (k + 1) (lt_le hj) hk) (hB.x0 (j + 1) (k + 1) hj hk)]
  rfl

theorem faceXn {n : Nat} (hB : Boundary3 L n) {j k : Nat} (hj : j < n) (hk : k < n) : Xf L n j k = false := by
  unfold Xf
  rw [f3_no0 (hB.xn j k (lt_le hj) (lt_le hk)) (hB.xn (j + 1) k hj (lt_le hk)) (hB.xn (j + 1) (k + 1) hj hk),
    f3_no0 (hB.xn j k (lt_le hj) (lt_le hk)) (hB.xn j (k + 1) (lt_le hj) hk) (hB.xn (j + 1) (k + 1) hj hk)]
  rfl

theorem faceY0 {n : Nat} (hB : Boundary3 L n) {i k : Nat} (hi : i < n) (hk : k < n) : Yf L i 0 k = false := by
  unfold Yf
  rw [f3_no2 (hB.y0 i k (lt_le hi) (lt_le hk)) (hB.y0 (i + 1) k hi (lt_le hk)) (hB.y0 (i + 1) (k + 1) hi hk),
    f3_no2 (hB.y0 i k (lt_le hi) (lt_le hk)) (hB.y0 i (k + 1) (lt_le hi) hk) (hB.y0 (i + 1) (k + 1) hi hk)]
  rfl

theorem faceYn {n : Nat} (hB : Boundary3 L n) {i k : Nat} (hi : i < n) (hk : k < n) : Yf L i n k = false := by
  unfold Yf
  rw [f3_no0 (hB.yn0 i k (lt_le hi) (lt_le hk)) (hB.yn0 (i + 1) k hi (lt_le hk)) (hB.yn0 (i + 1) (k + 1) hi hk),
    f3_no0 (hB.yn0 i k (lt_le hi) (lt_le hk)) (hB.yn0 i (k + 1) (lt_le hi) hk) (hB.yn0 (i + 1) (k + 1) hi hk)]
  rfl

theorem faceZn {n : Nat} (hB : Boundary3 L n) {i j : Nat} (hi : i < n) (hj : j < n) : Zf L i j n = false := by
  unfold Zf
  rw [f3_a3 (hB.zn i j (lt_le hi) (lt_le hj)), f3_a3 (hB.zn i j (lt_le hi) (lt_le hj))]
  rfl

/-- The bottom face, as a square grid of three labels. -/
def bot (L : Nat → Nat → Nat → L4) (i j : Nat) : Lab := cv (L i j 0)

theorem faceZ0 {n : Nat} (hB : Boundary3 L n) {i j : Nat} (hi : i < n) (hj : j < n) : Zf L i j 0 = cell (bot L) i j := by
  have z := fun a b (ha : a ≤ n) (hb : b ≤ n) => hB.z0 a b ha hb
  unfold Zf
  rw [f3_full (z i j (lt_le hi) (lt_le hj)) (z (i + 1) j hi (lt_le hj)) (z (i + 1) (j + 1) hi hj),
    f3_full (z i j (lt_le hi) (lt_le hj)) (z i (j + 1) (lt_le hi) hj) (z (i + 1) (j + 1) hi hj)]
  rfl

theorem cv_ne2 {x : L4} (h2 : x ≠ a2) (h3 : x ≠ a3) : cv x ≠ l2 := by
  cases x <;> first | exact fun h => Lab.noConfusion h | exact absurd rfl h2 | exact absurd rfl h3
theorem cv_ne1 {x : L4} (h1 : x ≠ a1) : cv x ≠ l1 := by
  cases x <;> first | exact fun h => Lab.noConfusion h | exact absurd rfl h1
theorem cv_ne0 {x : L4} (h0 : x ≠ a0) : cv x ≠ l0 := by
  cases x <;> first | exact fun h => Lab.noConfusion h | exact absurd rfl h0
theorem cv_is0 {x : L4} (h1 : x ≠ a1) (h2 : x ≠ a2) (h3 : x ≠ a3) : cv x = l0 := by
  cases x <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
theorem cv_is1 {x : L4} (h0 : x ≠ a0) (h2 : x ≠ a2) (h3 : x ≠ a3) : cv x = l1 := by
  cases x <;> first | rfl | exact absurd rfl h0 | exact absurd rfl h2 | exact absurd rfl h3
theorem cv_is2 {x : L4} (h0 : x ≠ a0) (h1 : x ≠ a1) (h3 : x ≠ a3) : cv x = l2 := by
  cases x <;> first | rfl | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h3

/-- The bottom face satisfies the conditions of Sperner's lemma on the square. -/
theorem bot_boundary {n : Nat} (hB : Boundary3 L n) : Boundary (bot L) n where
  bottom := fun i hi => cv_ne2 (hB.y0 i 0 hi (Nat.zero_le n)) (hB.z0 i 0 hi (Nat.zero_le n))
  corner0 := cv_is0 (hB.x0 0 0 (Nat.zero_le n) (Nat.zero_le n)) (hB.y0 0 0 (Nat.zero_le n) (Nat.zero_le n))
    (hB.z0 0 0 (Nat.zero_le n) (Nat.zero_le n))
  corner1 := cv_is1 (hB.xn 0 0 (Nat.zero_le n) (Nat.zero_le n)) (hB.y0 n 0 (Nat.le_refl n) (Nat.zero_le n))
    (hB.z0 n 0 (Nat.le_refl n) (Nat.zero_le n))
  left := fun j hj => cv_ne1 (hB.x0 j 0 hj (Nat.zero_le n))
  right := fun j hj => cv_ne0 (hB.xn j 0 hj (Nat.zero_le n))
  top := fun i hi => cv_is2 (hB.yn0 i 0 hi (Nat.zero_le n)) (hB.yn1 i 0 hi (Nat.zero_le n))
    (hB.z0 i n hi (Nat.le_refl n))

/-- **The parity of fully labelled tetrahedra is odd.** -/
theorem odd_full3 {n : Nat} (hB : Boundary3 L n) : xs3 (cube L) n = true := by
  rw [total3 L n]
  have hx : xs (fun j => xs (fun k => bx (Xf L 0 j k) (Xf L n j k)) n) n = false :=
    xs_false n fun j hj => xs_false n fun k hk => by rw [faceX0 hB hj hk, faceXn hB hj hk]; rfl
  have hy : xs (fun i => xs (fun k => bx (Yf L i 0 k) (Yf L i n k)) n) n = false :=
    xs_false n fun i hi => xs_false n fun k hk => by rw [faceY0 hB hi hk, faceYn hB hi hk]; rfl
  have hz : xs (fun i => xs (fun j => bx (Zf L i j 0) (Zf L i j n)) n) n =
      xs (fun i => xs (fun j => cell (bot L) i j) n) n :=
    xs_congr n fun i hi => xs_congr n fun j hj => by rw [faceZ0 hB hi hj, faceZn hB hi hj, bx_false]
  rw [hx, hy, hz, odd_full (bot L) (bot_boundary hB)]
  rfl

variable (L)

/-- The cube of the found tetrahedron. -/
def find3I (n : Nat) : Nat := search (fun i => xs (fun j => xs (fun k => cube L i j k) n) n) n
def find3J (n : Nat) : Nat := search (fun j => xs (fun k => cube L (find3I L n) j k) n) n
def find3K (n : Nat) : Nat := search (fun k => cube L (find3I L n) (find3J L n) k) n

/-- **Sperner's lemma on the cube, with the tetrahedron computed**: cube `(find3I, find3J, find3K)` lies in the grid
and one of its six Kuhn tetrahedra is fully labelled. -/
theorem sperner3 {n : Nat} (hB : Boundary3 L n) :
    find3I L n < n ∧ find3J L n < n ∧ find3K L n < n ∧
      (tXYZ L (find3I L n) (find3J L n) (find3K L n) = true ∨ tXZY L (find3I L n) (find3J L n) (find3K L n) = true ∨
       tYXZ L (find3I L n) (find3J L n) (find3K L n) = true ∨ tYZX L (find3I L n) (find3J L n) (find3K L n) = true ∨
       tZXY L (find3I L n) (find3J L n) (find3K L n) = true ∨ tZYX L (find3I L n) (find3J L n) (find3K L n) = true) := by
  obtain ⟨i1, i2⟩ := search_spec _ n (odd_full3 hB)
  obtain ⟨j1, j2⟩ := search_spec _ n i2
  obtain ⟨k1, k2⟩ := search_spec _ n j2
  refine ⟨i1, j1, k1, ?_⟩
  rcases bx_true k2 with h | h
  · rcases bx_true h with h | h
    · rcases bx_true h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases bx_true h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases bx_true h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

end VR.Numbers.Sperner3

#print axioms VR.Numbers.Sperner3.tetra_parity
#print axioms VR.Numbers.Sperner3.cube_alg
#print axioms VR.Numbers.Sperner3.cube_eq
#print axioms VR.Numbers.Sperner3.total3
#print axioms VR.Numbers.Sperner3.bot_boundary
#print axioms VR.Numbers.Sperner3.odd_full3
#print axioms VR.Numbers.Sperner3.sperner3
