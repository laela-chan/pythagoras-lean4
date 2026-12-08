import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open RealInnerProductSpace
open scoped InnerProductSpace

/-!
# The Pythagorean theorem in Lean 4

This file proves the Pythagorean theorem in two forms:

1. `pythagorean`: for perpendicular vectors `x` and `y` in a real inner
   product space, `‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2`.
2. `pythagorean_triangle`: for a right triangle `A B C` in the Euclidean
   plane, with the right angle at `A`,
   `dist B C ^ 2 = dist A B ^ 2 + dist A C ^ 2`.

Both proofs show every step. Neither is a one line alias of a library
theorem: the vector proof expands the inner product by hand, and the
triangle proof reduces distances to norms and then applies the vector
proof. A concrete 3-4-5 example is checked at the end.

Check the whole file with `lake build`. The expected `#print axioms`
output is `[propext, Classical.choice, Quot.sound]`, which are Lean's own
standard axioms. There is no `sorry` and no new axiom anywhere.
-/

/-- The Pythagorean theorem for vectors: if `x` and `y` are perpendicular,
then the squared length of their sum is the sum of their squared lengths.

Proof idea: the squared norm of a vector is its inner product with itself.
Expand `⟪x + y, x + y⟫` using additivity of the inner product in both
arguments, then use perpendicularity (`⟪x, y⟫ = 0`, and by symmetry
`⟪y, x⟫ = 0`) so the two cross terms vanish. -/
theorem pythagorean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (h : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  -- Step 1: rewrite every squared norm as an inner product with itself.
  rw [← real_inner_self_eq_norm_sq (x + y),
    ← real_inner_self_eq_norm_sq x, ← real_inner_self_eq_norm_sq y]
  -- Step 2: expand `⟪x + y, x + y⟫` into four inner products.
  rw [inner_add_left, inner_add_right, inner_add_right]
  -- Step 3: flip `⟪y, x⟫` to `⟪x, y⟫` by symmetry, then both cross
  -- terms are zero by the hypothesis `h`.
  rw [real_inner_comm x y, h]
  -- Step 4: only `⟪x, x⟫ + 0 + (0 + ⟪y, y⟫)` is left; finish by ring.
  ring

/-- The Pythagorean theorem for a right triangle in the Euclidean plane:
if the angle at `A` is a right angle, the squared distance from `B` to `C`
equals the sum of the squared distances from `A` to `B` and from `A` to `C`.

Proof idea: distances are norms of differences (`dist_eq_norm`), and
`B - C = (B - A) + (-(C - A))`. The two summands are perpendicular by
hypothesis, so the vector version applies. -/
theorem pythagorean_triangle {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : ⟪B - A, C - A⟫_ℝ = 0) :
    dist B C ^ 2 = dist A B ^ 2 + dist A C ^ 2 := by
  -- Step 1: the vector from `C` to `B` is perpendicular to the vector
  -- from `A` to `C` (negated), so the vector theorem applies to it.
  have hortho : ⟪B - A, -(C - A)⟫_ℝ = 0 := by
    rw [inner_neg_right, h, neg_zero]
  have hvec := pythagorean hortho
  -- Step 2: rewrite the three distances as norms of differences.
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  -- Step 3: `B - C = (B - A) + (-(C - A))`, and `‖A - B‖ = ‖B - A‖`,
  -- `‖A - C‖ = ‖C - A‖`, so the goal matches the vector theorem.
  have hBC : B - C = (B - A) + (-(C - A)) := by abel
  rw [hBC, norm_sub_rev A B, norm_sub_rev A C, hvec, norm_neg]

/-- The vector `(3, 0)` in the Euclidean plane. -/
def vec30 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]

/-- The vector `(0, 4)` in the Euclidean plane. -/
def vec04 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 4]

/-- The vectors `(3, 0)` and `(0, 4)` are perpendicular. -/
theorem three_four_orthogonal :
    ⟪vec30, vec04⟫_ℝ = 0 := by
  simp only [vec30, vec04]
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, Fin.sum_univ_two]

/-- The squared length of `(3, 0)` is `9`. -/
theorem norm_three_zero_sq :
    ‖vec30‖ ^ 2 = 9 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num [vec30]

/-- The squared length of `(0, 4)` is `16`. -/
theorem norm_zero_four_sq :
    ‖vec04‖ ^ 2 = 16 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num [vec04]

/-- Concrete check: the 3-4-5 triangle. The squared length of the
hypotenuse vector `(3, 0) + (0, 4)` is `25`, so its length is `5`. -/
theorem three_four_five_sq :
    ‖vec30 + vec04‖ ^ 2 = 25 := by
  rw [pythagorean three_four_orthogonal, norm_three_zero_sq, norm_zero_four_sq]
  norm_num

/-- The hypotenuse of the 3-4-5 triangle has length `5`. -/
theorem three_four_five :
    ‖vec30 + vec04‖ = 5 := by
  have h := three_four_five_sq
  have h1 : ‖vec30 + vec04‖
      = Real.sqrt (‖vec30 + vec04‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm
  rw [h1, h, show (25:ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

#print axioms pythagorean
#print axioms pythagorean_triangle
#print axioms three_four_five
