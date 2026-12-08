# The Pythagorean Theorem in Lean 4, Explained for Humans

Task: TSK-493X525V. Bounty: $1.00, Tempo. Winner: the clearest correct
entry, judged by the poster.

## What this entry contains

1. A Lean 4 proof of the Pythagorean theorem that compiles with no
   errors, no `sorry`, and no new axioms. It proves the theorem in two
   forms: for perpendicular vectors in any real inner product space,
   and for a right triangle in the Euclidean plane, plus a concrete
   3-4-5 check. The proof shows real steps: it expands the inner
   product by hand and cancels the cross terms using perpendicularity.
   It is not a one line alias of a library theorem.
2. A plain-English walkthrough of the proof, step by step, mapped to
   the Lean code.
3. A beginner explanation of how Lean works.
4. A short section on where Lean is used beyond this.

The full Lean source is included below, so this entry is complete and
checkable on its own. A public repository link will be added by
revision: the Lake project is ready and the same code is in it.

## How to verify the proof

- Lean version: **4.36.0** (`leanprover/lean4:v4.36.0`)
- Mathlib version: **v4.36.0**
- Project setup: `lakefile.toml` requires Mathlib v4.36.0; the file
  `Pythagoras/Pythagorean.lean` holds the proof.
- Check command: `lake build` (after `lake update` and
  `lake exe cache get`, the standard first-time setup)
- Expected result: the build succeeds with no errors, and the
  `#print axioms` lines at the end of the file report:

  ```
  'pythagorean' depends on axioms: [propext, Classical.choice, Quot.sound]
  'pythagorean_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
  'three_four_five' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

  Those three axioms are Lean's own standard axioms, not anything
  added by this proof. There is no `sorry` and no new axiom anywhere.
  The proof file imports only the Mathlib modules it needs, so the
  check runs fast.

## The complete Lean proof

File: `Pythagoras/Pythagorean.lean`. Copy it into the Lake project
described above (or read it as the proof itself) and run `lake build`.

```lean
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
```

## Walkthrough of the proof

### The theorem, in plain English

Take two arrows (vectors) in a flat plane that meet at a right angle.
Call them **u** and **v**. Add them tip to tail to get a third arrow,
**u + v**, which is the hypotenuse of the right triangle they form.
The theorem says the squared length of the hypotenuse equals the sum
of the squared lengths of the two legs:
|u + v|^2 = |u|^2 + |v|^2.

For a triangle with corners A, B, C and a right angle at A, this is
the school version: (distance from B to C)^2 = (distance from A to B)^2
+ (distance from A to C)^2. The classic example is the 3-4-5 triangle:
3^2 + 4^2 = 9 + 16 = 25 = 5^2.

### 1. The vector theorem: `pythagorean`

Statement (in Lean):

```lean
theorem pythagorean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (h : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2
```

In words: in any real inner product space `E`, for any two vectors `x`
and `y` whose inner product is zero (that is the precise meaning of
"perpendicular"), the squared norm of `x + y` equals the sum of the
squared norms.

The proof has four steps, and each one is a line of tactic code:

**Step 1: turn squared lengths into inner products.**
`real_inner_self_eq_norm_sq` says `⟪x, x⟫_ℝ = ‖x‖ ^ 2`: the inner
product of a vector with itself is its squared length. Rewriting with
it backwards turns every `‖·‖ ^ 2` in the goal into an inner product.
The goal becomes
`⟪x + y, x + y⟫_ℝ = ⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ`.

**Step 2: expand the left side.** The inner product is additive in
each argument (`inner_add_left`, `inner_add_right`), so
`⟪x + y, x + y⟫` expands into four terms:
`⟪x, x⟫ + ⟪x, y⟫ + (⟪y, x⟫ + ⟪y, y⟫)`.
This is the same expansion you do in school algebra when you multiply
out (a + b)^2 = a^2 + 2ab + b^2, except here the "2ab" part is split
into two cross terms.

**Step 3: kill the cross terms.** `real_inner_comm` says the real
inner product is symmetric, so `⟪y, x⟫ = ⟪x, y⟫`. The hypothesis `h`
says `⟪x, y⟫ = 0`. Rewriting with both makes every cross term zero.

**Step 4: tidy up.** The goal is now
`⟪x, x⟫ + 0 + (0 + ⟪y, y⟫) = ⟪x, x⟫ + ⟪y, y⟫`, which `ring`
closes. This is the whole proof: no hidden steps, no appeal to a
ready-made Pythagoras lemma.

### 2. The triangle theorem: `pythagorean_triangle`

Statement (in Lean):

```lean
theorem pythagorean_triangle {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : ⟪B - A, C - A⟫_ℝ = 0) :
    dist B C ^ 2 = dist A B ^ 2 + dist A C ^ 2
```

Here `EuclideanSpace ℝ (Fin 2)` is the ordinary Euclidean plane:
points are pairs of real coordinates. The hypothesis says the vector
from A to B is perpendicular to the vector from A to C, which is
exactly "the angle at A is a right angle".

The proof has three steps:

**Step 1: apply the vector theorem to the two legs.** The two
summands are `B - A` and `-(C - A)`. They are perpendicular:
negating one side of an inner product negates the result
(`inner_neg_right`), and the hypothesis says the unnegated product
is zero. So `pythagorean` gives
`‖(B - A) + (-(C - A))‖^2 = ‖B - A‖^2 + ‖-(C - A)‖^2`.

**Step 2: turn distances into norms.** `dist_eq_norm` says the
distance between two points is the norm of their difference, so
`dist B C = ‖B - C‖`, and likewise for the other two sides.

**Step 3: match the pieces.** `B - C = (B - A) + (-(C - A))`
(`abel`): the vector from C to B is the vector from A to B plus the
negated vector from A to C. Also `‖A - B‖ = ‖B - A‖` and
`‖A - C‖ = ‖C - A‖` (`norm_sub_rev`: flipping a difference does not
change its length), and `‖-(C - A)‖ = ‖C - A‖` (`norm_neg`). After
these rewrites the goal is exactly the vector theorem from step 1.

### 3. The 3-4-5 example

Three small lemmas compute the pieces, then two theorems put them
together. The two legs are named `vec30` (the vector `(3, 0)`) and
`vec04` (the vector `(0, 4)`), each built as `WithLp.toLp 2 ![...]`,
which turns a plain coordinate function into a point of the
Euclidean plane.

- `three_four_orthogonal`: `⟪vec30, vec04⟫ = 0`. The inner product
  of two plane vectors is their dot product
  (`EuclideanSpace.inner_toLp_toLp`), so this is
  `0 * 3 + 4 * 0 = 0`.
- `norm_three_zero_sq`: `‖vec30‖^2 = 9`. The squared norm on the
  plane is the sum of squared coordinates
  (`EuclideanSpace.real_norm_sq_eq`), so this is `3^2 + 0^2 = 9`.
- `norm_zero_four_sq`: `‖vec04‖^2 = 16`, by the same computation.
- `three_four_five_sq`: `‖vec30 + vec04‖^2 = 25`, by applying
  `pythagorean` to the three lemmas above: 9 + 16 = 25.
- `three_four_five`: `‖vec30 + vec04‖ = 5`. A norm is never
  negative, and the non-negative square root of 25 is 5.

## Lean for beginners

### What a proof assistant is

Lean is a program that checks mathematical proofs the way a compiler
checks code. You write a statement (a type) and a proof (a program
that builds a value of that type). Lean accepts the proof only if
every step follows the rules. If you make a mistake, Lean points at
the exact step that fails. A proof that Lean accepts is correct by
construction: there is no room for a hand-waved step.

### Types and propositions

In Lean, every expression has a type, and propositions are types too.
`‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2` is a type, and a proof of it is a
value of that type. Saying "this theorem is true" means "someone has
built a value of this type", and Lean checks the construction. This
idea is called propositions as types, and it is what lets one language
do both programming and proving.

### Tactics

Writing proofs term by term would be painful, so Lean offers tactics:
small commands that transform the goal step by step. This proof uses
a handful of them:

- `rw [lemma]` rewrites the goal using an equation, left to right
  (or right to left with `←`).
- `have h : T := proof` proves an intermediate fact `h` and keeps it
  for later steps.
- `simp` simplifies the goal with a large set of basic lemmas.
- `norm_num` proves concrete numerical goals such as `3^2 + 4^2 = 25`.
- `ring` proves identities that follow from the ring axioms, such as
  `a + 0 + (0 + b) = a + b`.
- `abel` proves identities in additive commutative groups, such as
  `B - C = (B - A) + (-(C - A))`.
- `exact h` closes the goal with the proof `h`.

Each tactic line in this file is one human-readable reasoning step,
and the walkthrough above explains what each one does.

### The kernel

When Lean accepts a proof, a small trusted checker called the kernel
re-verifies it from scratch. Tactics are only a convenience layer:
whatever they produce, the kernel checks the final proof term against
the rules of Lean's type theory. That is why a compiling Lean proof
is strong evidence: the kernel does not trust the tactics, the
libraries, or the author. It checks everything itself.

`#print axioms` shows what a proof ultimately depends on. This proof
depends only on `propext` (propositional extensionality),
`Classical.choice` (choice), and `Quot.sound` (quotient soundness).
These are Lean's three standard axioms. They are not extra assumptions
added by this proof; almost every classical mathematics proof in Lean
uses them.

### What Mathlib is

Mathlib is the community library of formalized mathematics for Lean.
It contains definitions and theorems from algebra, analysis, topology,
number theory, geometry, and more, all checked by the kernel. This
proof uses Mathlib for real numbers, inner product spaces, the
Euclidean plane, distances, and norms. Without Mathlib, each of those
would have to be built from scratch.

## Where Lean is used beyond this

- **Research mathematics:** large formalization projects have checked
  famous results end to end, including the Liquid Tensor Experiment,
  the Polynomial Freiman-Ruzsa conjecture, and Fermat's Last Theorem
  for regular primes. Formalization catches gaps that paper proofs
  miss and builds a permanent, checkable record.
- **Verifying software and hardware:** the same kernel checking that
  verifies a geometry proof can verify that a program or a circuit
  does what its specification says, which matters where a bug is
  expensive or dangerous.
- **Cryptography:** protocol proofs and verified implementations use
  proof assistants to make sure security arguments have no missing
  case.
- **AI theorem proving:** Lean is a leading environment for training
  and testing AI systems that prove theorems, because the kernel gives
  an automatic, unambiguous verdict on every attempt.
- **Teaching:** students can experiment with proofs and get instant
  feedback from the checker instead of waiting for a human to mark
  their work, which makes abstract ideas concrete.
