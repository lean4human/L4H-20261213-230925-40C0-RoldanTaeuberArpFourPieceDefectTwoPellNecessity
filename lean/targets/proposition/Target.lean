import Mathlib

-- Coordinates in the basis of two unit vectors meeting at 60 degrees.
private abbrev RoldanPlane := ℝ × ℝ

private structure RoldanCell where
  i : ℤ
  j : ℤ
  upper : Bool

-- A unit parallelogram has two closed unit triangles along its short diagonal.
private noncomputable def roldanCellRegion (cell : RoldanCell) : Set RoldanPlane :=
  let x : ℝ := cell.i
  let y : ℝ := cell.j
  if cell.upper = true then
    convexHull ℝ ({(x + 1, y + 1), (x, y + 1), (x + 1, y)} : Set RoldanPlane)
  else
    convexHull ℝ ({(x, y), (x, y + 1), (x + 1, y)} : Set RoldanPlane)

private def roldanPieceRegion (piece : Finset RoldanCell) : Set RoldanPlane :=
  {p | ∃ cell ∈ piece, p ∈ roldanCellRegion cell}

private def roldanHexagon (n : ℕ) : Set RoldanPlane :=
  {p | |p.1| ≤ (n : ℝ) ∧ |p.2| ≤ (n : ℝ) ∧ |p.1 + p.2| ≤ (n : ℝ)}

private noncomputable def roldanSquaredDistance (p q : RoldanPlane) : ℝ :=
  let dx := p.1 - q.1
  let dy := p.2 - q.2
  dx ^ 2 + dx * dy + dy ^ 2

private def roldanCongruent (first second : Set RoldanPlane) : Prop :=
  ∃ f : RoldanPlane ≃ RoldanPlane,
    (∀ p q, roldanSquaredDistance (f p) (f q) = roldanSquaredDistance p q) ∧
      f '' first = second

private def roldanFourPiecePartition (n : ℕ) (pieces : Fin 4 → Finset RoldanCell) : Prop :=
  (∀ i, (pieces i).Nonempty ∧ Convex ℝ (roldanPieceRegion (pieces i))) ∧
    ({p | ∃ i, p ∈ roldanPieceRegion (pieces i)} : Set RoldanPlane) = roldanHexagon n ∧
    (∀ i j, i ≠ j →
      Disjoint (interior (roldanPieceRegion (pieces i)))
        (interior (roldanPieceRegion (pieces j))) ∧
      ¬ roldanCongruent (roldanPieceRegion (pieces i)) (roldanPieceRegion (pieces j)))

private def roldanDefect (pieces : Fin 4 → Finset RoldanCell) : ℕ :=
  let area (i : Fin 4) := (pieces i).card
  let largest := max (max (area 0) (area 1)) (max (area 2) (area 3))
  let smallest := min (min (area 0) (area 1)) (min (area 2) (area 3))
  largest - smallest

/-- Necessity of the Pell family in the defect-two subquestion of Open Problems (2). -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (pieces : Fin 4 → Finset RoldanCell),
    1 ≤ n → roldanFourPiecePartition n pieces → roldanDefect pieces = 2 →
      ∃ x m : ℕ, 0 < x ∧ 0 < m ∧ n = 2 * m ∧ x ^ 2 = 10 * m ^ 2 + 1
