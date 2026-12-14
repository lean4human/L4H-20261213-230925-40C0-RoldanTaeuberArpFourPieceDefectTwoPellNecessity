-- trureturing-ref: ad68f17dff9d0958a157d8488d4235ccbf98eaae
import Target
import D5.S3.Geometry.Polygons.Roldan.FourPiece.CellGeometry
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.Necessity

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.FourPiece

open private RoldanCell roldanCellRegion roldanPieceRegion roldanHexagon
  roldanSquaredDistance roldanCongruent roldanFourPiecePartition roldanDefect from Target

private noncomputable def cellEmbedding : RoldanCell ↪ Cell where
  toFun c := by
    cases c
    rename_i i j upper
    exact Cell.mk i j upper
  inj' := by
    intro c d h
    cases c
    rename_i i j upper
    cases d
    rename_i i' j' upper'
    change Cell.mk i j upper = Cell.mk i' j' upper' at h
    injection h with hi hj hu
    subst i'
    subst j'
    subst upper'
    rfl

private theorem barycentric_mem_triangle (z u v w : Plane) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (hz : a • u + b • v + c • w = z) :
    z ∈ convexHull ℝ ({u, v, w} : Set Plane) := by
  apply mem_convexHull_of_exists_fintype (![a, b, c] : Fin 3 → ℝ)
    (![u, v, w] : Fin 3 → Plane)
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · simpa [Fin.sum_univ_three] using hs
  · intro i
    fin_cases i <;> simp
  · simpa [Fin.sum_univ_three] using hz

private theorem cell_region_eq (c : RoldanCell) :
    (cellEmbedding c).region = roldanCellRegion c := by
  cases c
  rename_i i j upper
  change (Cell.mk i j upper).region = _
  cases upper
  · simp only [roldanCellRegion, Bool.false_eq_true, ↓reduceIte]
    apply Set.Subset.antisymm
    · intro z hz
      simp only [Cell.region, Cell.bounds, Cell.bit, Bounds.region, Set.mem_ofPred_eq, between,
        Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_zero, Int.cast_one, add_zero] at hz
      obtain ⟨⟨hxlo, _⟩, ⟨hylo, _⟩, _, hsumHi⟩ := hz
      refine barycentric_mem_triangle z _ _ _
        (1 - (z.1 - (i : ℝ)) - (z.2 - (j : ℝ))) (z.2 - (j : ℝ)) (z.1 - (i : ℝ))
        ?_ ?_ ?_ ?_ ?_
      · linarith only [hsumHi]
      · linarith only [hylo]
      · linarith only [hxlo]
      · ring
      · apply Prod.ext <;> simp [smul_eq_mul] <;> ring
    · refine convexHull_min ?_ (Cell.mk i j false).bounds.convex
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;>
        simp only [Cell.region, Cell.bounds, Cell.bit, Bounds.region, Set.mem_ofPred_eq, between,
          Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_zero, Int.cast_one, add_zero] <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · simp only [roldanCellRegion, ↓reduceIte]
    apply Set.Subset.antisymm
    · intro z hz
      simp only [Cell.region, Cell.bounds, Cell.bit, Bounds.region, Set.mem_ofPred_eq, between,
        Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_zero, Int.cast_one, add_zero] at hz
      obtain ⟨⟨_, hxhi⟩, ⟨_, hyhi⟩, hsumLo, _⟩ := hz
      refine barycentric_mem_triangle z _ _ _
        (z.1 + z.2 - (i : ℝ) - (j : ℝ) - 1) ((i : ℝ) + 1 - z.1) ((j : ℝ) + 1 - z.2)
        ?_ ?_ ?_ ?_ ?_
      · linarith only [hsumLo]
      · linarith only [hxhi]
      · linarith only [hyhi]
      · ring
      · apply Prod.ext <;> simp [smul_eq_mul] <;> ring
    · refine convexHull_min ?_ (Cell.mk i j true).bounds.convex
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;>
        simp only [Cell.region, Cell.bounds, Cell.bit, Bounds.region, Set.mem_ofPred_eq, between,
          Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_zero, Int.cast_one, add_zero] <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private theorem mapped_realization_eq (s : Finset RoldanCell) :
    realization (s.map cellEmbedding) = roldanPieceRegion s := by
  ext z
  simp only [realization, Set.mem_iUnion, exists_prop, Finset.mem_map, roldanPieceRegion,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hz⟩
    exact ⟨c, hc, (cell_region_eq c) ▸ hz⟩
  · rintro ⟨c, hc, hz⟩
    exact ⟨cellEmbedding c, ⟨c, hc, rfl⟩, (cell_region_eq c).symm ▸ hz⟩

private theorem hex_region_eq (n : ℕ) : (hex (n : ℤ)).region = roldanHexagon n := by
  ext z
  simp only [hex, Bounds.region, between, roldanHexagon, Set.mem_setOf_eq, Set.mem_ofPred_eq,
    abs_le, Int.cast_neg, Int.cast_natCast] <;> tauto

private theorem defect_as_four_extrema (p : Pieces4) :
    defect p =
      max (max (area p 0) (area p 1)) (max (area p 2) (area p 3)) -
      min (min (area p 0) (area p 1)) (min (area p 2) (area p 3)) := by
  have hmin : leastArea p = min (min (area p 0) (area p 1)) (min (area p 2) (area p 3)) := by
    apply le_antisymm
    · simp only [le_min_iff]
      exact ⟨⟨least_le_area p 0, least_le_area p 1⟩, ⟨least_le_area p 2, least_le_area p 3⟩⟩
    · obtain ⟨i, hi⟩ := leastArea_attained p
      rw [← hi]
      fin_cases i <;> simp [min_le_iff]
  have hmax : greatestArea p = max (max (area p 0) (area p 1)) (max (area p 2) (area p 3)) := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := greatestArea_attained p
      rw [← hi]
      fin_cases i <;> simp [le_max_iff]
    · simp only [max_le_iff]
      exact ⟨⟨area_le_greatest p 0, area_le_greatest p 1⟩,
        ⟨area_le_greatest p 2, area_le_greatest p 3⟩⟩
  rw [defect, hmin, hmax]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n pieces hn hp hd
  unfold roldanFourPiecePartition at hp
  obtain ⟨hpieces, hcover, hseparate⟩ := hp
  let p : Pieces4 := fun i => (pieces i).map cellEmbedding
  have hregion (i : Fin 4) : piece p i = roldanPieceRegion (pieces i) :=
    mapped_realization_eq (pieces i)
  have hpartition : Partitions (n : ℤ) p := by
    apply partitions_of_regions
    · rw [hex_region_eq, ← hcover]
      ext z
      simp only [Set.mem_iUnion, hregion, Set.mem_setOf_eq]
    · intro i j hij
      rw [hregion i, hregion j]
      exact (hseparate i j hij).1
    · intro i
      exact (hpieces i).1.map
    · intro i
      rw [hregion i]
      exact (hpieces i).2
  have hnc : Noncongruent p := by
    intro i j hij hc
    obtain ⟨f, himage, hdistance⟩ := hc
    apply (hseparate i j hij).2
    unfold roldanCongruent
    rw [hregion i, hregion j] at himage
    refine ⟨f, ?_, himage⟩
    intro u v
    exact hdistance u v
  by_cases hunit : n = 1
  · subst n
    exact (no_pairwise_noncongruent_unit hpartition hnc).elim
  · have harea (i : Fin 4) : area p i = ((pieces i).card : ℤ) := by
      simp only [p, area, Finset.card_map]
    let a (i : Fin 4) : ℕ := (pieces i).card
    let largest : ℕ := max (max (a 0) (a 1)) (max (a 2) (a 3))
    let smallest : ℕ := min (min (a 0) (a 1)) (min (a 2) (a 3))
    have hdiff : largest - smallest = 2 := hd
    have hsmallest : smallest ≤ a 0 := by
      dsimp only [smallest]
      exact (min_le_left _ _).trans (min_le_left _ _)
    have hlargest : a 0 ≤ largest := by
      dsimp only [largest]
      exact (le_max_left _ _).trans (le_max_left _ _)
    have hle : smallest ≤ largest := hsmallest.trans hlargest
    have hdiffInt : (largest : ℤ) - (smallest : ℤ) = 2 := by
      calc
        (largest : ℤ) - (smallest : ℤ) = ((largest - smallest : ℕ) : ℤ) :=
          (Int.ofNat_sub hle).symm
        _ = 2 := by norm_num [hdiff]
    have hdefect : defect p = 2 := by
      rw [defect_as_four_extrema]
      simp only [harea]
      simpa only [largest, smallest, a, Nat.cast_max, Nat.cast_min] using hdiffInt
    have hn₂ : (2 : ℤ) ≤ n := by omega
    obtain ⟨m, x, hm, hx, hside, hpell⟩ := hpartition.pell_of_defect_two hn₂ hnc hdefect
    have hmCast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.le
    have hxCast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
    refine ⟨x.toNat, m.toNat, by omega, by omega, by omega, ?_⟩
    have hpellNat : (x.toNat : ℤ)^2 = 10 * (m.toNat : ℤ)^2 + 1 := by
      rw [hxCast, hmCast]
      linarith only [hpell]
    exact_mod_cast hpellNat
