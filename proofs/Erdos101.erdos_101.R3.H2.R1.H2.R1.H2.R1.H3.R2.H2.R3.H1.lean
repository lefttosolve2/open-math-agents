import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R3
import Mathlib

/-!
# Parallel pencils of slope `c`: `4 * #{4-point lines of slope c} ≤ |S|`

This file proves `OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R3.H1`, the parallel-pencil
bound for the four-point lines of `S` carrying a pair of points with equal value of the affine
functional `x ↦ x 1 - c * x 0` (the cases needed are `c = 3` and `c = -3`).

The mathematics is the following.  Fix `c : ℝ` and put `f x := x 1 - c * x 0`.

* `level_lineMap`: on the line spanned by `p` and `q`, the functional `f` is affine in the
  parameter, with the explicit formula `f (r • (q - p) + p) = r * f q + (1 - r) * f p`.
* `level_of_mem_line`: hence `f` is constant on the affine span of `p ≠ q` as soon as `f p = f q`.
* `smul_of_level_zero`: the kernel of `f` is one dimensional: two non-zero vectors of it are
  proportional (this is the only place where the plane is used, and it is elementary: both
  coordinates of such a vector are determined by the first one).
* `mem_line_of_level`: consequently, if `z` is on the line spanned by `p ≠ q` with `f p = f q`, then
  *every* point of the level `f = f z` lies on that line.
* `slope_bound`: two distinct four-point lines of `S` that share a point `z ∈ S` and carry an
  `f`-level pair are one and the same: each contains the level of `z`, so both contain the
  witnessing pair of the other, and two counted lines sharing two distinct points coincide
  (`eq_of_mem_of_mem`).  Hence the sets `S ∩ L` for the lines of the filter are pairwise disjoint
  four-element subsets of `S`, and `4 * #filter ≤ |S|`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace OMAProofSlope3

open EuclideanGeometry
open scoped EuclideanGeometry Classical

/-! ## Reused infrastructure from the pair-count file (`sw-pml.6.2.9`) -/

/-- A line counted by `linesWithPointsFor k S` is spanned by two distinct points of `S`. -/
theorem exists_affineSpan_pair_of_mem {k : ℕ} {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k S) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ ({p, q} : Set ℝ²) = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩ := hL
  exact ⟨p, hp, q, hq, hpq, rfl⟩

/-- **Two distinct points determine the line.** If `p ≠ q` both lie in the line spanned by
`p' ≠ q'`, then `p, q` span that same line. -/
theorem affineSpan_pair_eq_of_mem {p q p' q' : ℝ²} (hpq : p ≠ q) (hp'q' : p' ≠ q')
    (hp : p ∈ affineSpan ℝ ({p', q'} : Set ℝ²)) (hq : q ∈ affineSpan ℝ ({p', q'} : Set ℝ²)) :
    affineSpan ℝ ({p, q} : Set ℝ²) = affineSpan ℝ ({p', q'} : Set ℝ²) := by
  have hcol : Collinear ℝ ({p, q, p', q'} : Set ℝ²) :=
    collinear_insert_insert_of_mem_affineSpan_pair hp hq
  rw [Collinear.affineSpan_eq_of_ne hcol (by simp) (by simp) hpq,
    Collinear.affineSpan_eq_of_ne hcol (by simp) (by simp) hp'q']

/-- **Two counted lines sharing two distinct points coincide.** -/
theorem eq_of_mem_of_mem {k : ℕ} {S : Set ℝ²} {L L' : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k S) (hL' : L' ∈ linesWithPointsFor k S) {p q : ℝ²}
    (hpq : p ≠ q) (hpL : p ∈ L) (hqL : q ∈ L) (hpL' : p ∈ L') (hqL' : q ∈ L') : L = L' := by
  obtain ⟨p₁, -, q₁, -, hp₁q₁, rfl⟩ := exists_affineSpan_pair_of_mem hL
  obtain ⟨p₂, -, q₂, -, hp₂q₂, rfl⟩ := exists_affineSpan_pair_of_mem hL'
  have e₁ : affineSpan ℝ ({p, q} : Set ℝ²) = affineSpan ℝ ({p₁, q₁} : Set ℝ²) :=
    affineSpan_pair_eq_of_mem hpq hp₁q₁ hpL hqL
  have e₂ : affineSpan ℝ ({p, q} : Set ℝ²) = affineSpan ℝ ({p₂, q₂} : Set ℝ²) :=
    affineSpan_pair_eq_of_mem hpq hp₂q₂ hpL' hqL'
  rw [← e₁, e₂]

/-- A counted four-point line carries exactly four points of `S`. -/
theorem l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

/- ## The level functional `x ↦ x 1 - c * x 0` -/

/-- On the affine line through `p` and `q`, the level functional is affine in the parameter. -/
theorem level_lineMap (c r : ℝ) (p q : ℝ²) :
    (r • (q - p) + p : ℝ²) 1 - c * ((r • (q - p) + p : ℝ²) 0)
      = r * (q 1 - c * q 0) + (1 - r) * (p 1 - c * p 0) := by
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The level functional is constant on the line spanned by two points of equal level. -/
theorem level_of_mem_line {c : ℝ} {p q z : ℝ²} (_hpq : p ≠ q)
    (heq : p 1 - c * p 0 = q 1 - c * q 0) (hz : z ∈ line[ℝ, p, q]) :
    z 1 - c * z 0 = p 1 - c * p 0 := by
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  rw [← hr, AffineMap.lineMap_apply_module', level_lineMap, heq]
  ring

/-- The kernel of the level functional is one dimensional: two non-zero vectors of it are
proportional. -/
theorem smul_of_level_zero {c : ℝ} {u v : ℝ²} (hu : u 1 - c * u 0 = 0)
    (hv : v 1 - c * v 0 = 0) (hne : u ≠ 0) : ∃ t : ℝ, t • u = v := by
  have hu0 : u 0 ≠ 0 := by
    intro h0
    apply hne
    have hu1 : u 1 = 0 := by
      have h := hu
      rw [h0, mul_zero, sub_zero] at h
      exact h
    ext i
    fin_cases i
    · simpa using h0
    · simpa using hu1
  have hu1 : u 1 = c * u 0 := by linarith
  have hv1 : v 1 = c * v 0 := by linarith
  refine ⟨v 0 / u 0, ?_⟩
  ext i
  fin_cases i
  · show (v 0 / u 0) * u 0 = v 0
    exact div_mul_cancel₀ (v 0) hu0
  · show (v 0 / u 0) * u 1 = v 1
    rw [hu1, hv1]
    calc (v 0 / u 0) * (c * u 0) = c * (v 0 / u 0 * u 0) := by ring
      _ = c * v 0 := by rw [div_mul_cancel₀ (v 0) hu0]

/-- **The whole level of `z` lies on the line through `p` and `q`.**  If `z` is on the line spanned
by `p ≠ q` with `f p = f q` for the level functional `f x = x 1 - c * x 0`, then every point `x`
with `f x = f z` also lies on that line. -/
theorem mem_line_of_level {c : ℝ} {p q z x : ℝ²} (hpq : p ≠ q)
    (heq : p 1 - c * p 0 = q 1 - c * q 0) (hz : z ∈ line[ℝ, p, q])
    (hx : x 1 - c * x 0 = z 1 - c * z 0) : x ∈ line[ℝ, p, q] := by
  have hzp : z 1 - c * z 0 = p 1 - c * p 0 := level_of_mem_line hpq heq hz
  have hxp : x 1 - c * x 0 = p 1 - c * p 0 := by rw [hx, hzp]
  have hqpl : (q - p : ℝ²) 1 - c * ((q - p : ℝ²) 0) = 0 := by
    have h1 : (q - p : ℝ²) 1 = q 1 - p 1 := by simp
    have h0 : (q - p : ℝ²) 0 = q 0 - p 0 := by simp
    rw [h1, h0]
    linarith
  have hxpl : (x - p : ℝ²) 1 - c * ((x - p : ℝ²) 0) = 0 := by
    have h1 : (x - p : ℝ²) 1 = x 1 - p 1 := by simp
    have h0 : (x - p : ℝ²) 0 = x 0 - p 0 := by simp
    rw [h1, h0]
    linarith
  have hqpne : (q - p : ℝ²) ≠ 0 := fun h => hpq (sub_eq_zero.mp h).symm
  obtain ⟨t, ht⟩ := smul_of_level_zero hqpl hxpl hqpne
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, ?_⟩
  rw [AffineMap.lineMap_apply_module', ht]
  abel

/- ## The parallel-pencil bound -/

/-- **Parallel pencil bound.**  For a finite point set `S` and a finite family `A` of lines each
carrying exactly four points of `S`, at most `|S| / 4` members of `A` carry a pair of points of `S`
of equal `f`-level, where `f x = x 1 - c * x 0`. -/
theorem slope_bound (c : ℝ) (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      p 1 - c * p 0 = q 1 - c * q 0)).card ≤ S.card := by
  classical
  set F : Finset (AffineSubspace ℝ ℝ²) := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S,
    p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - c * p 0 = q 1 - c * q 0) with hF
  -- (a) each line of the filter carries exactly four points of `S`
  have hfour : ∀ L ∈ F, (S.filter (fun p => p ∈ (L : Set ℝ²))).card = 4 := by
    intro L hL
    exact l4_four (hA L (Finset.mem_filter.mp hL).1)
  -- (b) two distinct lines of the filter have no point of `S` in common
  have hdisj : (F : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => S.filter (fun p => p ∈ (L : Set ℝ²))) := by
    intro L hL L' hL' hne
    refine Finset.disjoint_left.mpr ?_
    rintro z hzL hzL'
    obtain ⟨hzS, hzmem⟩ := Finset.mem_filter.mp hzL
    obtain ⟨-, hzmem'⟩ := Finset.mem_filter.mp hzL'
    obtain ⟨hLA, p, hpS, q, hqS, hpL, hqL, hpq, heq⟩ := Finset.mem_filter.mp hL
    obtain ⟨hL'A, p', hp'S, q', hq'S, hp'L', hq'L', hp'q', heq'⟩ := Finset.mem_filter.mp hL'
    -- the witnessing pairs span the lines
    have hLline : L = line[ℝ, p, q] := by
      obtain ⟨p₀, -, q₀, -, hp₀q₀, hspan⟩ := exists_affineSpan_pair_of_mem (hA L hLA)
      rw [← hspan]
      exact (affineSpan_pair_eq_of_mem hpq hp₀q₀ (hspan.symm ▸ hpL) (hspan.symm ▸ hqL)).symm
    have hL'line : L' = line[ℝ, p', q'] := by
      obtain ⟨p₀, -, q₀, -, hp₀q₀, hspan⟩ := exists_affineSpan_pair_of_mem (hA L' hL'A)
      rw [← hspan]
      exact (affineSpan_pair_eq_of_mem hp'q' hp₀q₀ (hspan.symm ▸ hp'L') (hspan.symm ▸ hq'L')).symm
    -- all four witnesses have the level of `z`
    have hzlev : z 1 - c * z 0 = p 1 - c * p 0 :=
      level_of_mem_line hpq heq (hLline ▸ hzmem)
    have hp'lev : p' 1 - c * p' 0 = z 1 - c * z 0 :=
      (level_of_mem_line hp'q' heq' (hL'line ▸ hzmem')).symm
    have hq'lev : q' 1 - c * q' 0 = z 1 - c * z 0 := by
      rw [← heq']
      exact hp'lev
    -- hence both witnesses of `L'` lie on `L`
    have hp'inL : p' ∈ L := by
      rw [hLline]
      exact mem_line_of_level hpq heq (hLline ▸ hzmem) hp'lev
    have hq'inL : q' ∈ L := by
      rw [hLline]
      exact mem_line_of_level hpq heq (hLline ▸ hzmem) hq'lev
    exact hne (eq_of_mem_of_mem (hA L hLA) (hA L' hL'A) hp'q' hp'inL hq'inL hp'L' hq'L')
  -- (c) the disjoint union of the four-element subsets sits in `S`
  have hkey : F.card * 4 ≤ S.card := by
    have hsum : (F.biUnion (fun L => S.filter (fun p => p ∈ (L : Set ℝ²)))).card
        = ∑ L ∈ F, (S.filter (fun p => p ∈ (L : Set ℝ²))).card := Finset.card_biUnion hdisj
    have hsub : F.biUnion (fun L => S.filter (fun p => p ∈ (L : Set ℝ²))) ⊆ S := by
      intro x hx
      obtain ⟨L, hL, hxL⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hxL).1
    have hle : (F.biUnion (fun L => S.filter (fun p => p ∈ (L : Set ℝ²)))).card ≤ S.card :=
      Finset.card_le_card hsub
    rw [hsum, Finset.sum_const_nat hfour] at hle
    exact hle
  simpa [Nat.mul_comm] using hkey

end OMAProofSlope3

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R3.H1 := by
  intro S A hA
  exact ⟨by simpa using OMAProofSlope3.slope_bound 3 S A hA,
    by simpa using OMAProofSlope3.slope_bound (-3) S A hA⟩
