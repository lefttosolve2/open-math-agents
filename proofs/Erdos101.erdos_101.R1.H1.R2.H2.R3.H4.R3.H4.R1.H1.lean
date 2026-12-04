import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R1
import Mathlib

/-!
Step `Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R3.H4.R1.H1`: for a family `A` of four-point lines of
`S`, at most `|S| / 4` of them can carry a pair of `S`-points with `p 1 - σ * p 0` equal (σ = 1 and
σ = -1).  Such a line has direction `(1, σ)`; two distinct lines with that direction are parallel,
hence the four-point sets `S ∩ L` are pairwise disjoint pieces of `S`.
-/

open EuclideanGeometry
open scoped Classical

namespace MBimrose101

/-- Any two distinct points of `line[ℝ, p₁, p₂]` span that same line. -/
theorem line_eq_of_mem_pair {p₁ p₂ x y : ℝ²} (hxy : x ≠ y)
    (hx : x ∈ line[ℝ, p₁, p₂]) (hy : y ∈ line[ℝ, p₁, p₂]) :
    line[ℝ, x, y] = line[ℝ, p₁, p₂] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
  rcases hx with ⟨tx, rfl⟩
  rcases hy with ⟨ty, rfl⟩
  have htxy : tx ≠ ty := by
    intro h
    exact hxy (by rw [h])
  have hsub : ty - tx ≠ 0 := sub_ne_zero.mpr (Ne.symm htxy)
  apply le_antisymm
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tx, rfl⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨ty, rfl⟩
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-tx / (ty - tx), ?_⟩
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]
      ring
    · rw [Set.mem_singleton_iff.mp hz, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - tx) / (ty - tx), ?_⟩
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]
      ring

/-- A line spanned by two points with equal `z ↦ z 1 - σ * z 0` is exactly a level set of that
functional, hence has direction `(1, σ)`. -/
theorem mem_line_iff {σ : ℝ} {x y : ℝ²} (hxy : x ≠ y)
    (hsl : x 1 - σ * x 0 = y 1 - σ * y 0) (r : ℝ²) :
    r ∈ line[ℝ, x, y] ↔ r 1 - σ * r 0 = x 1 - σ * x 0 := by
  have hx0 : x 0 ≠ y 0 := by
    intro h
    have h1 : x 1 = y 1 := by
      have hs : σ * x 0 = σ * y 0 := by rw [h]
      linarith
    exact hxy (by ext i; fin_cases i <;> simp [h, h1])
  constructor
  · intro hr
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hr
    obtain ⟨t, rfl⟩ := hr
    rw [AffineMap.lineMap_apply_module]
    have : ((1 - t) • x + t • y) 1 - σ * (((1 - t) • x + t • y) 0)
        = (1 - t) * (x 1 - σ * x 0) + t * (y 1 - σ * y 0) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, hsl]; ring
  · intro hr
    have hden : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx0)
    set t : ℝ := (r 0 - x 0) / (y 0 - x 0) with ht_def
    have ht : t * (y 0 - x 0) = r 0 - x 0 := div_mul_cancel₀ _ hden
    have hyv : y 1 = x 1 - σ * x 0 + σ * y 0 := by linarith
    have hrv : r 1 = x 1 - σ * x 0 + σ * r 0 := by linarith
    have htv : t * (y 1 - x 1) = σ * (r 0 - x 0) := by
      have hyx : y 1 - x 1 = σ * (y 0 - x 0) := by rw [hyv]; ring
      rw [hyx]
      linear_combination σ * ht
    have key0 : (1 - t) * x 0 + t * y 0 = r 0 := by
      have expand : (1 - t) * x 0 + t * y 0 = x 0 + t * (y 0 - x 0) := by ring
      rw [expand]; linarith [ht]
    have key1 : (1 - t) * x 1 + t * y 1 = r 1 := by
      have expand : (1 - t) * x 1 + t * y 1 = x 1 + t * (y 1 - x 1) := by ring
      rw [expand]; linarith [htv, hrv]
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i
    · simpa using key0
    · simpa using key1

end MBimrose101

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R1.H1 := by
  intro S A hA
  have slope_bound : ∀ (σ : ℝ), 4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧
      p ≠ q ∧ p 1 - σ * p 0 = q 1 - σ * q 0)).card ≤ S.card := by
    intro σ
    classical
    set G := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      p 1 - σ * p 0 = q 1 - σ * q 0) with hG
    have hfour : ∀ L ∈ G, (S.filter (fun p => p ∈ L)).card = 4 := by
      intro L hL
      have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
      have h4 : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
        ext p; simp [and_comm]
      rw [← Set.ncard_coe_finset, h4]
      exact (hA L hLA).2
    have hwit : ∀ L ∈ G, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ L = line[ℝ, x, y] ∧
        x 1 - σ * x 0 = y 1 - σ * y 0 := by
      intro L hL
      obtain ⟨hLA, p, hp, q, hq, hpL, hqL, hpq, hsl⟩ := Finset.mem_filter.mp hL
      obtain ⟨⟨a, ha, b, hb, hab, hLab⟩, -⟩ := hA L hLA
      have hpL' : p ∈ line[ℝ, a, b] := hLab ▸ hpL
      have hqL' : q ∈ line[ℝ, a, b] := hLab ▸ hqL
      have hLeq : L = line[ℝ, p, q] := by
        calc L = line[ℝ, a, b] := hLab.symm
          _ = line[ℝ, p, q] := (MBimrose101.line_eq_of_mem_pair hpq hpL' hqL').symm
      exact ⟨p, hp, q, hq, hpq, hLeq, hsl⟩
    have hdisj : ∀ L ∈ G, ∀ L' ∈ G, L ≠ L' →
        Disjoint (S.filter (fun p => p ∈ L)) (S.filter (fun p => p ∈ L')) := by
      intro L hL L' hL' hne
      rw [Finset.disjoint_left]
      intro r hr hr'
      obtain ⟨-, hrL⟩ := Finset.mem_filter.mp hr
      obtain ⟨-, hrL'⟩ := Finset.mem_filter.mp hr'
      obtain ⟨x, -, y, -, hxy, hLeq, hsl⟩ := hwit L hL
      obtain ⟨x', -, y', -, hxy', hLeq', hsl'⟩ := hwit L' hL'
      rw [hLeq] at hrL
      rw [hLeq'] at hrL'
      have hval : r 1 - σ * r 0 = x 1 - σ * x 0 := (MBimrose101.mem_line_iff hxy hsl r).mp hrL
      have hval' : r 1 - σ * r 0 = x' 1 - σ * x' 0 :=
        (MBimrose101.mem_line_iff hxy' hsl' r).mp hrL'
      have hx'mem : x' ∈ line[ℝ, x, y] :=
        (MBimrose101.mem_line_iff hxy hsl x').mpr (by rw [← hval']; exact hval)
      have hy'mem : y' ∈ line[ℝ, x, y] :=
        (MBimrose101.mem_line_iff hxy hsl y').mpr (by rw [← hsl']; rw [← hval']; exact hval)
      exact hne (hLeq.trans (((MBimrose101.line_eq_of_mem_pair hxy' hx'mem hy'mem).symm).trans hLeq'.symm))
    have hcard := Finset.card_biUnion (fun L hL L' hL' hne => hdisj L hL L' hL' hne)
    have hsub : G.biUnion (fun L => S.filter (fun p => p ∈ L)) ⊆ S := by
      intro p hp
      obtain ⟨L, -, hpL⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hpL).1
    have hle : (G.biUnion (fun L => S.filter (fun p => p ∈ L))).card ≤ S.card :=
      Finset.card_le_card hsub
    have hsum : (G.biUnion (fun L => S.filter (fun p => p ∈ L))).card = 4 * G.card := by
      rw [hcard, Finset.sum_congr rfl hfour, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum] at hle
    exact hle
  exact ⟨slope_bound 1, slope_bound (-1)⟩
