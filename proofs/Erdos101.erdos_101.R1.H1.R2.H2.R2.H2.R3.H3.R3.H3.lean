import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Reusable extra geometry, combinatorics, and algebra lemmas for Wave-6B Erdos101 reductions
-/

namespace Scratch101W6B

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial BigOperators

private lemma line_eq_of_mem_of_ne {p q r : ℝ²} (_hpq : p ≠ q) (hpr : p ≠ r)
    (hr : r ∈ line[ℝ, p, q]) : line[ℝ, p, q] = line[ℝ, p, r] :=
  (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p q) hr hpr).symm

private lemma exists_lineMap_of_mem_line {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    ∃ t : ℝ, r = (1 - t) • p + t • q := by
  have hmem : r -ᵥ p ∈ (line[ℝ, p, q]).direction :=
    AffineSubspace.vsub_mem_direction hr (left_mem_affineSpan_pair ℝ p q)
  rw [direction_affineSpan, vectorSpan_pair] at hmem
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨-s, ?_⟩
  rw [vsub_eq_sub, vsub_eq_sub] at hs
  have h1 : r = p + s • (p - q) := by rw [hs]; abel
  rw [h1]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

-- ============================================================================
-- Group A & B (B1, B2, B3): Irreducible polynomial & four-point line lemmas
-- ============================================================================
theorem b_pderiv0_deg :
    ∀ F : MvPolynomial (Fin 2) ℝ, (pderiv 0 F).totalDegree ≤ F.totalDegree := by
  intro F
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hne : MvPolynomial.coeff (s + Finsupp.single 0 1) F ≠ 0 := by
    intro h0; rw [h0] at hs; simp at hs
  have hmem : s + Finsupp.single 0 1 ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (s + Finsupp.single 0 1).sum (fun _ e => e) ≤ F.totalDegree :=
    Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.sum fun _ e => e) hmem
  have hsum : (s + Finsupp.single 0 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

-- ============================================================================
-- Group C (B4, B5): EqvGen monotonicity for (b e / a e)
-- ============================================================================
-- ============================================================================
-- Group D (B6, B7): General tripartite (no x-distinctness assumption)
-- ============================================================================
theorem b_trip_distinct :
    ∀ S S1 S2 S3 : Finset ℝ²,
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
      ∀ T' : Finset (S × S × S),
        (∀ e ∈ T', (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3) →
        ∀ e ∈ T', (e.1 : ℝ²) ≠ e.2.1 ∧ (e.1 : ℝ²) ≠ e.2.2 ∧ (e.2.1 : ℝ²) ≠ e.2.2 := by
  intro S S1 S2 S3 ⟨d12, d13, d23⟩ T' hT e he
  obtain ⟨h1, h2, h3⟩ := hT e he
  exact ⟨fun h => Finset.disjoint_left.mp d12 h1 (h ▸ h2),
    fun h => Finset.disjoint_left.mp d13 h1 (h ▸ h3),
    fun h => Finset.disjoint_left.mp d23 h2 (h ▸ h3)⟩

-- ============================================================================
-- Group E (B8, B9): Anchor-block set-difference & nonemptiness lemmas
-- ============================================================================
-- ============================================================================
-- Group F (B10: #48548): Tripartite ℝ² × ℝ² × ℝ² without x-distinctness
-- ============================================================================
theorem b_w10_distinct_and_line :
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ∀ T : Finset (ℝ² × ℝ² × ℝ²),
        (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
        ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, e.1, e.2.1] = line[ℝ, e.1, e.2.2] := by
  intro W1 W2 W3 d12 d13 d23 T hT e he
  obtain ⟨h1, h2, h3, hmem⟩ := hT e he
  have h12 : e.1 ≠ e.2.1 := fun h => Finset.disjoint_left.mp d12 h1 (h ▸ h2)
  have h13 : e.1 ≠ e.2.2 := fun h => Finset.disjoint_left.mp d13 h1 (h ▸ h3)
  have h23 : e.2.1 ≠ e.2.2 := fun h => Finset.disjoint_left.mp d23 h2 (h ▸ h3)
  exact ⟨h12, h13, h23, line_eq_of_mem_of_ne h12 h13 hmem⟩

end Scratch101W6B

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R3.H3 := Scratch101W6B.b_pderiv0_deg
