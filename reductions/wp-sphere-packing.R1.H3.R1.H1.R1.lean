import OMAReductions.R_wp_sphere_packing_R1_H3_R1

-- Credit: @para1lel
namespace OMA.R_wp_sphere_packing_R1_H3_R1_H1_R1
open OMA.S_wp_sphere_packing MeasureTheory

/-- Floor the six coordinates after dilation by M+3. The extra three units
absorb the Euclidean norm of the rounding errors. -/
def H1 : Prop := ∀ (M K : ℕ), 0 < M → ∀ F : Finset (EuclideanSpace ℝ (Fin 6)),
    IsSpherePacking 6 (↑F : Set _) →
    (∀ x ∈ F, ∀ i : Fin 6, x i ∈ Set.Icc 0 ((K : ℝ) / (M + 3))) →
    ∃ C : Finset (Fin 6 → Fin (K + 1)), C.card = F.card ∧
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
        4 * (M : ℤ)^2 ≤ ∑ i, (((u i).val : ℤ) - (v i).val)^2

/-- Exact integer normalization of the density bound at relative accuracy 1/t. -/
def H2 : Prop := ∀ (A t M K : ℕ), 0 < t →
    (192 * (A*t*(M+3)^6)^2 ≤ ((t+1)*K^6)^2 ↔
    (A : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1)).toReal ≤
      (Real.pi^3 / (48*Real.sqrt 3))*(1+1/(t:ℝ))*((K:ℝ)/((M:ℝ)+3))^6)

/-- A finite grid certificate for each positive integer accuracy. Each fixed
(t,M,K) has only finitely many candidate separated subsets. -/
def H3 : Prop := ∀ t : ℕ, 0 < t → ∃ M K : ℕ, 0 < M ∧ 0 < K ∧
    ∀ C : Finset (Fin 6 → Fin (K+1)),
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
        4*(M:ℤ)^2 ≤ ∑ i, (((u i).val : ℤ) - (v i).val)^2) →
      192*(C.card*t*(M+3)^6)^2 ≤ ((t+1)*K^6)^2

theorem main : H1 → H2 → H3 → OMA.R_wp_sphere_packing_R1_H3_R1.H1 := by
  intro hr hn hg ε hε
  let D := Real.pi^3/(48*Real.sqrt 3)
  obtain ⟨t,ht⟩ := exists_nat_gt (max (D/ε) 0)
  have ht' : (0:ℝ)<t := (le_max_right _ _).trans_lt ht
  have htN : 0<t := by exact_mod_cast ht'
  have hlt := (div_lt_iff₀ hε).mp ((le_max_left _ _).trans_lt ht)
  have hacc : D*(1+1/(t:ℝ)) ≤ D+ε := by field_simp; linarith only [hlt]
  obtain ⟨M,K,hM,hK,hgrid⟩ := hg t htN
  refine ⟨(K:ℝ)/((M:ℝ)+3),by positivity,?_⟩
  intro F hP hF
  obtain ⟨C,hc,hsep⟩ := hr M K hM F hP hF
  have hb := (hn C.card t M K htN).mp (hgrid C hsep)
  rw [hc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hacc (by positivity))

end OMA.R_wp_sphere_packing_R1_H3_R1_H1_R1
