import OMAStatements.S_mo_414524
import Mathlib

open Filter Topology

namespace OMA.S_mo_414524

private lemma finite_ball_int (R : ℝ) :
    {m : Fin 2 → ℤ | m ≠ 0 ∧ Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤ R}.Finite := by
  let B : ℤ := max 0 ⌈R⌉
  have hsub : {m : Fin 2 → ℤ | m ≠ 0 ∧ Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤ R} ⊆
      {f : Fin 2 → ℤ | ∀ i : Fin 2, f i ∈ Set.Icc (-B) B} := by
    intro m hm i
    have hsqrt : Real.sqrt (∑ j : Fin 2, (m j : ℝ) ^ 2) ≤ R := hm.2
    have hR0 : 0 ≤ R := le_trans (Real.sqrt_nonneg _) hsqrt
    have hsq : (m i : ℝ) ^ 2 ≤ ∑ j : Fin 2, (m j : ℝ) ^ 2 := by
      fin_cases i <;> simp [Fin.sum_univ_two] <;> positivity
    have hle : |(m i : ℝ)| ≤ R := by
      have h1 : |(m i : ℝ)| = Real.sqrt ((m i : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      rw [h1]
      exact le_trans (Real.sqrt_le_sqrt hsq) hsqrt
    have hB : R ≤ (B : ℝ) := by
      have h1 : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
      have h2 : (⌈R⌉ : ℤ) ≤ B := le_max_right 0 ⌈R⌉
      exact le_trans h1 (by exact_mod_cast h2)
    have habs : |(m i : ℝ)| ≤ (B : ℝ) := le_trans hle hB
    rw [abs_le] at habs
    exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  exact (Set.Finite.pi' (fun _ : Fin 2 => Set.finite_Icc (-B) B)).subset hsub

private lemma harmonic_le_S_re (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ≤ (S 2 0 1 (N : ℝ)).re := by
  have hfin := finite_ball_int (N : ℝ)
  unfold S
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hterm : ∀ m : Fin 2 → ℤ,
      (Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (m i : ℝ) * (0 : Fin 2 → ℝ) i : ℝ) : ℂ)) /
        ((Real.sqrt (∑ i, (m i : ℝ) ^ 2) ^ (1 : ℝ) : ℝ) : ℂ)).re =
      1 / Real.sqrt (∑ i, (m i : ℝ) ^ 2) := by
    intro m
    simp [Real.rpow_one]
  rw [Complex.re_sum]
  simp_rw [hterm]
  let ι : ℕ → (Fin 2 → ℤ) := fun k => ![(k + 1 : ℤ), 0]
  have hinj : Function.Injective ι := by
    intro a b hab
    have h0 := congr_fun hab 0
    simp [ι] at h0
    omega
  have hsub : (Finset.range N).image ι ⊆ hfin.toFinset := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, ?_⟩
    · intro h0
      have := congr_fun h0 0
      simp [ι] at this
      omega
    · have hkN : k < N := Finset.mem_range.mp hk
      have hsum : ∑ i : Fin 2, ((ι k i : ℝ) ^ 2) = ((k : ℝ) + 1) ^ 2 := by
        simp [ι, Fin.sum_univ_two]
      rw [hsum, Real.sqrt_sq (by positivity)]
      exact_mod_cast Nat.succ_le_of_lt hkN
  have hle : ∑ m ∈ (Finset.range N).image ι, 1 / Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤
      ∑ m ∈ hfin.toFinset, 1 / Real.sqrt (∑ i, (m i : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  refine le_trans ?_ hle
  rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
  have hsum : ∑ i : Fin 2, ((ι k i : ℝ) ^ 2) = ((k : ℝ) + 1) ^ 2 := by
    simp [ι, Fin.sum_univ_two]
  rw [hsum, Real.sqrt_sq (by positivity)]

end OMA.S_mo_414524

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414524.main) := by
  intro hmain
  obtain ⟨L, hL⟩ := (hmain 2 (by norm_num) 0 1 (by norm_num)).1 (by norm_num)
  have hre : Tendsto (fun N : ℕ => (OMA.S_mo_414524.S 2 0 1 (N : ℝ)).re) atTop (𝓝 L.re) :=
    (Complex.continuous_re.tendsto L).comp (hL.comp tendsto_natCast_atTop_atTop)
  have hdiv : Tendsto (fun N : ℕ => (OMA.S_mo_414524.S 2 0 1 (N : ℝ)).re) atTop atTop :=
    tendsto_atTop_mono OMA.S_mo_414524.harmonic_le_S_re
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  have h1 : ∀ᶠ N : ℕ in atTop, (OMA.S_mo_414524.S 2 0 1 (N : ℝ)).re < L.re + 1 :=
    hre.eventually (Iio_mem_nhds (by linarith))
  have h2 : ∀ᶠ N : ℕ in atTop, L.re + 1 ≤ (OMA.S_mo_414524.S 2 0 1 (N : ℝ)).re :=
    hdiv.eventually (Filter.eventually_ge_atTop (L.re + 1))
  rcases (h1.and h2).exists with ⟨N, hlt, hge⟩
  linarith
