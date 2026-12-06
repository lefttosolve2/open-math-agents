import OMAStatements.S_arxiv_2307_16794

open OMA.S_arxiv_2307_16794

private lemma coeff_prod_012 {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries ℂ) (hf0 : ∀ i ∈ s, PowerSeries.coeff 0 (f i) = 1) :
    PowerSeries.coeff 0 (∏ i ∈ s, f i) = 1 ∧
    PowerSeries.coeff 1 (∏ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.coeff 1 (f i) ∧
    (2 : ℂ) * PowerSeries.coeff 2 (∏ i ∈ s, f i) =
      2 * (∑ i ∈ s, PowerSeries.coeff 2 (f i)) +
        (∑ i ∈ s, PowerSeries.coeff 1 (f i)) ^ 2 -
        ∑ i ∈ s, (PowerSeries.coeff 1 (f i)) ^ 2 := by
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert a s has ih =>
    have ha0 : PowerSeries.coeff 0 (f a) = 1 := hf0 a (Finset.mem_insert_self _ _)
    obtain ⟨ih0, ih1, ih2⟩ := ih fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert has, Finset.sum_insert has, Finset.sum_insert has,
      Finset.sum_insert has]
    have h0 : PowerSeries.coeff 0 (f a * ∏ i ∈ s, f i) = 1 := by
      simp [PowerSeries.coeff_mul, ha0, ih0]
    have h1 : PowerSeries.coeff 1 (f a * ∏ i ∈ s, f i) =
        PowerSeries.coeff 1 (f a) + ∑ i ∈ s, PowerSeries.coeff 1 (f i) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
      simp [ha0, ih0, ih1, add_comm]
    have h2 : (2 : ℂ) * PowerSeries.coeff 2 (f a * ∏ i ∈ s, f i) =
        2 * (PowerSeries.coeff 2 (f a) + ∑ i ∈ s, PowerSeries.coeff 2 (f i)) +
          (PowerSeries.coeff 1 (f a) + ∑ i ∈ s, PowerSeries.coeff 1 (f i)) ^ 2 -
          (PowerSeries.coeff 1 (f a) ^ 2 + ∑ i ∈ s, PowerSeries.coeff 1 (f i) ^ 2) := by
      have hm2 : PowerSeries.coeff 2 (f a * ∏ i ∈ s, f i) =
          PowerSeries.coeff 2 (f a) * PowerSeries.coeff 0 (∏ i ∈ s, f i) +
            PowerSeries.coeff 1 (f a) * PowerSeries.coeff 1 (∏ i ∈ s, f i) +
            PowerSeries.coeff 0 (f a) * PowerSeries.coeff 2 (∏ i ∈ s, f i) := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
          Finset.Nat.sum_antidiagonal_succ]
        simp
        ring
      rw [hm2, ha0, ih0, ih1]
      linear_combination ih2
    exact ⟨h0, h1, h2⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_16794.main := by
  intro N _ t ht x
  have h0 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      PowerSeries.coeff 0 (virtualLetter t (x i)) = 1 := fun i _ => by
    simp [virtualLetter]
  have h1 : ∀ i : Fin N,
      PowerSeries.coeff 1 (virtualLetter t (x i)) = (1 - t⁻¹) * x i := fun i => by
    simp [virtualLetter]
  have h2 : ∀ i : Fin N,
      PowerSeries.coeff 2 (virtualLetter t (x i)) =
        (1 - t⁻¹) * x i * (-(t⁻¹ * x i)) := fun i => by
    simp [virtualLetter]
  obtain ⟨_, hc1, hc2⟩ := coeff_prod_012 Finset.univ (fun i => virtualLetter t (x i)) h0
  simp_rw [h1, h2] at hc1 hc2
  refine ⟨?_, ?_⟩
  · rw [hc1, ← Finset.mul_sum]
    field_simp
    ring
  · have hs1 : (∑ i : Fin N, (1 - t⁻¹) * x i) = (1 - t⁻¹) * ∑ i : Fin N, x i :=
      (Finset.mul_sum _ _ _).symm
    have hs2 : (∑ i : Fin N, ((1 - t⁻¹) * x i) ^ 2) =
        (1 - t⁻¹) ^ 2 * ∑ i : Fin N, x i ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum]
    have hs3 : (∑ i : Fin N, (1 - t⁻¹) * x i * (-(t⁻¹ * x i))) =
        -((1 - t⁻¹) * t⁻¹) * ∑ i : Fin N, x i ^ 2 := by
      have hterm : ∀ i : Fin N,
          (1 - t⁻¹) * x i * (-(t⁻¹ * x i)) = -((1 - t⁻¹) * t⁻¹) * x i ^ 2 := fun i => by
        ring
      simp_rw [hterm, ← Finset.mul_sum]
    rw [hs1, hs2, hs3] at hc2
    have hmul : (2 : ℂ) * ((-t) ^ 2 * PowerSeries.coeff 2 (∏ i : Fin N, virtualLetter t (x i))) =
        (-t) ^ 2 * (2 * PowerSeries.coeff 2 (∏ i : Fin N, virtualLetter t (x i))) := by
      ring
    have hgoal : (2 : ℂ) * ((-t) ^ 2 * PowerSeries.coeff 2 (∏ i : Fin N, virtualLetter t (x i))) =
        2 * ((1 - t ^ 2) * (∑ i : Fin N, x i ^ 2) / 2 +
          (1 - t) ^ 2 * (∑ i : Fin N, x i) ^ 2 / 2) := by
      rw [hmul, hc2]
      field_simp
      ring
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hgoal
