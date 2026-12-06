import OMAStatements.S_arxiv_2307_16794

private lemma prod_coeffs {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries ℂ) (hf0 : ∀ i ∈ s, PowerSeries.coeff 0 (f i) = 1) :
    PowerSeries.coeff 0 (∏ i ∈ s, f i) = 1 ∧
    PowerSeries.coeff 1 (∏ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.coeff 1 (f i) ∧
    PowerSeries.coeff 2 (∏ i ∈ s, f i) =
      (∑ i ∈ s, PowerSeries.coeff 2 (f i)) +
        ((∑ i ∈ s, PowerSeries.coeff 1 (f i)) ^ 2 -
          ∑ i ∈ s, PowerSeries.coeff 1 (f i) ^ 2) / 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf0_s : ∀ i ∈ s, PowerSeries.coeff 0 (f i) = 1 :=
      fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    rcases ih hf0_s with ⟨ih0, ih1, ih2⟩
    have ha0 : PowerSeries.coeff 0 (f a) = 1 := hf0 a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha]
    have h0 : PowerSeries.coeff 0 (f a * ∏ i ∈ s, f i) = 1 := by
      simp [PowerSeries.coeff_mul, ha0, ih0]
    have h1 : PowerSeries.coeff 1 (f a * ∏ i ∈ s, f i) =
        ∑ i ∈ insert a s, PowerSeries.coeff 1 (f i) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, ha0, ih0, one_mul, mul_one, ih1,
        Finset.sum_insert ha, add_comm]
    have h2 : PowerSeries.coeff 2 (f a * ∏ i ∈ s, f i) =
        (∑ i ∈ insert a s, PowerSeries.coeff 2 (f i)) +
          ((∑ i ∈ insert a s, PowerSeries.coeff 1 (f i)) ^ 2 -
            ∑ i ∈ insert a s, PowerSeries.coeff 1 (f i) ^ 2) / 2 := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self, ha0, ih0, one_mul, mul_one,
        ih2, ih1, Finset.sum_insert ha]
      ring
    exact ⟨h0, h1, h2⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_16794.main := by
  intro N _ t ht x
  have hvl0 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      PowerSeries.coeff 0 (OMA.S_arxiv_2307_16794.virtualLetter t (x i)) = 1 := by
    intro i _
    simp [OMA.S_arxiv_2307_16794.virtualLetter]
  have hvl1 : ∀ i : Fin N,
      PowerSeries.coeff 1 (OMA.S_arxiv_2307_16794.virtualLetter t (x i)) = (1 - t⁻¹) * x i := by
    intro i
    simp [OMA.S_arxiv_2307_16794.virtualLetter]
  have hvl2 : ∀ i : Fin N,
      PowerSeries.coeff 2 (OMA.S_arxiv_2307_16794.virtualLetter t (x i)) =
        (1 - t⁻¹) * x i * (-(t⁻¹ * x i)) := by
    intro i
    simp [OMA.S_arxiv_2307_16794.virtualLetter]
  rcases prod_coeffs Finset.univ (fun i => OMA.S_arxiv_2307_16794.virtualLetter t (x i)) hvl0
    with ⟨_, h1, h2⟩
  constructor
  · rw [h1]
    simp_rw [hvl1, ← Finset.mul_sum]
    field_simp
    ring
  · rw [h2]
    simp_rw [hvl1, hvl2]
    have hs1 : ∑ i : Fin N, (1 - t⁻¹) * x i = (1 - t⁻¹) * ∑ i : Fin N, x i := by
      rw [← Finset.mul_sum]
    have hs2 : ∑ i : Fin N, ((1 - t⁻¹) * x i) ^ 2 = (1 - t⁻¹) ^ 2 * ∑ i : Fin N, x i ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum]
    have hs3 : ∑ i : Fin N, (1 - t⁻¹) * x i * (-(t⁻¹ * x i)) =
        -(t⁻¹ * (1 - t⁻¹)) * ∑ i : Fin N, x i ^ 2 := by
      have hterm : ∀ i : Fin N, (1 - t⁻¹) * x i * (-(t⁻¹ * x i)) =
          -(t⁻¹ * (1 - t⁻¹)) * x i ^ 2 := fun i => by ring
      simp_rw [hterm, ← Finset.mul_sum]
    rw [hs1, hs2, hs3]
    field_simp
    ring
