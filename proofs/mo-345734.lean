import OMAStatements.S_mo_345734

open OMA.S_mo_345734

namespace OMA.P_mo_345734

private lemma mem_multiIndices {d N : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIndices d N ↔ ∑ j : Fin d, α j = N := by
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun j => ?_, hsum⟩
    have hle : α j ≤ ∑ i : Fin d, α i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

private lemma sum_multiIndices_div_factorial :
    ∀ (d N : ℕ) (x : Fin d → ℝ),
      (∑ α ∈ multiIndices d N, ∏ j : Fin d, x j ^ α j / (Nat.factorial (α j) : ℝ)) =
        (∑ j : Fin d, x j) ^ N / (Nat.factorial N : ℝ)
  | 0, 0, x => by
      have huniv : multiIndices 0 0 = {Fin.elim0} := by
        ext α
        simp only [mem_multiIndices, Finset.mem_singleton]
        exact ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
      rw [huniv]
      simp
  | 0, N + 1, x => by
      have hempty : multiIndices 0 (N + 1) = ∅ := by
        ext α
        simp [mem_multiIndices]
      rw [hempty]
      simp [zero_pow (Nat.succ_ne_zero N)]
  | d + 1, N, x => by
      let S : ℝ := ∑ j : Fin d, x j.succ
      have ih : ∀ k : ℕ,
          (∑ β ∈ multiIndices d k, ∏ j : Fin d, x j.succ ^ β j / (Nat.factorial (β j) : ℝ)) =
            S ^ k / (Nat.factorial k : ℝ) := fun k =>
        sum_multiIndices_div_factorial d k (fun j => x j.succ)
      have hbij :
          (∑ α ∈ multiIndices (d + 1) N,
              ∏ j : Fin (d + 1), x j ^ α j / (Nat.factorial (α j) : ℝ)) =
          ∑ k ∈ Finset.range (N + 1),
            (x 0 ^ k / (Nat.factorial k : ℝ)) *
              (∑ β ∈ multiIndices d (N - k),
                ∏ j : Fin d, x j.succ ^ β j / (Nat.factorial (β j) : ℝ)) := by
        rw [Finset.sum_congr rfl (fun k _ => Finset.mul_sum _ _ _)]
        rw [Finset.sum_sigma' (Finset.range (N + 1)) (fun k => multiIndices d (N - k))
          (fun k β => x 0 ^ k / (Nat.factorial k : ℝ) *
            ∏ j : Fin d, x j.succ ^ β j / (Nat.factorial (β j) : ℝ))]
        refine Finset.sum_bij (fun α _ => ⟨α 0, fun j => α j.succ⟩) ?_ ?_ ?_ ?_
        · intro α hα
          rw [mem_multiIndices, Fin.sum_univ_succ] at hα
          simp only [Finset.mem_sigma, Finset.mem_range, mem_multiIndices]
          exact ⟨by omega, by omega⟩
        · intro α₁ _ α₂ _ h
          have h0 : α₁ 0 = α₂ 0 := congrArg Sigma.fst h
          have hs : (fun j : Fin d => α₁ j.succ) = (fun j : Fin d => α₂ j.succ) :=
            eq_of_heq (Sigma.mk.inj h).2
          ext j
          refine Fin.cases h0 (fun i => congrFun hs i) j
        · intro ⟨k, β⟩ hmem
          simp only [Finset.mem_sigma, Finset.mem_range, mem_multiIndices] at hmem
          refine ⟨Fin.cons k β, ?_, ?_⟩
          · rw [mem_multiIndices, Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            omega
          · ext <;> simp
        · intro α _
          rw [Fin.prod_univ_succ]
      rw [hbij]
      simp_rw [ih]
      have hfac_pos : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      rw [eq_div_iff hfac_pos, Fin.sum_univ_succ, add_pow]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hchoose : (Nat.choose N k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (N - k) : ℝ) =
          (Nat.factorial N : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
      have hk_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnk_ne : (Nat.factorial (N - k) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - k))
      field_simp [hk_ne, hnk_ne]
      dsimp only [S]
      calc
        x 0 ^ k * (∑ j : Fin d, x j.succ) ^ (N - k) * (Nat.factorial N : ℝ)
          = x 0 ^ k * (∑ j : Fin d, x j.succ) ^ (N - k) *
              ((Nat.choose N k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (N - k) : ℝ)) := by
            rw [hchoose]
        _ = x 0 ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (N - k) : ℝ) *
              (∑ j : Fin d, x j.succ) ^ (N - k) * (Nat.choose N k : ℝ) := by ring

private lemma norm_mode_term {d : ℕ} (ξ : Fin d → ℤ) (c : ℂ) (α : Fin d → ℕ) (t : Fin d → ℝ) :
    ‖c * (∏ j : Fin d, ((Complex.I * (ξ j : ℂ)) ^ (α j) / (Nat.factorial (α j) : ℂ))) *
        Complex.exp (((∑ j : Fin d, (ξ j : ℝ) * t j : ℝ) : ℂ) * Complex.I)‖ =
      ‖c‖ * ∏ j : Fin d, |(ξ j : ℝ)| ^ (α j) / (Nat.factorial (α j) : ℝ) := by
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
    Complex.norm_natCast]

private lemma part1 (d N : ℕ) (ξ : Fin d → ℤ) (c : ℂ) (t : Fin d → ℝ) :
    derivSum (Finsupp.single ξ c) N t =
      ‖c‖ * (∑ j : Fin d, |(ξ j : ℝ)|) ^ N / (Nat.factorial N : ℝ) := by
  by_cases hc : c = 0
  · subst hc
    simp [derivSum, fourierDeriv]
  · unfold derivSum
    have hterm : ∀ α : Fin d → ℕ,
        ‖fourierDeriv (Finsupp.single ξ c) α t‖ =
          ‖c‖ * ∏ j : Fin d, |(ξ j : ℝ)| ^ (α j) / (Nat.factorial (α j) : ℝ) := by
      intro α
      unfold fourierDeriv
      have hsupp : (Finsupp.single ξ c).support = {ξ} := by
        ext η; simp [Finsupp.mem_support_iff, Finsupp.single_apply, hc]
      rw [hsupp, Finset.sum_singleton, Finsupp.single_eq_same]
      exact norm_mode_term ξ c α t
    simp_rw [hterm]
    rw [← Finset.mul_sum, sum_multiIndices_div_factorial, mul_div_assoc]

private lemma part2 (d N : ℕ) (a : (Fin d → ℤ) →₀ ℂ) (t : Fin d → ℝ) :
    derivSum a N t ≤
      ∑ ξ ∈ a.support, ‖a ξ‖ * (∑ j : Fin d, |(ξ j : ℝ)|) ^ N / (Nat.factorial N : ℝ) := by
  unfold derivSum
  calc
    ∑ α ∈ multiIndices d N, ‖fourierDeriv a α t‖
      ≤ ∑ α ∈ multiIndices d N,
          ∑ ξ ∈ a.support,
            ‖a ξ * (∏ j : Fin d, ((Complex.I * (ξ j : ℂ)) ^ (α j) / (Nat.factorial (α j) : ℂ))) *
              Complex.exp (((∑ j : Fin d, (ξ j : ℝ) * t j : ℝ) : ℂ) * Complex.I)‖ := by
        apply Finset.sum_le_sum
        intro α _
        exact norm_sum_le _ _
    _ = ∑ ξ ∈ a.support, ∑ α ∈ multiIndices d N,
          ‖a ξ‖ * ∏ j : Fin d, |(ξ j : ℝ)| ^ (α j) / (Nat.factorial (α j) : ℝ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ξ _
        apply Finset.sum_congr rfl; intro α _
        exact norm_mode_term ξ (a ξ) α t
    _ = ∑ ξ ∈ a.support, ‖a ξ‖ * (∑ j : Fin d, |(ξ j : ℝ)|) ^ N / (Nat.factorial N : ℝ) := by
        apply Finset.sum_congr rfl; intro ξ _
        rw [← Finset.mul_sum, sum_multiIndices_div_factorial, mul_div_assoc]

private lemma fourierDeriv_smul {d : ℕ} (c : ℂ) (a : (Fin d → ℤ) →₀ ℂ)
    (α : Fin d → ℕ) (t : Fin d → ℝ) :
    fourierDeriv (c • a) α t = c * fourierDeriv a α t := by
  unfold fourierDeriv
  have hsub : (c • a).support ⊆ a.support := Finsupp.support_smul
  rw [Finset.sum_subset hsub]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ξ _
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · intro ξ _ hnot
    have h0 : (c • a) ξ = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [h0]

private lemma fourierDeriv_add {d : ℕ} (a b : (Fin d → ℤ) →₀ ℂ)
    (α : Fin d → ℕ) (t : Fin d → ℝ) :
    fourierDeriv (a + b) α t = fourierDeriv a α t + fourierDeriv b α t := by
  unfold fourierDeriv
  let U := a.support ∪ b.support
  have h1 : (a + b).support ⊆ U := Finsupp.support_add
  have h2 : a.support ⊆ U := Finset.subset_union_left
  have h3 : b.support ⊆ U := Finset.subset_union_right
  rw [Finset.sum_subset h1 (fun ξ _ hnot => by simp [Finsupp.notMem_support_iff.mp hnot])]
  rw [Finset.sum_subset h2 (fun ξ _ hnot => by simp [Finsupp.notMem_support_iff.mp hnot])]
  rw [Finset.sum_subset h3 (fun ξ _ hnot => by simp [Finsupp.notMem_support_iff.mp hnot])]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ξ _
  simp only [Finsupp.coe_add, Pi.add_apply]
  ring

private lemma part3 (d N : ℕ) (a b : (Fin d → ℤ) →₀ ℂ) (c : ℂ) (t : Fin d → ℝ) :
    0 ≤ derivSum a N t ∧
    derivSum (c • a) N t = ‖c‖ * derivSum a N t ∧
    derivSum (a + b) N t ≤ derivSum a N t + derivSum b N t := by
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun α _ => norm_nonneg _
  · unfold derivSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    rw [fourierDeriv_smul, norm_mul]
  · unfold derivSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro α _
    rw [fourierDeriv_add]
    exact norm_add_le _ _

end OMA.P_mo_345734

theorem OMA.solution : type_of% @OMA.S_mo_345734.main :=
  ⟨OMA.P_mo_345734.part1, OMA.P_mo_345734.part2, OMA.P_mo_345734.part3⟩
