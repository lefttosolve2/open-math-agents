import OMAStatements.S_mo_414524

namespace OMA.P_mo_414524

open OMA.S_mo_414524 Filter Topology

theorem disproof : ¬ (∀ n : ℕ, 2 ≤ n → ∀ x : Fin n → ℝ, ∀ α : ℝ, 0 < α →
    ((n : ℝ) / 2 - 1 / 2 < α → ∃ L : ℂ, Tendsto (fun R : ℝ => S n x α R) atTop (𝓝 L)) ∧
    (α < (n : ℝ) / 2 - 1 / 2 → Tendsto (fun R : ℝ => ‖S n x α R‖) atTop atTop)) := by
  intro h
  have hconv := (h 2 le_rfl (fun _ => 0) 1 zero_lt_one).1 (by norm_num)
  obtain ⟨L, hL⟩ := hconv
  have hre : Tendsto (fun N : ℕ => (S 2 (fun _ => 0) 1 (N : ℝ)).re) atTop (𝓝 L.re) :=
    (Complex.continuous_re.tendsto L).comp (hL.comp tendsto_natCast_atTop_atTop)
  have hge : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1 : ℕ) ≤
      (S 2 (fun _ => 0) 1 (N : ℝ)).re := by
    intro N
    let A : Set (Fin 2 → ℤ) := {m | m ≠ 0 ∧ Real.sqrt (∑ i : Fin 2, (m i : ℝ) ^ 2) ≤ (N : ℝ)}
    have hA_fin : A.Finite := by
      have hsub : A ⊆ Set.pi Set.univ (fun _ => Set.Icc (-(N : ℤ)) (N : ℤ)) := by
        intro m hm i _
        have hsq : (m i : ℝ) ^ 2 ≤ ∑ j : Fin 2, (m j : ℝ) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin 2 => (m j : ℝ) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have habs : |(m i : ℝ)| ≤ (N : ℝ) := by
          calc |(m i : ℝ)| = Real.sqrt ((m i : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ Real.sqrt (∑ j : Fin 2, (m j : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
            _ ≤ (N : ℝ) := hm.2
        have hle := abs_le.mp habs
        exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
      exact (Set.Finite.pi fun _ => Set.finite_Icc _ _).subset hsub
    have hS_eq : S 2 (fun _ => 0) 1 (N : ℝ) =
        ∑ m ∈ hA_fin.toFinset,
          (1 : ℂ) / ((Real.sqrt (∑ i : Fin 2, (m i : ℝ) ^ 2) : ℝ) : ℂ) := by
      unfold S
      rw [finsum_mem_eq_finite_toFinset_sum _ hA_fin]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Real.rpow_one]
    rw [hS_eq, Complex.re_sum]
    have hre_term : ∀ m : Fin 2 → ℤ,
        ((1 : ℂ) / ((Real.sqrt (∑ i : Fin 2, (m i : ℝ) ^ 2) : ℝ) : ℂ)).re =
          1 / Real.sqrt (∑ i : Fin 2, (m i : ℝ) ^ 2) := by
      intro m
      rw [one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    simp_rw [hre_term]
    let f : ℕ → Fin 2 → ℤ := fun k => ![((k + 1 : ℕ) : ℤ), 0]
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h0 : f a 0 = f b 0 := congrFun hab 0
      simp only [f, Matrix.cons_val_zero] at h0
      omega
    have hf_mem : ∀ k ∈ Finset.range N, f k ∈ hA_fin.toFinset := by
      intro k hk
      rw [Set.Finite.mem_toFinset]
      refine ⟨?_, ?_⟩
      · intro h0
        have := congrFun h0 0
        simp [f] at this
        omega
      · have hk_lt : k < N := Finset.mem_range.mp hk
        have hsum : ∑ i : Fin 2, (f k i : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) ^ 2 := by
          simp [f, Fin.sum_univ_two]
        rw [hsum, Real.sqrt_sq (by positivity)]
        exact_mod_cast hk_lt
    have hf_val : ∀ k ∈ Finset.range N,
        1 / Real.sqrt (∑ i : Fin 2, (f k i : ℝ) ^ 2) = 1 / ((k + 1 : ℕ) : ℝ) := by
      intro k _
      have hsum : ∑ i : Fin 2, (f k i : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) ^ 2 := by
        simp [f, Fin.sum_univ_two]
      rw [hsum, Real.sqrt_sq (by positivity)]
    calc ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
        = ∑ k ∈ Finset.range N, 1 / Real.sqrt (∑ i : Fin 2, (f k i : ℝ) ^ 2) :=
          Finset.sum_congr rfl fun k hk => (hf_val k hk).symm
      _ = ∑ m ∈ (Finset.range N).image f, 1 / Real.sqrt (∑ i : Fin 2, (m i : ℝ) ^ 2) :=
          (Finset.sum_image
            (f := fun m : Fin 2 → ℤ => 1 / Real.sqrt (∑ i : Fin 2, (m i : ℝ) ^ 2))
            (fun a _ b _ h => hf_inj h)).symm
      _ ≤ ∑ m ∈ hA_fin.toFinset, 1 / Real.sqrt (∑ i : Fin 2, (m i : ℝ) ^ 2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => by positivity)
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
          exact hf_mem k hk
  have hdiv : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ))
      atTop atTop := by
    simpa [one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  have htop : Tendsto (fun N : ℕ => (S 2 (fun _ => 0) 1 (N : ℝ)).re) atTop atTop :=
    tendsto_atTop_mono hge hdiv
  have hbdd := hre.eventually (Iio_mem_nhds (lt_add_one L.re))
  have hbig := htop.eventually (Filter.eventually_ge_atTop (L.re + 1))
  obtain ⟨N, h1, h2⟩ := (hbdd.and hbig).exists
  linarith

end OMA.P_mo_414524

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414524.main) := OMA.P_mo_414524.disproof
