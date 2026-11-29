import OMAStatements.S_mo_337397

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337397.main) := by
  intro hmain
  let A : Matrix (Fin 1) (Fin 2) (Polynomial ℤ) := !![2, Polynomial.X]
  have hrow : OMA.S_mo_337397.GeneratedBy (OMA.S_mo_337397.rowSpace A) 1 :=
    ⟨fun i j => A i j, rfl⟩
  obtain ⟨s, hs⟩ := (hmain (Polynomial ℤ) 1 2 A 1).mp hrow
  have hrange : Set.range s = {s 0} := by
    ext v
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      rfl
    · rintro rfl
      exact ⟨0, rfl⟩
  rw [hrange] at hs
  have heven : ∀ v ∈ OMA.S_mo_337397.colSpace A, (2 : ℤ) ∣ (v 0).eval 0 := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      fin_cases j
      · change (2 : ℤ) ∣ (2 : Polynomial ℤ).eval 0
        rw [show (2 : Polynomial ℤ) = 1 + 1 by ring, Polynomial.eval_add, Polynomial.eval_one]
        exact dvd_refl 2
      · change (2 : ℤ) ∣ (Polynomial.X : Polynomial ℤ).eval 0
        rw [Polynomial.eval_X]
        exact dvd_zero 2
    · simp only [Pi.zero_apply, Polynomial.eval_zero, dvd_zero]
    · intro x y _ _ hx hy
      simp only [Pi.add_apply, Polynomial.eval_add]
      exact dvd_add hx hy
    · intro a x _ hx
      simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul]
      exact dvd_mul_of_dvd_right hx _
  let f : Polynomial ℤ := s 0 0
  have hf_mem : s 0 ∈ OMA.S_mo_337397.colSpace A := by
    rw [← hs]
    exact Submodule.subset_span (Set.mem_singleton (s 0))
  have hf_even : (2 : ℤ) ∣ f.eval 0 := heven (s 0) hf_mem
  have hcol0 : (fun i => A i 0) ∈ Submodule.span (Polynomial ℤ) {s 0} := by
    rw [hs]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hcol1 : (fun i => A i 1) ∈ Submodule.span (Polynomial ℤ) {s 0} := by
    rw [hs]
    exact Submodule.subset_span ⟨1, rfl⟩
  obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.mp hcol0
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hcol1
  have hp0 : p * f = 2 := congr_fun hp 0
  have hq0 : q * f = Polynomial.X := congr_fun hq 0
  have h2eval : (2 : Polynomial ℤ).eval 0 = 2 := by
    rw [show (2 : Polynomial ℤ) = 1 + 1 by ring, Polynomial.eval_add, Polynomial.eval_one]
    norm_num
  have hp_ne : p ≠ 0 := by
    intro h
    rw [h, zero_mul] at hp0
    have he := congr_arg (Polynomial.eval 0) hp0
    rw [Polynomial.eval_zero, h2eval] at he
    omega
  have hf_ne : f ≠ 0 := by
    intro h
    rw [h, mul_zero] at hp0
    have he := congr_arg (Polynomial.eval 0) hp0
    rw [Polynomial.eval_zero, h2eval] at he
    omega
  have hdeg : f.natDegree = 0 := by
    have hd := congr_arg Polynomial.natDegree hp0
    rw [Polynomial.natDegree_mul hp_ne hf_ne, Polynomial.natDegree_ofNat] at hd
    omega
  have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hfe : f.eval 0 = f.coeff 0 := by
    conv_lhs => rw [hfC]
    exact Polynomial.eval_C
  rw [hfe] at hf_even
  rw [hfC] at hq0
  have hc1 := congr_arg (fun r : Polynomial ℤ => r.coeff 1) hq0
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_one] at hc1
  have h2dvd1 : (2 : ℤ) ∣ 1 := by
    rw [← hc1]
    exact dvd_mul_of_dvd_right hf_even _
  omega
