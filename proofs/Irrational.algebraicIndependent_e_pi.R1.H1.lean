import OMAReductions.R_Irrational_algebraicIndependent_e_pi_R1

open Finset

theorem OMA.solution : OMA.R_Irrational_algebraicIndependent_e_pi_R1.H1 := by
  intro h
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hp0
  have hsupp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp0
  set D : ℕ := ∏ m ∈ p.support, (p.coeff m).den
  have hD_pos : 0 < D := Finset.prod_pos fun m _ => (p.coeff m).pos
  have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  let cInt : (Fin 2 →₀ ℕ) → ℤ := fun m =>
    if hm : m ∈ p.support then (p.coeff m).num * ((D / (p.coeff m).den : ℕ) : ℤ) else 0
  have hcInt_eq : ∀ m ∈ p.support, (cInt m : ℝ) = (D : ℝ) * ((p.coeff m : ℚ) : ℝ) := by
    intro m hm
    have hdvd : (p.coeff m).den ∣ D := Finset.dvd_prod_of_mem (fun k => (p.coeff k).den) hm
    have hmul_nat : (p.coeff m).den * (D / (p.coeff m).den) = D := Nat.mul_div_cancel' hdvd
    have hden_ne : ((p.coeff m).den : ℝ) ≠ 0 := by exact_mod_cast (p.coeff m).pos.ne'
    have hmul_real : ((p.coeff m).den : ℝ) * ((D / (p.coeff m).den : ℕ) : ℝ) = (D : ℝ) := by
      exact_mod_cast hmul_nat
    simp only [cInt, dif_pos hm, Int.cast_mul, Int.cast_natCast, Rat.cast_def]
    rw [mul_div_assoc', eq_div_iff hden_ne]
    linear_combination ((p.coeff m).num : ℝ) * hmul_real
  have hcInt_ne : ∀ m ∈ p.support, cInt m ≠ 0 := by
    intro m hm h0
    have h1 := hcInt_eq m hm
    rw [h0, Int.cast_zero] at h1
    have hcoeff0 : ((p.coeff m : ℚ) : ℝ) = 0 := by
      rcases mul_eq_zero.mp h1.symm with hD0 | hc0
      · exact absurd hD0 hD_ne
      · exact hc0
    have hq0 : p.coeff m = 0 := by exact_mod_cast hcoeff0
    exact (MvPolynomial.mem_support_iff.mp hm) hq0
  set i0 : ℕ := (p.support.image (fun m => m 0)).min' (hsupp.image _)
  set j0 : ℕ := (p.support.image (fun m => m 1)).min' (hsupp.image _)
  set imax : ℕ := (p.support.image (fun m => m 0)).max' (hsupp.image _)
  set jmax : ℕ := (p.support.image (fun m => m 1)).max' (hsupp.image _)
  set d : ℕ := max (imax - i0) (jmax - j0)
  have hi0_le : ∀ m ∈ p.support, i0 ≤ m 0 := fun m hm =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem (fun k : Fin 2 →₀ ℕ => k 0) hm)
  have hj0_le : ∀ m ∈ p.support, j0 ≤ m 1 := fun m hm =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem (fun k : Fin 2 →₀ ℕ => k 1) hm)
  have himax_ge : ∀ m ∈ p.support, m 0 ≤ imax := fun m hm =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem (fun k : Fin 2 →₀ ℕ => k 0) hm)
  have hjmax_ge : ∀ m ∈ p.support, m 1 ≤ jmax := fun m hm =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem (fun k : Fin 2 →₀ ℕ => k 1) hm)
  let mkMon : ℕ → ℕ → (Fin 2 →₀ ℕ) := fun a b => Finsupp.single 0 a + Finsupp.single 1 b
  have hmk_eq : ∀ m : Fin 2 →₀ ℕ, mkMon (m 0) (m 1) = m := by
    intro m
    ext k
    fin_cases k <;> simp [mkMon]
  have hmk_0 : ∀ a b : ℕ, (mkMon a b) 0 = a := by intro a b; simp [mkMon]
  have hmk_1 : ∀ a b : ℕ, (mkMon a b) 1 = b := by intro a b; simp [mkMon]
  let c : Fin (d + 1) → Fin (d + 1) → ℤ := fun i j => cInt (mkMon (i0 + i.1) (j0 + j.1))
  have hc_zero_row : ∃ j : Fin (d + 1), c 0 j ≠ 0 := by
    have hmem : i0 ∈ p.support.image (fun m => m 0) := Finset.min'_mem _ _
    obtain ⟨m, hm, hm0⟩ := Finset.mem_image.mp hmem
    have hj_lt : m 1 - j0 < d + 1 := by
      have := hjmax_ge m hm
      have := hj0_le m hm
      omega
    refine ⟨⟨m 1 - j0, hj_lt⟩, ?_⟩
    have hmeq : mkMon i0 (j0 + (m 1 - j0)) = m := by
      rw [← hm0, Nat.add_sub_of_le (hj0_le m hm), hmk_eq]
    simpa [c, hmeq] using hcInt_ne m hm
  have hc_zero_col : ∃ i : Fin (d + 1), c i 0 ≠ 0 := by
    have hmem : j0 ∈ p.support.image (fun m => m 1) := Finset.min'_mem _ _
    obtain ⟨m, hm, hm1⟩ := Finset.mem_image.mp hmem
    have hi_lt : m 0 - i0 < d + 1 := by
      have := himax_ge m hm
      have := hi0_le m hm
      omega
    refine ⟨⟨m 0 - i0, hi_lt⟩, ?_⟩
    have hmeq : mkMon (i0 + (m 0 - i0)) j0 = m := by
      rw [← hm1, Nat.add_sub_of_le (hi0_le m hm), hmk_eq]
    simpa [c, hmeq] using hcInt_ne m hm
  have hsum_zero : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      (c i j : ℝ) * Real.exp (i : ℝ) * Real.pi ^ (j : ℕ) = 0 := by
    have hD_eval : (D : ℝ) * MvPolynomial.aeval ![Real.exp 1, Real.pi] p = 0 := by
      rw [hp, mul_zero]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum] at hD_eval
    have hfactor : ∀ m ∈ p.support,
        (D : ℝ) * ((algebraMap ℚ ℝ (p.coeff m)) * ∏ k : Fin 2, (![Real.exp 1, Real.pi] k) ^ m k) =
        (Real.exp (i0 : ℝ) * Real.pi ^ j0) *
          ((cInt m : ℝ) * Real.exp ((m 0 - i0 : ℕ) : ℝ) * Real.pi ^ (m 1 - j0)) := by
      intro m hm
      have hprod : ∏ k : Fin 2, (![Real.exp 1, Real.pi] k) ^ m k =
          (Real.exp 1) ^ (m 0) * Real.pi ^ (m 1) := by
        simp [Fin.prod_univ_two]
      rw [hprod, show algebraMap ℚ ℝ (p.coeff m) = ((p.coeff m : ℚ) : ℝ) from rfl, ← mul_assoc,
        ← hcInt_eq m hm]
      have hexp : (Real.exp 1) ^ (m 0) = Real.exp (i0 : ℝ) * Real.exp ((m 0 - i0 : ℕ) : ℝ) := by
        rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]
        congr 1
        have := hi0_le m hm
        exact_mod_cast (Nat.add_sub_of_le this).symm
      have hpi : Real.pi ^ (m 1) = Real.pi ^ j0 * Real.pi ^ (m 1 - j0) := by
        rw [← pow_add, Nat.add_sub_of_le (hj0_le m hm)]
      rw [hexp, hpi]
      ring
    have hsum_supp : ∑ m ∈ p.support,
        (cInt m : ℝ) * Real.exp ((m 0 - i0 : ℕ) : ℝ) * Real.pi ^ (m 1 - j0) = 0 := by
      have h1 : (Real.exp (i0 : ℝ) * Real.pi ^ j0) *
          ∑ m ∈ p.support, (cInt m : ℝ) * Real.exp ((m 0 - i0 : ℕ) : ℝ) * Real.pi ^ (m 1 - j0) = 0 := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_congr rfl hfactor]
        exact hD_eval
      have hne_fac : Real.exp (i0 : ℝ) * Real.pi ^ j0 ≠ 0 :=
        mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero _ Real.pi_pos.ne')
      exact (mul_eq_zero.mp h1).resolve_left hne_fac
    rw [← hsum_supp]
    rw [← Fintype.sum_prod_type']
    let T : Finset (Fin (d + 1) × Fin (d + 1)) :=
      Finset.univ.filter (fun ij => mkMon (i0 + ij.1.1) (j0 + ij.2.1) ∈ p.support)
    have hsub : ∑ ij : Fin (d + 1) × Fin (d + 1),
        (c ij.1 ij.2 : ℝ) * Real.exp (ij.1 : ℝ) * Real.pi ^ (ij.2 : ℕ) =
        ∑ ij ∈ T, (c ij.1 ij.2 : ℝ) * Real.exp (ij.1 : ℝ) * Real.pi ^ (ij.2 : ℕ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ T) fun ij _ hnot => ?_
      have hnotm : mkMon (i0 + ij.1.1) (j0 + ij.2.1) ∉ p.support := by
        simpa [T] using hnot
      simp only [c, cInt, dif_neg hnotm, Int.cast_zero, zero_mul]
    rw [hsub]
    refine Finset.sum_nbij (fun ij => mkMon (i0 + ij.1.1) (j0 + ij.2.1)) ?_ ?_ ?_ ?_
    · intro ij hij
      exact (Finset.mem_filter.mp hij).2
    · intro ij1 _ ij2 _ heq
      have h0 : i0 + ij1.1.1 = i0 + ij2.1.1 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        simpa [hmk_0] using this
      have h1 : j0 + ij1.2.1 = j0 + ij2.2.1 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simpa [hmk_1] using this
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro m hm
      have hi_lt : m 0 - i0 < d + 1 := by
        have := himax_ge m hm; have := hi0_le m hm; omega
      have hj_lt : m 1 - j0 < d + 1 := by
        have := hjmax_ge m hm; have := hj0_le m hm; omega
      refine ⟨(⟨m 0 - i0, hi_lt⟩, ⟨m 1 - j0, hj_lt⟩), ?_, ?_⟩
      · simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.add_sub_of_le (hi0_le m hm), Nat.add_sub_of_le (hj0_le m hm), hmk_eq]
        exact hm
      · dsimp only
        rw [Nat.add_sub_of_le (hi0_le m hm), Nat.add_sub_of_le (hj0_le m hm), hmk_eq]
    · intro ij _
      simp [c, hmk_0, hmk_1]
  by_cases hpos : ∃ i j : Fin (d + 1), 0 < (i : ℕ) + (j : ℕ) ∧ c i j ≠ 0
  · exact h d c hc_zero_row hc_zero_col hpos hsum_zero
  · push Not at hpos
    have hc00 : c 0 0 ≠ 0 := by
      obtain ⟨j, hj⟩ := hc_zero_row
      by_cases hj0 : j = 0
      · rwa [hj0] at hj
      · have hgt : 0 < ((0 : Fin (d + 1)) : ℕ) + (j : ℕ) := by
          have : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
          omega
        exact absurd (hpos 0 j hgt) hj
    have hcollapse : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (c i j : ℝ) * Real.exp (i : ℝ) * Real.pi ^ (j : ℕ) = (c 0 0 : ℝ) := by
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · rw [Finset.sum_eq_single (0 : Fin (d + 1))]
        · simp
        · intro j _ hj0
          have hgt : 0 < ((0 : Fin (d + 1)) : ℕ) + (j : ℕ) := by
            have : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
            omega
          simp [hpos 0 j hgt]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro i _ hi0
        refine Finset.sum_eq_zero fun j _ => ?_
        have hgt : 0 < (i : ℕ) + (j : ℕ) := by
          have : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
          omega
        simp [hpos i j hgt]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hcollapse] at hsum_zero
    have : c 0 0 = 0 := by exact_mod_cast hsum_zero
    exact hc00 this
