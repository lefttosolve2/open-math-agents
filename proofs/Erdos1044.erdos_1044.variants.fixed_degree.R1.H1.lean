import OMAReductions.R_Erdos1044_erdos_1044_variants_fixed_degree_R1

/-! Attainment of `Erdos1044.erdos_1044.variants.fixed_degree` by `X ^ n - 1`. -/

open Polynomial Erdos1044

theorem OMA.solution : OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1.H1 := by
  intro n hn
  refine ⟨X ^ n - 1, ?_, ?_, rfl⟩
  · have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
    have hcard : (nthRootsFinset n (1 : ℂ)).card = n := hζ.card_nthRootsFinset
    let e : {x : ℂ // x ∈ nthRootsFinset n 1} ≃ Fin n :=
      (nthRootsFinset n (1 : ℂ)).equivFinOfCardEq hcard
    refine ⟨n, hn, fun i => (e.symm i).1, fun i => ?_, ?_⟩
    · have hpow : (e.symm i).1 ^ n = 1 :=
        (mem_nthRootsFinset hn (1 : ℂ)).mp (e.symm i).2
      have hnorm : ‖(e.symm i).1‖ ^ n = 1 := by
        rw [← norm_pow, hpow, norm_one]
      have hle : ‖(e.symm i).1‖ ≤ 1 := by
        by_contra! hgt
        have := one_lt_pow₀ hgt hn.ne'
        linarith
      exact hle
    · rw [X_pow_sub_one_eq_prod hn hζ]
      rw [← Finset.prod_coe_sort (nthRootsFinset n (1 : ℂ)) (fun x => X - C x)]
      exact (Equiv.prod_comp e.symm (fun x : {x : ℂ // x ∈ nthRootsFinset n 1} => X - C x.1)).symm
  · simpa using (natDegree_X_pow_sub_C (R := ℂ) (n := n) (r := (1 : ℂ)))
