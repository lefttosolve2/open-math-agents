import OMAStatements.S_mo_476743
open OMA.S_mo_476743
private lemma orth (e o : Entries 4) : AllOrthogonal (assemble e o) ↔ o ∈ (sliceMap e).ker := by
  rw [LinearMap.mem_ker, funext_iff]
  unfold AllOrthogonal
  conv_lhs => rw [← star_eq_zero (x := ∑ i, ∑ j, assemble e o i j 0 * star (assemble e o i j 1)), ← star_eq_zero (x := ∑ i, ∑ k, assemble e o i 0 k * star (assemble e o i 1 k)), ← star_eq_zero (x := ∑ j, ∑ k, assemble e o 0 j k * star (assemble e o 1 j k))]
  simp [assemble, sliceMap, Fin.sum_univ_two, Fin.forall_fin_succ, mul_comm, add_assoc, add_comm, add_left_comm]
private lemma bound {a b c x y z : ℂ} (h : a*x+b*star y+c*star z=0) :
    ‖a‖*‖x‖ ≤ ‖b‖*‖y‖+‖c‖*‖z‖ := by
  have he : a*x = -(b*star y+c*star z) := by linear_combination h
  calc ‖a‖*‖x‖ = ‖a*x‖ := (norm_mul _ _).symm
       _ = ‖b*star y+c*star z‖ := by rw [he, norm_neg]
       _ ≤ _ := by simpa only [norm_mul,norm_star] using norm_add_le (b*star y) (c*star z)
private noncomputable def small (e : Entries 4) : Entries 3 →ₗ[ℝ] Entries 3 where
  toFun u := sliceMap e (completeOdd u 0)
  map_add' := by intros; funext i; fin_cases i <;> simp [sliceMap, completeOdd, mul_add] <;> ring
  map_smul' := by intros; funext i; fin_cases i <;> simp [sliceMap, completeOdd, Complex.real_smul] <;> ring
private lemma small_inj (e : Entries 4) (he : ‖e 1‖+‖e 2‖+‖e 3‖ < ‖e 0‖) : Function.Injective (small e) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  have h0 := congrFun hu 0
  have h1 := congrFun hu 1
  have h2 := congrFun hu 2
  simp [small, sliceMap, completeOdd] at h0 h1 h2
  have b0 := bound h0
  have b1 := bound h1
  have b2 := bound h2
  simp only [Complex.norm_conj] at b0 b1 b2
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 3 => ‖u i‖) (Finset.univ_nonempty)
  have m0 := hm 0 (Finset.mem_univ _)
  have m1 := hm 1 (Finset.mem_univ _)
  have m2 := hm 2 (Finset.mem_univ _)
  have iz : ‖u i‖ = 0 := by
    by_contra hz
    have hp := lt_of_le_of_ne (norm_nonneg (u i)) (Ne.symm hz)
    have ht := mul_lt_mul_of_pos_right he hp
    have p1 := norm_nonneg (e 1)
    have p2 := norm_nonneg (e 2)
    have p3 := norm_nonneg (e 3)
    have q0 := mul_le_mul_of_nonneg_left m0 p1
    have q1 := mul_le_mul_of_nonneg_left m1 p1
    have q2 := mul_le_mul_of_nonneg_left m2 p2
    have q3 := mul_le_mul_of_nonneg_left m0 p2
    have q4 := mul_le_mul_of_nonneg_left m2 p3
    have q5 := mul_le_mul_of_nonneg_left m1 p3
    have t1 := mul_nonneg p1 hp.le
    have t2 := mul_nonneg p2 hp.le
    have t3 := mul_nonneg p3 hp.le
    fin_cases i <;> dsimp at * <;> linarith
  funext j
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa [iz] using hm j (Finset.mem_univ _)) (norm_nonneg _)
private lemma splitOdd (e : Entries 4) (u : Entries 3) (w : ℂ) :
    sliceMap e (completeOdd u w) = small e u + sliceMap e (completeOdd 0 w) := by
  funext i
  fin_cases i <;> simp [sliceMap, completeOdd, small] <;> ring
private lemma dim (n : ℕ) : Module.finrank ℝ (Entries n) = n * 2 := by simp [Entries, Module.finrank_pi_fintype, Complex.finrank_real_complex]
theorem OMA.solution : type_of% @OMA.S_mo_476743.main := by
  refine ⟨?_, orth, ?_, ?_⟩
  · intro T
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  · intro e
    have h := (sliceMap e).finrank_range_add_finrank_ker
    have hle := Submodule.finrank_le (sliceMap e).range
    rw [dim] at h hle
    omega
  · intro e he w
    have hinj := small_inj e he
    obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hinj (-(sliceMap e (completeOdd 0 w)))
    refine ⟨u, ?_, ?_⟩
    · change AllOrthogonal _
      rw [orth, LinearMap.mem_ker, splitOdd, hu]
      simp
    · intro v hv
      apply hinj
      change AllOrthogonal _ at hv
      rw [orth, LinearMap.mem_ker, splitOdd] at hv
      rw [hu]
      exact eq_neg_of_add_eq_zero_left hv
