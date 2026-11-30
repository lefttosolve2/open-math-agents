import OMAStatements.S_mo_95899

-- Credit: @marcusbuffett

open OMA.S_mo_95899

private lemma lo_term {N d : ℕ} (hd : 2 ≤ d) (hdiv : d ∣ N + 1) : (1 : ℝ) / (2 * d) ≤ term N d := by
  have hz := Nat.mod_eq_zero_of_dvd hdiv
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)] at hz
  have hr := Nat.mod_lt N (by omega : 0 < d)
  have he : N % d = d - 1 := by
    by_contra! h; rw [Nat.mod_eq_of_lt (by omega : N % d + 1 < d)] at hz; omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold term; rw [he, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
    show (1 : ℝ) / (2 * d) = (d / 2) / d ^ 2 by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_95899.main := by
  intro B M
  have ⟨K, hK⟩ : ∃ K : ℕ, 4 * B < ∑ p ∈ K.primesBelow, (1 : ℝ) / p := by
    by_contra! h; refine not_summable_one_div_on_primes (summable_of_sum_range_le (c := 4 * B)
      (fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _) fun K => ?_)
    simpa [Nat.primesBelow, Finset.sum_filter, Set.indicator] using h K
  let P := 2 * ∏ p ∈ K.primesBelow, p
  have hP : 0 < P := Nat.mul_pos two_pos (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primesBelow hp).pos)
  let N := (M + K + 4) * P - 1
  have hN : N + 1 = (M + K + 4) * P := Nat.sub_add_cancel (Nat.mul_pos (by omega) hP)
  have hNge : M + K + 4 ≤ N + 1 := hN ▸ Nat.le_mul_of_pos_right _ hP
  have hsub : K.primesBelow ⊆ N.primesBelow := fun p hp =>
    Nat.mem_primesBelow.mpr ⟨by have := (Nat.mem_primesBelow.mp hp).1; omega, (Nat.mem_primesBelow.mp hp).2⟩
  have hdiv (p : ℕ) (hp : p ∈ K.primesBelow) : p * 2 ∣ N + 1 := by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
    exact hN ▸ dvd_mul_of_dvd_right ⟨c, by dsimp [P]; rw [hc]; ring⟩ _
  have hB : B < ∑ p ∈ K.primesBelow, (1 : ℝ) / p / 4 := by rw [← Finset.sum_div]; linarith
  refine ⟨N, by omega, hB.trans_le ?_, hB.trans_le ?_⟩
  · refine (Finset.sum_le_sum fun p hp => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by unfold term; positivity)
    have hp2 := (Nat.prime_of_mem_primesBelow hp).two_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    refine le_trans ?_ (lo_term hp2 ((dvd_mul_right p 2).trans (hdiv p hp)))
    rw [div_div, mul_comm]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  · refine (Finset.sum_le_sum fun p hp => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.sum_nonneg fun _ _ => by unfold term; positivity)
    have hp2 := (Nat.prime_of_mem_primesBelow hp).two_le
    refine le_trans ?_ (Finset.single_le_sum (f := fun q => term N (p * q))
      (fun _ _ => by unfold term; positivity) (Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩))
    convert lo_term (by omega : 2 ≤ p * 2) (hdiv p hp) using 1
    push_cast; ring
