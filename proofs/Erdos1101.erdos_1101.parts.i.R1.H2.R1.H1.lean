import OMAReductions.R_Erdos1101_erdos_1101_parts_i_R1_H2_R1

open Filter Erdos1101
open scoped Classical Topology

theorem OMA.solution : OMA.R_Erdos1101_erdos_1101_parts_i_R1_H2_R1.H1 := by
  intro u hu hp hs hn
  let f := fun i : ℕ => 1 - 1 / (u i : ℝ)
  have nz : (∏' i, f i) ≠ 0 := by simpa [f] using hn
  have hmin : ∀ i, 2 ≤ u i := by
    intro i
    have hne : ∀ j, u j ≠ 1 := by
      intro j hj
      exact nz (tprod_of_exists_eq_zero ⟨j, by simp [f, hj]⟩)
    have h := hp i (i+1) (by omega)
    by_contra! hlt
    have hz : u i = 0 := by have := hne i; omega
    rw [hz, Nat.coprime_zero_left] at h
    exact hne _ h
  refine ⟨hmin, ?_, ?_⟩
  · -- Every prime outside the range survives the sieve.
    intro hfin
    apply not_summable_one_div_on_primes
    apply (summable_subtype_and_compl (s := Set.range u)).mp
    constructor
    · apply (Equiv.ofInjective u hu.injective).summable_iff.mp
      refine hs.of_nonneg_of_le ?_ ?_
      · intro i
        change 0 ≤ Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) (u i)
        simp only [Set.indicator_apply]
        split <;> positivity
      intro i
      change Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) (u i) ≤ _
      simp only [Set.indicator_apply]
      split <;> simp [div_nonneg]
    · apply summable_of_hasFiniteSupport
      refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
      intro x hx
      have hprime : (x : ℕ).Prime := by
        by_contra h
        exact hx (Set.indicator_of_notMem h _)
      intro i hi
      rcases (Nat.dvd_prime hprime).mp hi with h | h
      · have := hmin i
        omega
      · exact x.property ⟨i, h⟩
  · intro q hq
    have hm : Multipliable f := by
      simpa only [f, sub_eq_add_neg] using Real.multipliable_one_add_of_summable hs.neg
    have ht := hm.hasProd.tendsto_prod_nat.mul_const (∏' i, f i)⁻¹
    rw [mul_inv_cancel₀ nz] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hq)] with n h
    refine ⟨Finset.prod_pos (fun i _ => sub_pos.mpr ?_), le_of_lt h⟩
    have hi : (1 : ℝ) < u i := by exact_mod_cast hmin i
    exact (div_lt_one (by linarith : (0 : ℝ) < u i)).mpr hi
