import OMAStatements.S_mo_297397

theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  unfold OMA.S_mo_297397.M
  -- Rewrite double sum over pairs (n, k) with 1 ≤ n ≤ N, 1 ≤ k ≤ N / n as sum over m = n * k ∈ (0, N]
  have h1 : (∑ n ∈ Finset.Ioc 0 N, ∑ k ∈ Finset.Ioc 0 (N / n), ArithmeticFunction.moebius k) =
      ∑ m ∈ Finset.Ioc 0 N, ∑ k ∈ m.divisors, ArithmeticFunction.moebius k := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨n, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors]
      have hnk_pos : 0 < n * k := Nat.mul_pos hp.1.1 hp.2.1
      have hnk_le : n * k ≤ N := by
        have := Nat.mul_le_mul_left n hp.2.2
        exact le_trans this (Nat.mul_div_le N n)
      exact ⟨⟨hnk_pos, hnk_le⟩, dvd_mul_left k n, hnk_pos.ne'⟩
    · intro ⟨n₁, k₁⟩ hp₁ ⟨n₂, k₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp₁ hp₂
      have hk : k₁ = k₂ := by simpa using congrArg Sigma.snd heq
      have hmul : n₁ * k₁ = n₂ * k₂ := by simpa using congrArg Sigma.fst heq
      subst hk
      have hn : n₁ = n₂ := Nat.eq_of_mul_eq_mul_right hp₁.2.1 hmul
      subst hn; rfl
    · intro ⟨m, k⟩ hm
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hm
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hm.2.1 hm.1.1
      let n := m / k
      have hnk : n * k = m := Nat.div_mul_cancel hm.2.1
      have hm_pos : 0 < m := hm.1.1
      have hn_pos : 0 < n := by
        by_contra h0
        have : n = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, zero_mul] at hnk
        omega
      have hn_le : n ≤ N := le_trans (Nat.div_le_self m k) hm.1.2
      have hk_le : k ≤ N / n := (Nat.le_div_iff_mul_le hn_pos).mpr (by rw [mul_comm, hnk]; exact hm.1.2)
      refine ⟨⟨n, k⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Ioc]
        exact ⟨⟨hn_pos, hn_le⟩, ⟨hk_pos, hk_le⟩⟩
      · ext
        · exact hnk
        · rfl
    · intro _ _; rfl
  rw [h1]
  have hmob : ∀ m : ℕ, 1 ≤ m → (∑ k ∈ m.divisors, ArithmeticFunction.moebius k) = if m = 1 then 1 else 0 := by
    intro m hm
    have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
    have hsum : ∑ x ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
        ∑ k ∈ m.divisors, ArithmeticFunction.moebius k := by
      rw [Nat.sum_divisorsAntidiagonal (f := fun d e => ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdiv_ne : m / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd_pos.ne', Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
      simp [ArithmeticFunction.zeta_apply, hdiv_ne]
    rwa [hsum] at h
  have hmob_sum : (∑ m ∈ Finset.Ioc 0 N, ∑ k ∈ m.divisors, ArithmeticFunction.moebius k) =
      ∑ m ∈ Finset.Ioc 0 N, if m = 1 then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun m hm => hmob m (Finset.mem_Ioc.mp hm).1
  rw [hmob_sum, Finset.sum_ite_eq']
  simp [Finset.mem_Ioc, hN]
