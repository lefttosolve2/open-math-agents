import OMAStatements.S_mo_507754

-- Problem mo-507754
-- Credit: @tarnhold

/-! Every finite subgroup of `Fˣ` is cyclic and its power sums vanish unless `|G| ∣ i`. -/

theorem OMA.solution : type_of% @OMA.S_mo_507754.main := by
  intro F _ G _
  have hcyc : IsCyclic G := inferInstance
  obtain ⟨t, ht⟩ := hcyc.exists_generator
  have hord : orderOf t = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ht]
    exact Nat.card_eq_fintype_card
  refine ⟨t, hord, ?_⟩
  intro i
  split_ifs with hdvd
  · have hall : ∀ g : G, (g.val.val : F) ^ i = 1 := by
      intro g
      obtain ⟨k, rfl⟩ := hdvd
      have hpow : g ^ Fintype.card G = 1 := pow_card_eq_one
      have hgk : g ^ (Fintype.card G * k) = 1 := by rw [pow_mul, hpow, one_pow]
      have hval : ((g ^ (Fintype.card G * k) : G).val.val : F) = 1 := by rw [hgk]; rfl
      simpa using hval
    calc
      ∑ g : G, (g.val.val : F) ^ i = ∑ _g : G, (1 : F) := Finset.sum_congr rfl fun g _ => hall g
      _ = (Fintype.card G : F) := by simp
  · have htne : (t.val.val : F) ^ i ≠ 1 := by
      intro heq
      have hti : t ^ i = 1 := by
        apply Subtype.ext
        apply Units.ext
        simpa using heq
      have hdiv : orderOf t ∣ i := orderOf_dvd_of_pow_eq_one hti
      rw [hord] at hdiv
      exact hdvd hdiv
    let S : F := ∑ g : G, (g.val.val : F) ^ i
    have hmul : (t.val.val : F) ^ i * S = S := by
      dsimp [S]
      rw [Finset.mul_sum]
      calc
        ∑ g : G, (t.val.val : F) ^ i * (g.val.val : F) ^ i
            = ∑ g : G, (((t * g : G).val.val : F) ^ i) := by
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [← mul_pow]
              rfl
        _ = ∑ g : G, (g.val.val : F) ^ i := by
              exact Equiv.sum_comp (Equiv.mulLeft t) (fun g : G => (g.val.val : F) ^ i)
    have hzero : ((t.val.val : F) ^ i - 1) * S = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr htne)
