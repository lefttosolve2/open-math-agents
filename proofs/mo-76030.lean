import OMAStatements.S_mo_76030

theorem OMA.solution : type_of% @OMA.S_mo_76030.main := by
  intro p hp
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  set F : ℕ → ℚ := fun n => ((p : ℚ) - 1) / (n : ℚ) with hF
  have hcop : ∀ a ∈ Finset.Icc 1 (p - 1), Nat.Coprime a p := by
    intro a ha
    have h := Finset.mem_Icc.mp ha
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have step1 : ∑ a ∈ Finset.Icc 1 (p - 1), F (orderOf ((a : ℕ) : ZMod p)) =
      ∑ u : (ZMod p)ˣ, F (orderOf u) := by
    refine Finset.sum_bij' (fun a ha => ZMod.unitOfCoprime a (hcop a ha))
      (fun u _ => (u : ZMod p).val) ?_ ?_ ?_ ?_ ?_
    · intros; exact Finset.mem_univ _
    · intro u _
      have hne : (u : ZMod p) ≠ 0 := u.ne_zero
      have hlt := ZMod.val_lt (u : ZMod p)
      have hpos : 0 < (u : ZMod p).val := by
        rcases Nat.eq_zero_or_pos (u : ZMod p).val with h | h
        · exact absurd ((ZMod.val_eq_zero _).mp h) hne
        · exact h
      exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
    · intro a ha
      have h := Finset.mem_Icc.mp ha
      simp only [ZMod.coe_unitOfCoprime]
      exact ZMod.val_cast_of_lt (by omega)
    · intro u _
      apply Units.ext
      simp [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    · intro a ha
      rw [← orderOf_units, ZMod.coe_unitOfCoprime]
  have step2 : ∑ u : (ZMod p)ˣ, F (orderOf u) =
      ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) * F d := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (p - 1).divisors)
      (g := fun u : (ZMod p)ˣ => orderOf u)
      (fun u _ => Nat.mem_divisors.mpr ⟨ZMod.orderOf_units_dvd_card_sub_one u, by omega⟩)]
    apply Finset.sum_congr rfl
    intro d hd
    have hdvd : d ∣ Fintype.card (ZMod p)ˣ := by
      rw [ZMod.card_units]; exact (Nat.mem_divisors.mp hd).1
    rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]),
      Finset.sum_const, IsCyclic.card_orderOf_eq_totient hdvd, nsmul_eq_mul]
  rw [step1, step2, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [hF]
  ring
