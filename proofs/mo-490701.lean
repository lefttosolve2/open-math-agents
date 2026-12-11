import OMAStatements.S_mo_490701
open OMA.S_mo_490701
open Set Topology
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490701.main) := by
  intro h
  let a := Real.sqrt 2
  have ha : Irrational a := irrational_sqrt_two
  have hd : DenseRange (fun n : ℤ => n • (a : Circle1)) := AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using ha)
  let f : Circle1 → Quotient (leaves a) := fun y => Quotient.mk _ (0,y)
  have hf : Continuous f := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
  let _ := h a
  have he : f = fun _ => f 0 := by
    apply hd.equalizer hf continuous_const
    funext n
    apply Quotient.sound
    refine ⟨-(n : ℝ), ?_, ?_⟩
    · simp
    · simp only [← AddCircle.coe_zsmul, ← AddCircle.coe_add, zsmul_eq_mul, neg_mul,
        mul_comm, add_neg_cancel]
      rfl
  obtain ⟨t, ht, hs⟩ := Quotient.exact (congrFun he (((1/2 : ℝ) : Circle1)))
  change (0 : Circle1) = 0 + ↑t at ht
  change (0 : Circle1) = ↑(1/2 : ℝ) + ↑(a*t) at hs
  rw [zero_add] at ht
  rw [← AddCircle.coe_add] at hs
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp ht.symm
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).mp hs.symm
  simp [zsmul_eq_mul] at hn hm
  subst t
  by_cases hz : n = 0
  · subst n
    norm_num at hm
    have : (2 : ℤ)*m = 1 := by exact_mod_cast (show (2 : ℝ)*m = 1 by linarith)
    omega
  · exact ha ⟨((m : ℚ)-1/2)/n, by push_cast; rw [div_eq_iff (by exact_mod_cast hz)]; linarith⟩
