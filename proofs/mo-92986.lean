import OMAStatements.S_mo_92986

-- Problem: mo-92986
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_92986.main := by
  intro p hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hincl : ∀ k : ℤ, OMA.S_mo_92986.inclusion p ((k : ℤ) : ZMod p) =
      (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
    intro k
    unfold OMA.S_mo_92986.inclusion
    rw [ZMod.lift_coe]
    simp [nsmul_eq_mul]
  have hproj : ∀ (c : ZMod p) (m : ℤ),
      OMA.S_mo_92986.projection p c ((m : ℤ) : ZMod (p ^ 2)) = c * (m : ZMod p) := by
    intro c m
    unfold OMA.S_mo_92986.projection
    simp
  have hinj : Function.Injective (OMA.S_mo_92986.inclusion p) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    rw [hincl] at hx
    have h1 : (((p : ℤ) * k : ℤ) : ZMod (p ^ 2)) = 0 := by
      push_cast
      exact hx
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have h2 : (p : ℤ) * p ∣ p * k := by
      have h := h1
      push_cast at h
      rw [pow_two] at h
      exact h
    have h3 : (p : ℤ) ∣ k := (mul_dvd_mul_iff_left hp0).mp h2
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr h3
  have hker : ∀ (c : ZMod p) (y : ZMod (p ^ 2)), IsUnit c → OMA.S_mo_92986.projection p c y = 0 →
      ∃ x, OMA.S_mo_92986.inclusion p x = y := by
    intro c y hc hy
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective y
    rw [hproj] at hy
    have h0 : ((m : ℤ) : ZMod p) = 0 := hc.mul_right_eq_zero.mp hy
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h0
    refine ⟨(k : ZMod p), ?_⟩
    rw [hincl]
    push_cast
    rfl
  have hcok : ∀ i : (ZMod p)ˣ, OMA.S_mo_92986.IsCokernel (OMA.S_mo_92986.inclusion p) (OMA.S_mo_92986.projection p i) := by
    intro i
    have hsurj : Function.Surjective (OMA.S_mo_92986.projection p (i : ZMod p)) := by
      intro c
      obtain ⟨m, hm⟩ := ZMod.intCast_surjective (((i⁻¹ : (ZMod p)ˣ) : ZMod p) * c)
      refine ⟨(m : ZMod (p ^ 2)), ?_⟩
      rw [hproj, hm, ← mul_assoc, Units.mul_inv, one_mul]
    unfold OMA.S_mo_92986.IsCokernel
    refine ⟨?_, ?_⟩
    · refine AddMonoidHom.ext fun x => ?_
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      show OMA.S_mo_92986.projection p (i : ZMod p) (OMA.S_mo_92986.inclusion p ((k : ℤ) : ZMod p)) = 0
      rw [hincl]
      have h : (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) = (((p : ℤ) * k : ℤ) : ZMod (p ^ 2)) := by
        push_cast
        rfl
      rw [h, hproj]
      push_cast
      simp
    · intro D _ g hg
      have hle : (OMA.S_mo_92986.projection p (i : ZMod p)).ker ≤ g.ker := by
        intro y hy
        rw [AddMonoidHom.mem_ker] at hy ⊢
        obtain ⟨x, rfl⟩ := hker _ y i.isUnit hy
        exact DFunLike.congr_fun hg x
      obtain ⟨v, hv⟩ : ∃ v : ZMod p →+ D, v.comp (OMA.S_mo_92986.projection p (i : ZMod p)) = g := by
        refine ⟨(QuotientAddGroup.lift _ g hle).comp
          (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj).symm.toAddMonoidHom, ?_⟩
        refine AddMonoidHom.ext fun y => ?_
        have h : (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj).symm
            (OMA.S_mo_92986.projection p (i : ZMod p) y) =
            (y : ZMod (p ^ 2) ⧸ (OMA.S_mo_92986.projection p (i : ZMod p)).ker) := by
          rw [AddEquiv.symm_apply_eq]
          rfl
        show QuotientAddGroup.lift _ g hle
          ((QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj).symm
            (OMA.S_mo_92986.projection p (i : ZMod p) y)) = g y
        rw [h]
        rfl
      refine ⟨v, hv, fun u hu => AddMonoidHom.ext fun c => ?_⟩
      obtain ⟨y, rfl⟩ := hsurj c
      exact (DFunLike.congr_fun hu y).trans (DFunLike.congr_fun hv y).symm
  refine ⟨hinj, hcok, ?_⟩
  intro i j
  refine ⟨?_, ?_⟩
  · have e1 : i * j⁻¹ * (j * i⁻¹) = 1 := by group
    have e2 : j * i⁻¹ * (i * j⁻¹) = 1 := by group
    have e3 : j * i⁻¹ * i = j := by group
    refine ⟨{ toFun := fun x => ((j * i⁻¹ : (ZMod p)ˣ) : ZMod p) * x
              invFun := fun x => ((i * j⁻¹ : (ZMod p)ˣ) : ZMod p) * x
              left_inv := ?_
              right_inv := ?_
              map_add' := ?_ }, ?_⟩
    · intro x
      show ((i * j⁻¹ : (ZMod p)ˣ) : ZMod p) * (((j * i⁻¹ : (ZMod p)ˣ) : ZMod p) * x) = x
      rw [← mul_assoc, ← Units.val_mul, e1, Units.val_one, one_mul]
    · intro x
      show ((j * i⁻¹ : (ZMod p)ˣ) : ZMod p) * (((i * j⁻¹ : (ZMod p)ˣ) : ZMod p) * x) = x
      rw [← mul_assoc, ← Units.val_mul, e2, Units.val_one, one_mul]
    · intro x y
      exact mul_add _ _ _
    · refine AddMonoidHom.ext fun y => ?_
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective y
      show ((j * i⁻¹ : (ZMod p)ˣ) : ZMod p) * OMA.S_mo_92986.projection p (i : ZMod p) ((m : ℤ) : ZMod (p ^ 2)) =
        OMA.S_mo_92986.projection p (j : ZMod p) ((m : ℤ) : ZMod (p ^ 2))
      rw [hproj, hproj, ← mul_assoc, ← Units.val_mul, e3]
  · constructor
    · rintro ⟨e, he1, he2⟩
      have h1 : e (p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
        have h : e (OMA.S_mo_92986.inclusion p ((1 : ℤ) : ZMod p)) = OMA.S_mo_92986.inclusion p ((1 : ℤ) : ZMod p) :=
          DFunLike.congr_fun he1 _
        have h' : OMA.S_mo_92986.inclusion p ((1 : ℤ) : ZMod p) = (p : ZMod (p ^ 2)) := by
          rw [hincl]
          simp
        rw [h'] at h
        exact h
      obtain ⟨m, hm⟩ := ZMod.intCast_surjective (e 1)
      have h2 : (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) = p := by
        rw [hm, ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, mul_one]
        exact h1
      have h3 : ((((p : ℤ) * (m - 1) : ℤ)) : ZMod (p ^ 2)) = 0 := by
        push_cast
        rw [mul_sub, h2, mul_one, sub_self]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
      have h4 : (p : ℤ) * p ∣ p * (m - 1) := by
        have h := h3
        push_cast at h
        rw [pow_two] at h
        exact h
      have h5 : (p : ℤ) ∣ m - 1 := (mul_dvd_mul_iff_left hp0).mp h4
      have h6 : ((m : ℤ) : ZMod p) = 1 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - 1) p).mpr h5
        push_cast at h
        exact sub_eq_zero.mp h
      have h7 : OMA.S_mo_92986.projection p (j : ZMod p) (e 1) = OMA.S_mo_92986.projection p (i : ZMod p) 1 :=
        DFunLike.congr_fun he2 1
      rw [← hm] at h7
      have h8 : (1 : ZMod (p ^ 2)) = ((1 : ℤ) : ZMod (p ^ 2)) := by simp
      rw [h8, hproj, hproj, h6] at h7
      apply Units.ext
      simpa using h7.symm
    · rintro rfl
      exact ⟨AddEquiv.refl _, AddMonoidHom.ext fun _ => rfl, AddMonoidHom.ext fun _ => rfl⟩
