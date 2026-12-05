import OMAStatements.S_mo_92986

namespace OMA.P_mo_92986

open OMA.S_mo_92986

private lemma inclusion_apply {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    inclusion p x = (p : ZMod (p ^ 2)) * (x.val : ZMod (p ^ 2)) := by
  unfold inclusion
  have hx : x = ((x.val : ℤ) : ZMod p) := by simp
  rw [hx, ZMod.lift_coe]
  simp [nsmul_eq_mul]

private lemma projection_apply {p : ℕ} [Fact p.Prime] (i : ZMod p) (x : ZMod (p ^ 2)) :
    projection p i x = i * (x.val : ZMod p) := by
  unfold projection
  simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
  change i * ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) x = _
  have hx : x = (x.val : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val x).symm
  conv_lhs => rw [hx]
  rw [map_natCast]

theorem solution : type_of% @OMA.S_mo_92986.main := by
  intro p hp
  have hp_pos : 0 < p := hp.out.pos
  have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
  let _ : NeZero p := ⟨hp_pos.ne'⟩
  let _ : NeZero (p ^ 2) := ⟨hp2_pos.ne'⟩
  let _ : Fact (1 < p) := ⟨hp.out.one_lt⟩
  let _ : Fact (1 < p ^ 2) := ⟨by have := hp.out.one_lt; nlinarith⟩
  have hinj : Function.Injective (inclusion p) := by
    intro x y hxy
    rw [inclusion_apply, inclusion_apply] at hxy
    have hmul : ((p * x.val : ℕ) : ZMod (p ^ 2)) = ((p * y.val : ℕ) : ZMod (p ^ 2)) := by
      simpa [Nat.cast_mul] using hxy
    rw [ZMod.natCast_eq_natCast_iff'] at hmul
    have hxlt : x.val < p := x.val_lt
    have hylt : y.val < p := y.val_lt
    have hpx : p * x.val < p ^ 2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left hxlt hp_pos
    have hpy : p * y.val < p ^ 2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left hylt hp_pos
    rw [Nat.mod_eq_of_lt hpx, Nat.mod_eq_of_lt hpy] at hmul
    have hval : x.val = y.val := Nat.eq_of_mul_eq_mul_left hp_pos hmul
    exact (ZMod.val_injective p) hval
  have hcoker : ∀ i : (ZMod p)ˣ, IsCokernel (inclusion p) (projection p i) := by
    intro i
    have hcomp : (projection p i).comp (inclusion p) = 0 := by
      apply AddMonoidHom.ext
      intro x
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, inclusion_apply]
      unfold projection
      simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        map_mul, map_natCast, ZMod.natCast_self, zero_mul]
      change (i : ZMod p) * 0 = 0
      rw [mul_zero]
    refine ⟨hcomp, fun D _ g hg => ?_⟩
    have hgp : p • g 1 = 0 := by
      have h1 := DFunLike.congr_fun hg 1
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] at h1
      have hinc1 : inclusion p 1 = p • (1 : ZMod (p ^ 2)) := by
        rw [inclusion_apply]
        have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
        rw [h1val, Nat.cast_one, mul_one, nsmul_eq_mul, mul_one]
      rw [hinc1, map_nsmul] at h1
      exact h1
    let g1 : ZMod p →+ D := ZMod.lift p
      ⟨{ toFun := fun k : ℤ => k • g 1
         map_zero' := zero_zsmul (g 1)
         map_add' := fun a b => add_zsmul (g 1) a b }, by
        change (p : ℤ) • g 1 = 0
        rw [natCast_zsmul]
        exact hgp⟩
    let u : ZMod p →+ D := g1.comp (AddMonoidHom.mulLeft (i⁻¹ : (ZMod p)ˣ).val)
    have hu_comp : u.comp (projection p i) = g := by
      apply AddMonoidHom.ext
      intro x
      simp only [AddMonoidHom.comp_apply, u, projection_apply]
      change g1 (((i⁻¹ : (ZMod p)ˣ) : ZMod p) * (((i : (ZMod p)ˣ) : ZMod p) * (x.val : ZMod p))) = g x
      have hinv : ((i⁻¹ : (ZMod p)ˣ) : ZMod p) * ((i : (ZMod p)ˣ) : ZMod p) = 1 := Units.inv_mul i
      rw [← mul_assoc, hinv, one_mul]
      have hg1 : g1 (x.val : ZMod p) = x.val • g 1 := by
        have hcast : (x.val : ZMod p) = ((x.val : ℤ) : ZMod p) := (Int.cast_natCast x.val).symm
        rw [hcast, ZMod.lift_coe]
        change (x.val : ℤ) • g 1 = x.val • g 1
        exact natCast_zsmul (g 1) x.val
      rw [hg1, ← map_nsmul]
      congr 1
      simp [nsmul_eq_mul]
    refine ⟨u, hu_comp, fun u' hu' => ?_⟩
    apply AddMonoidHom.ext
    intro y
    have hsurj : ∃ x : ZMod (p ^ 2), projection p i x = y := by
      refine ⟨(((i⁻¹ : (ZMod p)ˣ) * y : ZMod p).val : ZMod (p ^ 2)), ?_⟩
      unfold projection
      simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        map_natCast, ZMod.natCast_zmod_val]
      change ((i : (ZMod p)ˣ) : ZMod p) * (((i⁻¹ : (ZMod p)ˣ) : ZMod p) * y) = y
      rw [← mul_assoc, Units.mul_inv, one_mul]
    rcases hsurj with ⟨x, rfl⟩
    have h1 := DFunLike.congr_fun hu' x
    have h2 := DFunLike.congr_fun hu_comp x
    exact h1.trans h2.symm
  refine ⟨hinj, hcoker, fun i j => ⟨?_, ?_⟩⟩
  · let e : ZMod p ≃+ ZMod p :=
      { toFun := fun x => ((j * i⁻¹ : (ZMod p)ˣ) : ZMod p) * x
        invFun := fun x => ((i * j⁻¹ : (ZMod p)ˣ) : ZMod p) * x
        left_inv := fun x => by
          dsimp only
          rw [← mul_assoc]
          have : ((i * j⁻¹ : (ZMod p)ˣ) : ZMod p) * ((j * i⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
            rw [← Units.val_mul]
            simp
          rw [this, one_mul]
        right_inv := fun x => by
          dsimp only
          rw [← mul_assoc]
          have : ((j * i⁻¹ : (ZMod p)ˣ) : ZMod p) * ((i * j⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
            rw [← Units.val_mul]
            simp
          rw [this, one_mul]
        map_add' := fun x y => mul_add _ x y }
    refine ⟨e, ?_⟩
    apply AddMonoidHom.ext
    intro x
    simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
      projection_apply]
    change ((j * i⁻¹ : (ZMod p)ˣ) : ZMod p) * (((i : (ZMod p)ˣ) : ZMod p) * (x.val : ZMod p)) =
      ((j : (ZMod p)ˣ) : ZMod p) * (x.val : ZMod p)
    rw [← mul_assoc]
    congr 1
    rw [← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
  · constructor
    · rintro ⟨e, hinc, hproj⟩
      have hinc1 : e (p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
        have h1 := DFunLike.congr_fun hinc 1
        simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
          inclusion_apply, ZMod.val_one, Nat.cast_one, mul_one] at h1
        exact h1
      have hep : e (p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * e 1 := by
        have h1 : (p : ZMod (p ^ 2)) = p • (1 : ZMod (p ^ 2)) := by rw [nsmul_eq_mul, mul_one]
        conv_lhs => rw [h1]
        rw [map_nsmul, nsmul_eq_mul]
      rw [hep] at hinc1
      set a := e 1
      set m : ℕ := a.val
      have ha_mod : (m : ZMod p) = 1 := by
        have hmul : ((p * m : ℕ) : ZMod (p ^ 2)) = ((p : ℕ) : ZMod (p ^ 2)) := by
          simpa [m, Nat.cast_mul, ZMod.natCast_zmod_val] using hinc1
        rw [ZMod.natCast_eq_natCast_iff] at hmul
        have hcong : m ≡ 1 [MOD p] := by
          rcases le_total p (p * m) with hle | hle
          · have h1 : p ^ 2 ∣ p * m - p := (Nat.modEq_iff_dvd' hle).mp hmul.symm
            rw [pow_two] at h1
            have h1' : p * p ∣ p * (m - 1) := by rwa [Nat.mul_sub_one]
            have hdiv : p ∣ m - 1 := (Nat.mul_dvd_mul_iff_left hp_pos).mp h1'
            rcases Nat.eq_zero_or_pos m with ha0 | hapos
            · rw [ha0, mul_zero] at hmul
              have : p ^ 2 ∣ p := by
                have := (Nat.modEq_zero_iff_dvd).mp hmul.symm
                simpa using this
              have hle2 := Nat.le_of_dvd hp_pos this
              have : 2 ≤ p := hp.out.two_le
              nlinarith
            · exact ((Nat.modEq_iff_dvd' hapos).mpr hdiv).symm
          · have h2 : p ^ 2 ∣ p - p * m := (Nat.modEq_iff_dvd' hle).mp hmul
            rw [pow_two] at h2
            have h2' : p * p ∣ p * (1 - m) := by rwa [Nat.mul_sub, mul_one]
            have hdiv : p ∣ 1 - m := (Nat.mul_dvd_mul_iff_left hp_pos).mp h2'
            rcases Nat.eq_zero_or_pos m with ha0 | hapos
            · rw [ha0, Nat.sub_zero] at hdiv
              have := Nat.le_of_dvd Nat.one_pos hdiv
              have := hp.out.two_le
              omega
            · have hm1 : m = 1 := by nlinarith
              rw [hm1]
        simpa using (ZMod.natCast_eq_natCast_iff m 1 p).mpr hcong
      have hp1 := DFunLike.congr_fun hproj 1
      simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
        projection_apply] at hp1
      have h1val : (1 : ZMod (p ^ 2)).val = 1 := ZMod.val_one (p ^ 2)
      have haval : ((e 1).val : ZMod p) = 1 := ha_mod
      change ((j : (ZMod p)ˣ) : ZMod p) * ((e 1).val : ZMod p) =
        ((i : (ZMod p)ˣ) : ZMod p) * ((1 : ZMod (p ^ 2)).val : ZMod p) at hp1
      rw [haval, h1val, Nat.cast_one, mul_one, mul_one] at hp1
      exact Units.ext hp1.symm
    · rintro rfl
      exact ⟨AddEquiv.refl _, rfl, rfl⟩

end OMA.P_mo_92986

theorem OMA.solution : type_of% @OMA.S_mo_92986.main :=
  OMA.P_mo_92986.solution
