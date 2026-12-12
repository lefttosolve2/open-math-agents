import OMAStatements.S_mo_105741
open OMA.S_mo_105741
theorem frac (a b : ℚ) : Int.fract a = Int.fract b ↔ (a : T) = (b : T) := by
  rw [← AddCircle.coe_fract a, ← AddCircle.coe_fract b]
  symm
  apply AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) <;> simp [Int.fract_nonneg, Int.fract_lt_one]
theorem OMA.solution : type_of% @OMA.S_mo_105741.main := by
  constructor
  · intro n hn K hs he hdet ho
    have hp : 0 < (denom K : ℚ) := by unfold denom; positivity
    let g : Points K → Disc K := fun a => ⟨coord a.val, a.property, fun i => ⟨by unfold coord; positivity, (div_lt_one hp).2 (by exact_mod_cast (a.val i).2)⟩⟩
    have inj : Function.Injective g := by
      intro a b h
      apply Subtype.ext
      funext i
      apply Fin.ext
      have h' := congrFun (congrArg Subtype.val h) i
      change (_ : ℚ) / _ = _ / _ at h'
      exact_mod_cast (div_left_inj' hp.ne').mp h'
    have sur : Function.Surjective g := by
      intro x
      let f := Int.castRingHom ℚ
      let v := fun i => (gram K x.val i).num
      have hv (i) : (v i : ℚ) = gram K x.val i := Rat.coe_int_num_of_den_eq_one (x.property.1 i)
      have key (i) : ((K.adjugate.mulVec v i : ℤ) : ℚ) = (K.det : ℚ) * x.val i := by
        calc
          _ = (f.mapMatrix K.adjugate).mulVec (gram K x.val) i := by simp [Matrix.mulVec, dotProduct, hv, f, RingHom.mapMatrix_apply]
          _ = ((f.mapMatrix K).adjugate.mulVec ((f.mapMatrix K).mulVec x.val)) i := by rw [f.map_adjugate]; rfl
          _ = (K.det : ℚ) * x.val i := by rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, ← f.map_det]; rfl
      have hd := Int.natAbs_pos.mpr hdet
      have hd' : denom K = K.det.natAbs := by unfold denom; omega
      have scaled (i) : ∃ z : ℤ, (z : ℚ) = (denom K : ℚ) * x.val i := by
        have hh' : (denom K : ℚ) = |(K.det : ℚ)| := by rw [hd', Nat.cast_natAbs, Int.cast_abs]
        rcases abs_cases (K.det : ℚ) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ⟨K.adjugate.mulVec v i, by rw [hh', h1]; exact key i⟩
        · exact ⟨-(K.adjugate.mulVec v i), by rw [hh', h1, Int.cast_neg, key i, neg_mul]⟩
      choose z hz using scaled
      have h0 i : 0 ≤ z i := by exact_mod_cast (show (0 : ℚ) ≤ z i by rw [hz]; exact mul_nonneg hp.le (x.property.2 i).1)
      have hlt i : z i < (denom K : ℤ) := by exact_mod_cast (show (z i : ℚ) < denom K by rw [hz]; simpa using mul_lt_mul_of_pos_left (x.property.2 i).2 hp)
      let u : Grid K := fun i => ⟨(z i).toNat, by have := h0 i; have := hlt i; omega⟩
      have hu : coord u = x.val := by
        funext i
        change ((z i).toNat : ℚ) / _ = _
        apply (div_eq_iff hp.ne').2
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (h0 i), hz, mul_comm]
      exact ⟨⟨u, hu.symm ▸ x.property.1⟩, Subtype.ext hu⟩
    let e := Equiv.ofBijective g ⟨inj,sur⟩
    refine ⟨e, fun _ => rfl, ?_⟩
    intro p
    have S (a b c : Points K) : sumTest a b c ↔ classVec (e a) + classVec (e b) = classVec (e c) := by
      simp only [sumTest, frac, AddCircle.coe_add, funext_iff, Pi.add_apply, classVec]; rfl
    have Q (a : Points K) : coord a.val = (e a).val := rfl
    simp only [compute, Finset.mem_filter, Finset.mem_univ, true_and, S, Q, frac, Equiv.trans_apply, Equiv.apply_symm_apply, e.surjective.forall]
  · intro A _ _ _ q ho hq
    let z := (AddEquiv.neg A).toEquiv
    refine ⟨z, ⟨fun _ _ => neg_add _ _, hq⟩, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨a,ha⟩ := exists_ne (0 : A)
      have hh : -a = a := Equiv.congr_fun h a
      have htwo : 2 • a = 0 := by rw [two_nsmul]; simpa only [hh] using neg_add_cancel a
      have hd := Nat.dvd_gcd (addOrderOf_dvd_natCard a) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr htwo)
      rw [ho.coprime_two_right] at hd
      exact ha (by simpa using Nat.dvd_one.mp hd)
    · ext a; exact neg_neg a
    · intro p hp
      let f : A ≃+ A := ⟨p,hp.1⟩
      ext a; exact (map_neg f a).symm
