import OMAStatements.S_mo_92986

open OMA.S_mo_92986
open scoped BigOperators

private theorem integerInclusion (p : ℕ) (x : ℤ) :
    inclusion p (x : ZMod p) = ((p * x : ℤ) : ZMod (p ^ 2)) := by
  unfold inclusion
  rw [ZMod.lift_coe]
  simp [nsmul_eq_mul]

private theorem integerProjection (p : ℕ) (i : ZMod p) (x : ℤ) :
    projection p i (x : ZMod (p ^ 2)) = i * (x : ZMod p) := by
  simp [projection]

private theorem addHomApplyInt {n : ℕ} {A : Type*} [AddGroup A]
    (f : ZMod n →+ A) (x : ℤ) : f (x : ZMod n) = x • f 1 := by
  rw [← map_zsmul]
  simp [zsmul_eq_mul]

private theorem projectionSurjective (p : ℕ) (i : (ZMod p)ˣ) :
    Function.Surjective (projection p i) := by
  intro y
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective (i⁻¹.val * y)
  refine ⟨(x : ZMod (p ^ 2)), ?_⟩
  rw [integerProjection, hx, ← mul_assoc]
  simp

private theorem zeroProjectionIff (p : ℕ) (i : (ZMod p)ˣ) (x : ℤ) :
    projection p i (x : ZMod (p ^ 2)) = 0 ↔ (p : ℤ) ∣ x := by
  rw [integerProjection, Units.mul_right_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem OMA.solution : type_of% @OMA.S_mo_92986.main := by
  intro p hp
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  refine ⟨?_, ?_, ?_⟩
  · apply (ZMod.lift_injective p).mpr
    intro x hx
    have hh : inclusion p (x : ZMod p) = 0 := (ZMod.lift_coe _ _ _).trans hx
    rw [integerInclusion, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, pow_two] at hh
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (mul_dvd_mul_iff_left hp').mp hh
  · intro i
    have hz : (projection p i).comp (inclusion p) = 0 := by
      ext y
      obtain ⟨x, rfl⟩ := ZMod.intCast_surjective y
      change projection p i (inclusion p (x : ZMod p)) = 0
      rw [integerInclusion, zeroProjectionIff]
      exact dvd_mul_right _ _
    refine ⟨hz, ?_⟩
    intro D _ g hg
    have hker : (projection p i).ker ≤ g.ker := by
      intro y hy
      obtain ⟨x, rfl⟩ := ZMod.intCast_surjective y
      obtain ⟨z, rfl⟩ := (zeroProjectionIff p i x).mp hy
      change g (((p * z : ℤ)) : ZMod (p ^ 2)) = 0
      rw [← integerInclusion]
      exact DFunLike.congr_fun hg _
    let q := projection p i
    have hq := projectionSurjective p i
    let e : { g : ZMod (p ^ 2) →+ D // q.ker ≤ g.ker } ≃ (ZMod p →+ D) :=
      q.liftOfRightInverse (Function.surjInv hq) (Function.rightInverse_surjInv hq)
    refine ⟨e ⟨g, hker⟩, ?_, ?_⟩
    · exact q.liftOfRightInverse_comp (Function.surjInv hq) (Function.rightInverse_surjInv hq) ⟨g, hker⟩
    · intro u hu
      exact q.eq_liftOfRightInverse (Function.surjInv hq) (Function.rightInverse_surjInv hq) g hker u hu
  · intro i j
    constructor
    · let e : ZMod p ≃+ ZMod p := (AddAut.mulLeft (j * i⁻¹)).toAdd
      refine ⟨e, ?_⟩
      ext y
      obtain ⟨x, rfl⟩ := ZMod.intCast_surjective y
      change (j.val * i⁻¹.val) * projection p i (x : ZMod (p ^ 2)) =
        projection p j (x : ZMod (p ^ 2))
      simp only [integerProjection, mul_assoc, Units.inv_mul_cancel_left]
    · constructor
      · rintro ⟨e, he, hq⟩
        obtain ⟨a, ha⟩ := ZMod.intCast_surjective (e 1)
        have h := DFunLike.congr_fun he (1 : ZMod p)
        change e (inclusion p (1 : ZMod p)) = inclusion p (1 : ZMod p) at h
        rw [← Int.cast_one, integerInclusion, mul_one] at h
        change e.toAddMonoidHom ((p : ℤ) : ZMod (p ^ 2)) = _ at h
        rw [addHomApplyInt, show e.toAddMonoidHom 1 = (a : ZMod (p ^ 2)) from ha.symm,
          zsmul_eq_mul, ← Int.cast_mul] at h
        have hd : (p : ℤ) ∣ a - 1 := by
          have hz : (((p : ℤ) * (a - 1) : ℤ) : ZMod (p ^ 2)) = 0 := by
            push_cast at h ⊢
            linear_combination h
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, pow_two] at hz
          exact (mul_dvd_mul_iff_left hp').mp hz
        have ha' : (a : ZMod p) = 1 := by
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) p).mpr hd
          push_cast at hz
          exact sub_eq_zero.mp hz
        have h := DFunLike.congr_fun hq (1 : ZMod (p ^ 2))
        change projection p j (e 1) = projection p i 1 at h
        rw [← ha, integerProjection, ha', mul_one] at h
        have hi := integerProjection p i (1 : ℤ)
        simp only [Int.cast_one, mul_one] at hi
        rw [hi] at h
        exact Units.ext h.symm
      · rintro rfl
        exact ⟨AddEquiv.refl _, rfl, rfl⟩
