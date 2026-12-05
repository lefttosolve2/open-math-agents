import OMAStatements.S_mo_386836

open OMA.S_mo_386836

theorem OMA.solution : type_of% @OMA.S_mo_386836.main := by
  intro p ℓ hp hℓ hne
  let E := RatFunc (ZMod p)
  let k := Constants p
  let K := FunctionField p
  let i := algebraMap E k
  let j := algebraMap k K
  let s : E := RatFunc.X
  have hs : s ≠ 0 := RatFunc.X_ne_zero
  have his : i s ≠ 0 := by simpa only [map_zero] using i.injective.ne hs
  have hjs : j (i s) ≠ 0 := by simpa only [map_zero] using j.injective.ne his
  have hℓunit : IsUnit (ℓ : K) := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hdiv : p ∣ ℓ := (CharP.cast_eq_zero_iff K p ℓ).mp hz
    have hp1 := hp.out.ne_one
    exact hne (((Nat.dvd_prime hℓ).mp hdiv).resolve_left hp1).symm
  refine ⟨inferInstance, hℓunit, Units.mk0 (j (i s)) hjs, ?_, ?_⟩
  · intro n
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (i s) (pow_pos hℓ.pos n)
    have hr0 : r ≠ 0 := by
      intro hz
      have he : 0 < ℓ ^ n := pow_pos hℓ.pos n
      rw [hz, zero_pow (ne_of_gt he)] at hr
      exact his hr.symm
    have hjr : j r ≠ 0 := by simpa only [map_zero] using j.injective.ne hr0
    refine ⟨Units.mk0 (j r) hjr, ?_⟩
    apply Units.ext
    change j r ^ (ℓ ^ n) = j (i s)
    rw [← map_pow, hr]
  · intro m hm hu
    have hu' : j (i s) ^ m = (1 : K) := congrArg Units.val hu
    have hsm : s ^ m = 1 := i.injective (j.injective (by simpa only [map_pow, map_one] using hu'))
    have hz : Polynomial.aeval s ((Polynomial.X : Polynomial (ZMod p)) ^ m - Polynomial.C 1) = 0 := by
      simp [hsm]
    have hpz := (transcendental_iff.mp (RatFunc.transcendental_X (K := ZMod p))) _ hz
    exact Polynomial.X_pow_sub_C_ne_zero hm 1 hpz
