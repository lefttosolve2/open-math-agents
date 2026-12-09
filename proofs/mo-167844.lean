import OMAStatements.S_mo_167844

namespace OMA.Mo167844

private abbrev R := ℚ × ZMod 2
private def leftId : R := (1, 0)
private def rightId : R := (0, 1)
private def half : R := (1/2, 0)

private theorem two_mod_two : (2 : ZMod 2) = 0 := ZMod.natCast_self 2

private theorem agree_integer {S : Type} [CommSemiring S] (f g : R →+* S) (a : ℤ) :
    f (a : R) = g (a : R) := by
  cases a with
  | ofNat n => simp
  | negSucc n =>
    let b : R := ((n + 1 : ℕ) : R)
    let x : R := (Int.negSucc n : ℤ)
    have hx : x + b = 0 := by simp [x, b, Int.cast_negSucc]
    have hf : f x + f b = 0 := by simpa using congrArg f hx
    have hg : g x + g b = 0 := by simpa using congrArg g hx
    have hab : f b = g b := by simp [b]
    change f x = g x
    calc
      f x = f x + (g b + g x) := by rw [add_comm (g b), hg, add_zero]
      _ = (f x + f b) + g x := by rw [← add_assoc, hab]
      _ = g x := by rw [hf, zero_add]

private theorem epi_initial (S : Type) [CommSemiring S] (f g : R →+* S) : f = g := by
  have hhalf : half * ((2 : ℕ) : R) = leftId := by
    apply Prod.ext
    · change (1/2 : ℚ) * 2 = 1
      norm_num
    · change (0 : ZMod 2) * 2 = 0
      simp
  have htwo : ((2 : ℕ) : R) * leftId = ((2 : ℕ) : R) := by
    apply Prod.ext
    · change (2 : ℚ) * 1 = 2
      simp
    · change (2 : ZMod 2) * 0 = 2
      rw [mul_zero, two_mod_two]
  have hsum : leftId + rightId = 1 := by simp [leftId, rightId, Prod.ext_iff]
  have horth : leftId * rightId = 0 := by simp [leftId, rightId, Prod.ext_iff]
  have hleftMul (u v : R →+* S) : u leftId * v leftId = u leftId := by
    have hu : u ((2 : ℕ) : R) = ((2 : ℕ) : S) := map_natCast u 2
    have hv : v ((2 : ℕ) : R) = ((2 : ℕ) : S) := map_natCast v 2
    have h₁ : u half * ((2 : ℕ) : S) = u leftId := by simpa only [map_mul, hu] using congrArg u hhalf
    have h₂ : ((2 : ℕ) : S) * v leftId = ((2 : ℕ) : S) := by simpa only [map_mul, hv] using congrArg v htwo
    rw [← h₁, mul_assoc, h₂]
  have hleft : f leftId = g leftId := by
    rw [← hleftMul f g, mul_comm, hleftMul g f]
  have hrightMul (u v : R →+* S) (h : u leftId = v leftId) :
      u rightId * v rightId = u rightId := by
    have huv : v leftId + v rightId = 1 := by simpa using congrArg v hsum
    have hz : u rightId * v leftId = 0 := by
      rw [← h, ← map_mul, mul_comm, horth, map_zero]
    calc
      u rightId * v rightId = u rightId * (v leftId + v rightId) := by
        rw [mul_add, hz, zero_add]
      _ = u rightId := by rw [huv, mul_one]
  have hright : f rightId = g rightId := by
    rw [← hrightMul f g hleft, mul_comm, hrightMul g f hleft.symm]
  have rat_part (q : ℚ) : f (q, 0) = g (q, 0) := by
    let y : R := (q, 0)
    let z : R := ((q.den : ℚ)⁻¹, 0)
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hy : y * leftId = y := by simp [y, leftId]
    have hz : (q.den : R) * z = leftId := by
      simp [z, leftId, Prod.ext_iff, hd]
    have fraction : y * (q.den : R) = (q.num : R) * leftId := by
      apply Prod.ext
      · change q * (q.den : ℚ) = (q.num : ℚ) * 1
        rw [mul_one]
        exact (eq_div_iff hd).mp (Rat.num_div_den q).symm
      · simp [y, leftId]
    have hden : (q.den : S) * f z = f leftId := by simpa using congrArg f hz
    have hnum (u : R →+* S) : u y * (q.den : S) = u (q.num : R) * u leftId := by
      simpa using congrArg u fraction
    change f y = g y
    calc
      f y = (f y * (q.den : S)) * f z := by rw [mul_assoc, hden, ← map_mul, hy]
      _ = (g y * (q.den : S)) * f z := by
        rw [hnum f, hnum g, hleft, agree_integer f g]
      _ = g y := by rw [mul_assoc, hden, hleft, ← map_mul, hy]
  have mod_part (b : ZMod 2) : f (0, b) = g (0, b) := by
    have hb : (b.val : R) * rightId = (0, b) := by
      simp [rightId, Prod.ext_iff]
    rw [← hb, map_mul, map_mul, map_natCast, map_natCast, hright]
  ext p
  obtain ⟨q, b⟩ := p
  have h : ((q, 0) : R) + (0, b) = (q, b) := by simp
  rw [← h, map_add, map_add, rat_part, mod_part]

private theorem half_not_fraction (a b : ℤ) (hb : IsUnit (b : R))
    (h : half * (b : R) = (a : R)) : False := by
  have hq : (1/2 : ℚ) * (b : ℚ) = (a : ℚ) := congrArg Prod.fst h
  have hq' : (b : ℚ) = 2 * (a : ℚ) := by linarith
  have hi : b = 2 * a := by exact_mod_cast hq'
  have hmod : (b : ZMod 2) = 0 := by
    rw [hi, Int.cast_mul]
    change (2 : ZMod 2) * (a : ZMod 2) = 0
    rw [two_mod_two, zero_mul]
  have hu : IsUnit (b : ZMod 2) := by
    simpa using hb.map (RingHom.snd ℚ (ZMod 2))
  exact (isUnit_iff_ne_zero.mp hu) hmod

private theorem no_nat_localization_quotient (M : Submonoid ℕ) (f : Localization M →+* R) :
    ¬ Function.Surjective f := by
  intro hs
  obtain ⟨z, hz⟩ := hs half
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj M z
  have hb : IsUnit ((b : ℕ) : R) := by
    simpa using (IsLocalization.map_units (Localization M) b).map f
  have h : half * ((b : ℕ) : R) = (a : R) := by
    simpa [hz] using congrArg f hab
  exact half_not_fraction (a : ℤ) ((b : ℕ) : ℤ) (by simpa using hb) (by simpa using h)

private theorem no_int_localization_quotient (M : Submonoid ℤ) (f : Localization M →+* R) :
    ¬ Function.Surjective f := by
  intro hs
  obtain ⟨z, hz⟩ := hs half
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj M z
  have hb : IsUnit ((b : ℤ) : R) := by
    simpa using (IsLocalization.map_units (Localization M) b).map f
  have h : half * ((b : ℤ) : R) = (a : R) := by
    simpa [hz] using congrArg f hab
  exact half_not_fraction a b hb h

end OMA.Mo167844

open OMA.Mo167844 in
theorem OMA.solution : type_of% @OMA.S_mo_167844.main :=
  ⟨epi_initial, no_nat_localization_quotient, no_int_localization_quotient⟩
