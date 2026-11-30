import OMAStatements.S_mo_144873

open OMA.S_mo_144873 PowerSeries

private abbrev Residue (i : ℕ) := ZMod (2 ^ (i + 1))
private abbrev CoeffRing := (i : ℕ) → Residue i

private noncomputable def diagonal : PowerSeries CoeffRing :=
  PowerSeries.mk fun n i => if n = i then 1 else 0

-- Projection to coordinate i sends this series to X^i.
private theorem diagonal_regular : IsRegular diagonal := by
  have injective : Function.Injective (diagonal * ·) := by
    intro p q hpq
    ext n i
    let ev : CoeffRing →+* Residue i := Pi.evalRingHom Residue i
    have hdiag : PowerSeries.map ev diagonal = X ^ i := by
      ext m
      simp [diagonal, ev, coeff_map, coeff_mk, coeff_X_pow]
    have heq := congrArg (PowerSeries.map ev) hpq
    simp only [map_mul, hdiag] at heq
    have h' := congrArg (coeff n) (X_pow_mul_cancel heq)
    simpa [coeff_map, ev] using h'
  refine ⟨injective, ?_⟩
  intro p q hpq
  apply injective
  change diagonal * p = diagonal * q
  change p * diagonal = q * diagonal at hpq
  rwa [mul_comm diagonal p, mul_comm diagonal q]

private theorem two_powers_nonzero (n : ℕ) : (2 : CoeffRing) ^ n ≠ 0 := by
  intro h
  have h' : (2 : Residue n) ^ n = 0 := congrFun h n
  have hdvd : 2 ^ (n + 1) ∣ (2 : ℕ) ^ n :=
    (ZMod.natCast_eq_zero_iff _ _).mp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h')
  have hle := Nat.le_of_dvd (by positivity : 0 < (2 : ℕ) ^ n) hdvd
  rw [pow_succ] at hle
  have hpos : 0 < (2 : ℕ) ^ n := by positivity
  omega

-- The n-th coefficient is killed by the (n + 1)-st power of 2.
private theorem diagonal_killed :
    PowerSeries.map (algebraMap CoeffRing (Localization.Away (2 : CoeffRing))) diagonal = 0 := by
  ext n
  rw [coeff_map, map_zero, diagonal, coeff_mk]
  apply (IsLocalization.map_eq_zero_iff (Submonoid.powers (2 : CoeffRing)) _ _).2
  refine ⟨⟨2 ^ (n + 1), ⟨n + 1, rfl⟩⟩, ?_⟩
  funext i
  by_cases hi : n = i
  · subst i
    change (2 : Residue n) ^ (n + 1) * (if n = n then 1 else 0) = 0
    have hzero : (2 : Residue n) ^ (n + 1) = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ (n + 1))
    rw [hzero, zero_mul]
  · change (2 : Residue i) ^ (n + 1) * (if n = i then 1 else 0) = 0
    simp [hi]

private theorem injective_mul_image {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.FaithfullyFlat) {r : R} (hr : IsRegular r) :
    Function.Injective (f r * ·) := by
  letI : Algebra R S := f.toAlgebra
  haveI : Module.FaithfullyFlat R S := hf
  exact Module.Flat.isSMulRegular_of_isRegular (M := S) hr

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144873.main) := by
  intro h
  classical
  let f : Fin 2 → CoeffRing := fun i => if i = 0 then 1 else 2
  have hspan : Ideal.span (Set.range f) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, by simp [f]⟩) isUnit_one
  have hf₁ : f 1 = 2 := rfl
  have hf : (coverMap f).FaithfullyFlat := h CoeffRing 2 f hspan
  let Target := (i : Fin 2) → PowerSeries (Localization.Away (f i))
  have hreg := injective_mul_image (coverMap f) hf diagonal_regular
  let v : Target := fun i => if i = 1 then 1 else 0
  have hv : coverMap f diagonal * v = coverMap f diagonal * 0 := by
    rw [mul_zero]
    funext i
    by_cases hi : i = 1
    · subst i
      have hzero : coverMap f diagonal 1 = 0 := by
        change PowerSeries.map (algebraMap CoeffRing (Localization.Away (f 1))) diagonal = 0
        rw [hf₁]
        exact diagonal_killed
      change coverMap f diagonal 1 * v 1 = 0
      rw [hzero, zero_mul]
    · change (coverMap f diagonal i) * (if i = 1 then 1 else 0) = 0
      simp [hi]
  have h₁ : (1 : PowerSeries (Localization.Away (f 1))) = 0 := by
    simpa [v] using congrFun (hreg hv) (1 : Fin 2)
  rw [hf₁] at h₁
  have hsub : Subsingleton (Localization.Away (2 : CoeffRing)) :=
    subsingleton_of_zero_eq_one (congrArg constantCoeff h₁.symm)
  obtain ⟨n, hn⟩ :=
    (IsLocalization.subsingleton_iff (M := Submonoid.powers (2 : CoeffRing))
      (S := Localization.Away (2 : CoeffRing))).1 hsub
  exact two_powers_nonzero n hn
