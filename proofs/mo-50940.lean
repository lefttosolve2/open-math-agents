import OMAStatements.S_mo_50940

open OMA.S_mo_50940

private lemma branch_delta (t : ℚˣ) :
    (branchModel 0 1 (-1) t).Δ = 64 * (t : ℚ) ^ 6 := by
  simp [branchModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma not_prime_mul_sq_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (u : ℚ) (h : (p : ℚ) = (q : ℚ) * u ^ 2) : False := by
  have h1 : (p : ℚ) * (u.den : ℚ) ^ 2 = (q : ℚ) * (u.num : ℚ) ^ 2 := by
    have hden : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
    have hu : u = (u.num : ℚ) / (u.den : ℚ) := (Rat.num_div_den u).symm
    rw [hu, div_pow] at h
    field_simp [hden] at h
    linarith
  have h2 : (p : ℤ) * (u.den : ℤ) ^ 2 = (q : ℤ) * u.num ^ 2 := by
    exact_mod_cast h1
  have h3 : p * u.den ^ 2 = q * u.num.natAbs ^ 2 := by
    zify
    simpa [sq_abs] using h2
  have hdvd1 : p ∣ q * u.num.natAbs ^ 2 := ⟨u.den ^ 2, h3.symm⟩
  have hnpq : ¬ p ∣ q := fun hdiv => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdiv)
  have hdvd_num_sq : p ∣ u.num.natAbs ^ 2 := (hp.dvd_mul.mp hdvd1).resolve_left hnpq
  have hdvd_num : p ∣ u.num.natAbs := hp.dvd_of_dvd_pow hdvd_num_sq
  have ⟨k, hk⟩ := hdvd_num
  have h4 : p * u.den ^ 2 = p * (q * p * k ^ 2) := by
    calc
      p * u.den ^ 2 = q * (p * k) ^ 2 := by rw [← hk]; exact h3
      _ = p * (q * p * k ^ 2) := by ring
  have h5 : u.den ^ 2 = q * p * k ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos h4
  have hdvd_den_sq : p ∣ u.den ^ 2 := ⟨q * k ^ 2, by rw [h5]; ring⟩
  have hdvd_den : p ∣ u.den := hp.dvd_of_dvd_pow hdvd_den_sq
  have hcop : Nat.Coprime u.num.natAbs u.den := u.reduced
  have hdvd_one : p ∣ 1 := hcop ▸ Nat.dvd_gcd ⟨k, hk⟩ hdvd_den
  exact hp.not_dvd_one hdvd_one

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50940.main) := by
  intro hmain
  have hfin : (fixedBranchClasses 0 1 (-1)).Finite :=
    hmain 0 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  let tOf : Nat.Primes → ℚˣ := fun p => Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr p.prop.ne_zero)
  let f : Nat.Primes → CurveClass := fun p => curveClass (branchModel 0 1 (-1) (tOf p))
  have hmem : ∀ p : Nat.Primes, f p ∈ fixedBranchClasses 0 1 (-1) := by
    intro p
    refine ⟨tOf p, ?_, rfl⟩
    rw [WeierstrassCurve.isElliptic_iff, branch_delta]
    refine isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 6 ?_))
    exact (tOf p).ne_zero
  have hinj : Function.Injective f := by
    intro p q hpq
    have horb : MulAction.orbitRel (WeierstrassCurve.VariableChange ℚ) (WeierstrassCurve ℚ)
        (branchModel 0 1 (-1) (tOf p)) (branchModel 0 1 (-1) (tOf q)) :=
      Quotient.exact hpq
    rcases horb with ⟨C, hC⟩
    dsimp at hC
    have hΔ : (C • branchModel 0 1 (-1) (tOf q)).Δ = (branchModel 0 1 (-1) (tOf p)).Δ := by
      rw [hC]
    rw [WeierstrassCurve.variableChange_Δ, branch_delta, branch_delta] at hΔ
    by_contra hpq_ne
    have hpq_nat : (p : ℕ) ≠ (q : ℕ) := fun h => hpq_ne (Subtype.ext h)
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr p.prop.pos
    have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr q.prop.pos
    have hpow : ((p : ℚ) / (q : ℚ)) ^ 6 = ((C.u⁻¹ : ℚ) ^ 2) ^ 6 := by
      have hq0 : (q : ℚ) ≠ 0 := hq_pos.ne'
      have hu0 : (C.u : ℚ) ≠ 0 := C.u.ne_zero
      have h64 : (C.u : ℚ)⁻¹ ^ 12 * (64 * (q : ℚ) ^ 6) = 64 * (p : ℚ) ^ 6 := by
        simpa [tOf] using hΔ
      field_simp [hq0, hu0] at h64 ⊢
      linarith
    have hpow_eq : (p : ℚ) / (q : ℚ) = (C.u⁻¹ : ℚ) ^ 2 := by
      refine (pow_left_inj₀ (div_pos hp_pos hq_pos).le (sq_nonneg _) (by norm_num)).mp hpow
    have hmul : (p : ℚ) = (q : ℚ) * (C.u⁻¹ : ℚ) ^ 2 := by
      have hq0 : (q : ℚ) ≠ 0 := hq_pos.ne'
      field_simp [hq0] at hpow_eq ⊢
      linarith
    exact not_prime_mul_sq_eq p.prop q.prop hpq_nat (C.u⁻¹ : ℚ) hmul
  have hinf : Set.Infinite (Set.range f) := Set.infinite_range_of_injective hinj
  have hsub : Set.range f ⊆ fixedBranchClasses 0 1 (-1) := by
    rintro _ ⟨p, rfl⟩
    exact hmem p
  exact hinf (hfin.subset hsub)
