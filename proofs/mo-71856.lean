import OMAStatements.S_mo_71856

open scoped BigOperators
open Filter Topology

private lemma bernoulli_six_val : bernoulli 6 = (1 / 42 : ℚ) := by
  have h1 : bernoulli 1 = (-1 / 2 : ℚ) := bernoulli_one
  have h2 : bernoulli 2 = (1 / 6 : ℚ) := by
    have hs := sum_bernoulli 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      bernoulli_zero, h1] at hs
    rw [show Nat.choose 3 0 = 1 by decide, show Nat.choose 3 1 = 3 by decide,
      show Nat.choose 3 2 = 3 by decide] at hs
    push_cast at hs
    linarith
  have h3 : bernoulli 3 = 0 := by
    have hs := sum_bernoulli 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      bernoulli_zero, h1, h2] at hs
    rw [show Nat.choose 4 0 = 1 by decide, show Nat.choose 4 1 = 4 by decide,
      show Nat.choose 4 2 = 6 by decide, show Nat.choose 4 3 = 4 by decide] at hs
    push_cast at hs
    linarith
  have h4 : bernoulli 4 = -(1 / 30 : ℚ) := by
    have hs := sum_bernoulli 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      bernoulli_zero, h1, h2, h3] at hs
    rw [show Nat.choose 5 0 = 1 by decide, show Nat.choose 5 1 = 5 by decide,
      show Nat.choose 5 2 = 10 by decide, show Nat.choose 5 3 = 10 by decide,
      show Nat.choose 5 4 = 5 by decide] at hs
    push_cast at hs
    linarith
  have h5 : bernoulli 5 = 0 := by
    have hs := sum_bernoulli 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      bernoulli_zero, h1, h2, h3, h4] at hs
    rw [show Nat.choose 6 0 = 1 by decide, show Nat.choose 6 1 = 6 by decide,
      show Nat.choose 6 2 = 15 by decide, show Nat.choose 6 3 = 20 by decide,
      show Nat.choose 6 4 = 15 by decide, show Nat.choose 6 5 = 6 by decide] at hs
    push_cast at hs
    linarith
  have hs := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, h1, h2, h3, h4, h5] at hs
  rw [show Nat.choose 7 0 = 1 by decide, show Nat.choose 7 1 = 7 by decide,
    show Nat.choose 7 2 = 21 by decide, show Nat.choose 7 3 = 35 by decide,
    show Nat.choose 7 4 = 35 by decide, show Nat.choose 7 5 = 21 by decide,
    show Nat.choose 7 6 = 7 by decide] at hs
  push_cast at hs
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_71856.main := by
  have h2 : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two
  have h6 : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
    have hz := riemannZeta_two_mul_nat (k := 3) (by decide)
    norm_num [Nat.factorial, bernoulli_six_val] at hz
    convert hz using 1
    ring
  have hp2 : HasProd (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-2 : ℂ))⁻¹) (riemannZeta 2) := by
    simpa using riemannZeta_eulerProduct_hasProd (s := (2 : ℂ)) (by norm_num)
  have hp3 : HasProd (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-3 : ℂ))⁻¹) (riemannZeta 3) := by
    simpa using riemannZeta_eulerProduct_hasProd (s := (3 : ℂ)) (by norm_num)
  have hp6 : HasProd (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-6 : ℂ))⁻¹) (riemannZeta 6) := by
    simpa using riemannZeta_eulerProduct_hasProd (s := (6 : ℂ)) (by norm_num)
  have hz6ne : riemannZeta 6 ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have hp6_inv : HasProd (fun p : Nat.Primes => 1 - (p : ℂ) ^ (-6 : ℂ)) (riemannZeta 6)⁻¹ := by
    change Tendsto (fun s : Finset Nat.Primes => ∏ p ∈ s, (1 - (p : ℂ) ^ (-6 : ℂ))) atTop
      (𝓝 (riemannZeta 6)⁻¹)
    have hinv : Tendsto (fun s : Finset Nat.Primes => (∏ p ∈ s, (1 - (p : ℂ) ^ (-6 : ℂ))⁻¹)⁻¹)
        atTop (𝓝 (riemannZeta 6)⁻¹) := Filter.Tendsto.inv₀ hp6 hz6ne
    refine hinv.congr fun s => ?_
    simp [Finset.prod_inv_distrib]
  have hp_prod :
      HasProd (fun p : Nat.Primes => 1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2))
        (riemannZeta 3 * (riemannZeta 6)⁻¹ * riemannZeta 2) := by
    change Tendsto (fun s : Finset Nat.Primes => ∏ p ∈ s, (1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2)))
      atTop (𝓝 (riemannZeta 3 * (riemannZeta 6)⁻¹ * riemannZeta 2))
    have hmul : Tendsto (fun s : Finset Nat.Primes =>
        (∏ p ∈ s, (1 - (p : ℂ) ^ (-3 : ℂ))⁻¹) *
        (∏ p ∈ s, (1 - (p : ℂ) ^ (-6 : ℂ))) *
        (∏ p ∈ s, (1 - (p : ℂ) ^ (-2 : ℂ))⁻¹)) atTop
        (𝓝 (riemannZeta 3 * (riemannZeta 6)⁻¹ * riemannZeta 2)) :=
      Filter.Tendsto.mul (Filter.Tendsto.mul hp3 hp6_inv) hp2
    refine hmul.congr fun s => ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp_ge2 : (2 : ℕ) ≤ p.1 := p.2.two_le
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p.1 ≠ 0)
    have hp1 : (p : ℂ) ≠ 1 := by exact_mod_cast (by omega : p.1 ≠ 1)
    have hp2_ne : (p : ℂ) ^ 2 ≠ 1 := by
      have hgt : (1 : ℕ) < p.1 ^ 2 := by nlinarith
      intro heq
      have : p.1 ^ 2 = 1 := by exact_mod_cast heq
      omega
    have hgt3 : (1 : ℕ) < p.1 ^ 3 := by
      have hp3_eq : p.1 ^ 3 = p.1 * p.1 * p.1 := by ring
      nlinarith
    have hp3_ne : (p : ℂ) ^ 3 ≠ 1 := by
      intro heq
      have : p.1 ^ 3 = 1 := by exact_mod_cast heq
      omega
    have hgt6 : (1 : ℕ) < p.1 ^ 6 := by
      have hp6_eq : p.1 ^ 6 = (p.1 ^ 3) ^ 2 := by ring
      nlinarith
    have hp6_ne : (p : ℂ) ^ 6 ≠ 1 := by
      intro heq
      have : p.1 ^ 6 = 1 := by exact_mod_cast heq
      omega
    have hneg2 : (p : ℂ) ^ (-2 : ℂ) = ((p : ℂ) ^ 2)⁻¹ := by
      rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
    have hneg3 : (p : ℂ) ^ (-3 : ℂ) = ((p : ℂ) ^ 3)⁻¹ := by
      rw [show (-3 : ℂ) = -((3 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
    have hneg6 : (p : ℂ) ^ (-6 : ℂ) = ((p : ℂ) ^ 6)⁻¹ := by
      rw [show (-6 : ℂ) = -((6 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
    rw [hneg2, hneg3, hneg6]
    have hsub0 : (p : ℂ) - (p : ℂ) ^ 2 ≠ 0 := fun h => hp1 (by
      have : (p : ℂ) * (1 - (p : ℂ)) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hp0
      · linear_combination -h')
    have h1m2 : 1 - ((p : ℂ) ^ 2)⁻¹ ≠ 0 := fun h => hp2_ne (by
      rw [sub_eq_zero] at h
      simpa using congrArg Inv.inv h.symm)
    have h1m3 : 1 - ((p : ℂ) ^ 3)⁻¹ ≠ 0 := fun h => hp3_ne (by
      rw [sub_eq_zero] at h
      simpa using congrArg Inv.inv h.symm)
    field_simp
    ring
  rw [hp_prod.tprod_eq, h2, h6]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring
