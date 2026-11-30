import OMAStatements.S_arxiv_2203_11422

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11422.main := by
  intro p t m hp hp2 hm
  have hq : 0 < p ^ t := pos_of_ne_zero (pow_ne_zero _ hp.out.ne_zero)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hm' : (m : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hm h
  haveI : CharP (PowerSeries (ZMod p)) p :=
    charP_of_injective_ringHom (f := (C : ZMod p →+* PowerSeries (ZMod p))) C_injective p
  have h1 : ((1 : PowerSeries (ZMod p)) + X) ^ (p ^ t * m) - 1 =
      X ^ (p ^ t) * ∑ i ∈ Finset.range m, (1 + X ^ (p ^ t)) ^ i := by
    rw [pow_mul, add_pow_char_pow, one_pow, ← mul_geom_sum]
    ring
  have hg : (∑ i ∈ Finset.range m, ((1 : PowerSeries (ZMod p)) + X ^ (p ^ t)) ^ i).order = 0 := by
    apply order_zero_of_unit
    rw [isUnit_iff_constantCoeff]
    simp [hm']
  have hc : constantCoeff ((2 : PowerSeries (ZMod p)) + X) ≠ 0 := by
    have e2 : (2 : PowerSeries (ZMod p)) = C (2 : ZMod p) := (map_ofNat C 2).symm
    rw [e2, map_add, constantCoeff_C, constantCoeff_X, add_zero]
    exact h2
  have hi : ((2 : PowerSeries (ZMod p)) + X)⁻¹.order = 0 := by
    apply order_zero_of_unit
    exact IsUnit.of_mul_eq_one _ (PowerSeries.inv_mul_cancel _ hc)
  have key : (OMA.S_arxiv_2203_11422.reducedAlexander p (p ^ t * m)).order = ((p ^ t : ℕ) : ℕ∞) := by
    unfold OMA.S_arxiv_2203_11422.reducedAlexander
    rw [order_neg, h1, order_mul, order_mul, hg, hi, order_X_pow]
    simp
  refine ⟨?_, key⟩
  intro h0
  rw [h0, order_zero] at key
  exact ENat.top_ne_natCast _ key
