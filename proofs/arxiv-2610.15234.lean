import OMAStatements.S_arxiv_2610_15234

open scoped BigOperators

namespace OMA.S_arxiv_2610_15234

lemma choose_mul_factorial_product (a : ℚ) (n : ℕ) :
    (n.factorial : ℚ) * Ring.choose a n = ∏ i ∈ Finset.range n, (a - (i : ℚ)) := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    ← Polynomial.aeval_eq_smeval, Polynomial.aeval_def,
    ← Polynomial.eval_map, descPochhammer_map, descPochhammer_eval_eq_prod_range]

lemma choose_num_div (a : ℚ) (n : ℕ) :
    Ring.choose a n =
      Rat.divInt (∏ i ∈ Finset.range n, (a.num - (a.den : ℤ) * (i : ℤ)))
        (a.den ^ n * n.factorial : ℕ) := by
  have hb : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
  have ha : a * (a.den : ℚ) = a.num := ((div_eq_iff hb).mp a.num_div_den).symm
  have hden : (a.den : ℚ) ^ n * (n.factorial : ℚ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hb) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have hprod : (∏ i ∈ Finset.range n, (a.den : ℚ) * (a - (i : ℚ))) =
      (a.den : ℚ) ^ n * ∏ i ∈ Finset.range n, (a - (i : ℚ)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [Rat.divInt_eq_div, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, eq_div_iff hden, mul_comm,
    mul_assoc, choose_mul_factorial_product, ← hprod, Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, mul_sub, mul_comm (a.den : ℚ) a, ha]

lemma dvd_scaled_falling (A : ℤ) (b n k : ℕ) [NeZero k]
    (hbk : b.Coprime k) (hk : k ∣ n.factorial) :
    (k : ℤ) ∣ ∏ i ∈ Finset.range n, (A - (b : ℤ) * (i : ℤ)) := by
  -- Choose a natural representative for A divided by b modulo k.
  let u := ZMod.unitOfCoprime b hbk
  let x : ZMod k := (↑(u⁻¹) : ZMod k) * (A : ZMod k)
  have hx : (b : ZMod k) * (x.val : ZMod k) = (A : ZMod k) := by
    rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime b hbk]
    change (u : ZMod k) * ((↑(u⁻¹) : ZMod k) * (A : ZMod k)) = _
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hfall : (k : ℤ) ∣ ∏ i ∈ Finset.range n, ((x.val : ℤ) - (i : ℤ)) := by
    rw [← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial]
    exact Int.natCast_dvd_natCast.mpr (hk.trans (Nat.factorial_dvd_descFactorial _ _))
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hfall ⊢
  simp only [Int.cast_prod, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hfall ⊢
  rw [← hx]
  simp only [← mul_sub, Finset.prod_mul_distrib, hfall, mul_zero]

end OMA.S_arxiv_2610_15234

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15234.main := by
  intro p hp a n hb
  -- Split the factorial into its p-power part and its prime-to-p cofactor.
  let k := ordProj[p] n.factorial
  let c := ordCompl[p] n.factorial
  have hk : k ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hbk : a.den.Coprime k := ((hp.out.coprime_iff_not_dvd.mpr hb).symm).pow_right _
  obtain ⟨q, hq⟩ :=
    @OMA.S_arxiv_2610_15234.dvd_scaled_falling a.num a.den n k ⟨hk⟩ hbk (Nat.ordProj_dvd _ _)
  have hf : k * c = n.factorial := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hden : a.den ^ n * n.factorial = k * (a.den ^ n * c) := by
    rw [← hf, mul_left_comm]
  have hchoose : Ring.choose a n = Rat.divInt q (a.den ^ n * c : ℕ) := by
    rw [OMA.S_arxiv_2610_15234.choose_num_div, hq, hden, Int.natCast_mul, mul_comm (k : ℤ) q,
      mul_comm (k : ℤ) ((a.den ^ n * c : ℕ) : ℤ),
      Rat.divInt_mul_right (Int.natCast_ne_zero.mpr hk)]
  have hd : (Ring.choose a n).den ∣ a.den ^ n * c := by
    rw [hchoose]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  exact fun h => hp.out.not_dvd_mul (fun hpow => hb (hp.out.dvd_of_dvd_pow hpow))
    (Nat.not_dvd_ordCompl hp.out n.factorial_ne_zero) (h.trans hd)
