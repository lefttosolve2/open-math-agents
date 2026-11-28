import OMAStatements.S_mo_346207

section

open OMA.S_mo_346207 Finset

private noncomputable def egfExp {R : Type*} [Field R] (t : R) : PowerSeries R :=
  PowerSeries.mk fun m => t ^ m / (m.factorial : R)

private lemma egfExp_zero {R : Type*} [Field R] : egfExp (0 : R) = 1 := by
  ext m
  cases m with
  | zero => simp [egfExp]
  | succ m => simp [egfExp]

private lemma egfExp_add {R : Type*} [Field R] [CharZero R] (a b : R) :
    egfExp a * egfExp b = egfExp (a + b) := by
  ext m
  rw [PowerSeries.coeff_mul]
  simp only [egfExp, PowerSeries.coeff_mk]
  have hm : (m.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [eq_div_iff hm, Finset.sum_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (a ^ i / (i.factorial : R) * (b ^ j / (j.factorial : R))) * (m.factorial : R))]
  rw [add_pow]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hi0 : (i.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hmi0 : ((m - i).factorial : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
  have hchoose : (m.choose i : R) * (i.factorial : R) * ((m - i).factorial : R) =
      (m.factorial : R) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
  rw [← hchoose, div_eq_mul_inv, div_eq_mul_inv]
  calc
    a ^ i * (i.factorial : R)⁻¹ * (b ^ (m - i) * ((m - i).factorial : R)⁻¹) *
        ((m.choose i : R) * (i.factorial : R) * ((m - i).factorial : R))
      = a ^ i * b ^ (m - i) * (m.choose i : R) *
          ((i.factorial : R)⁻¹ * (i.factorial : R)) *
          (((m - i).factorial : R)⁻¹ * ((m - i).factorial : R)) := by ring
    _ = a ^ i * b ^ (m - i) * (m.choose i : R) := by
          rw [inv_mul_cancel₀ hi0, inv_mul_cancel₀ hmi0, mul_one, mul_one]

private lemma prod_egfExp {R : Type*} [Field R] [CharZero R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (t : ι → R) :
    ∏ i ∈ s, egfExp (t i) = egfExp (∑ i ∈ s, t i) := by
  induction s using Finset.induction_on with
  | empty => simp [egfExp_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, egfExp_add]

theorem OMA.solution : type_of% @OMA.S_mo_346207.main := by
  intro R _ _ k x
  ext n m
  rw [doubleEGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_pow, map_sum]
  simp only [doubleEGF, PowerSeries.coeff_mk]
  have hn : (n.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [U, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_sum : ∑ i ∈ Finset.range k, a i = n := (Finset.mem_finsuppAntidiag.mp ha).1
  have hterm : ∀ i : ℕ,
      PowerSeries.mk (fun m => x ^ (a i * m) / ((a i).factorial * m.factorial)) =
        PowerSeries.C ((a i).factorial : R)⁻¹ * egfExp (x ^ (a i)) := by
    intro i
    ext j
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, egfExp]
    rw [pow_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, prod_egfExp, ← map_prod PowerSeries.C, Finset.prod_inv_distrib]
  rw [PowerSeries.coeff_C_mul, egfExp, PowerSeries.coeff_mk]
  have hprod_ne : (∏ i ∈ Finset.range k, ((a i).factorial : R)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a i))
  have hmult : (∏ i ∈ Finset.range k, ((a i).factorial : R)) *
      (Nat.multinomial (Finset.range k) a : R) = (n.factorial : R) := by
    have hspec := Nat.multinomial_spec (Finset.range k) a
    rw [ha_sum] at hspec
    exact_mod_cast hspec
  have hinv : (∏ i ∈ Finset.range k, ((a i).factorial : R))⁻¹ =
      (Nat.multinomial (Finset.range k) a : R) / (n.factorial : R) := by
    rw [eq_div_iff hn, ← hmult, ← mul_assoc, inv_mul_cancel₀ hprod_ne, one_mul]
  rw [hinv, div_mul_div_comm, div_eq_mul_inv]

end
