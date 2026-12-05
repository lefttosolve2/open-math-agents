import OMAStatements.S_mo_460424

open Complex Function ModularForm OMA.S_mo_460424
namespace OMA.X_mo_460424

private noncomputable def prodAll (q : ℂ) := ∏' n : ℕ, (1-q^(n+1))
private noncomputable def prodOdd (q : ℂ) := ∏' n : ℕ, (1-q^(2*n+1))

private lemma oddConv (q : ℂ) (hq : ‖q‖ < 1) : Multipliable (fun n : ℕ => 1-q^(2*n+1)) := by
  apply multipliable_one_add_of_summable (f := fun n : ℕ => -q^(2*n+1))
  simpa [Function.comp_def] using (summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective
    (by intro a b (h : 2*a+1 = 2*b+1); omega : Function.Injective (fun n : ℕ => 2*n+1))

private lemma splitProd (q : ℂ) (hq : ‖q‖ < 1) : prodAll q = prodOdd q * prodAll (q^2) := by
  let f (n : ℕ) := 1-q^(n+1)
  have he : Multipliable (fun n => f (2*n)) := oddConv q hq
  have hpow (n : ℕ) : f (2*n+1) = 1-(q^2)^(n+1) := by
    dsimp [f]; rw [← pow_mul]; congr 2 <;> omega
  have ho : Multipliable (fun n => f (2*n+1)) := by
    simp_rw [hpow]
    exact multipliable_one_sub_pow (by rw [norm_pow]; nlinarith [norm_nonneg q])
  have hh := (tprod_even_mul_odd he ho).symm
  simp_rw [hpow] at hh
  simpa [prodAll,prodOdd,f] using hh

private lemma prod_identity (q : ℂ) (hq : ‖q‖ < 1) :
    prodAll (-q)*prodAll q*prodAll ((q^2)^2) = (prodAll (q^2))^3 := by
  have hm : ‖-q‖ < 1 := by simpa using hq
  have hs : ‖q^2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have pair : prodOdd (-q) * prodOdd q = prodOdd (q^2) := by
    unfold prodOdd
    rw [← (oddConv (-q) hm).tprod_mul (oddConv q hq)]
    apply tprod_congr
    intro n
    have he : Odd (2*n+1) := ⟨n,rfl⟩
    rw [he.neg_pow, pow_right_comm]; ring
  have h₁ := splitProd (-q) hm
  rw [neg_sq] at h₁
  rw [h₁,splitProd q hq]
  calc _ = (prodOdd (-q)*prodOdd q)*prodAll ((q^2)^2)*(prodAll (q^2))^2 := by ring
       _ = _ := by rw [pair,← splitProd (q^2) hs]; ring

end OMA.X_mo_460424
open OMA.X_mo_460424
theorem OMA.solution : type_of% @OMA.S_mo_460424.main := by
  intro τ hτ
  let q := Periodic.qParam 1 (τ/2)
  have hq : ‖q‖ < 1 := Periodic.norm_qParam_lt_one (by norm_num)
    (by simpa using half_pos hτ)
  have hq₁ : Periodic.qParam 1 ((τ+1)/2) = -q := by
    simp only [Periodic.qParam,q,Complex.ofReal_one,div_one]
    rw [show 2*(Real.pi:ℂ)*I*((τ+1)/2) = 2*(Real.pi:ℂ)*I*(τ/2) + Real.pi*I by ring,
        Complex.exp_add,Complex.exp_pi_mul_I]; ring
  have hq₂ : Periodic.qParam 1 τ = q^2 := by
    simp only [Periodic.qParam,q,Complex.ofReal_one,div_one,← Complex.exp_nat_mul]
    congr 1; norm_num; ring
  have hq₄ : Periodic.qParam 1 (2*τ) = (q^2)^2 := by
    rw [← hq₂]; simp only [Periodic.qParam,Complex.ofReal_one,div_one,← Complex.exp_nat_mul]
    congr 1; norm_num; ring
  let d := Complex.exp (-(Real.pi*I)/24)
  have hp : d * Periodic.qParam 24 ((τ+1)/2) * Periodic.qParam 24 (τ/2) * Periodic.qParam 24 (2*τ) =
      (Periodic.qParam 24 τ)^3 := by
    simp only [d,Periodic.qParam,← Complex.exp_add,← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have he (z : ℂ) : ModularForm.eta z = Periodic.qParam 24 z * prodAll (Periodic.qParam 1 z) := rfl
  have ht : d * ModularForm.eta ((τ+1)/2) * ModularForm.eta (τ/2) * ModularForm.eta (2*τ) = (ModularForm.eta τ)^3 := by
    simp only [he,hq₁,hq₂,hq₄]
    calc _ = (d * Periodic.qParam 24 ((τ+1)/2) * Periodic.qParam 24 (τ/2) * Periodic.qParam 24 (2*τ)) *
          (prodAll (-q) * prodAll q * prodAll ((q^2)^2)) := by ring
         _ = _ := by rw [hp,prod_identity q hq]; ring
  have hne := eta_ne_zero (z := τ) hτ
  unfold weberF weberF1 weberF2
  change (d * _ / _) * (_ / _) * (_ * _ / _) = _
  field_simp [hne]
  rw [mul_comm τ 2]
  linear_combination ht
