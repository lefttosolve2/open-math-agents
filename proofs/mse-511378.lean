import OMAStatements.S_mse_511378

open OMA.S_mse_511378

theorem OMA.solution : type_of% @OMA.S_mse_511378.main := by
  let f (n : ℕ) : ℝ := 1/((n:ℝ)+1)^3
  have hf : Summable f := by
    have h₀ : Summable (fun k : ℕ => 1/(k:ℝ)^3) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    simpa [f,Nat.cast_add] using (summable_nat_add_iff 1).mpr h₀
  have hlo : (6:ℝ)/5 < zetaThree := by
    calc
      _ < ∑ n ∈ Finset.range 20, f n := by norm_num [Finset.sum_range_succ,f]
      _ ≤ _ := hf.sum_le_tsum _ (fun n _ => by dsimp [f]; positivity)
  let g (n : ℕ) : ℝ := 1/((n:ℝ)+4)^2
  have hg : Summable g := by
    have h₀ : Summable (fun k : ℕ => 1/(k:ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    simpa [g,Nat.cast_add] using (summable_nat_add_iff 4).mpr h₀
  have hshift : Summable (fun n => g (n+1)) := (summable_nat_add_iff 1).mpr hg
  have hsum : (∑' n, (g n-g (n+1))/2) = 1/32 := by
    rw [tsum_div_const,hg.tsum_sub hshift]
    have h := hg.tsum_eq_zero_add
    norm_num [g] at h ⊢
    linarith
  have hcomp (n : ℕ) : f (n+4) ≤ (g n-g (n+1))/2 := by
    let t : ℝ := (n:ℝ)+4
    have ht : 0 < t := by dsimp [t]; positivity
    have he : ((n+4:ℕ):ℝ)+1 = t+1 := by push_cast [t]; ring
    have he' : ((n+1:ℕ):ℝ)+4 = t+1 := by push_cast [t]; ring
    simp only [f,g,he,he']
    change 1/(t+1)^3 ≤ (1/t^2-1/(t+1)^2)/2
    rw [show (1/t^2-1/(t+1)^2)/2 = (2*t+1)/(2*t^2*(t+1)^2) by
      field_simp <;> ring]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hm : 2*t^2 ≤ (2*t+1)*(t+1) := by nlinarith
    calc
      _ = (t+1)^2*(2*t^2) := by ring
      _ ≤ (t+1)^2*((2*t+1)*(t+1)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring
  have hup : zetaThree < (11:ℝ)/9 := by
    have hsf : Summable (fun n => f (n+4)) := (summable_nat_add_iff 4).mpr hf
    have hsg : Summable (fun n => (g n-g (n+1))/2) := (hg.sub hshift).div_const 2
    have htail := hsf.tsum_le_tsum hcomp hsg
    rw [hsum] at htail
    have hsplit := hf.sum_add_tsum_nat_add 4
    change _ + _ = zetaThree at hsplit
    rw [← hsplit]
    have hfinite : (∑ n ∈ Finset.range 4, f n) = (1+1/8+1/27+1/64:ℝ) := by
      norm_num [Finset.sum_range_succ,f]
    linarith only [hfinite,htail]
  refine ⟨hlo,hup,?_⟩
  intro a b hb hb' eq
  rw [eq] at hlo hup
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hL : (6:ℝ)*b < 5*a := by
    have e := (lt_div_iff₀ hbR).mp hlo
    linarith
  have hU : (9:ℝ)*a < 11*b := by
    have e := (div_lt_iff₀ hbR).mp hup
    linarith
  have hL' : (6:ℤ)*(b:ℤ) < 5*a := by exact_mod_cast hL
  have hU' : (9:ℤ)*a < 11*(b:ℤ) := by exact_mod_cast hU
  interval_cases b <;> norm_num at hL' hU' <;> omega