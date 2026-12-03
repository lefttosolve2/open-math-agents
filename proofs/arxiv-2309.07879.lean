import OMAStatements.S_arxiv_2309_07879

open OMA.S_arxiv_2309_07879

namespace OMA.X_arxiv_2309_07879

private theorem silver_good (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) :
    0 < nextSilver z ∧ nextSilver z ≤ 1 ∧
      (1-nextSilver z)/(1+nextSilver z) ≤ ((1-z)/(1+z))^2 := by
  let t := 1-z
  let r := Real.sqrt (1+t^2)
  let w := z*(t+r)
  have ht : 0 ≤ t := sub_nonneg.mpr hz'
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r := by nlinarith [sq_nonneg t]
  have hr2 : r ≤ 1+t^2 := by
    have he := mul_nonneg hr (sub_nonneg.mpr hr1)
    nlinarith
  have hw0 : 0 < w := mul_pos hz (by linarith)
  have he (y : ℝ) : z+y-z*y = 1-(1-z)*(1-y) := by ring
  have hright : 0 ≤ 1-z*t := by
    have := mul_le_mul_of_nonneg_right hz' ht
    dsimp [t] at this ⊢
    linarith
  have hw1 : w ≤ 1 := by
    have hsq : (z*r)^2 ≤ (1-z*t)^2 := by
      rw [mul_pow,hs]
      unfold t
      nlinarith [sq_nonneg (1-z)]
    have hzr := (sq_le_sq₀ (mul_nonneg hz.le hr) hright).mp hsq
    unfold w
    nlinarith
  have hrz : 0 ≤ 1+z^2-z*(r+1) := by
    have hrr := mul_le_mul_of_nonneg_left hr2 hz.le
    have ht2 := mul_le_mul_of_nonneg_right hz' (sq_nonneg t)
    unfold t at hrr ht2
    nlinarith
  have hprod := mul_nonneg (sub_nonneg.mpr hr1) hrz
  have hlow : 2*z ≤ w*(1+z^2) := by
    have hcalc : (t+r)*(1+z^2)-2 = (r-1)*(1+z^2-z*(r+1)) := by
      dsimp [t] at hs ⊢
      linear_combination z*hs
    have hh : 0 ≤ (t+r)*(1+z^2)-2 := hcalc.symm ▸ hprod
    have hh' := mul_nonneg hz.le hh
    unfold w
    nlinarith
  change 0 < w ∧ w ≤ 1 ∧ _
  refine ⟨hw0,hw1,?_⟩
  change (1-w)/(1+w) ≤ ((1-z)/(1+z))^2
  rw [div_pow]
  have hw1p : 0 < 1+w := by positivity
  have hz1p : 0 < (1+z)^2 := by positivity
  apply (div_le_div_iff₀ hw1p hz1p).mpr
  nlinarith

end OMA.X_arxiv_2309_07879

open OMA.X_arxiv_2309_07879 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07879.main := by
  intro κ hκ i
  have hκ' : 0 < κ := by linarith
  have hgood (j : ℕ) : 0 < silver κ j ∧ silver κ j ≤ 1 := by
    induction j with
    | zero => exact ⟨one_div_pos.mpr hκ', (div_le_iff₀ hκ').mpr (by simpa using hκ)⟩
    | succ j ih => exact ⟨(silver_good _ ih.1 ih.2).1,(silver_good _ ih.1 ih.2).2.1⟩
  unfold rate
  rw [silver]
  have h := (silver_good _ (hgood i).1 (hgood i).2).2.2
  have hn : 0 ≤ (1-nextSilver (silver κ i))/(1+nextSilver (silver κ i)) := by
    have he := silver_good _ (hgood i).1 (hgood i).2
    exact div_nonneg (sub_nonneg.mpr he.2.1) (by linarith [he.1])
  exact pow_le_pow_left₀ hn h _
