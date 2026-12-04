import OMAStatements.S_arxiv_2004_14497

namespace OMA.X_arxiv_2004_14497

open OMA.S_arxiv_2004_14497 Filter MeasureTheory

private theorem weightMass_nonneg {n : ℕ} (w : Fin n → ℝ) : 0 ≤ weightMass w := by
  unfold weightMass
  positivity

private theorem weightedNorm_nonneg {n : ℕ} (w u : Fin n → ℝ) (p : ℝ) :
    0 ≤ weightedNorm w u p := by
  unfold weightedNorm
  positivity [weightMass_nonneg w]

private theorem normalized_bound {n : ℕ} (w u v : Fin n → ℝ) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    |∑ i, w i * (u i * v i)| ≤ weightMass w * weightedNorm w u p * weightedNorm w v q := by
  let M := weightMass w
  have hM : 0 ≤ M := weightMass_nonneg w
  by_cases hz : M = 0
  · have hall (i : Fin n) : w i = 0 := by
      have hi : |w i| ≤ M :=
        Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)
      exact abs_eq_zero.mp (le_antisymm (hi.trans_eq hz) (abs_nonneg _))
    simp [hall, show weightMass w = 0 from hz]
  have hp : p ≠ 0 := hpq.pos.ne'
  have hq : q ≠ 0 := hpq.symm.pos.ne'
  let t : Fin n → ℝ := fun i => |w i| / M
  have ht (i : Fin n) : 0 ≤ t i := div_nonneg (abs_nonneg _) hM
  let a (i : Fin n) := t i ^ (1/p) * |u i|
  let b (i : Fin n) := t i ^ (1/q) * |v i|
  have ha (i : Fin n) : 0 ≤ a i := by dsimp [a]; positivity [ht i]
  have hb (i : Fin n) : 0 ≤ b i := by dsimp [b]; positivity [ht i]
  have hab (i : Fin n) : a i * b i = t i * (|u i| * |v i|) := by
    dsimp [a,b]
    rw [mul_mul_mul_comm, ← Real.rpow_add' (ht i) (by positivity [hpq.pos, hpq.symm.pos]),
      one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
  have hpower (x : ℝ) (hx : 0 ≤ x) (r : ℝ) (hr : r ≠ 0) (i : Fin n) :
      (t i ^ (1/r) * x) ^ r = t i * x^r := by
    rw [Real.mul_rpow (Real.rpow_nonneg (ht i) _) hx, ← Real.rpow_mul (ht i),
      one_div_mul_cancel hr, Real.rpow_one]
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (Finset.univ : Finset (Fin n)))
    hpq (fun i _ => ha i) (fun i _ => hb i)
  simp_rw [hab, a, b, hpower _ (abs_nonneg _) p hp, hpower _ (abs_nonneg _) q hq] at hhold
  change (∑ i, t i * (|u i| * |v i|)) ≤ weightedNorm w u p * weightedNorm w v q at hhold
  calc
    |∑ i, w i * (u i*v i)| ≤ ∑ i, |w i * (u i*v i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = M * ∑ i, t i * (|u i| * |v i|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_mul, ← mul_assoc]
      dsimp [t]
      field_simp [hz] <;> ring
    _ ≤ M * weightedNorm w u p * weightedNorm w v q := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hhold hM

theorem result : type_of% @OMA.S_arxiv_2004_14497.main := by
  intro Ω _ μ _ c w u v p q hpq hO ε hε
  obtain ⟨C,hC,h⟩ := hO ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  refine (measure_mono ?_).trans hn
  intro ω hω
  change C * |c n| < |weightMass (w n ω)|
  by_contra! hh
  let U := weightedNorm (w n ω) (u n ω) p
  let V := weightedNorm (w n ω) (v n ω) q
  have hU : 0 ≤ U := weightedNorm_nonneg _ _ _
  have hV : 0 ≤ V := weightedNorm_nonneg _ _ _
  rw [abs_of_nonneg (weightMass_nonneg _)] at hh
  change C * |c n * U * V| < |∑ i, w n ω i * (u n ω i * v n ω i)| at hω
  rw [abs_mul, abs_mul, abs_of_nonneg hU, abs_of_nonneg hV] at hω
  have hbound := normalized_bound (w n ω) (u n ω) (v n ω) hpq
  change _ ≤ weightMass (w n ω) * U * V at hbound
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hU) hV
  apply (not_lt_of_ge (hbound.trans hm))
  simpa [mul_assoc] using hω

end OMA.X_arxiv_2004_14497

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_14497.main := OMA.X_arxiv_2004_14497.result
