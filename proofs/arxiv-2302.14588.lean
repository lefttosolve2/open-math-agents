import OMAStatements.S_arxiv_2302_14588

namespace OMA.P_arxiv_2302_14588

open OMA.S_arxiv_2302_14588

theorem solution : type_of% @OMA.S_arxiv_2302_14588.main := by
  intro lam hlam M
  let K : ℝ := max lam 1
  have hK_ge1 : 1 ≤ K := le_max_right lam 1
  have hK_gelam : lam ≤ K := le_max_left lam 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  let A : ℝ := (M : ℝ) * (K + 1)
  let C : ℝ := Real.sqrt (1 + 2 * A ^ 2 + 2 * K ^ 2)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C, hC_pos, fun n f hf x y a b ha hb => ?_⟩
  let d : ℝ := dist x y
  let a' : ℝ := f x + (f x - a) / lam
  let u : ℝ := a - f x
  let v : ℝ := b - f y
  have hu : 0 < u := sub_pos.mpr ha
  have hv : 0 < v := sub_pos.mpr hb
  have hlip : |f x - f y| ≤ (M : ℝ) * d := by
    simpa [Real.dist_eq, d] using hf.dist_le_mul x y
  have hsum_eq : u / lam + v = (b - a') + (f x - f y) := by
    dsimp only [a', u, v]
    field_simp [hlam.ne']
    ring
  have hsum_le : u / lam + v ≤ |b - a'| + (M : ℝ) * d := by
    rw [hsum_eq]
    exact add_le_add (le_abs_self _) ((le_abs_self _).trans hlip)
  have hu_le : u ≤ K * (|b - a'| + (M : ℝ) * d) := by
    have h1 : u / lam ≤ |b - a'| + (M : ℝ) * d := by linarith
    have h2 : u ≤ lam * (|b - a'| + (M : ℝ) * d) := by
      have := (div_le_iff₀ hlam).mp h1
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right hK_gelam (by positivity))
  have hv_le : v ≤ K * (|b - a'| + (M : ℝ) * d) := by
    have h1 : v ≤ |b - a'| + (M : ℝ) * d := by
      have : 0 < u / lam := div_pos hu hlam
      linarith
    exact h1.trans (le_mul_of_one_le_left (by positivity) hK_ge1)
  have huv_abs : |u - v| ≤ K * (|b - a'| + (M : ℝ) * d) := by
    rw [abs_le]
    constructor <;> linarith
  have hab_eq : a - b = (f x - f y) + (u - v) := by
    dsimp only [u, v]; ring
  have hab_le : |a - b| ≤ A * d + K * |b - a'| := by
    rw [hab_eq]
    calc |f x - f y + (u - v)| ≤ |f x - f y| + |u - v| := abs_add_le _ _
      _ ≤ (M : ℝ) * d + K * (|b - a'| + (M : ℝ) * d) := add_le_add hlip huv_abs
      _ = A * d + K * |b - a'| := by dsimp only [A]; ring
  have hsq : d ^ 2 + (a - b) ^ 2 ≤ C ^ 2 * (d ^ 2 + (a' - b) ^ 2) := by
    have hab_sq : (a - b) ^ 2 ≤ (A * d + K * |b - a'|) ^ 2 := by
      rw [← sq_abs (a - b)]
      exact pow_le_pow_left₀ (abs_nonneg _) hab_le 2
    have h2ab : (A * d + K * |b - a'|) ^ 2 ≤ 2 * (A * d) ^ 2 + 2 * (K * |b - a'|) ^ 2 := by
      nlinarith [sq_nonneg (A * d - K * |b - a'|)]
    have hba_sq : |b - a'| ^ 2 = (a' - b) ^ 2 := by
      rw [sq_abs]; ring
    have hC_sq : C ^ 2 = 1 + 2 * A ^ 2 + 2 * K ^ 2 := Real.sq_sqrt (by positivity)
    rw [hC_sq]
    nlinarith [sq_nonneg d, sq_nonneg (a' - b), sq_nonneg A, sq_nonneg K, hab_sq, h2ab, hba_sq]
  dsimp only [separation]
  rw [← Real.sqrt_sq hC_pos.le, ← Real.sqrt_mul (sq_nonneg C)]
  exact Real.sqrt_le_sqrt hsq

end OMA.P_arxiv_2302_14588

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14588.main :=
  OMA.P_arxiv_2302_14588.solution
