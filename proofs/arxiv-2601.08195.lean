import OMAStatements.S_arxiv_2601_08195
import Mathlib

/-!
Disproof. Every entry of `normalizedConjugator n` tends to `1`: the diagonal weights tend to `1`
and both exponentials tend to `0` (their exponents have real part `-3/2 * rate n` with
`rate n → ∞`). Hence for any column scales with limits `A i j`, the identity
`N(i+1,j) * (N(i,j) c) = N(i,j) * (N(i+1,j) c)` gives `A (i+1) j = A i j` in the limit. With
`A (i+1) j = χ * A i j` and `χ ≠ 1` this forces `A = 0`, contradicting `A ≠ 0`.
-/

open Filter Topology in
open OMA.S_arxiv_2601_08195 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_08195.main) := by
  rintro ⟨c, A, hlim, hA0, -, χ, -, hχ1, hrow⟩
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hf : Tendsto firstWeight atTop (𝓝 1) := by
    have := ((h0.pow 2).const_add 1).sqrt
    rw [show Real.sqrt (1 + (0 : ℝ) ^ 2) = 1 by norm_num] at this
    exact this
  have hs : Tendsto secondWeight atTop (𝓝 1) := by
    have := (((h0.pow 2).const_mul 5).const_add 1).sqrt
    rw [show Real.sqrt (1 + 5 * (0 : ℝ) ^ 2) = 1 by norm_num] at this
    exact this
  have hg : Tendsto geometricWeight atTop (𝓝 1) := by
    have := (hf.mul hs).rpow_const (p := 1 / 3) (Or.inl (by norm_num))
    rw [show ((1 : ℝ) * 1) ^ (1 / 3 : ℝ) = 1 by norm_num] at this
    exact this
  have hd : ∀ i, Tendsto (fun n => diagonal n i) atTop (𝓝 1) := by
    intro i
    fin_cases i
    · exact tendsto_const_nhds
    · show Tendsto (fun n => firstWeight n / geometricWeight n) atTop (𝓝 1)
      have := hf.div hg one_ne_zero
      rw [div_one] at this
      exact this
    · show Tendsto (fun n => firstWeight n * secondWeight n / geometricWeight n ^ 2) atTop (𝓝 1)
      have := (hf.mul hs).div (hg.pow 2) (by norm_num)
      rw [show (1 : ℝ) * 1 / 1 ^ 2 = 1 by norm_num] at this
      exact this
  have hg1 : ∀ n, 1 ≤ geometricWeight n := by
    intro n
    have a : 1 ≤ firstWeight n :=
      Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))
    have b : 1 ≤ secondWeight n :=
      Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))
    exact Real.one_le_rpow (by nlinarith) (by norm_num)
  have hrate : Tendsto rate atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (r := 1 / 2) (by norm_num))
    have h1 := hg1 n
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    show (n : ℝ) * (1 / 2) ≤ ((n : ℝ) + 1) * (geometricWeight n / 2)
    nlinarith
  have hexp : ∀ z : ℂ, z.re < 0 →
      Tendsto (fun n => Complex.exp (z * (rate n : ℂ))) atTop (𝓝 0) := by
    intro z hz
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : (fun n => ‖Complex.exp (z * (rate n : ℂ))‖) = fun n => Real.exp (rate n * z.re) := by
      funext n
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      congr 1
      ring
    rw [e]
    exact Real.tendsto_exp_atBot.comp (hrate.atTop_mul_const_of_neg hz)
  have hre : ω.re = -1 / 2 := rfl
  have him : ω.im = Real.sqrt 3 / 2 := rfl
  have hneg1 : (ω - 1).re < 0 := by
    rw [Complex.sub_re, Complex.one_re, hre]
    norm_num
  have hneg2 : (ω ^ 2 - 1).re < 0 := by
    rw [Complex.sub_re, Complex.one_re, pow_two, Complex.mul_re, hre, him]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hN : ∀ i j, Tendsto (fun n => normalizedConjugator n i j) atTop (𝓝 1) := by
    intro i j
    have h1 := ((hd i).div (hd j) one_ne_zero).ofReal
    have h2 := ((tendsto_const_nhds (x := (1 : ℂ))).add
      ((hexp _ hneg1).mul_const (ω ^ ((3 + j.val - i.val) % 3)))).add
      ((hexp _ hneg2).mul_const (ω ^ (2 * ((3 + j.val - i.val) % 3))))
    have h3 := h1.mul h2
    rw [show (((1 : ℝ) / 1 : ℝ) : ℂ) * (1 + 0 * ω ^ ((3 + j.val - i.val) % 3) +
      0 * ω ^ (2 * ((3 + j.val - i.val) % 3))) = 1 by simp] at h3
    exact h3
  have heq : ∀ i j, A (i + 1) j = A i j := by
    intro i j
    have t1 := (hN (i + 1) j).mul (hlim i j)
    have t2 := (hN i j).mul (hlim (i + 1) j)
    have e : (fun n => normalizedConjugator n (i + 1) j * (normalizedConjugator n i j * c n j)) =
        fun n => normalizedConjugator n i j * (normalizedConjugator n (i + 1) j * c n j) := by
      funext n
      ring
    rw [e] at t1
    have := tendsto_nhds_unique t2 t1
    rw [one_mul, one_mul] at this
    exact this
  apply hA0
  ext i j
  have h := hrow i j
  rw [heq] at h
  have hm : (χ - 1) * A i j = 0 := by linear_combination -h
  rcases mul_eq_zero.1 hm with h' | h'
  · exact absurd (sub_eq_zero.1 h') hχ1
  · exact h'
