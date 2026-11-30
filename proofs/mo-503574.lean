import OMAStatements.S_mo_503574

open OMA.S_mo_503574
open scoped BigOperators

lemma dyadicVertex_fin_mem (m : ℕ) (i : Fin (2^m + 1)) :
    dyadicVertex m (i.val : ℤ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < (2 : ℝ)^m := by positivity
  have hi : i.val ≤ 2^m := Nat.le_of_lt_succ i.isLt
  constructor
  · unfold dyadicVertex
    positivity
  · unfold dyadicVertex
    apply (div_le_iff₀ hpos).2
    rw [one_mul]
    exact_mod_cast hi

noncomputable def oscillatingMap (x : ℝ) : ℝ :=
  (1 + Real.sin (2 * Real.pi * x^2)) / 2

lemma oscillatingMap_mem (x : ℝ) : oscillatingMap x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold oscillatingMap
  exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * x^2)],
    by linarith [Real.sin_le_one (2 * Real.pi * x^2)]⟩

lemma oscillatingMap_nat (k : ℕ) : oscillatingMap k = 1 / 2 := by
  unfold oscillatingMap
  rw [show 2 * Real.pi * (k : ℝ)^2 = ((k^2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  have h := Real.sin_add_nat_mul_two_pi 0 (k^2)
  rw [zero_add, Real.sin_zero] at h
  rw [h, add_zero]

lemma oscillatingMap_peak (k : ℕ) :
    oscillatingMap (Real.sqrt ((k : ℝ)^2 + 1 / 4)) = 1 := by
  unfold oscillatingMap
  rw [Real.sq_sqrt (by positivity)]
  rw [show 2 * Real.pi * ((k : ℝ)^2 + 1 / 4) =
     Real.pi / 2 + ((k^2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_503574.main := by
  refine ⟨oscillatingMap, 1, 1 / 8, ?_, fun x _ => oscillatingMap_mem x,
    by norm_num, by norm_num, ?_, ?_⟩
  · unfold oscillatingMap
    fun_prop
  · intro x y
    obtain ⟨hx₀, hx₁⟩ := oscillatingMap_mem x
    obtain ⟨hy₀, hy₁⟩ := oscillatingMap_mem y
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [dist_nonneg (x := x) (y := y)]
  intro n m g hg hclose
  obtain ⟨v, _, hv⟩ := hg
  let k : ℕ := 2^n
  let s : ℝ := Real.sqrt ((k : ℝ)^2 + 1 / 4)
  let t : ℝ := (k : ℝ) * (s - k)
  have hkpow : (k : ℝ) = (2 : ℝ)^n := by simp [k]
  have hk : 0 < (k : ℝ) := by rw [hkpow]; positivity
  have hs : (k : ℝ) ≤ s := by
    apply (Real.le_sqrt hk.le (by positivity)).2
    nlinarith
  have hsquare : s^2 = (k : ℝ)^2 + 1 / 4 := Real.sq_sqrt (by positivity)
  have ht₀ : 0 ≤ t := mul_nonneg hk.le (sub_nonneg.mpr hs)
  have ht₁ : t ≤ 1 / 8 := by
    dsimp only [t]
    nlinarith [sq_nonneg (s - (k : ℝ))]
  let j : ℤ := ((k * k : ℕ) : ℤ)
  have hbase : dyadicVertex n j = (k : ℝ) := by
    unfold dyadicVertex
    rw [← hkpow]
    dsimp only [j]
    push_cast
    field_simp
  have hstart := hv j 0 (by norm_num) (by norm_num)
  rw [hbase] at hstart
  simp only [zero_div, add_zero, sub_zero, one_mul, zero_mul] at hstart
  have hpeak := hv j t ht₀ (by linarith)
  rw [hbase, ← hkpow] at hpeak
  have hpoint : (k : ℝ) + t / (k : ℝ) = s := by
    dsimp only [t]
    field_simp
    ring
  rw [hpoint] at hpeak
  obtain ⟨ha₀, ha₁⟩ := dyadicVertex_fin_mem m (v j)
  obtain ⟨hb₀, hb₁⟩ := dyadicVertex_fin_mem m (v (j + 1))
  have hdelta : g s - g k ≤ 1 / 8 := by
    rw [hpeak, hstart]
    have hle := mul_le_mul_of_nonneg_left
      (show dyadicVertex m (v (j + 1)).val - dyadicVertex m (v j).val ≤ 1 by linarith)
      ht₀
    linarith
  have h₁ := hclose (k : ℝ)
  have h₂ := hclose s
  rw [Real.dist_eq, oscillatingMap_nat, abs_le] at h₁
  rw [Real.dist_eq, oscillatingMap_peak, abs_le] at h₂
  linarith [h₁.1, h₂.2]
