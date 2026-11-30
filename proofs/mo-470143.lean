import OMAStatements.S_mo_470143
import Mathlib

open MeasureTheory Set Filter OMA.S_mo_470143
open scoped ENNReal Topology

private noncomputable def c : ℝ := Real.sqrt (1 / 2)

private theorem c_pos : 0 < c := Real.sqrt_pos.2 (by norm_num)
private theorem c_sq : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
private theorem c_le_one : c ≤ 1 := by nlinarith [c_pos, c_sq]

private noncomputable def coin : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac c + (1 / 2 : ℝ≥0∞) • Measure.dirac (-c)

private theorem coin_prob : IsProbabilityMeasure coin := by
  constructor
  have h₁ : Measure.dirac c Set.univ = 1 := measure_univ
  have h₂ : Measure.dirac (-c) Set.univ = 1 := measure_univ
  simp only [coin, Measure.add_apply, Measure.smul_apply, smul_eq_mul, h₁, h₂, mul_one]
  rw [ENNReal.div_add_div_same, one_add_one_eq_two]
  exact ENNReal.div_self (a := (2 : ℝ≥0∞)) (by norm_num) (by simp)

private theorem coin_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂coin) = (f c + f (-c)) / 2 := by
  unfold coin
  have hi (x : ℝ) : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac x) :=
    (integrable_dirac (f := f) (a := x) (by simp)).smul_measure
      (by simp)
  rw [integral_add_measure (hi c) (hi (-c))]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_div]
  norm_num
  ring

private theorem coin_sign : ∀ᵐ x ∂coin, x = c ∨ x = -c := by
  rw [ae_iff]
  simp [coin]

private theorem position_integral {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, w i = c ∨ w i = -c) (j : ℕ) :
    ∃ z : ℤ, position w j = (z : ℝ) * c := by
  classical
  let f (i : ℕ) : ℤ := if h : i < n then if w ⟨i, h⟩ = c then 1 else -1 else 0
  refine ⟨∑ i ∈ Finset.range j, f i, ?_⟩
  simp only [position, Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i < n
  · rcases hw ⟨i, h⟩ with he | he
    · simp [f, h, he]
    · have hne : -c ≠ c := by linarith [c_pos]
      simp [f, h, he, hne]
  · simp [f, h]

private theorem no_exit (m : ℕ) (hm : 0 < m) :
    loss coin (2 * m ^ 2) = 0 := by
  let _ : IsProbabilityMeasure coin := coin_prob
  let n := 2 * m ^ 2
  have hn : 0 < n := by dsimp [n]; positivity
  have hn' : 0 < n - 1 := by
    have h : 0 < m ^ 2 := pow_pos hm _
    dsimp [n]
    omega
  have hnformula : (n : ℝ) = 2 * (m : ℝ) ^ 2 := by push_cast [n]; rfl
  have hsqr : (2 * (m : ℝ) * c) ^ 2 = (n : ℝ) := by
    rw [hnformula, mul_pow, c_sq]
    ring
  have hthreshold : Real.sqrt (n : ℝ) = 2 * (m : ℝ) * c := by
    rw [← hsqr, Real.sqrt_sq (mul_nonneg (by positivity) c_pos.le)]
  have habs : ∀ᵐ w : Fin n → ℝ ∂(Measure.pi (fun _ : Fin n => coin)),
      ∀ i, w i = c ∨ w i = -c := by
    exact ae_all_iff.mpr (fun i => Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => coin)
      (i := i) coin_sign)
  have heq : survives (n - 1) =ᵐ[Measure.pi (fun _ : Fin n => coin)] survives n := by
    filter_upwards [habs] with w hw
    apply propext
    constructor
    · intro hp j hj hjn
      by_cases hprev : j ≤ n - 1
      · exact hp j hj hprev
      have he : j = n := by omega
      subst j
      have hprevb := hp (n - 1) hn' le_rfl
      obtain ⟨z, hz⟩ := position_integral w hw (n - 1)
      rw [hz, abs_mul, abs_of_pos c_pos] at hprevb
      have hzlt : |(z : ℝ)| < 2 * m := by
        have hroot : Real.sqrt ((n - 1 : ℕ) : ℝ) < Real.sqrt (n : ℝ) := by
          have hnn : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - 1 < n by omega)
          exact Real.sqrt_lt_sqrt (by positivity) hnn
        rw [hthreshold] at hroot
        exact (mul_lt_mul_iff_of_pos_right c_pos).mp (hprevb.trans_lt hroot)
      have hzle : |(z : ℝ)| + 1 ≤ 2 * m := by
        rw [← Int.cast_abs] at hzlt ⊢
        have hzi : |z| < 2 * (m : ℤ) := by exact_mod_cast hzlt
        have hzi' : |z| + 1 ≤ 2 * (m : ℤ) := by omega
        exact_mod_cast hzi'
      have hlast : |w ⟨n - 1, by omega⟩| = c := by
        rcases hw ⟨n - 1, by omega⟩ with h | h
        · simp [h, abs_of_pos c_pos]
        · simp [h, abs_of_pos c_pos]
      have hstep : position w n = position w (n - 1) + w ⟨n - 1, by omega⟩ := by
        calc
          position w n = position w ((n - 1) + 1) :=
            congrArg (position w) (by omega)
          _ = _ := by
            rw [position, Finset.sum_range_succ, dif_pos (show n - 1 < n by omega)]
            rfl
      rw [hstep, hz, hthreshold]
      calc
        _ ≤ |(z : ℝ) * c| + |w ⟨n - 1, by omega⟩| := abs_add_le _ _
        _ = (|(z : ℝ)| + 1) * c := by rw [abs_mul, abs_of_pos c_pos, hlast, add_mul, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hzle c_pos.le
    · intro hp j hj hle
      exact hp j hj (by omega)
  unfold loss Measure.real
  change (Measure.pi (fun _ : Fin n => coin) (survives (n - 1))).toReal -
    (Measure.pi (fun _ : Fin n => coin) (survives n)).toReal = 0
  rw [measure_congr heq, sub_self]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470143.main) := by
  intro h
  have hsym : Measure.map (fun x : ℝ => -x) coin = coin := by
    unfold coin
    rw [Measure.map_add _ _ measurable_neg, Measure.map_smul, Measure.map_smul]
    simp [add_comm]
  have hbound : ∀ᵐ x ∂coin, |x| ≤ 1 := by
    filter_upwards [coin_sign] with x hx
    rcases hx with rfl | rfl <;> simpa [abs_of_pos c_pos] using c_le_one
  have hmean : (∫ x : ℝ, x ∂coin) = 0 := by
    rw [coin_integral (fun x => x)]
    ring
  have hvar : (∫ x : ℝ, x ^ 2 ∂coin) = 1 / 2 := by
    rw [coin_integral (fun x => x ^ 2), neg_sq, c_sq]
    norm_num
  obtain ⟨g, n₀, _, hg⟩ := h coin coin_prob hsym hbound hmean hvar
  let m := n₀ + 1
  have hn₀ : n₀ ≤ 2 * m ^ 2 := by
    have hs : m ≤ m ^ 2 := by nlinarith
    dsimp [m] at *
    omega
  obtain ⟨hpos, hle⟩ := hg _ hn₀
  rw [no_exit m (Nat.succ_pos _)] at hle
  exact hpos.not_ge hle
