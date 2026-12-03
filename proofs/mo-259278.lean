import OMAStatements.S_mo_259278

namespace OMA.P_mo_259278

open OMA.S_mo_259278
open Filter Topology

theorem solution : ∀ (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1),
    StrictMono (tower q) ∧
    (∀ n : ℕ, 0 ≤ Real.exp q-tower q n ∧
      Real.exp q-tower q n ≤ q^n*(Real.exp q-1)) ∧
    Tendsto (tower q) atTop (𝓝 (Real.exp q)) := by
  intro q h₀ h₁
  have hexp_pos : 0 < Real.exp q := Real.exp_pos q
  have hexp_gt1 : 1 < Real.exp q := Real.one_lt_exp_iff.mpr h₀
  have hc_pos : 0 < q / Real.exp q := div_pos h₀ hexp_pos
  have hstep_eq : ∀ n, tower q (n + 1) = Real.exp ((q / Real.exp q) * tower q n) := by
    intro n
    simp only [tower]
    rw [← Real.exp_mul]
  have hlt_exp : ∀ n, tower q n < Real.exp q := by
    intro n
    induction n with
    | zero => simpa [tower] using hexp_gt1
    | succ n ih =>
      rw [hstep_eq n, Real.exp_lt_exp]
      calc (q / Real.exp q) * tower q n
          < (q / Real.exp q) * Real.exp q := mul_lt_mul_of_pos_left ih hc_pos
        _ = q := div_mul_cancel₀ q (ne_of_gt hexp_pos)
  have hstep_gt : ∀ n, tower q n < tower q (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [hstep_eq 0]
      simp only [tower, mul_one]
      exact Real.one_lt_exp_iff.mpr hc_pos
    | succ n ih =>
      rw [hstep_eq n, hstep_eq (n + 1), Real.exp_lt_exp]
      exact mul_lt_mul_of_pos_left ih hc_pos
  have hstrict : StrictMono (tower q) := strictMono_nat_of_lt_succ hstep_gt
  have herr : ∀ n : ℕ, 0 ≤ Real.exp q - tower q n ∧
      Real.exp q - tower q n ≤ q ^ n * (Real.exp q - 1) := by
    intro n
    refine ⟨sub_nonneg.mpr (le_of_lt (hlt_exp n)), ?_⟩
    induction n with
    | zero => simp [tower]
    | succ n ih =>
      rw [hstep_eq n]
      have h1 : Real.exp q - Real.exp ((q / Real.exp q) * tower q n) ≤
          q * (Real.exp q - tower q n) := by
        have hle := Real.add_one_le_exp ((q / Real.exp q) * tower q n - q)
        have hrew : Real.exp ((q / Real.exp q) * tower q n) =
            Real.exp q * Real.exp ((q / Real.exp q) * tower q n - q) := by
          rw [← Real.exp_add]
          congr 1; ring
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hexp_pos)
        have hqmul : Real.exp q * (q / Real.exp q) = q := mul_div_cancel₀ q (ne_of_gt hexp_pos)
        have hexpand : Real.exp q * ((q / Real.exp q) * tower q n - q + 1) =
            q * tower q n - Real.exp q * q + Real.exp q := by
          calc Real.exp q * ((q / Real.exp q) * tower q n - q + 1)
              = (Real.exp q * (q / Real.exp q)) * tower q n - Real.exp q * q + Real.exp q := by ring
            _ = q * tower q n - Real.exp q * q + Real.exp q := by rw [hqmul]
        linarith
      calc Real.exp q - Real.exp ((q / Real.exp q) * tower q n)
          ≤ q * (Real.exp q - tower q n) := h1
        _ ≤ q * (q ^ n * (Real.exp q - 1)) := mul_le_mul_of_nonneg_left ih (le_of_lt h₀)
        _ = q ^ (n + 1) * (Real.exp q - 1) := by ring
  refine ⟨hstrict, herr, ?_⟩
  have hzero : Tendsto (fun n : ℕ => Real.exp q - tower q n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (herr n).1) (fun n => (herr n).2) ?_
    have hpow : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt h₀) h₁
    simpa using hpow.mul_const (Real.exp q - 1)
  have hadd := hzero.const_sub (Real.exp q)
  simpa using hadd

end OMA.P_mo_259278

theorem OMA.solution : type_of% @OMA.S_mo_259278.main := OMA.P_mo_259278.solution
