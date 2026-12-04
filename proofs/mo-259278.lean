import OMAStatements.S_mo_259278
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_259278.main := by
  intro q h₀ h₁
  have hE : 0 < Real.exp q := Real.exp_pos q
  have hcpos : 0 < q / Real.exp q := div_pos h₀ hE
  have hcL : q / Real.exp q * Real.exp q = q := div_mul_cancel₀ q hE.ne'
  have h0 : OMA.S_mo_259278.tower q 0 = 1 := rfl
  have hstep : ∀ n, OMA.S_mo_259278.tower q (n + 1)
      = Real.exp (q / Real.exp q * OMA.S_mo_259278.tower q n) := by
    intro n
    show (Real.exp (q / Real.exp q)) ^ (OMA.S_mo_259278.tower q n) = _
    rw [← Real.exp_mul]
  have hmono : ∀ n, OMA.S_mo_259278.tower q n < OMA.S_mo_259278.tower q (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [hstep 0, h0, mul_one]
      exact Real.one_lt_exp_iff.mpr hcpos
    | succ k ih =>
      have h := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ih hcpos)
      rw [← hstep k, ← hstep (k + 1)] at h
      exact h
  have hub : ∀ n, OMA.S_mo_259278.tower q n ≤ Real.exp q := by
    intro n
    induction n with
    | zero =>
      rw [h0]
      exact Real.one_le_exp h₀.le
    | succ k ih =>
      rw [hstep k]
      calc Real.exp (q / Real.exp q * OMA.S_mo_259278.tower q k)
          ≤ Real.exp (q / Real.exp q * Real.exp q) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ih hcpos.le)
        _ = Real.exp q := by rw [hcL]
  have herr : ∀ n, Real.exp q - OMA.S_mo_259278.tower q n ≤ q ^ n * (Real.exp q - 1) := by
    intro n
    induction n with
    | zero =>
      rw [h0]
      simp
    | succ k ih =>
      rw [hstep k]
      have h1 : q / Real.exp q * OMA.S_mo_259278.tower q k - q + 1
          ≤ Real.exp (q / Real.exp q * OMA.S_mo_259278.tower q k - q) :=
        Real.add_one_le_exp _
      have h2 : Real.exp (q / Real.exp q * OMA.S_mo_259278.tower q k)
          = Real.exp q * Real.exp (q / Real.exp q * OMA.S_mo_259278.tower q k - q) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h5 : Real.exp q * (q / Real.exp q * OMA.S_mo_259278.tower q k)
          = q * OMA.S_mo_259278.tower q k := by
        rw [← mul_assoc, mul_comm (Real.exp q), hcL]
      have h6 : Real.exp q * (q / Real.exp q * OMA.S_mo_259278.tower q k - q + 1)
          ≤ Real.exp q * Real.exp (q / Real.exp q * OMA.S_mo_259278.tower q k - q) :=
        mul_le_mul_of_nonneg_left h1 hE.le
      have h7 : Real.exp q * (q / Real.exp q * OMA.S_mo_259278.tower q k - q + 1)
          = q * OMA.S_mo_259278.tower q k - Real.exp q * q + Real.exp q := by
        rw [← h5]
        ring
      have h3 : Real.exp q - Real.exp (q / Real.exp q * OMA.S_mo_259278.tower q k)
          ≤ q * (Real.exp q - OMA.S_mo_259278.tower q k) := by
        rw [h2]
        rw [h7] at h6
        linarith
      calc Real.exp q - Real.exp (q / Real.exp q * OMA.S_mo_259278.tower q k)
          ≤ q * (Real.exp q - OMA.S_mo_259278.tower q k) := h3
        _ ≤ q * (q ^ k * (Real.exp q - 1)) := mul_le_mul_of_nonneg_left ih h₀.le
        _ = q ^ (k + 1) * (Real.exp q - 1) := by ring
  have hlim : Filter.Tendsto (fun n : ℕ => q ^ n * (Real.exp q - 1)) Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le h₁).mul_const (Real.exp q - 1)
    simpa using h
  have hsq : Filter.Tendsto (fun n => Real.exp q - OMA.S_mo_259278.tower q n)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun n => sub_nonneg.mpr (hub n)) herr hlim
  refine ⟨strictMono_nat_of_lt_succ hmono, fun n => ⟨sub_nonneg.mpr (hub n), herr n⟩, ?_⟩
  have h := hsq.const_sub (Real.exp q)
  simpa using h
