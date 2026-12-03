import OMAStatements.S_mo_259278
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_259278.main := by
  intro q h₀ h₁
  have hE : 0 < Real.exp q := Real.exp_pos q
  have hform : ∀ n, OMA.S_mo_259278.tower q (n+1)
      = Real.exp q * Real.exp (-(q * (Real.exp q - OMA.S_mo_259278.tower q n) / Real.exp q)) := by
    intro n
    have e1 : OMA.S_mo_259278.tower q (n+1)
        = Real.exp (q / Real.exp q * OMA.S_mo_259278.tower q n) := by
      show (Real.exp (q / Real.exp q)) ^ OMA.S_mo_259278.tower q n = _
      rw [Real.exp_mul]
    rw [e1, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hgap : ∀ n, 0 < Real.exp q - OMA.S_mo_259278.tower q n := by
    intro n
    induction n with
    | zero =>
      show 0 < Real.exp q - 1
      linarith [Real.add_one_lt_exp h₀.ne']
    | succ k ih =>
      rw [hform k]
      have hu : 0 < q * (Real.exp q - OMA.S_mo_259278.tower q k) / Real.exp q :=
        div_pos (mul_pos h₀ ih) hE
      have h1 : Real.exp (-(q * (Real.exp q - OMA.S_mo_259278.tower q k) / Real.exp q))
          < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_zero] at h1
      nlinarith [mul_lt_mul_of_pos_left h1 hE]
  have hstep : ∀ n, Real.exp q - OMA.S_mo_259278.tower q (n+1)
      ≤ q * (Real.exp q - OMA.S_mo_259278.tower q n)
      ∧ OMA.S_mo_259278.tower q n < OMA.S_mo_259278.tower q (n+1) := by
    intro n
    rw [hform n]
    have hu : Real.exp q * (q * (Real.exp q - OMA.S_mo_259278.tower q n) / Real.exp q)
        = q * (Real.exp q - OMA.S_mo_259278.tower q n) := by
      field_simp
    have h1 := Real.add_one_le_exp (-(q * (Real.exp q - OMA.S_mo_259278.tower q n) / Real.exp q))
    have h2 := mul_le_mul_of_nonneg_left h1 hE.le
    have h3 := mul_pos (sub_pos.mpr h₁) (hgap n)
    constructor
    · nlinarith [h2, hu]
    · nlinarith [h2, hu, h3]
  have hbound : ∀ n, 0 ≤ Real.exp q - OMA.S_mo_259278.tower q n
      ∧ Real.exp q - OMA.S_mo_259278.tower q n ≤ q ^ n * (Real.exp q - 1) := by
    intro n
    refine ⟨(hgap n).le, ?_⟩
    induction n with
    | zero =>
      show Real.exp q - 1 ≤ q ^ 0 * (Real.exp q - 1)
      rw [pow_zero, one_mul]
    | succ k ih =>
      calc Real.exp q - OMA.S_mo_259278.tower q (k+1)
          ≤ q * (Real.exp q - OMA.S_mo_259278.tower q k) := (hstep k).1
        _ ≤ q * (q ^ k * (Real.exp q - 1)) := mul_le_mul_of_nonneg_left ih h₀.le
        _ = q ^ (k+1) * (Real.exp q - 1) := by ring
  refine ⟨strictMono_nat_of_lt_succ (fun n => (hstep n).2), hbound, ?_⟩
  have hz : Filter.Tendsto (fun n : ℕ => q ^ n * (Real.exp q - 1)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le h₁).mul_const (Real.exp q - 1)
  have hg : Filter.Tendsto (fun n : ℕ => Real.exp q - OMA.S_mo_259278.tower q n) Filter.atTop
      (nhds 0) :=
    squeeze_zero (fun n => (hbound n).1) (fun n => (hbound n).2) hz
  have ht := (tendsto_const_nhds (x := Real.exp q)).sub hg
  simpa using ht
