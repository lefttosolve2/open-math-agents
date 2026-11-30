import OMAStatements.S_mo_259278

open OMA.S_mo_259278 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_259278.main := by
  intro q h₀ h₁
  let L := Real.exp q
  let c := q/L
  have hL : 0 < L := Real.exp_pos _
  have hc : 0 < c := div_pos h₀ hL
  have hq : c*L = q := div_mul_cancel₀ _ hL.ne'
  have hs (n : ℕ) : tower q (n+1) = Real.exp (c*tower q n) := by
    rw [tower, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have hmono : StrictMono (tower q) := by
    apply strictMono_nat_of_lt_succ
    intro n
    induction n with
    | zero =>
      rw [hs, tower, mul_one]
      exact Real.one_lt_exp_iff.mpr hc
    | succ n ih =>
      calc
        tower q (n+1) = Real.exp (c*tower q n) := hs n
        _ < Real.exp (c*tower q (n+1)) := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ih hc)
        _ = tower q (n+1+1) := (hs (n+1)).symm
  have hle (n : ℕ) : tower q n ≤ L := by
    induction n with
    | zero => exact Real.one_le_exp_iff.mpr h₀.le
    | succ n ih =>
      rw [hs]
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left ih hc.le).trans_eq hq
  have hstep (n : ℕ) : L-tower q (n+1) ≤ q*(L-tower q n) := by
    have hexp : Real.exp (c*tower q n) = L*Real.exp (-(c*(L-tower q n))) := by
      change _ = Real.exp q * _
      rw [← Real.exp_add]
      congr 1
      rw [← hq]
      ring
    have hineq : 1-Real.exp (-(c*(L-tower q n))) ≤ c*(L-tower q n) := by
      linarith only [Real.add_one_le_exp (-(c*(L-tower q n)))]
    rw [hs,hexp]
    calc
      _ = L*(1-Real.exp (-(c*(L-tower q n)))) := by ring
      _ ≤ L*(c*(L-tower q n)) := mul_le_mul_of_nonneg_left hineq hL.le
      _ = _ := by rw [← mul_assoc,mul_comm L c,hq]
  have herr (n : ℕ) : L-tower q n ≤ q^n*(L-1) := by
    induction n with
    | zero => simp [tower]
    | succ n ih =>
      calc
        _ ≤ q*(L-tower q n) := hstep n
        _ ≤ q*(q^n*(L-1)) := mul_le_mul_of_nonneg_left ih h₀.le
        _ = _ := by rw [pow_succ]; ring
  refine ⟨hmono, fun n => ⟨sub_nonneg.mpr (hle n),herr n⟩, ?_⟩
  have hlim : Tendsto (fun n : ℕ => q^n*(L-1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le h₁).mul_const (L-1)
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨N,fun n hn => ?_⟩
  have hN' := hN n hn
  have hL1 : 1 ≤ L := hle 0
  have hnn : 0 ≤ q^n*(L-1) := mul_nonneg (pow_nonneg h₀.le _) (sub_nonneg.mpr hL1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hN'
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle n))]
  linarith only [herr n,hN']