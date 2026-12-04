import OMAStatements.S_mo_259278

open OMA.S_mo_259278 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_259278.main := by
  intro q h₀ h₁
  let L := Real.exp q
  let c := q / L
  have hL : 0 < L := Real.exp_pos q
  have hc : 0 < c := div_pos h₀ hL
  have hcL : c * L = q := div_mul_cancel₀ q hL.ne'
  have hnext (n : ℕ) : tower q (n + 1) = Real.exp (c * tower q n) := by
    change (Real.exp c) ^ tower q n = _
    rw [Real.rpow_def_of_pos (Real.exp_pos c), Real.log_exp]
  have hfixed : Real.exp (c * L) = L := by rw [hcL]
  have hmono : StrictMono (fun x : ℝ => Real.exp (c * x)) :=
    fun _ _ h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hc)
  have hstrict : StrictMono (tower q) := by
    apply strictMono_nat_of_lt_succ
    intro n
    induction n with
    | zero =>
      rw [hnext 0]
      change 1 < Real.exp (c * 1)
      rw [mul_one]
      exact Real.one_lt_exp_iff.mpr hc
    | succ n ih =>
      calc
        tower q (n + 1) = Real.exp (c * tower q n) := hnext n
        _ < Real.exp (c * tower q (n + 1)) := hmono ih
        _ = tower q (n + 1 + 1) := (hnext (n + 1)).symm
  have hbelow (n : ℕ) : tower q n < L := by
    induction n with
    | zero => exact Real.one_lt_exp_iff.mpr h₀
    | succ n ih =>
      rw [hnext n, ← hfixed]
      exact hmono ih
  have hcontract (x : ℝ) : L - Real.exp (c * x) ≤ q * (L - x) := by
    have hfactor : Real.exp (c * x) = L * Real.exp (-(c * (L - x))) := by
      calc
        Real.exp (c * x) = Real.exp (c * L + -(c * (L - x))) := by
          congr 1
          ring
        _ = Real.exp (c * L) * Real.exp (-(c * (L - x))) := Real.exp_add _ _
        _ = L * Real.exp (-(c * (L - x))) := by rw [hfixed]
    calc
      L - Real.exp (c * x) = L - L * Real.exp (-(c * (L - x))) := by rw [hfactor]
      _ ≤ L - L * (-(c * (L - x)) + 1) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hL.le) L
      _ = (c * L) * (L - x) := by ring
      _ = q * (L - x) := by rw [hcL]
  have herror (n : ℕ) : L - tower q n ≤ q ^ n * (L - 1) := by
    induction n with
    | zero => simp [tower]
    | succ n ih =>
      calc
        L - tower q (n + 1) = L - Real.exp (c * tower q n) := by rw [hnext n]
        _ ≤ q * (L - tower q n) := hcontract _
        _ ≤ q * (q ^ n * (L - 1)) := mul_le_mul_of_nonneg_left ih h₀.le
        _ = q ^ (n + 1) * (L - 1) := by rw [pow_succ]; ring
  have hgeom : Tendsto (fun n : ℕ => q ^ n * (L - 1)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le h₁).mul_const (L - 1)
  have hlower : Tendsto (fun n : ℕ => L - q ^ n * (L - 1)) atTop (𝓝 L) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := L)).sub hgeom
  refine ⟨hstrict, fun n => ⟨sub_nonneg.mpr (hbelow n).le, herror n⟩, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
    (fun n => sub_le_comm.mp (herror n)) (fun n => (hbelow n).le)
