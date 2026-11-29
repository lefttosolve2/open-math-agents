import OMAReductions.R_Erdos962_erdos_962_R1

-- Credit: @Oceanswave
/-! Step-function `o(1)` construction and `Nat.findGreatest` bridge (`Erdos962.erdos_962.R1.H1`). -/

open Filter Real
open scoped Classical

private def sched962 (Nraw : ℕ → ℕ) : ℕ → ℕ
  | 0 => max 16 (Nraw 1)
  | d + 1 => max (sched962 Nraw d + 1) (Nraw (d + 1))

theorem OMA.solution : OMA.R_Erdos962_erdos_962_R1.H1 := by
  intro h2
  let Nraw : ℕ → ℕ := fun d =>
    if hd : 1 ≤ d then (eventually_atTop.mp (h2 d hd)).choose else 0
  have hNraw : ∀ d : ℕ, 1 ≤ d → ∀ n ≥ Nraw d, ∀ r : ℕ,
      Erdos962.Erdos962Prop n r →
      Real.log (r : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + (1 : ℝ) / (d : ℝ)) := by
    intro d hd
    dsimp only [Nraw]
    rw [dif_pos hd]
    exact (eventually_atTop.mp (h2 d hd)).choose_spec
  let T : ℕ → ℕ := sched962 Nraw
  have hT_ge : ∀ d : ℕ, d ≤ T d := by
    intro d
    induction d with
    | zero => exact Nat.zero_le _
    | succ d ih =>
      have : T d + 1 ≤ T (d + 1) := le_max_left (sched962 Nraw d + 1) (Nraw (d + 1))
      omega
  have hT_ge_Nraw : ∀ d : ℕ, 1 ≤ d → Nraw d ≤ T d := by
    intro d hd
    cases d with
    | zero => omega
    | succ d => exact le_max_right (sched962 Nraw d + 1) (Nraw (d + 1))
  have hT_mono : ∀ d : ℕ, T 0 ≤ T d := by
    intro d
    induction d with
    | zero => exact le_refl _
    | succ d ih =>
      have : T d + 1 ≤ T (d + 1) := le_max_left (sched962 Nraw d + 1) (Nraw (d + 1))
      omega
  let idx : ℕ → ℕ := fun n => Nat.findGreatest (fun d => T d ≤ n) n
  let ε : ℕ → ℝ := fun n => if idx n = 0 then 1 else (1 : ℝ) / ((idx n : ℝ))
  refine ⟨ε, ?_, ?_⟩
  · intro δ hδ
    let d : ℕ := ⌈1 / δ⌉₊ + 1
    have hd1 : 1 ≤ d := by omega
    refine eventually_atTop.mpr ⟨T d, fun n hn => ?_⟩
    have hd_le_idx : d ≤ idx n :=
      Nat.le_findGreatest ((hT_ge d).trans hn) hn
    have hidx_pos : 0 < idx n := by omega
    have hidx_posR : (0 : ℝ) < (idx n : ℝ) := Nat.cast_pos.mpr hidx_pos
    have hε_eq : ε n = (1 : ℝ) / (idx n : ℝ) := if_neg (by omega)
    rw [hε_eq, abs_of_pos (div_pos one_pos hidx_posR), div_lt_iff₀ hidx_posR]
    have h1 : 1 / δ < (d : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (show ⌈1 / δ⌉₊ < d by omega))
    have h2' : 1 < (d : ℝ) * δ := (div_lt_iff₀ hδ).mp h1
    have hd_le_idxR : (d : ℝ) ≤ (idx n : ℝ) := by exact_mod_cast hd_le_idx
    nlinarith
  · refine eventually_atTop.mpr ⟨T 1, fun n hn => ?_⟩
    have h1_le_n : 1 ≤ n := (hT_ge 1).trans hn
    have h1_le_idx : 1 ≤ idx n :=
      Nat.le_findGreatest h1_le_n hn
    have hTidx_le : T (idx n) ≤ n :=
      Nat.findGreatest_spec (P := fun d => T d ≤ n) (n := n) (m := 1) h1_le_n hn
    have hNraw_le : Nraw (idx n) ≤ n := (hT_ge_Nraw (idx n) h1_le_idx).trans hTidx_le
    have hε_eq : ε n = (1 : ℝ) / (idx n : ℝ) := if_neg (by omega)
    rw [hε_eq]
    by_cases hk0 : Erdos962.k n = 0
    · rw [hk0, Nat.cast_zero, Real.log_zero]
      have hn16 : 16 ≤ n := le_trans (le_max_left 16 (Nraw 1)) ((hT_mono 1).trans hn)
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      exact Real.rpow_nonneg hlog_nonneg _
    · have hprop : Erdos962.Erdos962Prop n (Erdos962.k n) := by
        have hspec := Nat.findGreatest_eq_iff.mp (rfl : Erdos962.k n = Erdos962.k n)
        exact hspec.2.1 hk0
      exact hNraw (idx n) h1_le_idx n hNraw_le (Erdos962.k n) hprop
