import OMAStatements.S_mo_193506
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_193506.main := by
  intro ι _ _ a K hK _
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hprod (S : Finset ι) :
      S.prod (fun i => Real.exp ((a i : ℝ) / (K : ℝ))) =
        Real.exp ((S.sum fun i => (a i : ℝ)) / (K : ℝ)) := by
    rw [← Real.exp_sum, Finset.sum_div]
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S, ?_⟩
    have hcast : (S.sum fun i => (a i : ℝ)) = (K : ℝ) := by
      exact_mod_cast hS
    rw [hprod, hcast, div_self hKne]
  · rintro ⟨S, hS⟩
    refine ⟨S, ?_⟩
    rw [hprod] at hS
    set x : ℝ := S.sum (fun i => (a i : ℝ)) with hxdef
    have hxnonneg : 0 ≤ x := by
      rw [hxdef]
      exact Finset.sum_nonneg fun i _ => Nat.cast_nonneg (a i)
    have hxpos : 0 < x := by
      by_contra hx
      have hxzero : x = 0 := le_antisymm (le_of_not_gt hx) hxnonneg
      have hthr : 0 < (K : ℝ) / Real.exp 1 :=
        div_pos hKpos (Real.exp_pos 1)
      rw [hxzero] at hS
      simp only [zero_div, ge_iff_le] at hS
      linarith
    set y : ℝ := x / (K : ℝ) with hydef
    have hypos : 0 < y := div_pos hxpos hKpos
    have hxy : x = y * (K : ℝ) := (div_eq_iff hKne).mp hydef.symm
    have hcross : (K : ℝ) * Real.exp y ≤ x * Real.exp 1 :=
      (div_le_div_iff₀ (Real.exp_pos 1) (Real.exp_pos y)).mp hS
    have hexp : Real.exp y ≤ y * Real.exp 1 := by
      have hmul : (K : ℝ) * Real.exp y ≤ (K : ℝ) * (y * Real.exp 1) := by
        calc
          (K : ℝ) * Real.exp y ≤ x * Real.exp 1 := hcross
          _ = (K : ℝ) * (y * Real.exp 1) := by
            rw [hxy]
            ring
      exact le_of_mul_le_mul_left hmul hKpos
    have hlower : y ≤ Real.log y + 1 := by
      have hcomp : Real.exp y ≤ Real.exp (Real.log y + 1) := by
        calc
          Real.exp y ≤ y * Real.exp 1 := hexp
          _ = Real.exp (Real.log y + 1) := by
            rw [Real.exp_add, Real.exp_log hypos]
      exact Real.exp_le_exp.mp hcomp
    have hupper : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hypos
    have hyone : y = 1 := by
      by_contra hyne
      have hstrict : Real.log y < y - 1 :=
        Real.log_lt_sub_one_of_pos hypos hyne
      linarith
    have hxK : x = (K : ℝ) := by
      rw [hxy, hyone, one_mul]
    have hreal : (S.sum fun i => (a i : ℝ)) = (K : ℝ) :=
      hxdef.symm.trans hxK
    exact_mod_cast hreal
