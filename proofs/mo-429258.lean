import OMAStatements.S_mo_429258
import Mathlib

/-!
# Counterexample to irrationality criterion for factorially small linear forms in `π` (MathOverflow 429258)

We refute the statement by exhibiting `x = 1` (which is rational, hence not irrational).
For any `n : ℕ`, pigeonhole on `{Int.fract (k * π) | 0 ≤ k ≤ n!}` divided into `n!` bins
yields `k₁ ≠ k₂` with `|Int.fract (k₁ * π) - Int.fract (k₂ * π)| < 1 / n!`, while
`irrational_pi` rules out equality, giving `0 < a * π + b < 1 / n!` for `x = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429258.main := by
  intro h
  have hirr : Irrational (1 : ℝ) := by
    refine h 1 fun n => ?_
    let M : ℕ := n.factorial
    have hMpos : 0 < M := Nat.factorial_pos n
    have hMreal : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
    let bin : Fin (M + 1) → Fin M := fun k =>
      ⟨Int.toNat ⌊(M : ℝ) * Int.fract ((k : ℝ) * Real.pi)⌋, by
        have hfr0 : 0 ≤ Int.fract ((k : ℝ) * Real.pi) := Int.fract_nonneg _
        have hfr1 : Int.fract ((k : ℝ) * Real.pi) < 1 := Int.fract_lt_one _
        have hfl0 : 0 ≤ ⌊(M : ℝ) * Int.fract ((k : ℝ) * Real.pi)⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg hMreal.le hfr0)
        have hflM : ⌊(M : ℝ) * Int.fract ((k : ℝ) * Real.pi)⌋ < (M : ℤ) :=
          Int.floor_lt.mpr (by simpa using mul_lt_mul_of_pos_left hfr1 hMreal)
        omega⟩
    have hlt : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
    obtain ⟨k₁, k₂, hne, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hlt
    have hfl_eq : ⌊(M : ℝ) * Int.fract ((k₁ : ℝ) * Real.pi)⌋ =
        ⌊(M : ℝ) * Int.fract ((k₂ : ℝ) * Real.pi)⌋ := by
      have h1 : 0 ≤ ⌊(M : ℝ) * Int.fract ((k₁ : ℝ) * Real.pi)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hMreal.le (Int.fract_nonneg _))
      have h2 : 0 ≤ ⌊(M : ℝ) * Int.fract ((k₂ : ℝ) * Real.pi)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hMreal.le (Int.fract_nonneg _))
      have hval : Int.toNat ⌊(M : ℝ) * Int.fract ((k₁ : ℝ) * Real.pi)⌋ =
          Int.toNat ⌊(M : ℝ) * Int.fract ((k₂ : ℝ) * Real.pi)⌋ :=
        congrArg Fin.val hbin
      omega
    set m : ℤ := ⌊(M : ℝ) * Int.fract ((k₁ : ℝ) * Real.pi)⌋
    have hm1_le : (m : ℝ) ≤ (M : ℝ) * Int.fract ((k₁ : ℝ) * Real.pi) := Int.floor_le _
    have hm1_lt : (M : ℝ) * Int.fract ((k₁ : ℝ) * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hm2_le : (m : ℝ) ≤ (M : ℝ) * Int.fract ((k₂ : ℝ) * Real.pi) := by
      rw [hfl_eq]; exact Int.floor_le _
    have hm2_lt : (M : ℝ) * Int.fract ((k₂ : ℝ) * Real.pi) < (m : ℝ) + 1 := by
      rw [hfl_eq]; exact Int.lt_floor_add_one _
    have hfr_ne : Int.fract ((k₁ : ℝ) * Real.pi) ≠ Int.fract ((k₂ : ℝ) * Real.pi) := by
      intro heq
      have hdiff : ((k₁ : ℝ) - (k₂ : ℝ)) * Real.pi =
          ((⌊(k₁ : ℝ) * Real.pi⌋ - ⌊(k₂ : ℝ) * Real.pi⌋ : ℤ) : ℝ) := by
        have e1 : Int.fract ((k₁ : ℝ) * Real.pi) =
            (k₁ : ℝ) * Real.pi - ⌊(k₁ : ℝ) * Real.pi⌋ := rfl
        have e2 : Int.fract ((k₂ : ℝ) * Real.pi) =
            (k₂ : ℝ) * Real.pi - ⌊(k₂ : ℝ) * Real.pi⌋ := rfl
        push_cast
        linarith
      have hkd : (k₁ : ℝ) - (k₂ : ℝ) ≠ 0 := by
        intro hz
        apply hne
        ext
        have : (k₁ : ℕ) = (k₂ : ℕ) := by
          exact_mod_cast (sub_eq_zero.mp hz : ((k₁ : ℕ) : ℝ) = ((k₂ : ℕ) : ℝ))
        exact this
      have hrat : Real.pi =
          (((⌊(k₁ : ℝ) * Real.pi⌋ - ⌊(k₂ : ℝ) * Real.pi⌋ : ℤ) / ((k₁ : ℤ) - (k₂ : ℤ)) : ℚ) : ℝ) := by
        push_cast at hdiff ⊢
        rw [← hdiff]
        field_simp [hkd]
      exact irrational_pi.ne_rat _ hrat
    rcases lt_or_gt_of_ne hfr_ne with hlt_fr | hgt_fr
    · refine ⟨(k₂ : ℤ) - (k₁ : ℤ), -(⌊(k₂ : ℝ) * Real.pi⌋ - ⌊(k₁ : ℝ) * Real.pi⌋), ?_, ?_⟩
      · have e1 : Int.fract ((k₁ : ℝ) * Real.pi) = (k₁ : ℝ) * Real.pi - ⌊(k₁ : ℝ) * Real.pi⌋ := rfl
        have e2 : Int.fract ((k₂ : ℝ) * Real.pi) = (k₂ : ℝ) * Real.pi - ⌊(k₂ : ℝ) * Real.pi⌋ := rfl
        push_cast
        linarith
      · have hMdiff : (M : ℝ) * (Int.fract ((k₂ : ℝ) * Real.pi) - Int.fract ((k₁ : ℝ) * Real.pi)) < 1 := by
          linarith
        have hlt_div : Int.fract ((k₂ : ℝ) * Real.pi) - Int.fract ((k₁ : ℝ) * Real.pi) < 1 / (M : ℝ) :=
          (lt_div_iff₀' hMreal).mpr hMdiff
        have e1 : Int.fract ((k₁ : ℝ) * Real.pi) = (k₁ : ℝ) * Real.pi - ⌊(k₁ : ℝ) * Real.pi⌋ := rfl
        have e2 : Int.fract ((k₂ : ℝ) * Real.pi) = (k₂ : ℝ) * Real.pi - ⌊(k₂ : ℝ) * Real.pi⌋ := rfl
        push_cast
        linarith
    · refine ⟨(k₁ : ℤ) - (k₂ : ℤ), -(⌊(k₁ : ℝ) * Real.pi⌋ - ⌊(k₂ : ℝ) * Real.pi⌋), ?_, ?_⟩
      · have e1 : Int.fract ((k₁ : ℝ) * Real.pi) = (k₁ : ℝ) * Real.pi - ⌊(k₁ : ℝ) * Real.pi⌋ := rfl
        have e2 : Int.fract ((k₂ : ℝ) * Real.pi) = (k₂ : ℝ) * Real.pi - ⌊(k₂ : ℝ) * Real.pi⌋ := rfl
        push_cast
        linarith
      · have hMdiff : (M : ℝ) * (Int.fract ((k₁ : ℝ) * Real.pi) - Int.fract ((k₂ : ℝ) * Real.pi)) < 1 := by
          linarith
        have hlt_div : Int.fract ((k₁ : ℝ) * Real.pi) - Int.fract ((k₂ : ℝ) * Real.pi) < 1 / (M : ℝ) :=
          (lt_div_iff₀' hMreal).mpr hMdiff
        have e1 : Int.fract ((k₁ : ℝ) * Real.pi) = (k₁ : ℝ) * Real.pi - ⌊(k₁ : ℝ) * Real.pi⌋ := rfl
        have e2 : Int.fract ((k₂ : ℝ) * Real.pi) = (k₂ : ℝ) * Real.pi - ⌊(k₂ : ℝ) * Real.pi⌋ := rfl
        push_cast
        linarith
  exact hirr ⟨1, by norm_num⟩
