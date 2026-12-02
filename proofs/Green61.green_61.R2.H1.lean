import OMAReductions.R_Green61_green_61_R2
import Mathlib

open scoped Pointwise Topology
open Filter

theorem OMA.solution : OMA.R_Green61_green_61_R2.H1 := by
  intro hcore
  classical
  let P : ℕ → Finset ℕ → Prop := fun n A => (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A
  have hA0 : ∀ n, P n (insert 0 ((Finset.Icc 1 n).image (· ^ 2))) := by
    intro n x hx
    exact Finset.mem_add.mpr ⟨x, Finset.mem_insert_of_mem hx, 0, Finset.mem_insert_self _ _,
      add_zero x⟩
  let m : ℕ → ℕ := fun n => sInf {k | ∃ A, P n A ∧ A.card = k}
  have hne : ∀ n, ({k | ∃ A, P n A ∧ A.card = k} : Set ℕ).Nonempty := fun n => ⟨_, _, hA0 n, rfl⟩
  have hmem : ∀ n, ∃ A, P n A ∧ A.card = m n := fun n => Nat.sInf_mem (hne n)
  have hle : ∀ n A, P n A → m n ≤ A.card := fun n A h => Nat.sInf_le ⟨A, h, rfl⟩
  have hpos : ∀ n, 1 ≤ n → ∀ A, P n A → 1 ≤ A.card := by
    intro n hn A h
    have h1 : 1 ∈ (Finset.Icc 1 n).image (· ^ 2) :=
      Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, by norm_num⟩
    obtain ⟨a, ha, b, hb, -⟩ := Finset.mem_add.mp (h h1)
    exact Finset.card_pos.mpr ⟨a, ha⟩
  have hm1 : ∀ n, 1 ≤ n → 1 ≤ m n := by
    intro n hn
    obtain ⟨A, hA, hc⟩ := hmem n
    rw [← hc]
    exact hpos n hn A hA
  refine ⟨fun n => max 0 (1 - Real.log (m n) / Real.log n), ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨N₀, hN⟩ := hcore (j + 1)
    refine ⟨max N₀ 2, fun n hn2 => ?_⟩
    have hn2' : 2 ≤ n := le_of_max_le_right hn2
    obtain ⟨A, hA, hc⟩ := hmem n
    have h := hN n (le_of_max_le_left hn2) A hA
    rw [hc] at h
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2'
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hmR : (1 : ℝ) ≤ m n := by exact_mod_cast hm1 n (by omega)
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have l : ((j : ℝ) + 1) * Real.log n ≤ ((j : ℝ) + 1 + 1) * Real.log (m n) := by
      have a : (n : ℝ) ^ (j + 1) ≤ ((m n : ℝ)) ^ (j + 1 + 1) := by exact_mod_cast h
      have b := Real.log_le_log (by positivity) a
      rw [Real.log_pow, Real.log_pow] at b
      push_cast at b
      linarith
    have hj2 : (0 : ℝ) < (j : ℝ) + 1 + 1 := by positivity
    have hlow : 1 - Real.log (m n) / Real.log n ≤ 1 / ((j : ℝ) + 1) := by
      have hq : ((j : ℝ) + 1) / ((j : ℝ) + 1 + 1) ≤ Real.log (m n) / Real.log n := by
        rw [div_le_div_iff₀ hj2 hln]
        linarith
      have e : 1 - ((j : ℝ) + 1) / ((j : ℝ) + 1 + 1) = 1 / ((j : ℝ) + 1 + 1) := by
        field_simp
        ring
      have hlt : 1 / ((j : ℝ) + 1 + 1) ≤ 1 / ((j : ℝ) + 1) :=
        one_div_le_one_div_of_le hj1 (by linarith)
      linarith
    have h0 : 0 ≤ max 0 (1 - Real.log (m n) / Real.log n) := le_max_left _ _
    have hle1 : max 0 (1 - Real.log (m n) / Real.log n) ≤ 1 / ((j : ℝ) + 1) :=
      max_le (by positivity) hlow
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith
  · intro n hn A hA
    have hcard := hle n A hA
    have hA1 := hpos n hn A hA
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [Nat.cast_one, Real.one_rpow]
      exact_mod_cast hA1
    · have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hge
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hmR : (0 : ℝ) < m n := by exact_mod_cast hm1 n hn
      have hid : (n : ℝ) ^ (Real.log (m n) / Real.log n) = m n := by
        rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hln.ne', Real.exp_log hmR]
      have h1 : (n : ℝ) ^ (1 - max 0 (1 - Real.log (m n) / Real.log n)) ≤
          (n : ℝ) ^ (Real.log (m n) / Real.log n) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        have := le_max_right 0 (1 - Real.log (m n) / Real.log n)
        linarith
      rw [hid] at h1
      have h2 : (m n : ℝ) ≤ A.card := by exact_mod_cast hcard
      exact le_trans h1 h2
