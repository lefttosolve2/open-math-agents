import OMAReductions.R_Erdos1060_erdos_1060_parts_i_R1

namespace OMAErdos1060H1

open Asymptotics Finset Filter Real
open scoped ArithmeticFunction.sigma Classical

def Mf (N : ℕ → ℕ) (n : ℕ) : ℕ := Nat.findGreatest (fun m => 1 ≤ m ∧ N m ≤ n) n

theorem le_Mf (N : ℕ → ℕ) (K n : ℕ) (h1 : K ≤ n) (h2 : 1 ≤ K) (h3 : N K ≤ n) : K ≤ Mf N n :=
  Nat.le_findGreatest h1 ⟨h2, h3⟩

theorem Mf_spec (N : ℕ → ℕ) (n : ℕ) (h : Mf N n ≠ 0) : 1 ≤ Mf N n ∧ N (Mf N n) ≤ n :=
  Nat.findGreatest_of_ne_zero (P := fun m => 1 ≤ m ∧ N m ≤ n) rfl h

theorem le_sigma (k : ℕ) (hk : k ≠ 0) : k ≤ σ 1 k := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self k hk)

theorem card_le (n : ℕ) (hn : 1 ≤ n) :
    #{k ≤ n | k * σ 1 k = n} ≤ (n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).card := by
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_Iic, Nat.mem_divisors] at hk ⊢
  obtain ⟨_, he⟩ := hk
  have hk0 : k ≠ 0 := by rintro rfl; simp at he; omega
  refine ⟨⟨Dvd.intro _ he, by omega⟩, Nat.le_sqrt.mpr ?_, he⟩
  calc k * k ≤ k * σ 1 k := Nat.mul_le_mul_left k (le_sigma k hk0)
    _ = n := he

theorem main_H1 : OMA.R_Erdos1060_erdos_1060_parts_i_R1.H1 := by
  intro hyp
  choose! N hN using hyp
  refine ⟨fun n => 1 / ((Mf N n : ℝ) * Real.log (Real.log n)), ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / c)
    filter_upwards [eventually_ge_atTop (max (K + 1) (N (K + 1)))] with n hn
    have hMn : K + 1 ≤ Mf N n :=
      le_Mf N (K + 1) n (le_of_max_le_left hn) (by omega) (le_of_max_le_right hn)
    have hMpos : (0 : ℝ) < Mf N n := by exact_mod_cast (by omega : 0 < Mf N n)
    have hcM : 1 / (Mf N n : ℝ) ≤ c := by
      rw [div_le_iff₀ hMpos]
      have h1 : (K : ℝ) + 1 ≤ Mf N n := by exact_mod_cast hMn
      have h2 := (div_lt_iff₀ hc).mp hK
      nlinarith
    show ‖1 / ((Mf N n : ℝ) * Real.log (Real.log n))‖ ≤ c * ‖1 / Real.log (Real.log (n : ℝ))‖
    rw [← one_div_mul_one_div, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact hcM
  · filter_upwards [eventually_ge_atTop (max 1 (N 1))] with n hn
    have h1 : 1 ≤ Mf N n := le_Mf N 1 n (le_of_max_le_left hn) le_rfl (le_of_max_le_right hn)
    have hs := Mf_spec N n (by omega)
    have hb := hN (Mf N n) hs.1 n hs.2
    refine le_trans ?_ hb
    exact_mod_cast card_le n (le_of_max_le_left hn)

end OMAErdos1060H1

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_i_R1.H1 := OMAErdos1060H1.main_H1
