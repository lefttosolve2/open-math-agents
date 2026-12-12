import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1
import Mathlib

/-! The odd divisors of 2n and n coincide. Complementary divisors cancel in
characteristic two except for the middle divisor of a square. -/

namespace PartitionOnoArtinSchreier


open Finset

noncomputable def sigmaSeries : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => ∑ m ∈ n.divisors, (m : ZMod 2)

noncomputable def oddTheta : PowerSeries (ZMod 2) := by
  classical
  exact PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0



open Finset PowerSeries

/-- The odd divisors of twice an integer are precisely its original odd divisors. -/
private theorem sigma_double (n : ℕ) :
    (∑ d ∈ (2*n).divisors, (d : ZMod 2)) = ∑ d ∈ n.divisors, (d : ZMod 2) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  symm
  apply Finset.sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (dvd_mul_left n 2),
      mul_ne_zero (by decide) hn⟩
  intro d hd hnd
  apply ZMod.natCast_eq_zero_iff_even.mpr
  by_contra h
  have hodd : Odd d := Nat.not_even_iff_odd.mp h
  exact hnd (Nat.mem_divisors.mpr ⟨(Nat.coprime_two_right.mpr hodd).dvd_mul_left.mp
    (Nat.dvd_of_mem_divisors hd), hn⟩)

/-- Off-diagonal complementary divisors cancel in characteristic two. -/
private theorem divisor_pairs_mod_two {n : ℕ} (hn : n ≠ 0) :
    (∑ _d ∈ n.divisors, (1 : ZMod 2)) = if IsSquare n then 1 else 0 := by
  classical
  let diag (a : ℕ × ℕ) : ZMod 2 := if a.1 = a.2 then 1 else 0
  let off (a : ℕ × ℕ) : ZMod 2 := if a.1 = a.2 then 0 else 1
  have hoff : ∑ a ∈ n.divisorsAntidiagonal, off a = 0 := by
    apply Finset.sum_involution (fun a _ => a.swap)
    · rintro ⟨a,b⟩ _
      by_cases h : a = b <;> simp [off, h, Ne.symm, CharTwo.add_self_eq_zero]
    · rintro ⟨a,b⟩ _ h he
      have h' : a = b := (congrArg Prod.snd he)
      simp [off, h'] at h
    · intro a _
      rfl
    · exact fun a ha => Nat.swap_mem_divisorsAntidiagonal.mpr ha
  calc
    _ = ∑ a ∈ n.divisorsAntidiagonal, (1 : ZMod 2) :=
      (Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ZMod 2))).symm
    _ = ∑ a ∈ n.divisorsAntidiagonal, (diag a + off a) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a.1 = a.2 <;> simp [diag, off, h]
    _ = ∑ a ∈ n.divisorsAntidiagonal, diag a := by rw [Finset.sum_add_distrib, hoff, add_zero]
    _ = _ := by
      split_ifs with hs
      · obtain ⟨r, hr⟩ := hs
        rw [Finset.sum_eq_single (r,r)]
        · simp [diag]
        · rintro ⟨a,b⟩ hab hne
          have hp := (Nat.mem_divisorsAntidiagonal.mp hab).1
          have h : a ≠ b := by
            rintro rfl
            have ha : a = r := by nlinarith [hr, hp]
            exact hne (by simp [ha])
          simp [diag, h]
        · exact fun h => (h (Nat.mem_divisorsAntidiagonal.mpr ⟨hr.symm,hn⟩)).elim
      · apply Finset.sum_eq_zero
        rintro ⟨a,b⟩ hab
        have hp := (Nat.mem_divisorsAntidiagonal.mp hab).1
        have h : a ≠ b := by
          rintro rfl
          exact hs ⟨a, hp.symm⟩
        simp [diag, h]

/-- The divisor-sum series satisfies an Artin–Schreier equation whose right
side records the odd squares. The power-series Frobenius calculation also
appears in @justusklocke-cloud's parent reduction (open-math-agents #18755). -/
theorem sigma_artin_schreier : sigmaSeries^2 + sigmaSeries = oddTheta := by
  classical
  have hsq : sigmaSeries ^ 2 = sigmaSeries.expand 2 (by decide) := by
    have h := MvPowerSeries.map_frobenius_expand 2 (by decide) (f := sigmaSeries)
    rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
    exact h.symm
  ext n
  rw [map_add, hsq]
  by_cases he : 2 ∣ n
  · obtain ⟨k, rfl⟩ := he
    rw [PowerSeries.coeff_expand_mul]
    simp only [sigmaSeries, oddTheta, PowerSeries.coeff_mk]
    rw [sigma_double]
    have hodd : ¬ Odd (2*k) := by simp
    simp [hodd, CharTwo.add_self_eq_zero]
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ he, zero_add]
    have hodd : Odd n := Nat.not_even_iff_odd.mp (fun h => he (even_iff_two_dvd.mp h))
    simp only [sigmaSeries, oddTheta, PowerSeries.coeff_mk, hodd, true_and]
    rw [← divisor_pairs_mod_two (n := n) (by rintro rfl; simp at he)]
    exact Finset.sum_congr rfl fun d hd =>
      (hodd.of_dvd_nat (Nat.dvd_of_mem_divisors hd)).natCast_zmod_two


end PartitionOnoArtinSchreier

theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1.H2 :=
  PartitionOnoArtinSchreier.sigma_artin_schreier
