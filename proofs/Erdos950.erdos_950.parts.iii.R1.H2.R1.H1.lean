import OMAReductions.R_Erdos950_erdos_950_parts_iii_R1_H2_R1
import Mathlib

/-!
# Erdos950.erdos_950.parts.iii.R1.H2.R1.H1: clearing the common denominator

Every `d` in the filtered set is positive and divides `P = ∏ d`, so `(P / d : ℕ) = P / d` in `ℚ`
and `∑ P / d = P * ∑ 1 / d`; dividing the integer inequality by `P > 0` gives the rational one.
-/

namespace OMA.E950H1

lemma aux (S : Finset ℕ) (hpos : ∀ d ∈ S, 0 < d) (m L : ℕ)
    (h : m * (∑ d ∈ S, (∏ e ∈ S, e) / d) ≤ L * ∏ d ∈ S, d) :
    (m : ℚ) * ∑ d ∈ S, (1 : ℚ) / (d : ℚ) ≤ L := by
  have hP : 0 < ∏ d ∈ S, d := Finset.prod_pos hpos
  have hP' : (0 : ℚ) < ((∏ d ∈ S, d : ℕ) : ℚ) := by exact_mod_cast hP
  have hcast : ((∑ d ∈ S, (∏ e ∈ S, e) / d : ℕ) : ℚ) =
      ((∏ e ∈ S, e : ℕ) : ℚ) * ∑ d ∈ S, (1 : ℚ) / (d : ℚ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (hpos d hd).ne'
    rw [Nat.cast_div (Finset.dvd_prod_of_mem _ hd) hd0]
    field_simp
  have hq : ((m * (∑ d ∈ S, (∏ e ∈ S, e) / d) : ℕ) : ℚ) ≤ ((L * ∏ d ∈ S, d : ℕ) : ℚ) :=
    Nat.cast_le.mpr h
  rw [Nat.cast_mul, Nat.cast_mul, hcast] at hq
  generalize ((∏ d ∈ S, d : ℕ) : ℚ) = P at hq hP'
  generalize ∑ d ∈ S, (1 : ℚ) / (d : ℚ) = s at hq ⊢
  by_contra hc
  push_neg at hc
  nlinarith [mul_lt_mul_of_pos_right hc hP']

end OMA.E950H1

open OMA.E950H1 in
theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_iii_R1_H2_R1.H1 := by
  intro hA m hm
  obtain ⟨N₀, hN⟩ := hA m hm
  refine ⟨N₀, fun n hn => ?_⟩
  exact aux _ (fun d hd => (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1) m _ (hN n hn)
