import OMAReductions.R_oeis_a287116_R1
import Mathlib

namespace A287116W
open OMA.S_oeis_a287116

def bad (n : ℕ) : Bool :=
  (List.range' 1 ((n + 1) / 3)).any fun a =>
    (List.range' 1 ((n + 1) / 3 / a)).any fun b =>
      (List.range' 1 ((n + 1) / 3 / (a * b))).any fun t =>
        decide (n < 4 * (a * b * t)) && decide ((4 * (a * b * t) - n) ∣ a + b)

lemma bad_of_rep (n : ℕ) (h : Rep n) : bad n = true := by
  obtain ⟨a, b, M, d, ha, hb, hM, hd, hnd, hab, hdab⟩ := h
  obtain ⟨t, rfl⟩ := hab
  have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hM)
  have hab1 : 0 < a * b := Nat.mul_pos ha hb
  have habM : a * b ≤ a * b * t := Nat.le_mul_of_pos_right _ ht
  have hdle : d ≤ a + b := Nat.le_of_dvd (by omega) hdab
  have h1 : a + b ≤ a * b + 1 := by nlinarith
  have hK : a * b * t ≤ (n + 1) / 3 := by omega
  have haK : a ≤ (n + 1) / 3 := by nlinarith
  have hbK : b ≤ (n + 1) / 3 / a := (Nat.le_div_iff_mul_le ha).mpr (by nlinarith)
  have htK : t ≤ (n + 1) / 3 / (a * b) := (Nat.le_div_iff_mul_le hab1).mpr (by nlinarith)
  have e : 4 * (a * b * t) - n = d := by omega
  simp only [bad, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range'_1]
  exact ⟨a, ⟨by omega, by omega⟩, b, ⟨by omega, by omega⟩, t, ⟨by omega, by omega⟩, by omega,
    by rw [e]; exact hdab⟩

lemma b288 : bad 288 = false := by decide +kernel
lemma b336 : bad 336 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b4545 : bad 4545 = false := by decide +kernel

end A287116W

theorem OMA.solution : OMA.R_oeis_a287116_R1.H2 := by
  intro n hn
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl
  · refine ⟨by norm_num, fun hs => ?_, fun h => ?_⟩
    · obtain ⟨r, hr⟩ := hs
      exact absurd ((Nat.exists_mul_self _).mp ⟨r, hr.symm⟩) (by decide +kernel)
    have := A287116W.bad_of_rep _ h
    rw [A287116W.b288] at this
    exact absurd this (by decide)
  · refine ⟨by norm_num, fun hs => ?_, fun h => ?_⟩
    · obtain ⟨r, hr⟩ := hs
      exact absurd ((Nat.exists_mul_self _).mp ⟨r, hr.symm⟩) (by decide +kernel)
    have := A287116W.bad_of_rep _ h
    rw [A287116W.b336] at this
    exact absurd this (by decide)
  · refine ⟨by norm_num, fun hs => ?_, fun h => ?_⟩
    · obtain ⟨r, hr⟩ := hs
      exact absurd ((Nat.exists_mul_self _).mp ⟨r, hr.symm⟩) (by decide +kernel)
    have := A287116W.bad_of_rep _ h
    rw [A287116W.b4545] at this
    exact absurd this (by decide)
