import OMAReductions.R_oeis_a002091_R1
import Mathlib
-- Step oeis-a002091.R1.H1: hypothesis H1 of reduction oeis-a002091.R1
-- Credit: @ehsanmok

namespace A002091H1
def primeB (n : ℕ) : Bool := 2 ≤ n && (List.range n).all fun d => d < 2 || n % d != 0

theorem primeB_sound {n : ℕ} (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rw [Nat.prime_def_lt]
  refine ⟨h.1, fun m hm hdvd => ?_⟩
  rcases h.2 m hm with h2 | h2
  · interval_cases m
    · rw [zero_dvd_iff] at hdvd
      omega
    · rfl
  · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) h2

def check : Bool := (List.range 301).all fun k =>
  k < 7 || k % 2 == 0 || (List.range 20).any fun p => primeB p && primeB (k - 2 * p) && 2 * p < k

theorem check_ok : check = true := by decide +kernel

end A002091H1

open A002091H1

theorem OMA.solution : OMA.R_oeis_a002091_R1.H1 := by
  intro k hk hodd h5
  have hodd' : k % 2 = 1 := Nat.odd_iff.mp hodd
  have hc := check_ok
  simp only [check, List.all_eq_true, List.mem_range] at hc
  have hk' := hc k (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true] at hk'
  rcases hk' with (h | h) | ⟨p, -, ⟨hp, hq⟩, hlt⟩
  · omega
  · omega
  · exact ⟨p, k - 2 * p, primeB_sound hp, primeB_sound hq, by omega⟩
