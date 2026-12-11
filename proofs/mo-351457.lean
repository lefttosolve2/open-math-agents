import OMAStatements.S_mo_351457
import Mathlib

namespace P351457
open OMA.S_mo_351457

def Sf (n : ℕ) : ℕ := ((List.range n).map (fun k => n % (k + 1))).sum

def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || (p % d != 0))

theorem sum_range_list (f : ℕ → ℕ) : ∀ m, ∑ k ∈ Finset.range m, f k = ((List.range m).map f).sum
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_list f m, List.range_succ, List.map_append,
      List.sum_append]
    simp

theorem S_eq (n : ℕ) : S n = Sf n := by
  unfold S Sf
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    ← sum_range_list]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [add_comm]

theorem isPrimeB_iff (p : ℕ) : isPrimeB p = true ↔ p.Prime := by
  rw [Nat.prime_def_lt']
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmp hdvd => ?_⟩
    rcases h m hmp with h' | h'
    · omega
    · exact h' (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · left; exact hd2
    · right
      intro hmod
      exact h d (by omega) hd (Nat.dvd_of_mod_eq_zero hmod)

def chk (p : ℕ) : Bool :=
  if p ∈ [2, 11, 17, 2161] then isPrimeB p && decide (1 < Nat.gcd p (Sf p))
  else !isPrimeB p || decide (Nat.gcd p (Sf p) ≤ 1)

theorem all_chk : (List.range 2162).all chk = true := by decide +kernel

end P351457

open OMA.S_mo_351457 P351457 in
theorem OMA.solution : type_of% @OMA.S_mo_351457.main := by
  intro p hp
  have hc : chk p = true := by
    have := List.all_eq_true.1 all_chk p (List.mem_range.2 (by omega))
    exact this
  rw [S_eq]
  unfold chk at hc
  have hmem : p ∈ ({2, 11, 17, 2161} : Finset ℕ) ↔ p ∈ [2, 11, 17, 2161] := by simp
  rw [hmem]
  split_ifs at hc with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, isPrimeB_iff] at hc
    exact ⟨fun _ => h, fun _ => hc⟩
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    refine ⟨fun ⟨hpr, hg⟩ => ?_, fun hm => absurd hm h⟩
    rcases hc with hc | hc
    · rw [← Bool.not_eq_true, isPrimeB_iff] at hc
      exact absurd hpr hc
    · omega
