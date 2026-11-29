import OMAStatements.S_oeis_a131391
import Mathlib

open OMA.S_oeis_a131391

theorem OMA.solution : type_of% @OMA.S_oeis_a131391.main := by
  classical
  intro h m hm
  have hd1 : d 1 = 0 := by rfl
  have hne : d (m + 1) ≠ 0 := by
    intro hz
    obtain ⟨n, hn, hu⟩ := h 0
    have hn1 : n = 1 := (hu 1 ⟨by omega, hd1⟩).symm
    have hnm : n = m + 1 := (hu (m + 1) ⟨by omega, hz⟩).symm
    omega
  have pos : (∃ n : ℕ, 1 ≤ n ∧ A131391 n = m) ↔ 0 < d (m + 1) := by
    constructor
    · rintro ⟨n, hn, he⟩
      unfold A131391 at he
      have hz : Nat.nth (fun x => 0 < d (x + 1)) (n - 1) ≠ 0 := by omega
      have hh := Nat.nth_mem_of_ne_zero hz
      simpa [he] using hh
    · intro hp
      have hh : m ∈ Set.range (Nat.nth (fun x => 0 < d (x + 1))) := Nat.subset_range_nth hp
      obtain ⟨i, hi⟩ := hh
      exact ⟨i + 1, by omega, by simpa [A131391] using hi⟩
  have neg : (∃ n : ℕ, 1 ≤ n ∧ A131392 n = m) ↔ d (m + 1) < 0 := by
    constructor
    · rintro ⟨n, hn, he⟩
      unfold A131392 at he
      have hz : Nat.nth (fun x => d (x + 1) < 0) (n - 1) ≠ 0 := by omega
      have hh := Nat.nth_mem_of_ne_zero hz
      simpa [he] using hh
    · intro hp
      have hh : m ∈ Set.range (Nat.nth (fun x => d (x + 1) < 0)) := Nat.subset_range_nth hp
      obtain ⟨i, hi⟩ := hh
      exact ⟨i + 1, by omega, by simpa [A131392] using hi⟩
  rw [pos, neg]
  omega