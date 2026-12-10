import OMAStatements.S_oeis_a293858
import Mathlib

-- Problem: oeis-a293858
-- Upstream: https://oeis.org/A293858
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_oeis_a293858.main := by
  open OMA.S_oeis_a293858 in
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro n hn ⟨q0, hq0, hq0p, hq0n⟩
  have hmem : ∀ q, q ∈ goodPrimes n ↔ q ≤ n / 2 ∧ q.Prime ∧ (n - q).Prime := by
    intro q
    simp only [goodPrimes, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
  have hne : (goodPrimes n).Nonempty := ⟨q0, (hmem q0).2 ⟨hq0, hq0p, hq0n⟩⟩
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup _ hne id
  have hpn : nearest n = p := hpeq
  obtain ⟨hp1, hp2, hp3⟩ := (hmem p).1 hp
  have hle : ∀ q, q ≤ n / 2 → q.Prime → (n - q).Prime → q ≤ p := by
    intro q h1 h2 h3
    have := Finset.le_sup (f := id) ((hmem q).2 ⟨h1, h2, h3⟩)
    rw [← hpn]; exact this
  have hfm : ∀ q, q ∈ failedPrimes n ↔ q.Prime ∧ p < q ∧ q ≤ n / 2 := by
    intro q
    simp only [failedPrimes, Finset.mem_filter, Finset.mem_range, hpn]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h2⟩
  refine ⟨p, (failedPrimes n).sort (· ≥ ·), hpn.symm, hp1, hp2, hp3,
    Finset.sortedGT_sort _, ?_, ?_, ?_, ?_, ?_⟩
  · intro q; rw [Finset.mem_sort, hfm]
  · intro q hq h
    rw [Finset.mem_sort, hfm] at hq
    have := hle q hq.2.2 hq.1 h
    omega
  · intro q h1 h2 h3
    have := hle q h1 h2 h3
    omega
  · rw [Finset.length_sort]; rfl
  · intro hpr
    have h2 : n - n / 2 = n / 2 := by
      obtain ⟨k, hk⟩ := hn; omega
    have := hle (n / 2) le_rfl hpr (by rw [h2]; exact hpr)
    rw [List.eq_nil_iff_forall_not_mem]
    intro q hq
    rw [Finset.mem_sort, hfm] at hq
    omega
