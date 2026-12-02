import OMAStatements.S_mo_341331
import Mathlib

open Polynomial Finset OMA.S_mo_341331

theorem OMA.solution : type_of% @OMA.S_mo_341331.main := by
  classical
  constructor
  · intro p hp n
    let candidates (x : ℝ) : Finset ℕ := {⌊x⌋₊ - 1, ⌊x⌋₊}
    let cover := p.roots.toFinset.biUnion candidates
    have hsub : hits p n ⊆ (cover : Set ℕ) := by
      intro k hk
      obtain ⟨hk1, -, x, hx, hroot⟩ := hk
      have hxk : k ≤ ⌊x⌋₊ := (Nat.le_floor_iff' (by omega)).mpr hx.1
      have hxk' : ⌊x⌋₊ ≤ k+1 := Nat.floor_le_of_le (by simpa using hx.2)
      have hxc : x ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hroot)
      have hkc : k ∈ candidates x := by
        simp only [candidates, mem_insert, mem_singleton]
        omega
      exact mem_biUnion.mpr ⟨x,hxc,hkc⟩
    calc
      _ ≤ cover.card := by simpa using Set.ncard_le_ncard hsub cover.finite_toSet
      _ ≤ ∑ x ∈ p.roots.toFinset, (candidates x).card := card_biUnion_le
      _ ≤ ∑ _ ∈ p.roots.toFinset, 2 := by
        exact sum_le_sum fun x _ => (card_insert_le _ _).trans (by simp)
      _ ≤ 2 * p.natDegree := by
        have h := (Multiset.toFinset_card_le p.roots).trans p.card_roots'
        simpa [mul_comm] using Nat.mul_le_mul_left 2 h
  · intro h
    let p : ℝ[X] := X - C 2
    have hp : p.natDegree = 1 := by simp [p]
    have hne : p ≠ 0 := by intro he; simp [he] at hp
    have hl : ({1,2} : Set ℕ) ⊆ hits p 2 := by
      intro k hk
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl
      · exact ⟨by decide, by decide, 2, by norm_num, by norm_num [p]⟩
      · exact ⟨by decide, by decide, 2, by norm_num, by norm_num [p]⟩
    have hf : (hits p 2).Finite := Set.Finite.subset (Set.finite_Icc 1 2) fun k hk => ⟨hk.1,hk.2.1⟩
    have hlow : 2 ≤ (hits p 2).ncard := by simpa using Set.ncard_le_ncard hl hf
    have hup := h p hne 2
    omega
