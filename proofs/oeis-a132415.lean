import OMAStatements.S_oeis_a132415
import Mathlib

-- Problem: OEIS A132415, indices of primes in A033461 (Kotesovec's conjecture).
-- Upstream: formal-conjectures statements/oeis-a132415.lean:0 (declaration OMA.S_oeis_a132415.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! For `n > 0`, `ways n = A033461 n`: a set `S` of positive integers with `∑ k² = n` corresponds to
the partition of `n` with parts `{k² : k ∈ S}` (distinct squares), with inverse `p ↦ {√i : i ∈ p}`.
For `n = 0`, `A033461 0 ≤ |Partition 0| = 1` is not prime, so the two predicates defining the
sequences agree for every `n`, and so do their `Nat.nth`. -/

namespace A132415Aux

open OMA.S_oeis_a132415

/-- The partition with parts `k²`, `k ∈ S`. -/
def toPart (n : ℕ) (S : Finset ℕ) (h0 : 0 ∉ S) (hs : ∑ k ∈ S, k ^ 2 = n) : Nat.Partition n where
  parts := S.val.map (fun k => k ^ 2)
  parts_pos := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hi
    have hk0 : k ≠ 0 := fun h => h0 (h ▸ hk)
    exact pow_pos (Nat.pos_of_ne_zero hk0) 2
  parts_sum := hs

theorem sq_inj : Function.Injective (fun k : ℕ => k ^ 2) := Nat.pow_left_injective (by norm_num)

theorem sqrt_sq_of_isSquare {i : ℕ} (h : IsSquare i) : (Nat.sqrt i) ^ 2 = i := by
  obtain ⟨r, rfl⟩ := h
  rw [Nat.sqrt_eq, sq]

theorem ways_eq (n : ℕ) : ways n = A033461 n := by
  unfold ways A033461
  refine Finset.card_bij (fun S hS => toPart n S (Finset.mem_filter.1 hS).2.1
    (Finset.mem_filter.1 hS).2.2) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨S.nodup.map sq_inj, ?_⟩
    intro i hi
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.1 hi
    exact ⟨k, by ring⟩
  · intro S hS T hT h
    have h1 := congrArg Nat.Partition.parts h
    exact Finset.val_injective (Multiset.map_injective sq_inj h1)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hnd, hsq⟩ := hp
    have hinj : ∀ x ∈ p.parts, ∀ y ∈ p.parts, Nat.sqrt x = Nat.sqrt y → x = y := by
      intro x hx y hy hxy
      rw [← sqrt_sq_of_isSquare (hsq x hx), ← sqrt_sq_of_isSquare (hsq y hy), hxy]
    have hnd2 : (p.parts.map Nat.sqrt).Nodup := hnd.map_on hinj
    have hval : (p.parts.map Nat.sqrt).toFinset.val = p.parts.map Nat.sqrt := by
      rw [Multiset.toFinset_val, hnd2.dedup]
    have hmap : (p.parts.map Nat.sqrt).toFinset.val.map (fun k => k ^ 2) = p.parts := by
      rw [hval, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id p.parts]
      apply Multiset.map_congr rfl
      intro i hi
      exact sqrt_sq_of_isSquare (hsq i hi)
    have hmem : (p.parts.map Nat.sqrt).toFinset ∈
        ((Finset.range (Nat.sqrt n + 1)).powerset.filter
          (fun S => 0 ∉ S ∧ ∑ k ∈ S, k ^ 2 = n)) := by
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        rw [Multiset.mem_toFinset, Multiset.mem_map] at hk
        obtain ⟨i, hi, rfl⟩ := hk
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Nat.sqrt_le_sqrt (Nat.Partition.le_of_mem_parts hi))
      · intro h0
        rw [Multiset.mem_toFinset, Multiset.mem_map] at h0
        obtain ⟨i, hi, hi0⟩ := h0
        have h1 := sqrt_sq_of_isSquare (hsq i hi)
        rw [hi0] at h1
        have h2 := p.parts_pos hi
        omega
      · show ((p.parts.map Nat.sqrt).toFinset.val.map (fun k => k ^ 2)).sum = n
        rw [hmap, p.parts_sum]
    exact ⟨_, hmem, Nat.Partition.ext hmap⟩

theorem solve : ∀ k : ℕ, 1 ≤ k → a k = primeIndex k := by
  intro k _
  unfold a primeIndex
  congr 1
  funext n
  apply propext
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [lt_self_iff_false, false_and, false_iff]
    intro hp
    have h1 : A033461 0 ≤ 1 := by
      unfold A033461
      calc _ ≤ (Finset.univ : Finset (Nat.Partition 0)).card := Finset.card_filter_le _ _
        _ = 1 := by rw [Finset.card_univ, Fintype.card_unique]
    have := hp.two_le
    omega
  · rw [ways_eq]
    exact ⟨fun h => h.2, fun h => ⟨hn, h⟩⟩

end A132415Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a132415.main := A132415Aux.solve
