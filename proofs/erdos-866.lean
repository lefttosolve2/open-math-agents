import OMAStatements.S_erdos_866

namespace OMA

open OMA.S_erdos_866

/-- Three distinct elements of `A` with even sum are the pairwise sums of three distinct
integers. -/
lemma erdos866_hasPairwiseSums_of_triple {A : Finset ℕ} {x y z : ℕ} (hx : x ∈ A) (hy : y ∈ A)
    (hz : z ∈ A) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hpar : (x + y + z) % 2 = 0) :
    HasPairwiseSums 3 A := by
  refine ⟨![((x : ℤ) + y - z) / 2, ((x : ℤ) + z - y) / 2, ((y : ℤ) + z - x) / 2], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd hij (by decide)
      | exact ⟨x, hx, by simp; omega⟩
      | exact ⟨y, hy, by simp; omega⟩
      | exact ⟨z, hz, by simp; omega⟩

/-- At most `N` odd numbers lie in `[1, 2N]`. -/
lemma erdos866_odd_card_le {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 (2 * N)) :
    (A.filter fun x => ¬ x % 2 = 0).card ≤ N := by
  calc (A.filter fun x => ¬ x % 2 = 0).card ≤ (Finset.range N).card := by
        apply Finset.card_le_card_of_injOn (fun x => x / 2)
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          have hx' := Finset.mem_Icc.mp (hA hx.1)
          rw [Finset.mem_coe, Finset.mem_range]
          show x / 2 < N
          omega
        · intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_filter] at hx hy
          have : x / 2 = y / 2 := hxy
          omega
    _ = N := Finset.card_range N

/-- For `N ≥ 3`, every `A ⊆ [1, 2N]` with `N + 1` elements has three distinct elements with
even sum, hence contains the pairwise sums of three distinct integers. -/
lemma erdos866_isThreshold {N : ℕ} (hN : 3 ≤ N) : IsThreshold 3 N 1 := by
  intro A hA hcard
  have hsplit : (A.filter fun x => x % 2 = 0).card + (A.filter fun x => ¬ x % 2 = 0).card
      = A.card := Finset.card_filter_add_card_filter_not _
  have hodd := erdos866_odd_card_le hA
  by_cases h3 : 2 < (A.filter fun x => x % 2 = 0).card
  · obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h3
    rw [Finset.mem_filter] at ha hb hc
    exact erdos866_hasPairwiseSums_of_triple ha.1 hb.1 hc.1 hab hac hbc (by omega)
  · have hE1 : 0 < (A.filter fun x => x % 2 = 0).card := by omega
    have hO2 : 1 < (A.filter fun x => ¬ x % 2 = 0).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hE1
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hO2
    rw [Finset.mem_filter] at he ha hb
    exact erdos866_hasPairwiseSums_of_triple he.1 ha.1 hb.1 (by omega) (by omega) hab (by omega)

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_866.main) := by
  intro h
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h.1
  have h2 := hN₀ (max N₀ 3) (le_max_left _ _)
  have hle : OMA.S_erdos_866.g 3 (max N₀ 3) ≤ 1 :=
    Nat.sInf_le (OMA.erdos866_isThreshold (le_max_right _ _))
  omega
