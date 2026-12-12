import OMAReductions.R_Erdos100_erdos_100_R1

namespace OMA.R_Erdos100_erdos_100_R1_H2_R1

open scoped EuclideanGeometry Classical

/-- Packing the sparse circles into unit intervals. -/
def H1 : Prop :=
  ∀ (A : Finset ℝ²) (p : ℝ²) (m b : ℕ), p ∈ A →
    Erdos100.DistancesSeparated A → (∀ q ∈ A, dist p q < (b : ℝ)) →
    (A.filter fun q => (A.filter fun r => dist p r = dist p q).card ≤ m).card ≤ b * m

/-- It suffices to handle sets where at every center more than half the
points belong to circles of multiplicity greater than a fixed threshold. -/
def H2 : Prop :=
  ∃ m k N : ℕ, 3 ≤ m ∧ 1 ≤ k ∧ ∀ A : Finset ℝ², N ≤ A.card →
    Erdos100.DistancesSeparated A →
    (∀ p ∈ A, 2 * (A.filter fun q => (A.filter fun r => dist p r = dist p q).card ≤ m).card < A.card) →
    ∃ p ∈ A, ∃ q ∈ A, (A.card : ℝ) < (k : ℝ) * dist p q

theorem packing : H1 := by
  intro A p m b hp hs hb
  let f : ℝ² → ℕ := fun q => ⌊dist p q⌋₊
  have hmap : Set.MapsTo f (↑(A.filter fun q => (A.filter fun r => dist p r = dist p q).card ≤ m) : Set ℝ²) ↑(Finset.range b) := by
    intro q hq
    exact Finset.mem_range.mpr ((Nat.floor_lt dist_nonneg).mpr
      (hb q (Finset.mem_filter.mp hq).1))
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _i ∈ Finset.range b, m := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : ((A.filter fun q => (A.filter fun r => dist p r = dist p q).card ≤ m).filter fun q => f q = i).Nonempty
      · obtain ⟨q, hq⟩ := h
        obtain ⟨hq, hqi⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqa, hqm⟩ := Finset.mem_filter.mp hq
        apply le_trans (Finset.card_le_card ?_) hqm
        intro r hr
        obtain ⟨hr, hri⟩ := Finset.mem_filter.mp hr
        have hra := (Finset.mem_filter.mp hr).1
        refine Finset.mem_filter.mpr ⟨hra, ?_⟩
        by_contra he
        have sep := hs p r p q hp hra hp hqa he
        have eq : ⌊dist p r⌋₊ = ⌊dist p q⌋₊ := hri.trans hqi.symm
        have lo := Nat.floor_le (dist_nonneg (x := p) (y := r))
        have hi := Nat.lt_floor_add_one (dist p r)
        rw [eq] at lo hi
        have lq := Nat.floor_le (dist_nonneg (x := p) (y := q))
        have uq := Nat.lt_floor_add_one (dist p q)
        exact (not_lt.mpr sep) (abs_lt.mpr ⟨by linarith, by linarith⟩)
      · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
        exact Nat.zero_le _
    _ = b * m := by simp

theorem main : H1 → H2 → OMA.R_Erdos100_erdos_100_R1.H2 := by
  rintro pack ⟨m, k, N, hm, hk, core⟩
  refine ⟨max k (4 * m), max N (4 * m + 1), by omega, ?_⟩
  intro n hn A ha hs
  subst n
  let K := max k (4 * m)
  by_contra! h
  have rich : ∀ p ∈ A, 2 * (A.filter fun q => (A.filter fun r => dist p r = dist p q).card ≤ m).card < A.card := by
    intro p hp
    let b := A.card / K + 1
    have hK : 0 < K := by unfold K; omega
    have bound : A.card < K * b := by
      unfold b
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.mod_add_div A.card K
      have := Nat.mod_lt A.card hK
      omega
    have hb : ∀ q ∈ A, dist p q < (b : ℝ) := by
      intro q hq
      apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
      exact lt_of_le_of_lt (h p hp q hq) (by exact_mod_cast bound)
    have hcount := pack A p m b hp hs hb
    have hdiv : 4 * m * (A.card / K) ≤ A.card :=
      le_trans (Nat.mul_le_mul_right _ (le_max_right k (4 * m))) (Nat.mul_div_le _ _)
    unfold b at hcount
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (A.card / K)] at hcount
    rw [Nat.mul_assoc] at hdiv
    omega
  obtain ⟨p, hp, q, hq, hlt⟩ := core A (by omega) hs rich
  exact (not_lt.mpr (h p hp q hq)) (hlt.trans_le
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) dist_nonneg))

end OMA.R_Erdos100_erdos_100_R1_H2_R1
