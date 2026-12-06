import OMAStatements.S_mo_291946
import Mathlib

/-!
# Proof of MO 291946: Central-shifted binomial sum `∑_{k=1}^z C(2z, z - k) = (4^z - C(2z, z)) / 2`

By symmetry `C(2z, z - k) = C(2z, z + k)`, doubling the sum over `1 ≤ k ≤ z` and adding `C(2z, z)`
reconstructs `∑_{j=0}^{2z} C(2z, j) = 2^(2z) = 4^z`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_291946.main := by
  intro z
  have hlower : ∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k) =
      ∑ j ∈ Finset.range z, (2 * z).choose j := by
    refine Finset.sum_bij (fun k _ => z - k) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkz⟩
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      rcases Finset.mem_Icc.mp hk₁ with ⟨_, h1⟩
      rcases Finset.mem_Icc.mp hk₂ with ⟨_, h2⟩
      omega
    · intro j hj
      have hjz : j < z := Finset.mem_range.mp hj
      refine ⟨z - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  have hupper : ∑ j ∈ Finset.Icc (z + 1) (2 * z), (2 * z).choose j =
      ∑ j ∈ Finset.range z, (2 * z).choose j := by
    refine Finset.sum_bij (fun j _ => 2 * z - j) ?_ ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      rcases Finset.mem_Icc.mp hj₁ with ⟨_, h1⟩
      rcases Finset.mem_Icc.mp hj₂ with ⟨_, h2⟩
      omega
    · intro i hi
      have hiz : i < z := Finset.mem_range.mp hi
      refine ⟨2 * z - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      have hj2 : j ≤ 2 * z := (Finset.mem_Icc.mp hj).2
      exact (Nat.choose_symm hj2).symm
  have hsplit : ∑ j ∈ Finset.range (2 * z + 1), (2 * z).choose j =
      (∑ j ∈ Finset.range z, (2 * z).choose j) + (2 * z).choose z +
        ∑ j ∈ Finset.Icc (z + 1) (2 * z), (2 * z).choose j := by
    have hset : Finset.range (2 * z + 1) =
        Finset.range z ∪ insert z (Finset.Icc (z + 1) (2 * z)) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range, Finset.mem_Icc]
      omega
    have hdisj1 : Disjoint (Finset.range z) (insert z (Finset.Icc (z + 1) (2 * z))) := by
      rw [Finset.disjoint_left]
      intro j hj hmem
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc] at hj hmem
      omega
    have hnotmem : z ∉ Finset.Icc (z + 1) (2 * z) := by
      simp [Finset.mem_Icc]
    rw [hset, Finset.sum_union hdisj1, Finset.sum_insert hnotmem]
    ring
  have htot : ∑ j ∈ Finset.range (2 * z + 1), (2 * z).choose j = 4 ^ z := by
    rw [Nat.sum_range_choose]
    have : (4 : ℕ) ^ z = 2 ^ (2 * z) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact this.symm
  have hnat : 2 * (∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k)) + (2 * z).choose z = 4 ^ z := by
    rw [hlower]
    linarith [hsplit, hupper, htot]
  have hq : 2 * (∑ k ∈ Finset.Icc 1 z, ((2 * z).choose (z - k) : ℚ)) + ((2 * z).choose z : ℚ) =
      (4 : ℚ) ^ z := by
    exact_mod_cast hnat
  linarith
