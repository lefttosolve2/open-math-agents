import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2_H1_R2_H3_R1

-- Problem: Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R2.H1.R2.H3.R1.H2
-- Freiman embedding. If a + i d (i < k) all lie in the image of S ⊆ [1, N] in ZMod p with
-- p > 2N, pick lifts x i ∈ S. Consecutive integer gaps x (i+1) - x i are congruent to the
-- first gap mod p and both lie in (-N, N), so they are all equal: the lifts form an integer
-- progression with nonzero step δ. Read forwards (δ > 0) or backwards (δ < 0), it is a
-- k-term progression in S with positive step.

namespace OMA_Freiman_R1H2

/-- Two integers of absolute value below `N` that agree modulo `p > 2N` are equal. -/
lemma eq_of_cast_eq {p N : ℕ} (hp : 2 * N < p) {u v : ℤ} (hu : |u| < N) (hv : |v| < N)
    (h : ((u : ℤ) : ZMod p) = ((v : ℤ) : ZMod p)) : u = v := by
  have hdvd : (p : ℤ) ∣ u - v := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h, sub_self]
  have hlt : |u - v| < (p : ℤ) := by
    have := abs_sub u v
    have hp' : (2 * N : ℤ) < p := by exact_mod_cast hp
    linarith
  linarith [Int.eq_zero_of_abs_lt_dvd hdvd hlt]

theorem main (k N p : ℕ) (hk : 3 ≤ k) (hp2 : 2 * N < p) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
      a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  rintro ⟨a, d, hd, hmem⟩
  have hlift : ∀ i, ∃ x : ℕ, i < k → x ∈ S ∧ (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i
    by_cases hi : i < k
    · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hmem i hi)
      exact ⟨x, fun _ => ⟨hx, hxe⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using hlift
  have hbd : ∀ i, i < k → 1 ≤ x i ∧ x i ≤ N := fun i hi =>
    Finset.mem_Icc.mp (hS (hx i hi).1)
  set δ : ℤ := (x 1 : ℤ) - x 0 with hδ
  have hδd : ((δ : ℤ) : ZMod p) = d := by
    rw [hδ]; push_cast
    rw [(hx 1 (by omega)).2, (hx 0 (by omega)).2]; push_cast; ring
  have hδN : |δ| < N := by
    have h0 := hbd 0 (by omega); have h1 := hbd 1 (by omega)
    rw [abs_lt]; constructor <;> omega
  -- every consecutive gap equals δ
  have hgap : ∀ i, i + 1 < k → (x (i + 1) : ℤ) - x i = δ := by
    intro i hi
    have hi0 := hbd i (by omega); have hi1 := hbd (i + 1) hi
    apply eq_of_cast_eq hp2 _ hδN
    · rw [hδd]; push_cast
      rw [(hx (i + 1) hi).2, (hx i (by omega)).2]; push_cast; ring
    · rw [abs_lt]; constructor <;> omega
  have hprog : ∀ i, i < k → (x i : ℤ) = x 0 + i * δ := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have := hgap i hi
      have := ih (by omega)
      push_cast
      linarith
  have hδ0 : δ ≠ 0 := by
    intro h0; apply hd; rw [← hδd, h0]; simp
  rcases lt_or_gt_of_ne hδ0 with hneg | hpos
  · -- read the progression backwards
    apply hfree
    refine ⟨x (k - 1), δ.natAbs, by omega, fun j hj => ?_⟩
    have hxk := hprog (k - 1) (by omega)
    have hxj := hprog (k - 1 - j) (by omega)
    have heq : x (k - 1) + j * δ.natAbs = x (k - 1 - j) := by
      have hc1 : ((k - 1 - j : ℕ) : ℤ) = (k : ℤ) - 1 - j := by omega
      have hc2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have : ((x (k - 1) + j * δ.natAbs : ℕ) : ℤ) = (x (k - 1 - j) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Int.natCast_natAbs, abs_of_neg hneg]
        linear_combination hxk - hxj + δ * (hc2 - hc1)
      exact_mod_cast this
    rw [heq]; exact (hx _ (by omega)).1
  · apply hfree
    refine ⟨x 0, δ.natAbs, by omega, fun j hj => ?_⟩
    have heq : x 0 + j * δ.natAbs = x j := by
      have : ((x 0 + j * δ.natAbs : ℕ) : ℤ) = (x j : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Int.natCast_natAbs, abs_of_pos hpos]
        linear_combination -(hprog j hj)
      exact_mod_cast this
    rw [heq]; exact (hx j hj).1

end OMA_Freiman_R1H2

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2_H1_R2_H3_R1.H2 :=
  fun k N p hk _ hp2 S hS hfree => OMA_Freiman_R1H2.main k N p hk hp2 S hS hfree
