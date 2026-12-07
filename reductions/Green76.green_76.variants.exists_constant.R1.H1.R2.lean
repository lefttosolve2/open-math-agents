import OMAReductions.R_Green76_green_76_variants_exists_constant_R1

-- Reduction Green76.green_76.variants.exists_constant.R1.H1.R2 of step Green76.green_76.variants.exists_constant.R1.H1
-- Credit: @para1lel

namespace OMA.R_Green76_green_76_variants_exists_constant_R1_H1_R2

/-- Monotone coordinate maps transport permutation-grid nets even when input coordinates tie. -/
def H1 : Prop := ∀ k b : ℕ, ∀ A : Finset (ℝ × ℝ),
    (∀ σ : Equiv.Perm (Fin A.card), ∃ P : Finset (Fin A.card × Fin A.card), P.card ≤ b ∧
      ∀ S : Finset (Fin A.card), S.card = k → ∃ p ∈ P,
        (∃ i ∈ S, i ≤ p.1) ∧ (∃ i ∈ S, p.1 ≤ i) ∧
        (∃ i ∈ S, σ i ≤ p.2) ∧ (∃ i ∈ S, p.2 ≤ σ i)) →
    ∃ P : Finset (ℝ × ℝ), P.card ≤ b ∧ Green76.HitsRichRectangles k A P

/-- Intersecting coordinate ranges in one color class admit one common grid point. -/
def H2 : Prop := ∀ n k b : ℕ, 0 < k → ∀ σ : Equiv.Perm (Fin n),
    (∃ col : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → Fin b,
      ∀ S T, col S = col T → (∃ i ∈ S.val, ∃ j ∈ T.val, i ≤ j) ∧
        (∃ i ∈ S.val, ∃ j ∈ T.val, σ i ≤ σ j)) →
    ∃ P : Finset (Fin n × Fin n), P.card ≤ b ∧ ∀ S : Finset (Fin n), S.card = k → ∃ p ∈ P,
      (∃ i ∈ S, i ≤ p.1) ∧ (∃ i ∈ S, p.1 ≤ i) ∧
      (∃ i ∈ S, σ i ≤ p.2) ∧ (∃ i ∈ S, p.2 ≤ σ i)

/-- The remaining uniform saving is a coloring problem on the k-subsets of a permutation. -/
def H3 : Prop := ∃ m k : ℕ, 0 < k ∧ ∀ n : ℕ, ∀ σ : Equiv.Perm (Fin n),
    ∃ col : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → Fin (m*n/(m+1)),
      ∀ S T, col S = col T → (∃ i ∈ S.val, ∃ j ∈ T.val, i ≤ j) ∧
        (∃ i ∈ S.val, ∃ j ∈ T.val, σ i ≤ σ j)

theorem main : H1 → H2 → H3 → OMA.R_Green76_green_76_variants_exists_constant_R1.H1 := by
  intro transport common ⟨m,k,hk,color⟩
  refine ⟨(m:ℝ)/(m+1), (div_lt_one (by positivity)).2 (by linarith), k, ?_⟩
  intro A
  obtain ⟨P,hP,hits⟩ := transport k (m*A.card/(m+1)) A (fun σ => common _ _ _ hk σ (color _ σ))
  refine ⟨P, ?_, hits⟩
  have h := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mp hP
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact_mod_cast h

end OMA.R_Green76_green_76_variants_exists_constant_R1_H1_R2
