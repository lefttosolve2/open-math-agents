import OMAStatements.S_arxiv_2304_12869
import Mathlib
theorem le_2304 (p n k : ℕ) (hp : p ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0) :
    OMA.S_arxiv_2304_12869.cyclotomic (p * n) ≤ OMA.S_arxiv_2304_12869.cyclotomic (p * (n * k)) := by
  unfold OMA.S_arxiv_2304_12869.cyclotomic
  rw [IntermediateField.adjoin_simple_le_iff]
  have he : Complex.exp (2 * Real.pi * Complex.I / ((p * n : ℕ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I / ((p * (n * k) : ℕ) : ℂ)) ^ k := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    push_cast
    field_simp
  rw [he]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_12869.main := by
  intro G H V W _ _ _ _ _ _ _ _ _ _ ρ σ p n m hp hn hm _ hnm h
  obtain ⟨k, rfl⟩ := hnm
  have hk : k ≠ 0 := by rintro rfl; simp at hm
  have hle := le_2304 p n k hp.ne_zero hn.ne' hk
  set C1 := OMA.S_arxiv_2304_12869.cyclotomic (p * n)
  set C2 := OMA.S_arxiv_2304_12869.cyclotomic (p * (n * k))
  calc C2 ⊔ OMA.S_arxiv_2304_12869.characterField ρ
      = (C2 ⊔ C1) ⊔ OMA.S_arxiv_2304_12869.characterField ρ := by rw [sup_eq_left.2 hle]
    _ = C2 ⊔ (C1 ⊔ OMA.S_arxiv_2304_12869.characterField ρ) := sup_assoc _ _ _
    _ = C2 ⊔ (C1 ⊔ OMA.S_arxiv_2304_12869.characterField σ) := by rw [h]
    _ = (C2 ⊔ C1) ⊔ OMA.S_arxiv_2304_12869.characterField σ := (sup_assoc _ _ _).symm
    _ = C2 ⊔ OMA.S_arxiv_2304_12869.characterField σ := by rw [sup_eq_left.2 hle]
