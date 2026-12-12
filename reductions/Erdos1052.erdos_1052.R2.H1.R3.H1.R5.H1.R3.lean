import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R3

open Polynomial

/- Homogenizing f and adjoining the factor Y gives a binary form with
at least three distinct projective zeros. Apply the uniform Thue–Mahler
bound to primitive pairs (x,1), counting zero values separately. -/
def H1 : Prop :=
  ∀ f : ℤ[X], f ≠ 0 → (∃ a b : ℂ, a ≠ b ∧ aeval a f = 0 ∧ aeval b f = 0) →
    ∀ s : ℕ, ∃ C : ℕ, ∀ T W : Finset ℕ, T.card ≤ s →
      (∀ x ∈ W, (eval (x : ℤ) f).natAbs.primeFactors ⊆ T) → W.card ≤ C

def H2 : Prop :=
  ∀ j : ℕ, 3 ≤ j → ∃ a b : ℂ, a ≠ b ∧
    aeval a (cyclotomic j ℤ) = 0 ∧ aeval b (cyclotomic j ℤ) = 0

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5.H1 := by
  classical
  intro bound roots M s
  induction M with
  | zero =>
    refine ⟨0, ?_⟩
    intro T W ht hw
    have empty : W = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro x hx
      obtain ⟨_, j, hj, hm, _⟩ := hw x hx
      omega)
    simp [empty]
  | succ M ih =>
    obtain ⟨C, hc⟩ := ih
    by_cases hi : 3 ≤ M + 1
    · obtain ⟨D, hd⟩ := bound _ (cyclotomic_ne_zero _ ℤ) (roots _ hi) s
      refine ⟨C + D, ?_⟩
      intro T W ht hw
      let A : Finset ℕ := W.filter (fun (x : ℕ) => (eval (x : ℤ) (cyclotomic (M+1) ℤ)).natAbs.primeFactors ⊆ T)
      have ha : A.card ≤ D := hd T A ht (fun x hx => (Finset.mem_filter.mp hx).2)
      have hb : (W \ A).card ≤ C := hc T _ ht (by
        intro x hx
        obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨xl, j, jl, ju, h⟩ := hw x hm
        have ne : j ≠ M+1 := by
          rintro rfl
          exact hn (Finset.mem_filter.mpr ⟨hm, h⟩)
        exact ⟨xl, j, jl, by omega, h⟩)
      have eqn := Finset.card_sdiff_add_card_eq_card (show A ⊆ W from Finset.filter_subset _ _)
      omega
    · refine ⟨C, ?_⟩
      intro T W ht hw
      apply hc T W ht
      intro x hx
      obtain ⟨_, j, jl, ju, _⟩ := hw x hx
      omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R3
