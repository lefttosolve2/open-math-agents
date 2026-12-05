import OMAStatements.S_arxiv_2609_30242
import Mathlib

namespace OMA.S_arxiv_2609_30242

lemma qE_zero {R : Type*} [CommRing R] (z q : ℕ → R) :
    ∀ (k : ℕ) (i : ℤ), (k : ℤ) < i → quantumE z q k i = 0
  | 0, i, h => by
    have h0 : i ≠ 0 := by
      intro h'
      rw [h'] at h
      simp at h
    simp [quantumE, h0]
  | 1, i, h => by
    have h0 : i ≠ 0 := by
      intro h'
      rw [h'] at h
      simp at h
    have h1 : i ≠ 1 := by
      intro h'
      rw [h'] at h
      simp at h
    simp [quantumE, h0, h1]
  | k + 2, i, h => by
    rw [quantumE]
    have h' : ((k : ℤ) + 2 < i) := by
      push_cast at h
      exact h
    rw [if_pos h']

lemma qE_diag {R : Type*} [CommRing R] (z q : ℕ → R) (k : ℕ) :
    quantumE z q (k + 2) ((k + 2 : ℕ) : ℤ) =
      z (k + 1) * quantumE z q (k + 1) ((k + 1 : ℕ) : ℤ) + q k * quantumE z q k (k : ℤ) := by
  rw [quantumE]
  have h1 : ¬ ((k : ℤ) + 2 < ((k + 2 : ℕ) : ℤ)) := by
    push_cast
    omega
  have h2 : quantumE z q (k + 1) ((k + 2 : ℕ) : ℤ) = 0 :=
    qE_zero z q (k + 1) _ (by push_cast; omega)
  have e1 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  have e2 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by
    push_cast
    ring
  rw [if_neg h1, h2, e1, e2, zero_add]

end OMA.S_arxiv_2609_30242

open OMA.S_arxiv_2609_30242

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30242.main := by
  intro n hn
  have hrec : ∀ k : ℕ, Ideal.Quotient.mk (relations n) (E n (k + 2) ((k + 2 : ℕ) : ℤ)) =
      Ideal.Quotient.mk (relations n) (coord Variable.z (k + 1)) *
        Ideal.Quotient.mk (relations n) (E n (k + 1) ((k + 1 : ℕ) : ℤ)) +
      Ideal.Quotient.mk (relations n) (coord Variable.q k) *
        Ideal.Quotient.mk (relations n) (E n k (k : ℤ)) := by
    intro k
    unfold E
    rw [qE_diag, map_add, map_mul, map_mul]
  have hen : Ideal.Quotient.mk (relations n) (E n n (n : ℤ)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.subset_span
    exact Or.inl (Or.inl (Set.mem_insert _ _))
  have hq : ∀ k, k < n → IsUnit (Ideal.Quotient.mk (relations n) (coord Variable.q k)) := by
    intro k hk
    have hc : (coord Variable.q k : Coeff n) = MvPolynomial.X (Variable.q ⟨k, hk⟩) := by
      simp [coord, hk]
    have hmem : (MvPolynomial.X (Variable.q ⟨k, hk⟩) *
        MvPolynomial.X (Variable.qInv ⟨k, hk⟩) - 1 : Coeff n) ∈ relations n := by
      apply Ideal.subset_span
      exact Or.inr ⟨⟨k, hk⟩, rfl⟩
    have h1 : Ideal.Quotient.mk (relations n) (coord Variable.q k) *
        Ideal.Quotient.mk (relations n) (MvPolynomial.X (Variable.qInv ⟨k, hk⟩)) = 1 := by
      rw [hc, ← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (relations n)), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hmem
    exact IsUnit.of_mul_eq_one _ h1
  have key : ∀ j, j ≤ n - 1 →
      Ideal.Quotient.mk (relations n) (E n (n - 1 - j) ((n - 1 - j : ℕ) : ℤ)) ∈
        Ideal.span {Ideal.Quotient.mk (relations n) (E n (n - 1) ((n - 1 : ℕ) : ℤ))} ∧
      Ideal.Quotient.mk (relations n) (E n (n - j) ((n - j : ℕ) : ℤ)) ∈
        Ideal.span {Ideal.Quotient.mk (relations n) (E n (n - 1) ((n - 1 : ℕ) : ℤ))} := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨Ideal.subset_span rfl, ?_⟩
      rw [Nat.sub_zero, hen]
      exact Ideal.zero_mem _
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have e3 : n - (j + 1) = n - 1 - j := by omega
      refine ⟨?_, ?_⟩
      · have hr := hrec (n - 1 - (j + 1))
        have e1 : n - 1 - (j + 1) + 2 = n - j := by omega
        have e2 : n - 1 - (j + 1) + 1 = n - 1 - j := by omega
        rw [e1, e2] at hr
        have hu := hq (n - 1 - (j + 1)) (by omega)
        rw [← Ideal.unit_mul_mem_iff_mem _ hu]
        have h3 : Ideal.Quotient.mk (relations n) (coord Variable.q (n - 1 - (j + 1))) *
            Ideal.Quotient.mk (relations n)
              (E n (n - 1 - (j + 1)) ((n - 1 - (j + 1) : ℕ) : ℤ)) =
            Ideal.Quotient.mk (relations n) (E n (n - j) ((n - j : ℕ) : ℤ)) -
            Ideal.Quotient.mk (relations n) (coord Variable.z (n - 1 - j)) *
              Ideal.Quotient.mk (relations n) (E n (n - 1 - j) ((n - 1 - j : ℕ) : ℤ)) := by
          rw [hr]
          ring
        rw [h3]
        exact Ideal.sub_mem _ h2 (Ideal.mul_mem_left _ _ h1)
      · rw [e3]
        exact h1
  have h0 := (key (n - 1) le_rfl).1
  have h1 : Ideal.Quotient.mk (relations n) (E n (n - 1 - (n - 1)) ((n - 1 - (n - 1) : ℕ) : ℤ)) =
      1 := by
    rw [Nat.sub_self]
    simp [E, quantumE]
  rw [h1] at h0
  exact Ideal.span_singleton_eq_top.1 ((Ideal.eq_top_iff_one _).2 h0)
