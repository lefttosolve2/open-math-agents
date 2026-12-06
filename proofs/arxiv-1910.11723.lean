import OMAStatements.S_arxiv_1910_11723

open OMA.S_arxiv_1910_11723 MvPolynomial

private lemma pderiv_swap {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (a b : σ) (f : MvPolynomial σ R) :
    pderiv a (pderiv b f) = pderiv b (pderiv a f) := by
  let P : MvPolynomial σ R → Prop := fun g => pderiv a (pderiv b g) = pderiv b (pderiv a g)
  change P f
  refine MvPolynomial.induction_on f ?_ ?_ ?_
  · intro r
    dsimp only [P]
    simp
  · intro p q hp hq
    dsimp only [P] at hp hq ⊢
    simp only [map_add, hp, hq]
  · intro p c hp
    dsimp only [P] at hp ⊢
    rw [Derivation.leibniz, Derivation.leibniz, pderiv_X, pderiv_X, Pi.single_apply,
      Pi.single_apply]
    simp only [smul_eq_mul, map_add]
    split_ifs <;> simp only [mul_one, mul_zero, add_zero, zero_add, map_zero,
      Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, hp] <;>
      split_ifs <;> ring

private lemma pderiv_uSum {m : ℕ} (α : Fin m) (B : Finset (Fin m)) :
    pderiv α (uSum B) = C (delta α B) := by
  dsimp [uSum, delta]
  rw [map_sum]
  simp only [pderiv_X, Pi.single_apply]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11723.main := by
  intro n k A B α f
  have h1 : pderiv α (uSum B * Eop k f) =
      C (delta α B) * Eop k f + uSum B * pderiv α (Eop k f) := by
    rw [Derivation.leibniz, pderiv_uSum, smul_eq_mul, smul_eq_mul]
    ring
  have hE : pderiv α (Eop k f) = Eop k (pderiv α f) + pderiv α f := by
    dsimp [Eop]
    rw [map_sub, map_sum, pderiv_C_mul]
    have hterm : ∀ i : Fin (n - 1),
        pderiv α (X i * pderiv i f) =
          (if i = α then pderiv α f else 0) + X i * pderiv i (pderiv α f) := by
      intro i
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul,
        pderiv_swap]
      split_ifs with h
      · subst h; simp [add_comm]
      · simp
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  refine ⟨?_, ?_⟩
  · rw [h1, hE]
    ring
  · have hA : pderiv α (uSum A * f) = C (delta α A) * f + uSum A * pderiv α f := by
      rw [Derivation.leibniz, pderiv_uSum, smul_eq_mul, smul_eq_mul]
      ring
    rw [hA]
    ring
