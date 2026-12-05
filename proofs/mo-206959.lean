import OMAStatements.S_mo_206959
import Mathlib.Tactic

open OMA.S_mo_206959 Polynomial
namespace D7Grid206959

lemma grid_injective {n : ℕ} (hn : 0 < n) : Function.Injective (@grid n) := by
  intro i j hij
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  apply Fin.ext
  dsimp only [grid] at hij
  field_simp [hN] at hij
  have hh : (i.val : ℝ) = j.val := by linarith
  exact_mod_cast hh

lemma polynomial_grid_ext {n : ℕ} (hn : 0 < n) (p q : Polynomial (Polynomial ℝ))
    (hp : p.natDegree < n) (hq : q.natDegree < n)
    (hpc : ∀ k, (p.coeff k).natDegree < n) (hqc : ∀ k, (q.coeff k).natDegree < n)
    (he : ∀ i j : Fin n, evaluate p (grid i) (grid j) = evaluate q (grid i) (grid j)) :
    p = q := by
  have hm : ∀ j : Fin n,
      p.map (evalRingHom (grid j)) = q.map (evalRingHom (grid j)) := by
    intro j
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (grid_injective hn)
    · intro i
      exact he i j
    · simp only [Fintype.card_fin]
      exact max_lt (lt_of_le_of_lt Polynomial.natDegree_map_le hp)
        (lt_of_le_of_lt Polynomial.natDegree_map_le hq)
  apply Polynomial.ext
  intro k
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (grid_injective hn)
  · intro j
    have hh := congrArg (fun r : Polynomial ℝ => r.coeff k) (hm j)
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at hh
    exact hh
  · simpa only [Fintype.card_fin] using max_lt (hpc k) (hqc k)

lemma permutation_eq {n : ℕ} (p q : Polynomial (Polynomial ℝ)) (σ τ : Equiv.Perm (Fin n))
    (hp : StrictMono (fun i : Fin n => evaluate p (grid i) (grid i)))
    (hq : StrictMono (fun i : Fin n => evaluate q (grid i) (grid i)))
    (he : observed p σ = observed q τ) : σ = τ := by
  have hd : ∀ i, evaluate p (grid (σ i)) (grid (σ i)) = evaluate q (grid (τ i)) (grid (τ i)) := by
    intro i
    have hh := congrArg (fun r : Matrix (Fin n) (Fin n) ℝ => r i i) he
    exact hh
  have hm : StrictMono (fun i => τ (σ.symm i)) := by
    intro i j hij
    have hh := hp hij
    have hi := hd (σ.symm i)
    have hj := hd (σ.symm j)
    simp only [Equiv.apply_symm_apply] at hi hj
    dsimp only at hh
    rw [hi,hj] at hh
    exact hq.lt_iff_lt.mp hh
  apply Equiv.ext
  intro i
  have hh := hm.apply_eq (x := σ i)
  simpa only [Equiv.symm_apply_apply] using hh.symm

lemma root : ∀ n : ℕ, 0 < n →
    Function.Injective (fun z : {p // Admissible n p} × Equiv.Perm (Fin n) =>
      observed z.1.val z.2) := by
  intro n hn
  rintro ⟨⟨p,hp⟩,σ⟩ ⟨⟨q,hq⟩,τ⟩ he
  have hστ := permutation_eq p q σ τ hp.2.2.1 hq.2.2.1 he
  subst τ
  have hh : ∀ i j : Fin n, evaluate p (grid i) (grid j) = evaluate q (grid i) (grid j) := by
    intro i j
    have hh := congrArg (fun r : Matrix (Fin n) (Fin n) ℝ => r (σ.symm i) (σ.symm j)) he
    simpa only [observed, Matrix.of_apply, Equiv.apply_symm_apply] using hh
  have hpq := polynomial_grid_ext hn p q hp.1 hq.1 hp.2.1 hq.2.1 hh
  subst q
  rfl

end D7Grid206959

theorem OMA.solution : type_of% @OMA.S_mo_206959.main := D7Grid206959.root
