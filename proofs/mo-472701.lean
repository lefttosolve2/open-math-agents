import OMAStatements.S_mo_472701
import Mathlib
open OMA.S_mo_472701
private theorem monprod {ι σ : Type} (s : Finset ι) (a : ι → σ →₀ ℕ) (b : ι → ℕ) : (∏ i ∈ s, MvPolynomial.monomial (a i) (b i)) = MvPolynomial.monomial (∑ i ∈ s, a i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    rfl
  | insert i s hi ih => simp [hi, ih, MvPolynomial.monomial_mul]
private theorem expandC {n d : ℕ} (e : ℕ) (s l : Bool) (w : Fin n → Row n d → ℕ) : coefficient e s l w = ∑ g ∈ tables n d e s l, ∏ v, w v (g v) := by
  classical
  unfold coefficient tables
  rw [Finset.prod_univ_sum, MvPolynomial.coeff_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g hg
  rw [monprod, MvPolynomial.coeff_monomial]
private theorem marks {n d k : ℕ} [NeZero k] (f : Fin k ↪ Fin n) (g : Fin n → Row n d) : (∏ v, mark f v (g v)) = ∏ j, multiplicity (g (f j)) (f (j+1)) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ f (fun j => multiplicity (g (f j)) (f (j+1)))]
  apply Finset.prod_congr rfl
  intro v hv
  apply Finset.prod_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]
theorem OMA.solution : type_of% @OMA.S_mo_472701.main := by
  classical
  intro n d e k hk s l
  dsimp only
  intro _
  simp only [expandC, marks, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_comm (s := tables n d e s l)]
  congr 1 <;> congr 1