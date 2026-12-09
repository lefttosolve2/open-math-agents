import OMAStatements.S_mo_481509
import Mathlib

open OMA.S_mo_481509

namespace OMA.P_mo_481509

private noncomputable def mass {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (i a b : Fin n) : ℝ :=
  if a = b then 0 else if i = a then 1 else if i = b then W a b / 4 else 0

private theorem mass_pair {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (i j a b : Fin n) (hij : i ≠ j) :
    mass W i a b * mass W j a b =
      (if a = i ∧ b = j then W i j / 4 else 0) +
      (if a = j ∧ b = i then W j i / 4 else 0) := by
  classical
  by_cases hab : a = b <;> by_cases hia : i = a <;> by_cases hib : i = b <;>
    by_cases hja : j = a <;> by_cases hjb : j = b <;>
    simp_all [mass, eq_comm] <;> try ring <;> aesop

private theorem mass_sum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hw : ∀ i j, W i j = W j i) (i j : Fin n) (hij : i ≠ j) :
    (∑ ab : Fin n × Fin n, mass W i ab.1 ab.2 * mass W j ab.1 ab.2) = W i j / 2 := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [mass_pair W i j _ _ hij, Finset.sum_add_distrib]
  simp only [ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', hw i j]
  <;> ring

private theorem pos_sum {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (∑ k : Fin n, ((if i = k then (1:ℝ) else 0) - (if j = k then 1 else 0)) ^ 2) = 2 := by
  classical
  have he (k : Fin n) : ((if i = k then (1:ℝ) else 0) - (if j = k then 1 else 0)) ^ 2 =
      (if k = i then (1:ℝ) else 0) + (if k = j then 1 else 0) := by
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [eq_comm] <;> ring
  simp only [he, Finset.sum_add_distrib]
  norm_num

end OMA.P_mo_481509

open OMA.P_mo_481509

theorem OMA.solution : type_of% @OMA.S_mo_481509.main := by
  classical
  intro n W hw hd
  refine ⟨n * n, n, (fun i k => mass W i (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2),
    (fun i k => if i = k then 1 else 0), ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    simp [hd]
  · have hm := mass_sum W hw i j hij
    have hm' : (∑ k : Fin (n*n), mass W i (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 *
        mass W j (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) = W i j / 2 := by
      rw [← Equiv.sum_comp (finProdFinEquiv : (Fin n × Fin n) ≃ Fin (n*n))]
      simpa using hm
    rw [hm', pos_sum i j hij]
    ring


