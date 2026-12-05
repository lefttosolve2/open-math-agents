import OMAStatements.S_arxiv_2108_00226
import Mathlib
open Finset OMA.S_arxiv_2108_00226
namespace Work
lemma scale {R : Type*} [CommSemiring R] (s : Multiset R) (x : R) (k : ℕ) :
    (s.map (fun a => a * x)).esymm k = s.esymm k * x ^ k := by
  classical
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map,
    Function.comp_def]
  rw [← Multiset.sum_map_mul_right]
  congr 1
  apply Multiset.map_congr rfl
  intro t ht
  have hc := (Multiset.mem_powersetCard.mp ht).2
  simpa [Multiset.prod_map_mul, hc]
lemma expand {R : Type*} [CommSemiring R] (s : Multiset R) (x : R) :
    (s.map (fun a => 1 + a * x)).prod =
      ∑ k ∈ range (s.card + 1), s.esymm k * x ^ k := by
  have h := congrArg (Polynomial.evalRingHom (1 : R))
    (Multiset.prod_X_add_C_eq_sum_esymm (s.map (fun a => a * x)))
  rw [map_multiset_prod] at h
  simpa [Multiset.map_map, Function.comp_def, scale] using h
end Work

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_00226.main := by
  classical
  intro R inst m n p v
  let s := (univ : Finset (Fin m)).val.map p
  have he (k : Fin n → Fin (m + 1)) :
      elementaryProduct p (parts k) = ∏ i, s.esymm (k i : ℕ) := by
    unfold elementaryProduct parts
    rw [Multiset.map_map]
    rfl
  have hx (x : R) : ∏ j, (1 + p j * x) =
      ∑ k : Fin (m + 1), s.esymm (k : ℕ) * x ^ (k : ℕ) := by
    have h := Work.expand s x
    have hs : s.card = m := by simp [s]
    rw [hs, ← Fin.sum_univ_eq_sum_range] at h
    first
    | simpa only [s, Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using h
    | simpa [s, Multiset.map_map, Function.comp_def, List.prod_ofFn] using h
  calc
    _ = ∑ k : Fin n → Fin (m + 1), elementaryProduct p (parts k) *
        ∏ i, v i ^ (k i : ℕ) := by
      unfold monomialSymmetric
      simp only [mul_sum, sum_filter, mul_ite, mul_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [sum_eq_single (parts k)]
      · simp
      · intro μ hμ hne
        simp [Ne.symm hne]
      · intro h
        exact False.elim (h (mem_image.mpr ⟨k, hk, rfl⟩))
    _ = ∑ k : Fin n → Fin (m + 1), ∏ i,
        (s.esymm (k i : ℕ) * v i ^ (k i : ℕ)) := by
      simp only [he, prod_mul_distrib]
    _ = ∏ i, ∑ k : Fin (m + 1), s.esymm (k : ℕ) * v i ^ (k : ℕ) := by
      symm
      simpa using (prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin (m + 1))))
        (fun i k => s.esymm (k : ℕ) * v i ^ (k : ℕ)))
    _ = _ := by
      exact prod_congr rfl (fun i _ => (hx (v i)).symm)
