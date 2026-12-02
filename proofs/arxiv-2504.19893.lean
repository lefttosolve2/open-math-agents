import OMAStatements.S_arxiv_2504_19893
import Mathlib

namespace OMA.S_arxiv_2504_19893

open MvPolynomial

private lemma sub_dvd_prod_sub_prod {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a b : R) (c : ι → R) :
    a - b ∣ (∏ t ∈ s, (a - c t)) - (∏ t ∈ s, (b - c t)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s hts ih =>
    rw [Finset.prod_insert hts, Finset.prod_insert hts]
    have hsplit : (a - c t) * (∏ k ∈ s, (a - c k)) - (b - c t) * (∏ k ∈ s, (b - c k)) =
        (a - b) * (∏ k ∈ s, (a - c k)) +
        (b - c t) * ((∏ k ∈ s, (a - c k)) - (∏ k ∈ s, (b - c k))) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)

private lemma not_mem_T_of_mem_C {ℓ : ℕ} {G : SimpleGraph (Fin ℓ)} {T C : Finset (Fin ℓ)}
    (hC : IsComponentOf G T C) {v : Fin ℓ} (hv : v ∈ C) : v ∉ T := by
  rcases hC with ⟨c, hcT, hCiff⟩
  have hreach : (removeVerts G T).Reachable c v := (hCiff v).mp hv
  rcases hreach with ⟨w⟩
  cases w with
  | nil => exact hcT
  | cons hadj w' =>
    have hlast : ∀ {x y : Fin ℓ} (p : (removeVerts G T).Walk x y), x ∉ T → y ∉ T := by
      intro x y p
      induction p with
      | nil => exact id
      | cons h _ ih => intro _; exact ih h.2.2
    exact hlast w' hadj.2.2

private lemma solution_aux : type_of% @OMA.S_arxiv_2504_19893.main := by
  intro K _ ℓ G T C _ hC i j hij
  have hval : sepDer K T C (X i - X j) =
      (if i ∈ C then ∏ t ∈ T, (X i - X t) else (0 : MvPolynomial (Fin ℓ) K)) -
      (if j ∈ C then ∏ t ∈ T, (X j - X t) else (0 : MvPolynomial (Fin ℓ) K)) := by
    rw [map_sub]
    simp [sepDer]
  rw [hval]
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C
  · rw [if_pos hi, if_pos hj]
    exact sub_dvd_prod_sub_prod T (X i) (X j) (fun t => X t)
  · rw [if_pos hi, if_neg hj, sub_zero]
    have hiT : i ∉ T := not_mem_T_of_mem_C hC hi
    have hjT : j ∈ T := by
      by_contra hjnot
      rcases hC with ⟨c, _, hCiff⟩
      have hci : (removeVerts G T).Reachable c i := (hCiff i).mp hi
      have hstep : (removeVerts G T).Adj i j := ⟨hij, hiT, hjnot⟩
      exact hj ((hCiff j).mpr (hci.trans hstep.reachable))
    exact Finset.dvd_prod_of_mem (fun t => (X i - X t : MvPolynomial (Fin ℓ) K)) hjT
  · rw [if_neg hi, if_pos hj, zero_sub]
    have hjT : j ∉ T := not_mem_T_of_mem_C hC hj
    have hiT : i ∈ T := by
      by_contra hinot
      rcases hC with ⟨c, _, hCiff⟩
      have hcj : (removeVerts G T).Reachable c j := (hCiff j).mp hj
      have hstep : (removeVerts G T).Adj j i := ⟨hij.symm, hjT, hinot⟩
      exact hi ((hCiff i).mpr (hcj.trans hstep.reachable))
    have hdvd : (X j - X i : MvPolynomial (Fin ℓ) K) ∣ ∏ t ∈ T, (X j - X t) :=
      Finset.dvd_prod_of_mem (fun t => (X j - X t : MvPolynomial (Fin ℓ) K)) hiT
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    linear_combination -hq
  · rw [if_neg hi, if_neg hj, sub_self]
    exact dvd_zero _

end OMA.S_arxiv_2504_19893

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19893.main :=
  OMA.S_arxiv_2504_19893.solution_aux
