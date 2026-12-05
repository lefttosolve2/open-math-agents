import OMAStatements.S_arxiv_2504_19893

open OMA.S_arxiv_2504_19893 MvPolynomial

namespace OMA.P_arxiv_2504_19893

lemma prod_sub_dvd {R : Type} [CommRing R] {ι : Type} (s : Finset ι) (u : ι → R) (a b : R) :
    (a - b) ∣ (∏ t ∈ s, (a - u t)) - ∏ t ∈ s, (b - u t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    obtain ⟨k, hk⟩ := ih
    refine ⟨(a - u x) * k + ∏ t ∈ s, (b - u t), ?_⟩
    have : (a - u x) * ∏ t ∈ s, (a - u t) - (b - u x) * ∏ t ∈ s, (b - u t)
        = (a - u x) * ((∏ t ∈ s, (a - u t)) - ∏ t ∈ s, (b - u t)) + (a - b) * ∏ t ∈ s, (b - u t) := by ring
    rw [this, hk]; ring

lemma notMem_of_reach {ℓ : ℕ} {G : SimpleGraph (Fin ℓ)} {T : Finset (Fin ℓ)} {c a : Fin ℓ}
    (h : (removeVerts G T).Reachable c a) (hc : c ∉ T) : a ∉ T := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hc
  | cons h p ih => exact ih h.2.2

end OMA.P_arxiv_2504_19893

open OMA.P_arxiv_2504_19893

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19893.main := by
  intro K _ ℓ G T C _ hC i j hij
  obtain ⟨c, hcT, hc⟩ := hC
  have key : ∀ a b, G.Adj a b → a ∈ C → b ∉ C → b ∈ T := by
    intro a b hab ha hb
    by_contra hbT
    have ha' := (hc a).1 ha
    exact hb ((hc b).2 (ha'.trans (SimpleGraph.Adj.reachable
      (G := removeVerts G T) ⟨hab, notMem_of_reach ha' hcT, hbT⟩)))
  rw [map_sub, sepDer, mkDerivation_X, mkDerivation_X]
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C <;> simp only [hi, hj, if_true, if_false]
  · exact prod_sub_dvd T (fun t => (X t : MvPolynomial (Fin ℓ) K)) _ _
  · rw [sub_zero]
    exact Finset.dvd_prod_of_mem (fun t => (X i - X t : MvPolynomial (Fin ℓ) K)) (key i j hij hi hj)
  · rw [zero_sub, dvd_neg, ← neg_dvd, neg_sub]
    exact Finset.dvd_prod_of_mem (fun t => (X j - X t : MvPolynomial (Fin ℓ) K)) (key j i hij.symm hj hi)
  · simp
