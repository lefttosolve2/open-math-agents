import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R4

-- Step aist-loebl-komlos-sos-conjecture.R4.H1
-- Loebl-Komlos-Sos conjecture for star trees: pick any vertex u of degree >= k in G,
-- send the star centre c to u, and map the remaining k vertices injectively into N_G(u).

namespace LKS_Star

open SimpleGraph Finset

private theorem lks_star : OMA.R_aist_loebl_komlos_sos_conjecture_R4.H1 := by
  classical
  intro n k hn G _ hS T _ ⟨c, hc⟩
  have hL_pos : 0 < (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hL_pos
  have hdeg : k ≤ (G.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.mem_filter.mp hu).2
  obtain ⟨N, hNsub, hNcard⟩ := Finset.exists_subset_card_eq hdeg
  have hcard_eq : Fintype.card {x : Fin (k + 1) // x ≠ c} = Fintype.card {y : Fin n // y ∈ N} := by
    have h1 : Fintype.card {x : Fin (k + 1) // x ≠ c} =
        ((Finset.univ : Finset (Fin (k + 1))).erase c).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
          invFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin,
      Fintype.card_coe, hNcard]
    omega
  let e : {x : Fin (k + 1) // x ≠ c} ≃ {y : Fin n // y ∈ N} := Fintype.equivOfCardEq hcard_eq
  let f : Fin (k + 1) → Fin n := fun x => if hx : x = c then u else (e ⟨x, hx⟩).1
  have hf_adj_u : ∀ (x : Fin (k + 1)) (hx : x ≠ c), G.Adj u (e ⟨x, hx⟩).1 := fun x hx =>
    (SimpleGraph.mem_neighborFinset G u _).1 (hNsub (e ⟨x, hx⟩).2)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x = c <;> by_cases hy : y = c
    · rw [hx, hy]
    · simp only [f, dif_pos hx, dif_neg hy] at hxy
      exact absurd (hxy ▸ hf_adj_u y hy) (G.loopless.irrefl u)
    · simp only [f, dif_neg hx, dif_pos hy] at hxy
      exact absurd (hxy.symm ▸ hf_adj_u x hx) (G.loopless.irrefl u)
    · simp only [f, dif_neg hx, dif_neg hy] at hxy
      have := e.injective (Subtype.ext hxy)
      exact congrArg Subtype.val this
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro x y hxy
  have hmem : c ∈ s(x, y) := hc s(x, y) hxy
  rcases Sym2.mem_iff.mp hmem with hcx | hcy
  · subst hcx
    have hyc : y ≠ c := hxy.ne.symm
    simp only [f, dif_pos rfl, dif_neg hyc]
    exact hf_adj_u y hyc
  · subst hcy
    have hxc : x ≠ c := hxy.ne
    simp only [f, dif_neg hxc, dif_pos rfl]
    exact (hf_adj_u x hxc).symm

end LKS_Star

theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R4.H1 :=
  LKS_Star.lks_star
