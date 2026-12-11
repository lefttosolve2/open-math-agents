import OMAReductions.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R2

-- Step wp-erdos-faber-lovasz-conjecture-on-coloring-unions-of-cliques.R1.H2.R2.H2
-- Extend a shared-vertex coloring of k cliques of size k to a proper k-coloring of
-- their union graph by bijectively assigning the remaining unused colors to the
-- private vertices inside each clique.

namespace EFL_ExtendH2

open SimpleGraph Finset

private theorem efl_extend_H2 :
    OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R2.H2 := by
  classical
  intro V _ k C f hcard hcov huniq hinj
  let shared : V → Prop := fun v => ∃ a b : Fin k, a ≠ b ∧ v ∈ C a ∧ v ∈ C b
  let Sh : Fin k → Finset V := fun i => (C i).filter (fun v => shared v)
  let Pr : Fin k → Finset V := fun i => (C i).filter (fun v => ¬ shared v)
  let Used : Fin k → Finset (Fin k) := fun i => (Sh i).image f
  let Free : Fin k → Finset (Fin k) := fun i => Finset.univ \ Used i
  have hSh_card : ∀ i : Fin k, (Used i).card = (Sh i).card := fun i => by
    apply Finset.card_image_of_injOn
    intro u hu v hv hfv
    rw [Finset.mem_coe, Finset.mem_filter] at hu hv
    exact hinj i ⟨hu.1, hu.2⟩ ⟨hv.1, hv.2⟩ hfv
  have hPr_card : ∀ i : Fin k, (Pr i).card = (Free i).card := fun i => by
    have hsplit : (Sh i).card + (Pr i).card = (C i).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Sh, Pr]
      tauto
    have hfree : (Free i).card = (Finset.univ : Finset (Fin k)).card - (Used i).card :=
      Finset.card_sdiff_of_subset (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin, hSh_card i] at hfree
    rw [hcard i] at hsplit
    omega
  have hcard_coe : ∀ i : Fin k,
      Fintype.card {v : V // v ∈ Pr i} = Fintype.card {c : Fin k // c ∈ Free i} := fun i => by
    simp only [Fintype.card_coe, hPr_card i]
  let e : ∀ i : Fin k, {v : V // v ∈ Pr i} ≃ {c : Fin k // c ∈ Free i} :=
    fun i => Fintype.equivOfCardEq (hcard_coe i)
  let idx : V → Fin k := fun v => (hcov v).choose
  have hidx_mem : ∀ v : V, v ∈ C (idx v) := fun v => (hcov v).choose_spec
  have hidx_eq : ∀ {v : V} {i : Fin k}, ¬ shared v → v ∈ C i → idx v = i :=
    fun hns hi => huniq _ _ _ hns (hidx_mem _) hi
  let g : V → Fin k := fun v =>
    if hs : shared v then f v
    else (e (idx v) ⟨v, Finset.mem_filter.mpr ⟨hidx_mem v, hs⟩⟩).1
  have hg_sh : ∀ {w : V}, shared w → g w = f w := fun hw => dif_pos hw
  have hg_priv : ∀ {w : V} {j : Fin k} (hns : ¬ shared w) (hwj : w ∈ C j),
      g w = (e j ⟨w, Finset.mem_filter.mpr ⟨hwj, hns⟩⟩).1 := by
    intro w j hns hwj
    have heq : idx w = j := hidx_eq hns hwj
    simp only [g, dif_neg hns]
    cases heq
    rfl
  have hcol_aux : ∀ {u v : V} {i : Fin k}, u ≠ v → u ∈ C i → v ∈ C i → g u ≠ g v := by
    intro u v i hne hui hvi
    by_cases hu : shared u <;> by_cases hv : shared v
    · rw [hg_sh hu, hg_sh hv]
      intro hfg
      exact hne (hinj i ⟨hui, hu⟩ ⟨hvi, hv⟩ hfg)
    · rw [hg_sh hu, hg_priv hv hvi]
      intro hfg
      have hu_used : f u ∈ Used i :=
        Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hui, hu⟩)
      have hv_free : (e i ⟨v, Finset.mem_filter.mpr ⟨hvi, hv⟩⟩).1 ∈ Free i :=
        (e i ⟨v, Finset.mem_filter.mpr ⟨hvi, hv⟩⟩).2
      exact (Finset.mem_sdiff.mp hv_free).2 (hfg ▸ hu_used)
    · rw [hg_priv hu hui, hg_sh hv]
      intro hfg
      have hv_used : f v ∈ Used i :=
        Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hvi, hv⟩)
      have hu_free : (e i ⟨u, Finset.mem_filter.mpr ⟨hui, hu⟩⟩).1 ∈ Free i :=
        (e i ⟨u, Finset.mem_filter.mpr ⟨hui, hu⟩⟩).2
      exact (Finset.mem_sdiff.mp hu_free).2 (hfg.symm ▸ hv_used)
    · rw [hg_priv hu hui, hg_priv hv hvi]
      intro hfg
      have hsub := (e i).injective (Subtype.ext hfg)
      exact hne (congrArg Subtype.val hsub)
  refine ⟨SimpleGraph.Coloring.mk g ?_⟩
  intro u v huv
  rcases huv with ⟨hne, ⟨i, hui, hvi⟩ | ⟨i, hvi, hui⟩⟩
  · exact hcol_aux hne hui hvi
  · exact hcol_aux hne hui hvi

end EFL_ExtendH2

theorem OMA.solution :
    OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R2.H2 :=
  EFL_ExtendH2.efl_extend_H2
