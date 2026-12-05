import OMAReductions.R_Erdos19_erdos_19_R4
import Mathlib

/-!
# Proof of Erdos19.erdos_19.R4.H1

Proves both components of `Erdos19.erdos_19.R4.H1`:
1. **Quadratic shared-vertex cap (`C.sharedSet.card ≤ n.choose 2`)**:
   Every shared vertex `v ∈ C.sharedSet` lies in `C.A i ∩ C.A j` for some pair of
   distinct cliques `i ≠ j : Fin n`, hence lies in the union over all 2-element
   subsets `P = {i, j} ∈ (Finset.univ : Finset (Fin n)).powersetCard 2` of `C.A i ∩ C.A j`.
   Since `(C.A i ∩ C.A j).card ≤ 1` (`C.inter_le`), summing over `P` gives
   `C.sharedSet.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card = n.choose 2`.
2. **Greedy extension of any proper `n`-coloring from `C.sharedSet` to `C.graph`**:
   Given `col : (C.graph.induce C.sharedSet).Coloring (Fin n)`:
   - For each clique `i : Fin n`, let `S_i = C.A i ∩ C.sharedSet` and `P_i = C.A i \ C.sharedSet`.
     Since `col` is injective on `S_i` (any two distinct vertices of `S_i` are adjacent in `C.graph`),
     the set of used colors `U_i = S_i.attach.image (fun x => col ⟨x.1, ...⟩)` has card `S_i.card`.
     Hence the unused colors `Finset.univ \ U_i` have cardinality `n - S_i.card = P_i.card`,
     giving a bijection `e_i : P_i ≃ (Finset.univ \ U_i)`.
   - Define `f : V → Fin n` by `col ⟨v, hv⟩` if `v ∈ C.sharedSet`, else `e_{i(v)} ⟨v, ...⟩`
     where `i(v)` is the unique clique containing the private vertex `v`.
   - If `C.graph.Adj u v`, then `u ≠ v` and both lie in a common clique `C.A i`:
     - Both shared: `col` is valid on `C.sharedSet`.
     - One shared (`u ∈ S_i`), one private (`v ∈ P_i`): `i(v) = i`, so `f v ∈ Finset.univ \ U_i`
       while `f u ∈ U_i`, hence `f u ≠ f v`.
     - Both private (`u, v ∈ P_i`): `i(u) = i = i(v)`, and `e_i` is injective, so `f u ≠ f v`.
-/

open SimpleGraph Finset Erdos19
open scoped Classical

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R4.H1 := by
  classical
  unfold OMA.R_Erdos19_erdos_19_R4.H1
  intro V n C
  constructor
  · -- Part 1: `C.sharedSet.card ≤ n.choose 2`.
    let pairs : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
    let interOf : Finset (Fin n) → Finset V := fun P =>
      if h : P.card = 2 then
        let i := (Finset.card_eq_two.mp h).choose
        let j := (Finset.card_eq_two.mp h).choose_spec.choose
        C.A i ∩ C.A j
      else ∅
    have hinter_le : ∀ P ∈ pairs, (interOf P).card ≤ 1 := by
      intro P hP
      have hPc : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
      simp only [interOf, dif_pos hPc]
      have hspec := (Finset.card_eq_two.mp hPc).choose_spec.choose_spec
      exact C.inter_le _ _ hspec.1
    have hsub : C.sharedSet ⊆ pairs.biUnion interOf := by
      intro v hv
      have hsh : C.IsShared v := (Finset.mem_filter.mp hv).2
      obtain ⟨i, j, hij, hvi, hvj⟩ := hsh
      let P : Finset (Fin n) := {i, j}
      have hPc : P.card = 2 := Finset.card_pair hij
      have hPmem : P ∈ pairs := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ P, hPc⟩
      refine Finset.mem_biUnion.mpr ⟨P, hPmem, ?_⟩
      simp only [interOf, dif_pos hPc]
      have hspec := (Finset.card_eq_two.mp hPc).choose_spec.choose_spec
      let i' := (Finset.card_eq_two.mp hPc).choose
      let j' := (Finset.card_eq_two.mp hPc).choose_spec.choose
      have hPeq : P = {i', j'} := hspec.2
      have hi'_mem : i' ∈ P := by rw [hPeq]; exact Finset.mem_insert_self i' {j'}
      have hj'_mem : j' ∈ P := by rw [hPeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j')
      have hvi' : v ∈ C.A i' := by
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hi'_mem
        rcases hi'_mem with h | h <;> rw [h] <;> assumption
      have hvj' : v ∈ C.A j' := by
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hj'_mem
        rcases hj'_mem with h | h <;> rw [h] <;> assumption
      exact Finset.mem_inter.mpr ⟨hvi', hvj'⟩
    calc C.sharedSet.card
        ≤ (pairs.biUnion interOf).card := Finset.card_le_card hsub
      _ ≤ ∑ P ∈ pairs, (interOf P).card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ pairs, 1 := Finset.sum_le_sum hinter_le
      _ = pairs.card := by simp
      _ = n.choose 2 := by simp [pairs, Finset.card_powersetCard, Fintype.card_fin]
  · -- Part 2: Extend any proper `n`-coloring from `C.sharedSet` to `C.graph`.
    rintro ⟨col⟩
    -- Helper: for any `i : Fin n`, build a bijection from private vertices of `C.A i` to unused colors.
    let Si : Fin n → Finset V := fun i => C.A i ∩ C.sharedSet
    let Pi : Fin n → Finset V := fun i => C.A i \ C.sharedSet
    let Ui : Fin n → Finset (Fin n) := fun i =>
      (Si i).attach.image (fun x => col ⟨x.1, (Finset.mem_inter.mp x.2).2⟩)
    have hUi_card : ∀ i : Fin n, (Ui i).card = (Si i).card := by
      intro i
      dsimp only [Ui]
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro x y hxy
        by_contra hne
        have hval_ne : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
        have hadj : (C.graph.induce (C.sharedSet : Set V)).Adj
            ⟨x.1, (Finset.mem_inter.mp x.2).2⟩ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩ :=
          ⟨hval_ne, i, (Finset.mem_inter.mp x.2).1, (Finset.mem_inter.mp y.2).1⟩
        exact col.valid hadj hxy
    let Remi : Fin n → Finset (Fin n) := fun i => Finset.univ \ Ui i
    have hPi_card : ∀ i : Fin n, Fintype.card (Pi i) = Fintype.card (Remi i) := by
      intro i
      simp only [Fintype.card_coe]
      have h1 : (Pi i).card = (C.A i).card - (Si i).card := by
        dsimp only [Pi, Si]
        rw [Finset.card_sdiff, Finset.inter_comm]
      have h2 : (Remi i).card = n - (Ui i).card := by
        dsimp only [Remi]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
      rw [h1, h2, C.card_eq i, hUi_card i]
    let e : ∀ i : Fin n, (Pi i) ≃ (Remi i) :=
      fun i => Fintype.equivOfCardEq (hPi_card i)
    -- Every vertex `v` belongs to some clique `cliqueOf v`; for private vertices this clique is unique.
    let cliqueOf : V → Fin n := fun v => (C.cover v).choose
    have hclique_mem : ∀ v : V, v ∈ C.A (cliqueOf v) := fun v => (C.cover v).choose_spec
    have hpriv_uniq : ∀ (v : V) (i : Fin n), v ∉ C.sharedSet → v ∈ C.A i → cliqueOf v = i := by
      intro v i hvnot hvi
      by_contra hne
      apply hvnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩, ?_⟩
      exact ⟨cliqueOf v, i, hne, hclique_mem v, hvi⟩
    let f : V → Fin n := fun v =>
      if hv : v ∈ C.sharedSet then col ⟨v, hv⟩
      else (e (cliqueOf v) ⟨v, Finset.mem_sdiff.mpr ⟨hclique_mem v, hv⟩⟩).1
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    intro u v hadj
    obtain ⟨huv, i, hui, hvi⟩ := hadj
    dsimp only [f]
    by_cases hu : u ∈ C.sharedSet <;> by_cases hv : v ∈ C.sharedSet
    · simp only [dif_pos hu, dif_pos hv]
      exact col.valid ⟨huv, i, hui, hvi⟩
    · simp only [dif_pos hu, dif_neg hv]
      have hcv : cliqueOf v = i := hpriv_uniq v i hv hvi
      have hfu_in : col ⟨u, hu⟩ ∈ Ui (cliqueOf v) := by
        rw [hcv]
        exact Finset.mem_image.mpr ⟨⟨u, Finset.mem_inter.mpr ⟨hui, hu⟩⟩, Finset.mem_attach _ _, rfl⟩
      have hfv_out : (e (cliqueOf v) ⟨v, Finset.mem_sdiff.mpr ⟨hclique_mem v, hv⟩⟩).1 ∉ Ui (cliqueOf v) :=
        (Finset.mem_sdiff.mp (e (cliqueOf v) ⟨v, Finset.mem_sdiff.mpr ⟨hclique_mem v, hv⟩⟩).2).2
      intro heq
      exact hfv_out (heq ▸ hfu_in)
    · simp only [dif_neg hu, dif_pos hv]
      have hcu : cliqueOf u = i := hpriv_uniq u i hu hui
      have hfv_in : col ⟨v, hv⟩ ∈ Ui (cliqueOf u) := by
        rw [hcu]
        exact Finset.mem_image.mpr ⟨⟨v, Finset.mem_inter.mpr ⟨hvi, hv⟩⟩, Finset.mem_attach _ _, rfl⟩
      have hfu_out : (e (cliqueOf u) ⟨u, Finset.mem_sdiff.mpr ⟨hclique_mem u, hu⟩⟩).1 ∉ Ui (cliqueOf u) :=
        (Finset.mem_sdiff.mp (e (cliqueOf u) ⟨u, Finset.mem_sdiff.mpr ⟨hclique_mem u, hu⟩⟩).2).2
      intro heq
      exact hfu_out (heq.symm ▸ hfv_in)
    · simp only [dif_neg hu, dif_neg hv]
      have hcu : cliqueOf u = i := hpriv_uniq u i hu hui
      have hcv : cliqueOf v = i := hpriv_uniq v i hv hvi
      have htransport : ∀ {j k : Fin n} (hjk : j = k) (x : Pi j) (y : Pi k),
          x.1 = y.1 → (e j x).1 = (e k y).1 := by
        intro j k hjk x y hxy
        subst hjk
        exact congrArg Subtype.val (congrArg (e j) (Subtype.ext hxy))
      intro heq
      have h1 : (e i ⟨u, Finset.mem_sdiff.mpr ⟨hui, hu⟩⟩).1 =
          (e i ⟨v, Finset.mem_sdiff.mpr ⟨hvi, hv⟩⟩).1 := by
        rw [← htransport hcu ⟨u, Finset.mem_sdiff.mpr ⟨hclique_mem u, hu⟩⟩
              ⟨u, Finset.mem_sdiff.mpr ⟨hui, hu⟩⟩ rfl,
            ← htransport hcv ⟨v, Finset.mem_sdiff.mpr ⟨hclique_mem v, hv⟩⟩
              ⟨v, Finset.mem_sdiff.mpr ⟨hvi, hv⟩⟩ rfl]
        exact heq
      have he_eq := (e i).injective (Subtype.ext h1)
      exact huv (congrArg Subtype.val he_eq)
