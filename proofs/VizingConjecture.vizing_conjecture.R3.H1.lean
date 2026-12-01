import OMAReductions.R_VizingConjecture_vizing_conjecture_R3

open SimpleGraph
open scoped BigOperators

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R3.H1 := by
  classical
  intro α β _ _ _ _ G H ⟨c, hc⟩
  obtain ⟨D, hD, hDcard⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  rw [← hDcard]
  let C : Fin G.dominationNumber → Finset α := fun i => Finset.univ.filter (fun x => c x = i)
  -- Every colour class C i is nonempty (otherwise G has a strictly smaller dominating set)
  have hCne : ∀ i : Fin G.dominationNumber, (C i).Nonempty := by
    intro i
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    let J := (Finset.univ.erase i).filter (fun j => (C j).Nonempty)
    let rep : ∀ j : Fin G.dominationNumber, (C j).Nonempty → α := fun j hj => hj.choose
    let S : Finset α := J.attach.image (fun j => rep j.1 ((Finset.mem_filter (s := Finset.univ.erase i) (p := fun k => (C k).Nonempty)).mp j.2).2)
    have hdomS : G.IsDominating (S : Set α) := by
      intro x
      have hne_i : c x ≠ i := by
        intro heq
        have : x ∈ C i := Finset.mem_filter.mpr ⟨Finset.mem_univ x, heq⟩
        rw [hemp] at this
        exact Finset.notMem_empty x this
      have hne_cx : (C (c x)).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
      have hjJ : c x ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne_i, Finset.mem_univ _⟩, hne_cx⟩
      let w := rep (c x) hne_cx
      have hwS : w ∈ S := Finset.mem_image.mpr ⟨⟨c x, hjJ⟩, Finset.mem_attach _ _, rfl⟩
      have hcw : c w = c x := (Finset.mem_filter.mp hne_cx.choose_spec).2
      by_cases hwx : x = w
      · exact Or.inl (Finset.mem_coe.mpr (hwx ▸ hwS))
      · exact Or.inr ⟨w, Finset.mem_coe.mpr hwS, hc x w hwx hcw.symm⟩
    have hle := dominationNumber_le_of_isDominating G S hdomS
    have hScard : S.card ≤ J.card := (Finset.card_image_le).trans (by simp)
    have hJcard : J.card ≤ (Finset.univ.erase i).card := Finset.card_le_card (Finset.filter_subset _ _)
    have herase : (Finset.univ.erase i).card = G.dominationNumber - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hpos : 0 < G.dominationNumber := Fin.pos i
    omega
  let rep : Fin G.dominationNumber → α := fun i => (hCne i).choose
  have hrep : ∀ i, c (rep i) = i := fun i => (Finset.mem_filter.mp (hCne i).choose_spec).2
  let D_slice : Fin G.dominationNumber → Finset β := fun i => (D.filter (fun p => c p.1 = i)).image Prod.snd
  let P_slice : Fin G.dominationNumber → Finset β := fun i =>
    Finset.univ.filter (fun y => y ∉ D_slice i ∧ ∀ y' ∈ D_slice i, ¬ H.Adj y' y)
  -- Step 1: For each i, γ(H) ≤ |D_slice i| + |P_slice i|
  have hH_le : ∀ i : Fin G.dominationNumber, H.dominationNumber ≤ (D_slice i).card + (P_slice i).card := by
    intro i
    have hdomH : H.IsDominating ((D_slice i ∪ P_slice i : Finset β) : Set β) := by
      intro y
      by_cases hyD : y ∈ D_slice i
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ hyD))
      · by_cases hyAdj : ∃ y' ∈ D_slice i, H.Adj y' y
        · obtain ⟨y', hy', hadj⟩ := hyAdj
          exact Or.inr ⟨y', Finset.mem_coe.mpr (Finset.mem_union_left _ hy'), hadj.symm⟩
        · push Not at hyAdj
          have hyP : y ∈ P_slice i := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyD, hyAdj⟩
          exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _ hyP))
    exact (dominationNumber_le_of_isDominating H (D_slice i ∪ P_slice i) hdomH).trans
      (Finset.card_union_le _ _)
  -- Step 2: For each y : β, |K_y| + |U_y| ≤ |S_y|
  let S_y : β → Finset α := fun y => (D.filter (fun p => p.2 = y)).image Prod.fst
  let K_y : β → Finset (Fin G.dominationNumber) := fun y => Finset.univ.filter (fun i => y ∈ D_slice i)
  let U_y : β → Finset (Fin G.dominationNumber) := fun y => Finset.univ.filter (fun i => y ∈ P_slice i)
  have hrow : ∀ y : β, (K_y y).card + (U_y y).card ≤ (S_y y).card := by
    intro y
    have hdisj : Disjoint (K_y y) (U_y y) := by
      rw [Finset.disjoint_left]
      intro i hiK hiU
      have h1 : y ∈ D_slice i := (Finset.mem_filter.mp hiK).2
      have h2 : y ∉ D_slice i := (Finset.mem_filter.mp (Finset.mem_filter.mp hiU).2).2.1
      exact h2 h1
    let R_y := Finset.univ \ (K_y y ∪ U_y y)
    let T_y : Finset α := S_y y ∪ R_y.image rep
    have hdomG : G.IsDominating (T_y : Set α) := by
      intro x
      let i := c x
      by_cases hiK : i ∈ K_y y
      · have hyD : y ∈ D_slice i := (Finset.mem_filter.mp hiK).2
        obtain ⟨⟨x', y'⟩, hp, hy'⟩ := Finset.mem_image.mp hyD
        dsimp only at hy'
        rw [hy'] at hp
        have hx'D : (x', y) ∈ D := (Finset.mem_filter.mp hp).1
        have hcx' : c x' = i := (Finset.mem_filter.mp hp).2
        have hx'S : x' ∈ S_y y := Finset.mem_image.mpr ⟨(x', y), Finset.mem_filter.mpr ⟨hx'D, rfl⟩, rfl⟩
        by_cases heq : x = x'
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ (heq ▸ hx'S)))
        · exact Or.inr ⟨x', Finset.mem_coe.mpr (Finset.mem_union_left _ hx'S), hc x x' heq hcx'.symm⟩
      · by_cases hiU : i ∈ U_y y
        · have hyP := (Finset.mem_filter.mp (Finset.mem_filter.mp hiU).2).2
          rcases hD (x, y) with hmem | ⟨⟨x', y'⟩, hmem, hadj⟩
          · exfalso
            have hyD : y ∈ D_slice i :=
              Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hmem, rfl⟩, rfl⟩
            exact hyP.1 hyD
          · rw [boxProd_adj] at hadj
            rcases hadj with ⟨hGx, hy_eq⟩ | ⟨hHy, hx_eq⟩
            · dsimp only at hy_eq
              rw [← hy_eq] at hmem
              have hx'S : x' ∈ S_y y :=
                Finset.mem_image.mpr ⟨(x', y), Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hmem, rfl⟩, rfl⟩
              exact Or.inr ⟨x', Finset.mem_coe.mpr (Finset.mem_union_left _ hx'S), hGx⟩
            · exfalso
              dsimp only at hx_eq hHy
              have hcx' : c x' = i := by rw [← hx_eq]
              have hy'D : y' ∈ D_slice i :=
                Finset.mem_image.mpr ⟨(x', y'), Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hmem, hcx'⟩, rfl⟩
              exact hyP.2 y' hy'D hHy.symm
        · have hiR : i ∈ R_y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by simp [hiK, hiU]⟩
          have hrT : rep i ∈ T_y := Finset.mem_union_right _ (Finset.mem_image_of_mem rep hiR)
          by_cases heq : x = rep i
          · exact Or.inl (Finset.mem_coe.mpr (heq ▸ hrT))
          · exact Or.inr ⟨rep i, Finset.mem_coe.mpr hrT, hc x (rep i) heq (hrep i).symm⟩
    have hGle := dominationNumber_le_of_isDominating G T_y hdomG
    have hTcard : T_y.card ≤ (S_y y).card + R_y.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    have hRcard : R_y.card + ((K_y y).card + (U_y y).card) = G.dominationNumber := by
      have h1 : R_y.card + (K_y y ∪ U_y y).card = (Finset.univ : Finset (Fin G.dominationNumber)).card := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    omega
  -- Step 3: Double counting across y : β and i : Fin γ(G)
  have hsumK : ∑ y : β, (K_y y).card = ∑ i : Fin G.dominationNumber, (D_slice i).card := by
    simp only [K_y, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.sum_boole]
  have hsumU : ∑ y : β, (U_y y).card = ∑ i : Fin G.dominationNumber, (P_slice i).card := by
    simp only [U_y, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.sum_boole]
  have hsumS : ∑ y : β, (S_y y).card ≤ D.card := by
    have hle1 : ∀ y : β, (S_y y).card ≤ (D.filter (fun p => p.2 = y)).card := fun _ => Finset.card_image_le
    calc
      ∑ y : β, (S_y y).card ≤ ∑ y : β, (D.filter (fun p => p.2 = y)).card :=
        Finset.sum_le_sum fun y _ => hle1 y
      _ = D.card := by
        simpa using Finset.sum_card_fiberwise_eq_card_filter (s := D) (t := (Finset.univ : Finset β)) (g := Prod.snd)
  calc
    G.dominationNumber * H.dominationNumber
        = ∑ _i : Fin G.dominationNumber, H.dominationNumber := by simp
    _ ≤ ∑ i : Fin G.dominationNumber, ((D_slice i).card + (P_slice i).card) :=
        Finset.sum_le_sum fun i _ => hH_le i
    _ = (∑ i : Fin G.dominationNumber, (D_slice i).card) +
          (∑ i : Fin G.dominationNumber, (P_slice i).card) := Finset.sum_add_distrib
    _ = (∑ y : β, (K_y y).card) + (∑ y : β, (U_y y).card) := by rw [← hsumK, ← hsumU]
    _ = ∑ y : β, ((K_y y).card + (U_y y).card) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ y : β, (S_y y).card := Finset.sum_le_sum fun y _ => hrow y
    _ ≤ D.card := hsumS
