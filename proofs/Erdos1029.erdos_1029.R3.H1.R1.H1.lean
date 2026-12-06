import OMAReductions.R_Erdos1029_erdos_1029_R3_H1_R1

namespace OMA.P_Erdos1029_erdos_1029_R3_H1_R1_H1

open Filter Finset BigOperators

open scoped Classical

private def mkCopy {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : α → β) (hinj : Function.Injective f) (hmap : ∀ {a b}, G.Adj a b → H.Adj (f a) (f b)) :
    G.Copy H :=
  ⟨⟨f, hmap⟩, hinj⟩

private lemma exists_ramsey_nat :
    ∀ n : ℕ, ∀ s t : ℕ, s + t = n →
      ∃ N : ℕ, ∀ C : SimpleGraph (Fin N),
        (SimpleGraph.completeGraph (Fin s)).IsContained C ∨
        (SimpleGraph.completeGraph (Fin t)).IsContained Cᶜ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s t hst
    cases s with
    | zero =>
      exact ⟨0, fun C => Or.inl ⟨mkCopy Fin.elim0 (fun i => i.elim0) (fun {i} => i.elim0)⟩⟩
    | succ s' =>
      cases t with
      | zero =>
        exact ⟨0, fun C => Or.inr ⟨mkCopy Fin.elim0 (fun i => i.elim0) (fun {i} => i.elim0)⟩⟩
      | succ t' =>
        rcases ih (s' + (t' + 1)) (by omega) s' (t' + 1) rfl with ⟨N₁, hN₁⟩
        rcases ih ((s' + 1) + t') (by omega) (s' + 1) t' rfl with ⟨N₂, hN₂⟩
        refine ⟨N₁ + N₂ + 1, fun C => ?_⟩
        let v0 : Fin (N₁ + N₂ + 1) := ⟨0, by omega⟩
        let rest := (Finset.univ : Finset (Fin (N₁ + N₂ + 1))).erase v0
        let A := rest.filter (fun u => C.Adj v0 u)
        let B := rest.filter (fun u => ¬ C.Adj v0 u)
        have hAB : A.card + B.card = N₁ + N₂ := by
          have hAB_eq : A.card + B.card = rest.card := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
            congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          rw [hAB_eq, Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
          omega
        by_cases hA : N₁ ≤ A.card
        · let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
          let emb : Fin N₁ ↪ Fin (N₁ + N₂ + 1) :=
            ⟨fun i => (eA (Fin.castLE hA i)).1,
             fun i j h => Fin.castLE_injective hA (eA.injective (Subtype.ext h))⟩
          rcases hN₁ (C.comap emb) with h1 | h2
          · obtain ⟨f⟩ : Nonempty _ := h1
            left
            refine ⟨mkCopy (fun i => Fin.cases v0 (fun j => emb (f j)) i) ?_ ?_⟩
            · intro i j
              refine Fin.cases ?_ (fun i' => ?_) i
              · refine Fin.cases (fun _ => rfl) (fun j' hEq => ?_) j
                simp only [Fin.cases_zero, Fin.cases_succ] at hEq
                have hmem : emb (f j') ∈ rest := (Finset.mem_filter.mp (eA _).2).1
                exact absurd hEq.symm (Finset.mem_erase.mp hmem).1
              · refine Fin.cases (fun hEq => ?_) (fun j' hEq => ?_) j
                · simp only [Fin.cases_zero, Fin.cases_succ] at hEq
                  have hmem : emb (f i') ∈ rest := (Finset.mem_filter.mp (eA _).2).1
                  exact absurd hEq (Finset.mem_erase.mp hmem).1
                · simp only [Fin.cases_succ] at hEq
                  exact congrArg Fin.succ (f.injective (emb.injective hEq))
            · intro i j
              refine Fin.cases ?_ (fun i' => ?_) i
              · refine Fin.cases (fun hij => absurd rfl hij) (fun j' _ => ?_) j
                simp only [Fin.cases_zero, Fin.cases_succ]
                exact (Finset.mem_filter.mp (eA _).2).2
              · refine Fin.cases (fun _ => ?_) (fun j' hij => ?_) j
                · simp only [Fin.cases_zero, Fin.cases_succ]
                  exact C.symm.1 _ _ (Finset.mem_filter.mp (eA _).2).2
                · simp only [Fin.cases_succ]
                  exact f.toHom.map_rel (fun h => hij (congrArg Fin.succ h))
          · obtain ⟨f⟩ : Nonempty _ := h2
            right
            refine ⟨mkCopy (fun i => emb (f i)) (fun i j h => f.injective (emb.injective h)) ?_⟩
            intro i j hij
            have hadj : (C.comap emb)ᶜ.Adj (f i) (f j) := f.toHom.map_rel hij
            exact ⟨fun h => hadj.1 (emb.injective h), hadj.2⟩
        · have hB : N₂ ≤ B.card := by omega
          let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
          let emb : Fin N₂ ↪ Fin (N₁ + N₂ + 1) :=
            ⟨fun i => (eB (Fin.castLE hB i)).1,
             fun i j h => Fin.castLE_injective hB (eB.injective (Subtype.ext h))⟩
          rcases hN₂ (C.comap emb) with h1 | h2
          · obtain ⟨f⟩ : Nonempty _ := h1
            left
            exact ⟨mkCopy (fun i => emb (f i)) (fun i j h => f.injective (emb.injective h))
              (fun hij => f.toHom.map_rel hij)⟩
          · obtain ⟨f⟩ : Nonempty _ := h2
            right
            refine ⟨mkCopy (fun i => Fin.cases v0 (fun j => emb (f j)) i) ?_ ?_⟩
            · intro i j
              refine Fin.cases ?_ (fun i' => ?_) i
              · refine Fin.cases (fun _ => rfl) (fun j' hEq => ?_) j
                simp only [Fin.cases_zero, Fin.cases_succ] at hEq
                have hmem : emb (f j') ∈ rest := (Finset.mem_filter.mp (eB _).2).1
                exact absurd hEq.symm (Finset.mem_erase.mp hmem).1
              · refine Fin.cases (fun hEq => ?_) (fun j' hEq => ?_) j
                · simp only [Fin.cases_zero, Fin.cases_succ] at hEq
                  have hmem : emb (f i') ∈ rest := (Finset.mem_filter.mp (eB _).2).1
                  exact absurd hEq (Finset.mem_erase.mp hmem).1
                · simp only [Fin.cases_succ] at hEq
                  exact congrArg Fin.succ (f.injective (emb.injective hEq))
            · intro i j
              refine Fin.cases ?_ (fun i' => ?_) i
              · refine Fin.cases (fun hij => absurd rfl hij) (fun j' _ => ?_) j
                simp only [Fin.cases_zero, Fin.cases_succ]
                have hm := Finset.mem_filter.mp (eB (Fin.castLE hB (f j'))).2
                exact ⟨(Finset.mem_erase.mp hm.1).1.symm, hm.2⟩
              · refine Fin.cases (fun _ => ?_) (fun j' hij => ?_) j
                · simp only [Fin.cases_zero, Fin.cases_succ]
                  have hm := Finset.mem_filter.mp (eB (Fin.castLE hB (f i'))).2
                  exact ⟨(Finset.mem_erase.mp hm.1).1, fun h => hm.2 (C.symm.1 _ _ h)⟩
                · simp only [Fin.cases_succ]
                  have hadj : (C.comap emb)ᶜ.Adj (f i') (f j') :=
                    f.toHom.map_rel (fun h => hij (congrArg Fin.succ h))
                  exact ⟨fun h => hadj.1 (emb.injective h), hadj.2⟩

private lemma classicalRamsey_gt_of_graph {V : Type*} [Fintype V] {s t : ℕ}
    (G : SimpleGraph V)
    (hs : ¬ (SimpleGraph.completeGraph (Fin s)).IsContained G)
    (ht : ¬ (SimpleGraph.completeGraph (Fin t)).IsContained Gᶜ) :
    Fintype.card V < SimpleGraph.classicalRamsey s t := by
  have hne : {n : ℕ | ∀ C : SimpleGraph (Fin n),
      (SimpleGraph.completeGraph (Fin s)).IsContained C ∨
      (SimpleGraph.completeGraph (Fin t)).IsContained Cᶜ}.Nonempty :=
    exists_ramsey_nat (s + t) s t rfl
  have hmem := Nat.sInf_mem hne
  change ∀ C : SimpleGraph (Fin (SimpleGraph.classicalRamsey s t)),
      (SimpleGraph.completeGraph (Fin s)).IsContained C ∨
      (SimpleGraph.completeGraph (Fin t)).IsContained Cᶜ at hmem
  by_contra hle; push Not at hle
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let emb : Fin (SimpleGraph.classicalRamsey s t) ↪ V :=
    ⟨fun i => eV (Fin.castLE hle i), fun i j h => Fin.castLE_injective hle (eV.injective h)⟩
  rcases hmem (G.comap emb) with h1 | h2
  · obtain ⟨f⟩ : Nonempty _ := h1
    exact hs ⟨mkCopy (fun i => emb (f i)) (fun i j h => f.injective (emb.injective h))
      (fun hij => f.toHom.map_rel hij)⟩
  · obtain ⟨f⟩ : Nonempty _ := h2
    apply ht
    refine ⟨mkCopy (fun i => emb (f i)) (fun i j h => f.injective (emb.injective h)) ?_⟩
    intro i j hij
    have hadj : (G.comap emb)ᶜ.Adj (f i) (f j) := f.toHom.map_rel hij
    exact ⟨fun h => hadj.1 (emb.injective h), hadj.2⟩

theorem ramsey_pos (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 ≤ SimpleGraph.classicalRamsey a b := by
  have h := classicalRamsey_gt_of_graph (⊥ : SimpleGraph (Fin 0)) (s := a) (t := b)
    (by rintro ⟨f⟩; exact (f ⟨0, by omega⟩).elim0)
    (by rintro ⟨f⟩; exact (f ⟨0, by omega⟩).elim0)
  rw [Fintype.card_fin] at h
  omega

theorem witness (a : ℕ) (ha : 1 ≤ a) :
    ∃ H : SimpleGraph (Fin (SimpleGraph.classicalRamsey a a - 1)),
      H.CliqueFree a ∧ Hᶜ.CliqueFree a := by
  have hpos := ramsey_pos a a ha ha
  have hlt : SimpleGraph.classicalRamsey a a - 1 < SimpleGraph.classicalRamsey a a := by omega
  have hnot : SimpleGraph.classicalRamsey a a - 1 ∉ {n : ℕ | ∀ C : SimpleGraph (Fin n),
      (SimpleGraph.completeGraph (Fin a)).IsContained C ∨
      (SimpleGraph.completeGraph (Fin a)).IsContained Cᶜ} := Nat.notMem_of_lt_sInf hlt
  obtain ⟨C, hC⟩ : ∃ C : SimpleGraph (Fin (SimpleGraph.classicalRamsey a a - 1)),
      ¬ ((SimpleGraph.completeGraph (Fin a)).IsContained C ∨
        (SimpleGraph.completeGraph (Fin a)).IsContained Cᶜ) := by
    by_contra hcon
    apply hnot
    intro C
    by_contra hC
    exact hcon ⟨C, hC⟩
  refine ⟨C, ?_, ?_⟩
  · by_contra h
    exact hC (Or.inl ((SimpleGraph.not_cliqueFree_iff_top_isContained a).mp h))
  · by_contra h
    exact hC (Or.inr ((SimpleGraph.not_cliqueFree_iff_top_isContained a).mp h))

theorem copy_image {M n : ℕ} (G : SimpleGraph (Fin M)) {W : Finset (Fin M)}
    {G' : SimpleGraph {x // x ∈ W}} (f : (SimpleGraph.completeGraph (Fin n)).Copy G')
    (hG' : ∀ u v, G'.Adj u v → G.Adj u.1 v.1) :
    ((Finset.univ : Finset (Fin n)).image (fun i => (f i).1)).card = n ∧
      G.IsClique (((Finset.univ : Finset (Fin n)).image (fun i => (f i).1) : Finset (Fin M)) :
        Set (Fin M)) := by
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (fun i : Fin n => (f i).1) :=
      fun i j h => f.injective (Subtype.ext h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_image] at hu hv
    obtain ⟨i, -, rfl⟩ := hu
    obtain ⟨j, -, rfl⟩ := hv
    have hadj : G'.Adj (f i) (f j) :=
      f.toHom.map_rel (fun h => huv (congrArg (fun k => (f k).1) h))
    exact hG' _ _ hadj

theorem deletion_core {M a b : ℕ} (G : SimpleGraph (Fin M))
    (Xa Xb : Finset (Finset (Fin M)))
    (hXa : ∀ S : Finset (Fin M), S.card = a → G.IsClique (S : Set (Fin M)) → S ∈ Xa)
    (hXb : ∀ S : Finset (Fin M), S.card = b → Gᶜ.IsClique (S : Set (Fin M)) → S ∈ Xb)
    (hne : ∀ S ∈ Xa ∪ Xb, S.Nonempty) (B : ℕ) (hB : Xa.card + Xb.card ≤ B) :
    M - B < SimpleGraph.classicalRamsey a b := by
  obtain ⟨D, hDc, hhit⟩ : ∃ D : Finset (Fin M), D.card ≤ Xa.card + Xb.card ∧
      ∀ S ∈ Xa ∪ Xb, ∃ x ∈ S, x ∈ D := by
    refine ⟨(Xa ∪ Xb).attach.image
      (fun S : {S // S ∈ Xa ∪ Xb} => Exists.choose (hne S.1 S.2)), ?_, ?_⟩
    · calc ((Xa ∪ Xb).attach.image
            (fun S : {S // S ∈ Xa ∪ Xb} => Exists.choose (hne S.1 S.2))).card
          ≤ (Xa ∪ Xb).attach.card := Finset.card_image_le
        _ = (Xa ∪ Xb).card := Finset.card_attach
        _ ≤ Xa.card + Xb.card := Finset.card_union_le _ _
    · intro S hS
      exact ⟨Exists.choose (hne S hS), Exists.choose_spec (hne S hS),
        Finset.mem_image_of_mem (fun S : {S // S ∈ Xa ∪ Xb} => Exists.choose (hne S.1 S.2))
          (Finset.mem_attach _ ⟨S, hS⟩)⟩
  have hWD : ∀ x : {x // x ∈ Finset.univ \ D}, x.1 ∉ D :=
    fun x => (Finset.mem_sdiff.mp x.2).2
  have h1 : ¬ (SimpleGraph.completeGraph (Fin a)).IsContained
      (G.comap (fun x : {x // x ∈ Finset.univ \ D} => x.1)) := by
    rintro ⟨f⟩
    obtain ⟨hc, hcl⟩ := copy_image G f (fun u v h => h)
    obtain ⟨x, hxS, hxD⟩ := hhit _ (Finset.mem_union_left _ (hXa _ hc hcl))
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxS
    exact hWD (f i) hxD
  have h2 : ¬ (SimpleGraph.completeGraph (Fin b)).IsContained
      (G.comap (fun x : {x // x ∈ Finset.univ \ D} => x.1))ᶜ := by
    rintro ⟨f⟩
    obtain ⟨hc, hcl⟩ := copy_image Gᶜ f (fun u v h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩)
    obtain ⟨x, hxS, hxD⟩ := hhit _ (Finset.mem_union_right _ (hXb _ hc hcl))
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxS
    exact hWD (f i) hxD
  have hlt := classicalRamsey_gt_of_graph _ h1 h2
  rw [Fintype.card_coe, Finset.card_univ_sdiff, Fintype.card_fin] at hlt
  omega

theorem mem_filter_of {M n : ℕ} {P : Finset (Fin M) → Prop} {inst : DecidablePred P}
    (S : Finset (Fin M)) (hc : S.card = n) (hP : P S) :
    S ∈ @Finset.filter _ P inst ((Finset.univ : Finset (Fin M)).powersetCard n) :=
  Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩, hP⟩

theorem card_of_mem_filter {M n : ℕ} {P : Finset (Fin M) → Prop} {inst : DecidablePred P}
    {S : Finset (Fin M)}
    (h : S ∈ @Finset.filter _ P inst ((Finset.univ : Finset (Fin M)).powersetCard n)) :
    S.card = n :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2

end OMA.P_Erdos1029_erdos_1029_R3_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R3_H1_R1.H1 := by
  unfold OMA.R_Erdos1029_erdos_1029_R3_H1_R1.H1
  refine ⟨fun a ha => ⟨OMA.P_Erdos1029_erdos_1029_R3_H1_R1_H1.ramsey_pos a a ha ha,
    OMA.P_Erdos1029_erdos_1029_R3_H1_R1_H1.witness a ha⟩, ?_⟩
  intro M B a b G ha hb hB
  refine OMA.P_Erdos1029_erdos_1029_R3_H1_R1_H1.deletion_core G _ _ ?_ ?_ ?_ B hB
  · intro S hc hcl
    exact OMA.P_Erdos1029_erdos_1029_R3_H1_R1_H1.mem_filter_of S hc hcl
  · intro S hc hcl
    exact OMA.P_Erdos1029_erdos_1029_R3_H1_R1_H1.mem_filter_of S hc hcl
  · intro S hS
    rw [← Finset.card_pos]
    rcases Finset.mem_union.mp hS with h | h
    · rw [OMA.P_Erdos1029_erdos_1029_R3_H1_R1_H1.card_of_mem_filter h]
      omega
    · rw [OMA.P_Erdos1029_erdos_1029_R3_H1_R1_H1.card_of_mem_filter h]
      omega
