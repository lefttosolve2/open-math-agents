import OMAStatements.S_arxiv_2411_10689

open OMA.S_arxiv_2411_10689

namespace OMA.P_arxiv_2411_10689

def L1 : Lang
  | 1 => Unit
  | _ => Empty

def K0 : Lang := fun _ => Empty

def C1 : Rules L1 where
  mem := fun _ => True
  forbid := fun _ => ∅

def D0 : Rules K0 where
  mem := fun A => A.size ≤ 1
  forbid := fun _ => ∅

lemma countable_L1 : Countable (Σ a, L1 a) := by
  haveI : Subsingleton (Σ a, L1 a) := ⟨by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    match a, ha, b, hb with
    | 1, (), 1, () => rfl⟩
  infer_instance

lemma countable_K0 : Countable (Σ a, K0 a) := by
  haveI : IsEmpty (Σ a, K0 a) := ⟨fun ⟨_, h⟩ => h.elim⟩
  infer_instance

lemma emb_comp {L : Lang} {A B C : Obj L} {f g}
    (hf : Emb A B f) (hg : Emb B C g) : Emb A C (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun r v => ?_⟩
  rw [hf.2 r v, hg.2 r (f ∘ v)]
  rfl

lemma smooth_C1 : Smooth C1 := by
  refine ⟨fun _ _ _ _ _ => trivial, ?_, ?_⟩
  · intro A B D _ _ _ f g hf hg
    exact ⟨emb_comp hf.1 hg.1, fun _ _ hp => False.elim hp⟩
  · refine ⟨fun _ _ => False, trivial, fun B _ => ⟨⟨fun i => i.elim0, ?_⟩, fun _ _ hp => False.elim hp⟩⟩
    intro k r v
    match k, r with
    | 1, () => exact (v 0).elim0

lemma smooth_D0 : Smooth D0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B e _ hA
    have hcard : A.size = B.size := by
      simpa using Fintype.card_congr e
    change B.size ≤ 1
    exact hcard ▸ hA
  · intro A B D _ _ _ f g hf hg
    exact ⟨emb_comp hf.1 hg.1, fun _ _ hp => False.elim hp⟩
  · refine ⟨fun r => r.elim, Nat.zero_le 1, fun B _ => ⟨⟨fun i => i.elim0, ?_⟩, fun _ _ hp => False.elim hp⟩⟩
    intro k r _
    exact r.elim

lemma countable_Obj_L1 : Countable (Obj L1) := by
  let enc : Obj L1 → Σ n : ℕ, Fin n → Prop :=
    fun A => ⟨A.size, fun i => A.model (k := 1) () (fun _ => i)⟩
  have hinj : Function.Injective enc := by
    intro A B h
    cases A with
    | mk n mA =>
      cases B with
      | mk m mB =>
        simp only [enc, Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, hm⟩
        have hm' : (fun i => mA (k := 1) () (fun _ => i)) = (fun i => mB (k := 1) () (fun _ => i)) :=
          eq_of_heq hm
        congr
        funext k r v
        match k, r with
        | 1, () =>
          have hv : v = fun _ => v 0 := funext fun j => congrArg v (Subsingleton.elim j 0)
          rw [hv]
          exact congrFun hm' (v 0)
  haveI : ∀ n : ℕ, Countable (Fin n → Prop) := fun n => by
    haveI : Finite Prop := Finite.of_equiv Bool (Equiv.propEquivBool.symm)
    infer_instance
  exact Function.Injective.countable hinj

lemma hasGeneric_C1 : HasGeneric C1.mem (Strong C1) := by
  refine ⟨?_, ?_⟩
  · haveI : Countable (Obj L1) := countable_Obj_L1
    infer_instance
  · intro A B C _ _ _ f g hf hg
    classical
    let S := Fin B.size ⊕ {c : Fin C.size // c ∉ Set.range g}
    let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
    let u0 : Fin B.size → S := Sum.inl
    let v0 : Fin C.size → S := fun c =>
      if h : c ∈ Set.range g then Sum.inl (f h.choose) else Sum.inr ⟨c, h⟩
    let u : Fin B.size → Fin (Fintype.card S) := e ∘ u0
    let v : Fin C.size → Fin (Fintype.card S) := e ∘ v0
    let P : S → Prop := Sum.elim
      (fun b => B.model (k := 1) () (fun _ => b))
      (fun c => C.model (k := 1) () (fun _ => c.1))
    let Dobj : Obj L1 := ⟨Fintype.card S, fun {k} r w =>
      match k, r with
      | 1, () => P (e.symm (w 0))⟩
    refine ⟨Dobj, trivial, u, v, ?_, ?_, ?_⟩
    · refine ⟨⟨e.injective.comp Sum.inl_injective, ?_⟩, fun _ _ hp => False.elim hp⟩
      intro k r w
      match k, r with
      | 1, () =>
        have hw : w = fun _ => w 0 := funext fun j => congrArg w (Subsingleton.elim j 0)
        change B.model (k := 1) () w ↔ P (e.symm (e (Sum.inl (w 0))))
        rw [Equiv.symm_apply_apply]
        nth_rw 1 [hw]
        rfl
    · have hv0 : Function.Injective v0 := by
        intro c1 c2 h12
        dsimp only [v0] at h12
        split_ifs at h12 with h1 h2 h2
        · have hfa : f h1.choose = f h2.choose := Sum.inl.inj h12
          have ha : h1.choose = h2.choose := hf.1.1 hfa
          rw [← h1.choose_spec, ← h2.choose_spec, ha]
        · exact congrArg Subtype.val (Sum.inr.inj h12)
      refine ⟨⟨e.injective.comp hv0, ?_⟩, fun _ _ hp => False.elim hp⟩
      intro k r w
      match k, r with
      | 1, () =>
        have hw : w = fun _ => w 0 := funext fun j => congrArg w (Subsingleton.elim j 0)
        change C.model (k := 1) () w ↔ P (e.symm (e (v0 (w 0))))
        rw [Equiv.symm_apply_apply]
        dsimp only [v0]
        split_ifs with h
        · change C.model (k := 1) () w ↔ B.model (k := 1) () (fun _ => f h.choose)
          have h1 : B.model (k := 1) () (fun _ => f h.choose) ↔ A.model (k := 1) () (fun _ => h.choose) :=
            (hf.1.2 (k := 1) () (fun _ => h.choose)).symm
          have h2 : A.model (k := 1) () (fun _ => h.choose) ↔ C.model (k := 1) () (fun _ => g h.choose) :=
            hg.1.2 (k := 1) () (fun _ => h.choose)
          rw [h1, h2, h.choose_spec]
          nth_rw 1 [hw]
        · change C.model (k := 1) () w ↔ C.model (k := 1) () (fun _ => w 0)
          nth_rw 1 [hw]
    · funext a
      dsimp only [Function.comp_apply, u, v, u0, v0]
      have h : g a ∈ Set.range g := ⟨a, rfl⟩
      rw [dif_pos h]
      have ha : h.choose = a := hg.1.1 h.choose_spec
      rw [ha]

lemma countable_Obj_K0 : Countable (Obj K0) := by
  have hinj : Function.Injective (Obj.size (L := K0)) := by
    intro A B h
    cases A with
    | mk n mA =>
      cases B with
      | mk m mB =>
        dsimp only at h
        subst h
        congr
        funext k r
        exact r.elim
  exact Function.Injective.countable hinj

lemma hasGeneric_D0 : HasGeneric D0.mem (Strong D0) := by
  refine ⟨?_, ?_⟩
  · haveI : Countable (Obj K0) := countable_Obj_K0
    infer_instance
  · intro A B C _ hB hC f g _ _
    let Dobj : Obj K0 := ⟨1, fun r => r.elim⟩
    let u : Fin B.size → Fin 1 := fun _ => 0
    let v : Fin C.size → Fin 1 := fun _ => 0
    haveI : Subsingleton (Fin B.size) := Fin.subsingleton_iff_le_one.mpr hB
    haveI : Subsingleton (Fin C.size) := Fin.subsingleton_iff_le_one.mpr hC
    refine ⟨Dobj, le_rfl, u, v, ?_, ?_, rfl⟩
    · exact ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun r => r.elim⟩, fun _ _ hp => False.elim hp⟩
    · exact ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun r => r.elim⟩, fun _ _ hp => False.elim hp⟩

end OMA.P_arxiv_2411_10689

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2411_10689.main) := by
  intro hmain
  have hgen := hmain OMA.P_arxiv_2411_10689.L1 OMA.P_arxiv_2411_10689.K0
    OMA.P_arxiv_2411_10689.countable_L1 OMA.P_arxiv_2411_10689.countable_K0
    OMA.P_arxiv_2411_10689.C1 OMA.P_arxiv_2411_10689.D0
    OMA.P_arxiv_2411_10689.smooth_C1 OMA.P_arxiv_2411_10689.smooth_D0
    OMA.P_arxiv_2411_10689.hasGeneric_C1 OMA.P_arxiv_2411_10689.hasGeneric_D0
  let A : Obj (SumLang OMA.P_arxiv_2411_10689.L1 OMA.P_arxiv_2411_10689.K0) :=
    ⟨0, fun _ _ => False⟩
  let B : Obj (SumLang OMA.P_arxiv_2411_10689.L1 OMA.P_arxiv_2411_10689.K0) :=
    ⟨1, fun {k} r _ =>
      match k, r with
      | 1, Sum.inl () => True
      | _, _ => False⟩
  let C : Obj (SumLang OMA.P_arxiv_2411_10689.L1 OMA.P_arxiv_2411_10689.K0) :=
    ⟨1, fun _ _ => False⟩
  have hAB : Strong OMA.P_arxiv_2411_10689.C1 (left A) (left B) Fin.elim0 ∧
      Strong OMA.P_arxiv_2411_10689.D0 (right A) (right B) Fin.elim0 := by
    refine ⟨⟨⟨fun i => i.elim0, ?_⟩, fun _ _ hp => False.elim hp⟩,
      ⟨⟨fun i => i.elim0, fun r => r.elim⟩, fun _ _ hp => False.elim hp⟩⟩
    intro k r v
    match k, r with
    | 1, () => exact (v 0).elim0
  have hAC : Strong OMA.P_arxiv_2411_10689.C1 (left A) (left C) Fin.elim0 ∧
      Strong OMA.P_arxiv_2411_10689.D0 (right A) (right C) Fin.elim0 := by
    refine ⟨⟨⟨fun i => i.elim0, ?_⟩, fun _ _ hp => False.elim hp⟩,
      ⟨⟨fun i => i.elim0, fun r => r.elim⟩, fun _ _ hp => False.elim hp⟩⟩
    intro k r v
    match k, r with
    | 1, () => exact (v 0).elim0
  rcases hgen.2 A B C ⟨trivial, Nat.zero_le 1⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
    Fin.elim0 Fin.elim0 hAB hAC with ⟨E, ⟨_, hEsize⟩, u, v, hu, hv, _⟩
  haveI : Subsingleton (Fin E.size) := Fin.subsingleton_iff_le_one.mpr hEsize
  let z : Fin 1 := 0
  let r1 : OMA.P_arxiv_2411_10689.L1 1 := ()
  have huv : (u ∘ fun _ : Fin 1 => z) = (v ∘ fun _ : Fin 1 => z) :=
    funext fun _ => Subsingleton.elim _ _
  have h1 : (left E).model (k := 1) r1 (u ∘ fun _ => z) :=
    (hu.1.1.2 (k := 1) r1 (fun _ : Fin 1 => z)).mp trivial
  have h2 : ¬ (left E).model (k := 1) r1 (v ∘ fun _ => z) :=
    fun h => (hv.1.1.2 (k := 1) r1 (fun _ : Fin 1 => z)).mpr h
  exact h2 (huv ▸ h1)
