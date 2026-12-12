import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H2_R1

/-!
Jaeger binary 4-flow theorem for finite loopless multigraphs without 1- or 3-edge cuts.
By strong induction on the number of edges, 0-edge cuts split disconnected edge sets and
2-edge cuts split along the cut while replacing the two cut edges by a single shortcut edge
on each side whose endpoints differ, aligning the two 4-flows via a Klein four-group
automorphism. After discarding isolated vertices, the remaining multigraph is 4-edge-connected.
Edmonds matroid-partition augmentation constructs two edge-disjoint spanning trees, and
Jaeger parity correction along the two trees yields two even subgraphs covering every edge.
-/

namespace OMA.J4Flow

open Finset
open scoped Classical symmDiff

/- Section 1: Cuts, parity, and Klein four-group relabeling -/

private def myCrosses {V : Type} [DecidableEq V] (U : Finset V) (e : Sym2 V) : Prop :=
  ¬ (e.map (fun v => decide (v ∈ U))).IsDiag

private lemma myCrosses_mk {V : Type} [DecidableEq V] {U : Finset V} {u v : V} :
    myCrosses U s(u, v) ↔ (u ∈ U ∧ v ∉ U) ∨ (v ∈ U ∧ u ∉ U) := by
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;>
    simp [myCrosses, Sym2.mk_isDiag_iff, hu, hv]

private lemma sym2_out_eq {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e :=
  Quot.out_eq e

private lemma myCrosses_compl {V : Type} [Fintype V] [DecidableEq V] (U : Finset V) (e : Sym2 V) :
    myCrosses Uᶜ e ↔ myCrosses U e := by
  induction e using Sym2.ind with
  | h u v =>
    rw [myCrosses_mk, myCrosses_mk]
    simp only [Finset.mem_compl]
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv]

private lemma even_card_symmDiff {E : Type*} [DecidableEq E] {S T : Finset E}
    (h : Even (S.card + T.card)) : Even (S ∆ T).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  · have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    rw [Nat.even_iff] at h ⊢
    omega
  · exact Finset.disjoint_left.mpr fun e h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1

private lemma even_filter_symmDiff {E : Type*} [DecidableEq E] (S T : Finset E)
    (p : E → Prop) [DecidablePred p] (hS : Even (S.filter p).card) (hT : Even (T.filter p).card) :
    Even ((S ∆ T).filter p).card := by
  have h : (S ∆ T).filter p = S.filter p ∆ T.filter p := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    constructor
    · rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), hp⟩
      · exact Or.inl ⟨⟨h1, hp⟩, fun h => h2 h.1⟩
      · exact Or.inr ⟨⟨h1, hp⟩, fun h => h2 h.1⟩
    · rintro (⟨⟨h1, hp⟩, h2⟩ | ⟨⟨h1, hp⟩, h2⟩)
      · exact ⟨Or.inl ⟨h1, fun h => h2 ⟨h, hp⟩⟩, hp⟩
      · exact ⟨Or.inr ⟨h1, fun h => h2 ⟨h, hp⟩⟩, hp⟩
  rw [h]
  exact even_card_symmDiff (hS.add hT)

private lemma even_card_symmDiff_singleton_flip {W : Type} [DecidableEq W]
    (A : Finset W) (u v : W) (huv : u ≠ v) (hA : Even A.card) :
    Even ((A ∆ {u}) ∆ {v}).card := by
  have h1 : Even (({u} : Finset W) ∆ ({v} : Finset W)).card := by
    have heq : ({u} : Finset W) ∆ {v} = {u, v} := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp [hxu, hxv, huv, huv.symm]
    rw [heq, Finset.card_pair huv]
    exact ⟨1, rfl⟩
  have hassoc : (A ∆ {u}) ∆ {v} = A ∆ ({u} ∆ {v}) := by
    ext x
    simp only [Finset.mem_symmDiff]
    by_cases ha : x ∈ A <;> by_cases hu : x ∈ ({u} : Finset W) <;>
      by_cases hv : x ∈ ({v} : Finset W) <;> simp [ha, hu, hv]
  rw [hassoc]
  exact even_card_symmDiff (hA.add h1)

private lemma relabel_flow {V E : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (D1 D2 : Finset E)
    (p1 : ∀ v, Even (D1.filter (fun e => v ∈ ends e)).card)
    (p2 : ∀ v, Even (D2.filter (fun e => v ∈ ends e)).card)
    (hcov : ∀ e, e ∈ D1 ∨ e ∈ D2)
    (e0 : E) (b1 b2 : Bool) (hb : b1 = true ∨ b2 = true) :
    ∃ D1' D2' : Finset E,
      (∀ v, Even (D1'.filter (fun e => v ∈ ends e)).card) ∧
      (∀ v, Even (D2'.filter (fun e => v ∈ ends e)).card) ∧
      (∀ e, e ∈ D1' ∨ e ∈ D2') ∧
      (e0 ∈ D1' ↔ b1 = true) ∧ (e0 ∈ D2' ↔ b2 = true) := by
  have p12 : ∀ v, Even ((D1 ∆ D2).filter (fun e => v ∈ ends e)).card :=
    fun v => even_filter_symmDiff D1 D2 (fun e => v ∈ ends e) (p1 v) (p2 v)
  have cov_swap : ∀ e, e ∈ D2 ∨ e ∈ D1 := fun e => (hcov e).symm
  have cov_1_12 : ∀ e, e ∈ D1 ∨ e ∈ D1 ∆ D2 := fun e => by
    by_cases h1 : e ∈ D1
    · exact Or.inl h1
    · exact Or.inr (Finset.mem_symmDiff.mpr (Or.inr ⟨(hcov e).resolve_left h1, h1⟩))
  have cov_12_2 : ∀ e, e ∈ D1 ∆ D2 ∨ e ∈ D2 := fun e => by
    by_cases h2 : e ∈ D2
    · exact Or.inr h2
    · exact Or.inl (Finset.mem_symmDiff.mpr (Or.inl ⟨(hcov e).resolve_right h2, h2⟩))
  by_cases h1 : e0 ∈ D1 <;> by_cases h2 : e0 ∈ D2
  · cases b1 <;> cases b2
    · simp at hb
    · exact ⟨D1 ∆ D2, D2, p12, p2, cov_12_2, by simp [Finset.mem_symmDiff, h1, h2], by simp [h2]⟩
    · exact ⟨D1, D1 ∆ D2, p1, p12, cov_1_12, by simp [h1], by simp [Finset.mem_symmDiff, h1, h2]⟩
    · exact ⟨D1, D2, p1, p2, hcov, by simp [h1], by simp [h2]⟩
  · cases b1 <;> cases b2
    · simp at hb
    · exact ⟨D2, D1, p2, p1, cov_swap, by simp [h2], by simp [h1]⟩
    · exact ⟨D1, D2, p1, p2, hcov, by simp [h1], by simp [h2]⟩
    · exact ⟨D1, D1 ∆ D2, p1, p12, cov_1_12, by simp [h1], by simp [Finset.mem_symmDiff, h1, h2]⟩
  · cases b1 <;> cases b2
    · simp at hb
    · exact ⟨D1, D2, p1, p2, hcov, by simp [h1], by simp [h2]⟩
    · exact ⟨D2, D1, p2, p1, cov_swap, by simp [h2], by simp [h1]⟩
    · exact ⟨D1 ∆ D2, D2, p12, p2, cov_12_2, by simp [Finset.mem_symmDiff, h1, h2], by simp [h2]⟩
  · exact absurd (hcov e0) (by simp [h1, h2])

private lemma odd_vertices_even {W : Type} [Fintype W] [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (hdiag : ∀ e, ¬ (ends e).IsDiag) (S : Finset (Fin m)) :
    Even (Finset.univ.filter (fun v : W => ¬ Even (S.filter (fun e => v ∈ ends e)).card)).card := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : Finset.univ.filter (fun v : W => ¬ Even ((∅ : Finset (Fin m)).filter (fun e => v ∈ ends e)).card) = ∅ := by
      ext v; simp
    rw [h0, Finset.card_empty]
    exact ⟨0, rfl⟩
  | @insert e S he ih =>
    obtain ⟨u, v, huv_eq⟩ : ∃ u v, s(u, v) = ends e := ⟨_, _, sym2_out_eq (ends e)⟩
    have huv : u ≠ v := fun h => hdiag e (huv_eq ▸ Sym2.mk_isDiag_iff.mpr h)
    set A := Finset.univ.filter (fun w : W => ¬ Even (S.filter (fun f => w ∈ ends f)).card)
    have hset : Finset.univ.filter (fun w : W => ¬ Even ((insert e S).filter (fun f => w ∈ ends f)).card) =
        (A ∆ {u}) ∆ {v} := by
      ext w
      have hcard : ((insert e S).filter (fun f => w ∈ ends f)).card =
          (S.filter (fun f => w ∈ ends f)).card + (if w ∈ ends e then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hw
        · rw [Finset.card_insert_of_notMem (fun h => he (Finset.mem_filter.mp h).1)]
        · omega
      have hmem : w ∈ ends e ↔ w = u ∨ w = v := by rw [← huv_eq, Sym2.mem_iff]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff,
        Finset.mem_singleton, A, hcard]
      by_cases hwu : w = u
      · subst w
        have hwe : u ∈ ends e := hmem.mpr (Or.inl rfl)
        rw [if_pos hwe]
        simp only [huv, or_false, not_true_eq_false, false_and, true_and]
        rw [Nat.even_iff, Nat.even_iff]
        simp only [and_false, false_or, not_not, not_false_eq_true, and_true]
        omega
      · by_cases hwv : w = v
        · subst w
          have hwe : v ∈ ends e := hmem.mpr (Or.inr rfl)
          rw [if_pos hwe]
          simp only [hwu, false_and, or_false, and_true, true_and,
            not_true_eq_false, not_false_eq_true]
          rw [Nat.even_iff, Nat.even_iff]
          simp only [and_false, false_or, not_not]
          omega
        · have hwe : w ∉ ends e := fun h => (hmem.mp h).elim hwu hwv
          simp [hwe, hwu, hwv]
    rw [hset]
    exact even_card_symmDiff_singleton_flip A u v huv ih

/- Section 2: Forests, reachability, components, and parity correction -/

private def tAdj {W : Type} {m : ℕ} (ends : Fin m → Sym2 W) (F : Finset (Fin m)) (u v : W) : Prop :=
  u ≠ v ∧ ∃ e ∈ F, ends e = s(u, v)

private def tReach {W : Type} {m : ℕ} (ends : Fin m → Sym2 W) (F : Finset (Fin m)) : W → W → Prop :=
  Relation.ReflTransGen (tAdj ends F)

private lemma tAdj_symm {W : Type} {m : ℕ} {ends : Fin m → Sym2 W} {F : Finset (Fin m)}
    {u v : W} (h : tAdj ends F u v) : tAdj ends F v u :=
  ⟨h.1.symm, h.2.imp fun _ he => ⟨he.1, he.2.trans Sym2.eq_swap⟩⟩

private lemma tReach_symm {W : Type} {m : ℕ} {ends : Fin m → Sym2 W} {F : Finset (Fin m)}
    {u v : W} (h : tReach ends F u v) : tReach ends F v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (tAdj_symm hab) ih

private lemma tReach_mono {W : Type} {m : ℕ} {ends : Fin m → Sym2 W} {F G : Finset (Fin m)}
    (hFG : F ⊆ G) {u v : W} (h : tReach ends F u v) : tReach ends G u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨hne, e, heF, he⟩ := hab
    exact ih.tail ⟨hne, e, hFG heF, he⟩

private lemma tReach_of_sub_reach {W : Type} {m : ℕ} {ends : Fin m → Sym2 W} {F G : Finset (Fin m)}
    (h : ∀ e ∈ F, ∀ u v, ends e = s(u, v) → tReach ends G u v)
    {x y : W} (hxy : tReach ends F x y) : tReach ends G x y := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨_, e, heF, he⟩ := hab
    exact ih.trans (h e heF _ _ he)

private lemma reach_split_edge {W : Type} [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (F : Finset (Fin m)) (e : Fin m) {c d x y : W}
    (he : ends e = s(c, d)) (hxy : tReach ends F x y) (hno : ¬ tReach ends (F.erase e) x y) :
    (tReach ends (F.erase e) x c ∧ tReach ends (F.erase e) d y) ∨
    (tReach ends (F.erase e) x d ∧ tReach ends (F.erase e) c y) := by
  induction hxy with
  | refl => exact absurd Relation.ReflTransGen.refl hno
  | @tail z y hxz hzy ih =>
    obtain ⟨hne, f, hfF, hf⟩ := hzy
    by_cases hfe : f = e
    · subst hfe
      have hpair : (z = c ∧ y = d) ∨ (z = d ∧ y = c) := Sym2.eq_iff.mp (hf.symm.trans he)
      by_cases hxz' : tReach ends (F.erase f) x z
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hxz', Relation.ReflTransGen.refl⟩
        · exact Or.inr ⟨hxz', Relation.ReflTransGen.refl⟩
      · rcases ih hxz' with ⟨hxc, hdz⟩ | ⟨hxd, hcz⟩
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hxc, Relation.ReflTransGen.refl⟩
          · exact absurd hxc hno
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hxd hno
          · exact Or.inr ⟨hxd, Relation.ReflTransGen.refl⟩
    · have hadj' : tAdj ends (F.erase e) z y := ⟨hne, f, Finset.mem_erase.mpr ⟨hfe, hfF⟩, hf⟩
      have hxz' : ¬ tReach ends (F.erase e) x z := fun h => hno (h.tail hadj')
      rcases ih hxz' with ⟨hxc, hdz⟩ | ⟨hxd, hcz⟩
      · exact Or.inl ⟨hxc, hdz.tail hadj'⟩
      · exact Or.inr ⟨hxd, hcz.tail hadj'⟩

private def IsForest {W : Type} [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (T : Finset (Fin m)) : Prop :=
  ∀ e ∈ T, ∀ u v, ends e = s(u, v) → ¬ tReach ends (T.erase e) u v

private lemma isForest_subset {W : Type} [DecidableEq W] {m : ℕ}
    {ends : Fin m → Sym2 W} {S T : Finset (Fin m)} (hST : S ⊆ T) (hT : IsForest ends T) :
    IsForest ends S := fun e he u v huv hreach =>
  hT e (hST he) u v huv (tReach_mono (Finset.erase_subset_erase e hST) hreach)

private lemma isForest_insert {W : Type} [DecidableEq W] {m : ℕ}
    {ends : Fin m → Sym2 W} {T : Finset (Fin m)} {e : Fin m} {u v : W}
    (hT : IsForest ends T) (heT : e ∉ T) (he : ends e = s(u, v)) (hno : ¬ tReach ends T u v) :
    IsForest ends (insert e T) := by
  intro f hf a b hab hreach
  by_cases hfe : f = e
  · subst hfe
    rw [Finset.erase_insert heT] at hreach
    rcases Sym2.eq_iff.mp (hab.symm.trans he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hno hreach
    · exact hno (tReach_symm hreach)
  · have hfT : f ∈ T := (Finset.mem_insert.mp hf).resolve_left hfe
    have her : (insert e T).erase f = insert e (T.erase f) := Finset.erase_insert_of_ne (Ne.symm hfe)
    rw [her] at hreach
    have hno_er' : ¬ tReach ends ((insert e (T.erase f)).erase e) a b := by
      rw [Finset.erase_insert (fun h => heT (Finset.mem_of_mem_erase h))]
      exact hT f hfT a b hab
    have hsplit := reach_split_edge ends (insert e (T.erase f)) e he hreach hno_er'
    rw [Finset.erase_insert (fun h => heT (Finset.mem_of_mem_erase h))] at hsplit
    have hfab : tReach ends T a b := by
      by_cases hab_eq : a = b
      · subst hab_eq; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨hab_eq, f, hfT, hab⟩
    have hsub : T.erase f ⊆ T := Finset.erase_subset f T
    rcases hsplit with ⟨hau, hvb⟩ | ⟨hav, hub⟩
    · exact hno ((tReach_symm (tReach_mono hsub hau)).trans (hfab.trans (tReach_symm (tReach_mono hsub hvb))))
    · exact hno ((tReach_mono hsub hub).trans ((tReach_symm hfab).trans (tReach_mono hsub hav)))

private noncomputable def compOf {W : Type} [Fintype W] [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (F : Finset (Fin m)) (v : W) : Finset W :=
  Finset.univ.filter (fun w => tReach ends F v w)

private noncomputable def comps {W : Type} [Fintype W] [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (F : Finset (Fin m)) : Finset (Finset W) :=
  Finset.univ.image (compOf ends F)

private lemma mem_compOf {W : Type} [Fintype W] [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (F : Finset (Fin m)) {u v : W} :
    v ∈ compOf ends F u ↔ tReach ends F u v := by
  simp [compOf]

private lemma compOf_eq_iff {W : Type} [Fintype W] [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (F : Finset (Fin m)) (u v : W) :
    compOf ends F u = compOf ends F v ↔ tReach ends F u v := by
  constructor
  · intro h
    have hv : v ∈ compOf ends F v := (mem_compOf ends F).mpr .refl
    rw [← h] at hv
    exact (mem_compOf ends F).mp hv
  · intro h
    ext w
    simp only [mem_compOf]
    exact ⟨fun huw => (tReach_symm h).trans huw, fun hvw => h.trans hvw⟩

private lemma comps_empty_card {W : Type} [Fintype W] [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) : (comps ends ∅).card = Fintype.card W := by
  unfold comps
  rw [Finset.card_image_of_injective]
  · simp
  · intro u v h
    have hr := (compOf_eq_iff ends ∅ u v).mp h
    cases hr with
    | refl => rfl
    | tail _ hab =>
      obtain ⟨_, e, he, _⟩ := hab
      exact absurd he (Finset.notMem_empty e)

private lemma comps_insert_card {W : Type} [Fintype W] [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (F : Finset (Fin m)) (e : Fin m) {u v : W}
    (heT : e ∉ F) (he : ends e = s(u, v)) (huv : u ≠ v) (hno : ¬ tReach ends F u v) :
    (comps ends (insert e F)).card + 1 = (comps ends F).card := by
  have hreach_ins : ∀ x y : W, tReach ends (insert e F) x y ↔
      tReach ends F x y ∨
      (tReach ends F x u ∧ tReach ends F v y) ∨
      (tReach ends F x v ∧ tReach ends F u y) := by
    intro x y
    constructor
    · intro h
      by_cases hF : tReach ends F x y
      · exact Or.inl hF
      · have hF' : ¬ tReach ends ((insert e F).erase e) x y := by rwa [Finset.erase_insert heT]
        have hs := reach_split_edge ends (insert e F) e he h hF'
        rw [Finset.erase_insert heT] at hs
        exact Or.inr hs
    · intro h
      have hsub : F ⊆ insert e F := Finset.subset_insert e F
      have he_r : tReach ends (insert e F) u v :=
        Relation.ReflTransGen.single ⟨huv, e, Finset.mem_insert_self e F, he⟩
      rcases h with hF | ⟨hxu, hvy⟩ | ⟨hxv, huy⟩
      · exact tReach_mono hsub hF
      · exact (tReach_mono hsub hxu).trans (he_r.trans (tReach_mono hsub hvy))
      · exact (tReach_mono hsub hxv).trans ((tReach_symm he_r).trans (tReach_mono hsub huy))
  set Cu := compOf ends F u
  set Cv := compOf ends F v
  have hCu_ne_Cv : Cu ≠ Cv := fun h => hno ((compOf_eq_iff ends F u v).mp h)
  have hCu_mem : Cu ∈ comps ends F := Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have hCv_mem : Cv ∈ comps ends F := Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have hCuv_eq : compOf ends (insert e F) u = Cu ∪ Cv := by
    ext w
    simp only [mem_compOf, Finset.mem_union, hreach_ins, Cu, Cv]
    constructor
    · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hno
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨.refl, h⟩)
  have hcomps_eq : comps ends (insert e F) = insert (Cu ∪ Cv) ((comps ends F).erase Cu |>.erase Cv) := by
    ext C
    simp only [comps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hxu : tReach ends F u x
      · left
        have hx : tReach ends (insert e F) u x := tReach_mono (Finset.subset_insert e F) hxu
        rw [← (compOf_eq_iff ends (insert e F) u x).mpr hx, hCuv_eq]
      · by_cases hxv : tReach ends F v x
        · left
          have h1 : tReach ends (insert e F) u v :=
            Relation.ReflTransGen.single ⟨huv, e, Finset.mem_insert_self e F, he⟩
          have h2 : tReach ends (insert e F) u x := h1.trans (tReach_mono (Finset.subset_insert e F) hxv)
          rw [← (compOf_eq_iff ends (insert e F) u x).mpr h2, hCuv_eq]
        · right
          have hsame : compOf ends (insert e F) x = compOf ends F x := by
            ext w; simp only [mem_compOf, hreach_ins]
            constructor
            · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
              · exact h
              · exact absurd (tReach_symm h1) hxu
              · exact absurd (tReach_symm h1) hxv
            · exact Or.inl
          rw [hsame]
          exact ⟨fun h => hxv ((compOf_eq_iff ends F v x).mp h.symm),
            fun h => hxu ((compOf_eq_iff ends F u x).mp h.symm), x, rfl⟩
    · rintro (rfl | ⟨hCv, hCu, x, rfl⟩)
      · exact ⟨u, hCuv_eq⟩
      · have hxu : ¬ tReach ends F u x := fun h => hCu ((compOf_eq_iff ends F u x).mpr h).symm
        have hxv : ¬ tReach ends F v x := fun h => hCv ((compOf_eq_iff ends F v x).mpr h).symm
        refine ⟨x, ?_⟩
        ext w; simp only [mem_compOf, hreach_ins]
        constructor
        · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact h
          · exact absurd (tReach_symm h1) hxu
          · exact absurd (tReach_symm h1) hxv
        · exact Or.inl
  have hnotmem : Cu ∪ Cv ∉ ((comps ends F).erase Cu).erase Cv := by
    intro hmem
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).2
    have hu_in : u ∈ compOf ends F x := hx ▸ Finset.mem_union_left Cv ((mem_compOf ends F).mpr .refl)
    have hv_in : v ∈ compOf ends F x := hx ▸ Finset.mem_union_right Cu ((mem_compOf ends F).mpr .refl)
    exact hno ((tReach_symm ((mem_compOf ends F).mp hu_in)).trans ((mem_compOf ends F).mp hv_in))
  rw [hcomps_eq, Finset.card_insert_of_notMem hnotmem]
  have hCv_in : Cv ∈ (comps ends F).erase Cu := Finset.mem_erase.mpr ⟨hCu_ne_Cv.symm, hCv_mem⟩
  have c1 := Finset.card_erase_add_one hCv_in
  have c2 := Finset.card_erase_add_one hCu_mem
  omega

private lemma forest_card_add_comps {W : Type} [Fintype W] [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (hdiag : ∀ e, ¬ (ends e).IsDiag) :
    ∀ T : Finset (Fin m), IsForest ends T → T.card + (comps ends T).card = Fintype.card W := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, zero_add, comps_empty_card]
  | @insert e T heT ih =>
    intro hF
    obtain ⟨u, v, he⟩ : ∃ u v, ends e = s(u, v) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
    have huv : u ≠ v := fun h => hdiag e (he ▸ Sym2.mk_isDiag_iff.mpr h)
    have hno : ¬ tReach ends T u v := by
      have := hF e (Finset.mem_insert_self e T) u v he
      rwa [Finset.erase_insert heT] at this
    have hih := ih (isForest_subset (Finset.subset_insert e T) hF)
    have hstep := comps_insert_card ends T e heT he huv hno
    rw [Finset.card_insert_of_notMem heT]
    omega

private lemma comps_card_pos {W : Type} [Fintype W] [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (F : Finset (Fin m)) (hW : Nonempty W) : 0 < (comps ends F).card := by
  obtain ⟨w⟩ := hW
  exact Finset.card_pos.mpr ⟨compOf ends F w, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩

private lemma comps_eq_one_iff_connected {W : Type} [Fintype W] [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (F : Finset (Fin m)) (hW : Nonempty W) :
    (comps ends F).card = 1 ↔ ∀ u v : W, tReach ends F u v := by
  constructor
  · intro h1 u v
    have hu : compOf ends F u ∈ comps ends F := Finset.mem_image_of_mem _ (Finset.mem_univ u)
    have hv : compOf ends F v ∈ comps ends F := Finset.mem_image_of_mem _ (Finset.mem_univ v)
    exact (compOf_eq_iff ends F u v).mp (Finset.card_le_one.mp (le_of_eq h1) _ hu _ hv)
  · intro hall
    obtain ⟨w0⟩ := hW
    have heq : comps ends F = {compOf ends F w0} := by
      ext C
      simp only [comps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨x, hx⟩ => hx ▸ (compOf_eq_iff ends F x w0).mpr (hall x w0),
        fun h => ⟨w0, h.symm⟩⟩
    rw [heq, Finset.card_singleton]

private lemma flip_single_vertex_even {W : Type} [DecidableEq W]
    (C : Finset W) (P Q : W → Prop) [DecidablePred P] [DecidablePred Q] (x : W) (hxC : x ∈ C)
    (hflip : Q x ↔ ¬ P x) (hrest : ∀ w ∈ C, w ≠ x → (Q w ↔ P w))
    (hodd : ¬ Even (C.filter P).card) : Even (C.filter Q).card := by
  have hdiff : C.filter Q = (C.filter P) ∆ {x} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
    by_cases hwx : w = x
    · subst hwx
      simp only [hxC, true_and, hflip, not_true_eq_false, and_false, false_or, true_and]
    · constructor
      · rintro ⟨hwC, hwQ⟩; exact Or.inl ⟨⟨hwC, (hrest w hwC hwx).mp hwQ⟩, hwx⟩
      · rintro (⟨⟨hwC, hwP⟩, _⟩ | ⟨hwx', _⟩)
        · exact ⟨hwC, (hrest w hwC hwx).mpr hwP⟩
        · exact absurd hwx' hwx
  rw [hdiff]
  by_cases hxP : x ∈ C.filter P
  · have heq : (C.filter P) ∆ {x} = (C.filter P).erase x := by
      ext w; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hwx : w = x
      · subst hwx; simp [hxP]
      · simp [hwx]
    rw [heq, Finset.card_erase_of_mem hxP]
    have hpos : 1 ≤ (C.filter P).card := Finset.card_pos.mpr ⟨x, hxP⟩
    rw [Nat.even_iff] at hodd ⊢; omega
  · have heq : (C.filter P) ∆ {x} = insert x (C.filter P) := by
      ext w; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hwx : w = x
      · subst hwx; simp [hxP]
      · simp [hwx]
    rw [heq, Finset.card_insert_of_notMem hxP]
    rw [Nat.even_iff] at hodd ⊢; omega

private lemma exists_even_correction {W : Type} [Fintype W] [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (hdiag : ∀ e, ¬ (ends e).IsDiag) :
    ∀ (k : ℕ) (T S : Finset (Fin m)), T.card = k → IsForest ends T →
      (∀ C ∈ comps ends T,
        Even (C.filter (fun v => ¬ Even (S.filter (fun e => v ∈ ends e)).card)).card) →
      ∃ B ⊆ T, ∀ v : W, Even (((S ∆ B).filter (fun e => v ∈ ends e)).card) := by
  intro k
  induction k with
  | zero =>
    intro T S hk _ hC
    have hTe : T = ∅ := Finset.card_eq_zero.mp hk
    subst hTe
    refine ⟨∅, Finset.empty_subset _, fun v => ?_⟩
    have hcomp : compOf ends ∅ v = {v} := by
      ext w; simp only [mem_compOf, Finset.mem_singleton]
      constructor
      · intro hr
        cases hr with
        | refl => rfl
        | tail _ hab => obtain ⟨_, e, he, _⟩ := hab; exact absurd he (Finset.notMem_empty e)
      · rintro rfl; exact .refl
    have hvC := hC {v} (hcomp ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v))
    have hsymm : S ∆ ∅ = S := by ext e; simp [Finset.mem_symmDiff]
    rw [hsymm]
    by_contra hodd
    have hfilt : ({v} : Finset W).filter (fun w => ¬ Even (S.filter (fun e => w ∈ ends e)).card) = {v} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hodd⟩⟩
    rw [hfilt, Finset.card_singleton] at hvC
    obtain ⟨t, ht⟩ := hvC; omega
  | succ k ih =>
    intro T S hk hFT hC
    obtain ⟨e, heT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    obtain ⟨u, v, he⟩ : ∃ u v, ends e = s(u, v) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
    have huv : u ≠ v := fun h => hdiag e (he ▸ Sym2.mk_isDiag_iff.mpr h)
    set T' := T.erase e
    have hT'card : T'.card = k := by rw [Finset.card_erase_of_mem heT, hk]; omega
    have hFT' : IsForest ends T' := isForest_subset (Finset.erase_subset e T) hFT
    have hno : ¬ tReach ends T' u v := hFT e heT u v he
    have heT' : e ∉ T' := Finset.notMem_erase e T
    set Cu := compOf ends T' u
    set Cv := compOf ends T' v
    have hdisj_uv : Disjoint Cu Cv := Finset.disjoint_left.mpr fun w hwu hwv =>
      hno (((mem_compOf ends T').mp hwu).trans (tReach_symm ((mem_compOf ends T').mp hwv)))
    have hCuv_mem : Cu ∪ Cv ∈ comps ends T := by
      have hreach_ins : ∀ w : W, tReach ends T u w ↔ tReach ends T' u w ∨ tReach ends T' v w := by
        intro w; constructor
        · intro h
          by_cases h1 : tReach ends T' u w
          · exact Or.inl h1
          · rcases reach_split_edge ends T e he h h1 with ⟨_, hvw⟩ | ⟨huv', _⟩
            · exact Or.inr hvw
            · exact absurd huv' hno
        · rintro (h | h)
          · exact tReach_mono (Finset.erase_subset e T) h
          · exact (Relation.ReflTransGen.single ⟨huv, e, heT, he⟩).trans
              (tReach_mono (Finset.erase_subset e T) h)
      have heq : compOf ends T u = Cu ∪ Cv := by
        ext w; simp only [mem_compOf, Finset.mem_union, Cu, Cv, hreach_ins]
      exact heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u)
    have hother : ∀ C ∈ comps ends T', C ≠ Cu → C ≠ Cv → C ∈ comps ends T := by
      intro C hCT' hCu hCv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hCT'
      have hxu : ¬ tReach ends T' u x := fun h => hCu ((compOf_eq_iff ends T' u x).mpr h).symm
      have hxv : ¬ tReach ends T' v x := fun h => hCv ((compOf_eq_iff ends T' v x).mpr h).symm
      have heq : compOf ends T x = compOf ends T' x := by
        ext w; simp only [mem_compOf]
        constructor
        · intro h; by_contra hno'
          rcases reach_split_edge ends T e he h hno' with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxu (tReach_symm h1)
          · exact hxv (tReach_symm h1)
        · exact tReach_mono (Finset.erase_subset e T)
      exact heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)
    set oddP : Finset (Fin m) → W → Prop := fun X w => ¬ Even (X.filter (fun f => w ∈ ends f)).card
    have hCuv_even : Even ((Cu ∪ Cv).filter (oddP S)).card := hC (Cu ∪ Cv) hCuv_mem
    have hsplit_card : ((Cu ∪ Cv).filter (oddP S)).card =
        (Cu.filter (oddP S)).card + (Cv.filter (oddP S)).card := by
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_uv)]
    by_cases hCu_ev : Even (Cu.filter (oddP S)).card
    · have hCv_ev : Even (Cv.filter (oddP S)).card := by
        rw [Nat.even_iff] at hCuv_even hCu_ev ⊢; omega
      obtain ⟨B, hBT', hB⟩ := ih T' S hT'card hFT' (fun C hCT' => by
        by_cases h1 : C = Cu
        · exact h1 ▸ hCu_ev
        · by_cases h2 : C = Cv
          · exact h2 ▸ hCv_ev
          · exact hC C (hother C hCT' h1 h2))
      exact ⟨B, hBT'.trans (Finset.erase_subset e T), hB⟩
    · have hCv_odd : ¬ Even (Cv.filter (oddP S)).card := by
        rw [Nat.even_iff] at hCuv_even hCu_ev ⊢; omega
      set S' := S ∆ {e}
      have hdeg_flip : ∀ w : W, oddP S' w ↔ if w = u ∨ w = v then ¬ oddP S w else oddP S w := by
        intro w
        have hw_mem : w ∈ ends e ↔ w = u ∨ w = v := by rw [he, Sym2.mem_iff]
        have hS' : (S'.filter (fun f => w ∈ ends f)).card =
            if w ∈ ends e then
              if e ∈ S then (S.filter (fun f => w ∈ ends f)).card - 1
              else (S.filter (fun f => w ∈ ends f)).card + 1
            else (S.filter (fun f => w ∈ ends f)).card := by
          by_cases hwe : w ∈ ends e
          · rw [if_pos hwe]
            by_cases heS : e ∈ S
            · rw [if_pos heS]
              have hfilt : S'.filter (fun f => w ∈ ends f) = (S.filter (fun f => w ∈ ends f)).erase e := by
                ext f; simp only [S', Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
                by_cases hfe : f = e
                · subst hfe; simp [heS]
                · simp [hfe]
              rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨heS, hwe⟩)]
            · rw [if_neg heS]
              have hfilt : S'.filter (fun f => w ∈ ends f) = insert e (S.filter (fun f => w ∈ ends f)) := by
                ext f; simp only [S', Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
                by_cases hfe : f = e
                · subst hfe; simp [heS, hwe]
                · simp [hfe]
              rw [hfilt, Finset.card_insert_of_notMem (fun h => heS (Finset.mem_filter.mp h).1)]
          · rw [if_neg hwe]
            congr 1; ext f
            simp only [S', Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
            by_cases hfe : f = e
            · subst hfe; simp [hwe]
            · simp [hfe]
        dsimp only [oddP]; rw [hS']
        by_cases hwu : w = u ∨ w = v
        · have hwe : w ∈ ends e := hw_mem.mpr hwu
          rw [if_pos hwu, if_pos hwe]
          split_ifs with heS
          · have hpos : 1 ≤ (S.filter (fun f => w ∈ ends f)).card :=
              Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hwe⟩⟩
            rw [Nat.even_iff, Nat.even_iff]; omega
          · rw [Nat.even_iff, Nat.even_iff]; omega
        · have hwe : w ∉ ends e := fun h => hwu (hw_mem.mp h)
          rw [if_neg hwu, if_neg hwe]
      have huCu : u ∈ Cu := (mem_compOf ends T').mpr .refl
      have hvCv : v ∈ Cv := (mem_compOf ends T').mpr .refl
      have hvCu : v ∉ Cu := fun h => hno ((mem_compOf ends T').mp h)
      have huCv : u ∉ Cv := fun h => hno (tReach_symm ((mem_compOf ends T').mp h))
      have hCu_ev' : Even (Cu.filter (oddP S')).card :=
        flip_single_vertex_even Cu (oddP S) (oddP S') u huCu
          (by rw [hdeg_flip u, if_pos (Or.inl rfl)])
          (fun w hwC hwu => by rw [hdeg_flip w, if_neg (fun h => h.elim hwu (fun hv => hvCu (hv ▸ hwC)))])
          hCu_ev
      have hCv_ev' : Even (Cv.filter (oddP S')).card :=
        flip_single_vertex_even Cv (oddP S) (oddP S') v hvCv
          (by rw [hdeg_flip v, if_pos (Or.inr rfl)])
          (fun w hwC hwv => by rw [hdeg_flip w, if_neg (fun h => h.elim (fun hu => huCv (hu ▸ hwC)) hwv)])
          hCv_odd
      obtain ⟨B', hB'T', hB'⟩ := ih T' S' hT'card hFT' (fun C hCT' => by
        by_cases h1 : C = Cu
        · exact h1 ▸ hCu_ev'
        · by_cases h2 : C = Cv
          · exact h2 ▸ hCv_ev'
          · have hu_not : u ∉ C := fun huC => by
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hCT'
              exact h1 ((compOf_eq_iff ends T' x u).mpr ((mem_compOf ends T').mp huC))
            have hv_not : v ∉ C := fun hvC => by
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hCT'
              exact h2 ((compOf_eq_iff ends T' x v).mpr ((mem_compOf ends T').mp hvC))
            have hsame : C.filter (oddP S') = C.filter (oddP S) := by
              refine Finset.filter_congr fun w hwC => ?_
              rw [hdeg_flip w, if_neg (fun h => h.elim (fun h' => hu_not (h' ▸ hwC)) (fun h' => hv_not (h' ▸ hwC)))]
            rw [hsame]; exact hC C (hother C hCT' h1 h2))
      have heB' : e ∉ B' := fun h => heT' (hB'T' h)
      have hsymm_eq : S' ∆ B' = S ∆ insert e B' := by
        ext f; simp only [S', Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        by_cases hfe : f = e
        · subst hfe; simp [heB']
        · simp [hfe]
      refine ⟨insert e B', Finset.insert_subset heT (hB'T'.trans (Finset.erase_subset e T)), fun w => ?_⟩
      rw [← hsymm_eq]; exact hB' w

/- Section 3: Exchange graph, chordless swaps, Edmonds two trees, and Jaeger 4-flow -/

private def canAdd {W : Type} [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (T : Finset (Fin m)) (e : Fin m) : Prop :=
  e ∉ T ∧ ∀ u v, ends e = s(u, v) → ¬ tReach ends T u v

private def exch {W : Type} [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (T : Finset (Fin m)) (a b : Fin m) : Prop :=
  a ∉ T ∧ b ∈ T ∧ ∃ u v, ends a = s(u, v) ∧ tReach ends T u v ∧ ¬ tReach ends (T.erase b) u v

private lemma min_path_sub_sdiff {W : Type} [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (T R : Finset (Fin m)) (hFT : IsForest ends T)
    {u v : W} (huv : tReach ends T u v)
    (havoid : ∀ f ∈ T, ¬ tReach ends (T.erase f) u v → f ∉ R) :
    tReach ends (T \ R) u v := by
  have hex : ∃ k, ∃ P ⊆ T, P.card = k ∧ tReach ends P u v := ⟨T.card, T, Finset.Subset.refl T, rfl, huv⟩
  obtain ⟨P, hPT, hPcard, hPuv⟩ := Nat.find_spec hex
  have hPR : P ⊆ T \ R := by
    intro f hfP
    refine Finset.mem_sdiff.mpr ⟨hPT hfP, havoid f (hPT hfP) ?_⟩
    intro hTer
    have hPmin : ¬ tReach ends (P.erase f) u v := by
      intro hPer
      have hlt : (P.erase f).card < Nat.find hex := by
        rw [Finset.card_erase_of_mem hfP, hPcard]
        have hpos : 0 < P.card := Finset.card_pos.mpr ⟨f, hfP⟩
        omega
      exact Nat.find_min hex hlt ⟨P.erase f, (Finset.erase_subset f P).trans hPT, rfl, hPer⟩
    obtain ⟨c, d, hf⟩ : ∃ c d, ends f = s(c, d) := ⟨_, _, (sym2_out_eq (ends f)).symm⟩
    have hsub : P.erase f ⊆ T.erase f := Finset.erase_subset_erase f hPT
    rcases reach_split_edge ends P f hf hPuv hPmin with ⟨huc, hdv⟩ | ⟨hud, hcv⟩
    · exact hFT f (hPT hfP) c d hf
        ((tReach_symm (tReach_mono hsub huc)).trans (hTer.trans (tReach_symm (tReach_mono hsub hdv))))
    · exact hFT f (hPT hfP) c d hf
        ((tReach_mono hsub hcv).trans ((tReach_symm hTer).trans (tReach_mono hsub hud)))
  exact tReach_mono hPR hPuv

private lemma tReach_swap_iff {W : Type} [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (hdiag : ∀ e, ¬ (ends e).IsDiag)
    (T : Finset (Fin m)) (a b : Fin m) (hex : exch ends T a b) (p q : W) :
    tReach ends (insert a (T.erase b)) p q ↔ tReach ends T p q := by
  obtain ⟨_, _, u, v, ha, hTuv, hno_uv⟩ := hex
  have huv : u ≠ v := fun h => hdiag a (ha ▸ Sym2.mk_isDiag_iff.mpr h)
  constructor
  · refine tReach_of_sub_reach (fun e he x y hxy => ?_)
    rcases Finset.mem_insert.mp he with rfl | he'
    · rcases Sym2.eq_iff.mp (hxy.symm.trans ha) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hTuv
      · exact tReach_symm hTuv
    · exact Relation.ReflTransGen.single ⟨fun h => hdiag e (hxy ▸ Sym2.mk_isDiag_iff.mpr h),
        e, Finset.mem_of_mem_erase he', hxy⟩
  · refine tReach_of_sub_reach (fun e he x y hxy => ?_)
    by_cases heb : e = b
    · subst heb
      have hsub : T.erase e ⊆ insert a (T.erase e) := Finset.subset_insert a _
      have ha_r : tReach ends (insert a (T.erase e)) u v :=
        Relation.ReflTransGen.single ⟨huv, a, Finset.mem_insert_self a _, ha⟩
      rcases reach_split_edge ends T e hxy hTuv hno_uv with ⟨hux, hyv⟩ | ⟨huy, hxv⟩
      · exact (tReach_symm (tReach_mono hsub hux)).trans (ha_r.trans (tReach_symm (tReach_mono hsub hyv)))
      · exact (tReach_mono hsub hxv).trans ((tReach_symm ha_r).trans (tReach_mono hsub huy))
    · exact Relation.ReflTransGen.single ⟨fun h => hdiag e (hxy ▸ Sym2.mk_isDiag_iff.mpr h),
        e, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heb, he⟩), hxy⟩

private lemma tReach_swap_erase_iff {W : Type} [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (hdiag : ∀ e, ¬ (ends e).IsDiag)
    (T : Finset (Fin m)) (a b1 b2 : Fin m)
    (hex1 : exch ends T a b1) (hb2T : b2 ∈ T) (hno2 : ¬ exch ends T a b2)
    (p q : W) :
    tReach ends ((insert a (T.erase b1)).erase b2) p q ↔ tReach ends (T.erase b2) p q := by
  obtain ⟨haT, _, u, v, ha, hTuv, hno1⟩ := hex1
  have hab2 : a ≠ b2 := fun h => haT (h ▸ hb2T)
  have huv : u ≠ v := fun h => hdiag a (ha ▸ Sym2.mk_isDiag_iff.mpr h)
  have hTb2_uv : tReach ends (T.erase b2) u v := by
    by_contra hnot; exact hno2 ⟨haT, hb2T, u, v, ha, hTuv, hnot⟩
  have her : (insert a (T.erase b1)).erase b2 = insert a ((T.erase b2).erase b1) := by
    rw [Finset.erase_insert_of_ne hab2, Finset.erase_right_comm]
  rw [her]
  constructor
  · refine tReach_of_sub_reach (fun e he x y hxy => ?_)
    rcases Finset.mem_insert.mp he with rfl | he'
    · rcases Sym2.eq_iff.mp (hxy.symm.trans ha) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hTb2_uv
      · exact tReach_symm hTb2_uv
    · exact Relation.ReflTransGen.single ⟨fun h => hdiag e (hxy ▸ Sym2.mk_isDiag_iff.mpr h),
        e, Finset.mem_of_mem_erase he', hxy⟩
  · refine tReach_of_sub_reach (fun e he x y hxy => ?_)
    by_cases heb1 : e = b1
    · subst heb1
      have hsub : (T.erase b2).erase e ⊆ insert a ((T.erase b2).erase e) := Finset.subset_insert a _
      have hno1' : ¬ tReach ends ((T.erase b2).erase e) u v := fun h =>
        hno1 (tReach_mono (Finset.erase_subset_erase e (Finset.erase_subset b2 T)) h)
      have ha_r : tReach ends (insert a ((T.erase b2).erase e)) u v :=
        Relation.ReflTransGen.single ⟨huv, a, Finset.mem_insert_self a _, ha⟩
      rcases reach_split_edge ends (T.erase b2) e hxy hTb2_uv hno1' with ⟨hux, hyv⟩ | ⟨huy, hxv⟩
      · exact (tReach_symm (tReach_mono hsub hux)).trans (ha_r.trans (tReach_symm (tReach_mono hsub hyv)))
      · exact (tReach_mono hsub hxv).trans ((tReach_symm ha_r).trans (tReach_mono hsub huy))
    · exact Relation.ReflTransGen.single ⟨fun h => hdiag e (hxy ▸ Sym2.mk_isDiag_iff.mpr h),
        e, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heb1, he⟩), hxy⟩

private lemma swap_seq_isForest {W : Type} [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (hdiag : ∀ e, ¬ (ends e).IsDiag) :
    ∀ (ps : List (Fin m × Fin m)) (T : Finset (Fin m)),
      IsForest ends T →
      (ps.map Prod.fst).Nodup →
      (ps.map Prod.snd).Nodup →
      (∀ i (hi : i < ps.length), exch ends T ps[i].1 ps[i].2) →
      (∀ i j (hi : i < ps.length) (hj : j < ps.length), i < j → ¬ exch ends T ps[i].1 ps[j].2) →
      let T' := (T \ (ps.map Prod.snd).toFinset) ∪ (ps.map Prod.fst).toFinset
      IsForest ends T' ∧ (∀ p q : W, tReach ends T' p q ↔ tReach ends T p q) := by
  intro ps
  induction ps with
  | nil =>
    intro T hFT _ _ _ _
    simp only [List.map_nil, List.toFinset_nil, Finset.sdiff_empty, Finset.union_empty]
    exact ⟨hFT, fun _ _ => trivial⟩
  | cons ab rest ih =>
    intro T hFT hnod1 hnod2 hex htri
    obtain ⟨a0, b0⟩ := ab
    have hex0 : exch ends T a0 b0 := hex 0 (by simp)
    have ⟨ha0T, hb0T, u0, v0, ha0_eq, _, hno0⟩ := hex0
    set T1 := insert a0 (T.erase b0)
    have hFT1 : IsForest ends T1 :=
      isForest_insert (isForest_subset (Finset.erase_subset b0 T) hFT)
        (fun h => ha0T (Finset.mem_of_mem_erase h)) ha0_eq hno0
    have hT1_reach : ∀ p q, tReach ends T1 p q ↔ tReach ends T p q :=
      tReach_swap_iff ends hdiag T a0 b0 hex0
    have ha0_not_rest : a0 ∉ rest.map Prod.fst := (List.nodup_cons.mp hnod1).1
    have hb0_not_rest : b0 ∉ rest.map Prod.snd := (List.nodup_cons.mp hnod2).1
    have hex_rest_T1 : ∀ i (hi : i < rest.length), exch ends T1 rest[i].1 rest[i].2 := by
      intro i hi
      have h1 : exch ends T rest[i].1 rest[i].2 := hex (i + 1) (Nat.succ_lt_succ hi)
      have hno0i : ¬ exch ends T a0 rest[i].2 := htri 0 (i + 1) (by simp) (Nat.succ_lt_succ hi) (Nat.zero_lt_succ i)
      have ha_ne : rest[i].1 ≠ a0 := fun h =>
        ha0_not_rest (h ▸ List.mem_map.mpr ⟨rest[i], List.getElem_mem hi, rfl⟩)
      have hb_ne : b0 ≠ rest[i].2 := fun h =>
        hb0_not_rest (h ▸ List.mem_map.mpr ⟨rest[i], List.getElem_mem hi, rfl⟩)
      obtain ⟨haT, hbT, u, v, hu, hr, hno⟩ := h1
      refine ⟨fun h => ?_, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hb_ne.symm, hbT⟩), u, v, hu,
        (hT1_reach u v).mpr hr, ?_⟩
      · rcases Finset.mem_insert.mp h with h' | h'
        · exact ha_ne h'
        · exact haT (Finset.mem_of_mem_erase h')
      · intro h'
        exact hno ((tReach_swap_erase_iff ends hdiag T a0 b0 rest[i].2 hex0 hbT hno0i u v).mp h')
    have htri_rest_T1 : ∀ i j (hi : i < rest.length) (hj : j < rest.length), i < j →
        ¬ exch ends T1 rest[i].1 rest[j].2 := by
      intro i j hi hj hij hexij
      have hno_ij : ¬ exch ends T rest[i].1 rest[j].2 :=
        htri (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
      have hno0j : ¬ exch ends T a0 rest[j].2 :=
        htri 0 (j + 1) (by simp) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ j)
      have ha_T : rest[i].1 ∉ T := (hex (i + 1) (Nat.succ_lt_succ hi)).1
      have hb_T : rest[j].2 ∈ T := (hex (j + 1) (Nat.succ_lt_succ hj)).2.1
      obtain ⟨_, _, u, v, hu, hr, hno⟩ := hexij
      refine hno_ij ⟨ha_T, hb_T, u, v, hu, (hT1_reach u v).mp hr, fun h' => hno ?_⟩
      exact (tReach_swap_erase_iff ends hdiag T a0 b0 rest[j].2 hex0 hb_T hno0j u v).mpr h'
    obtain ⟨hFT2, hT2_reach⟩ := ih T1 hFT1 (List.nodup_cons.mp hnod1).2 (List.nodup_cons.mp hnod2).2
      hex_rest_T1 htri_rest_T1
    have ha0_not_snd : a0 ∉ rest.map Prod.snd := by
      intro hmem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
      exact ha0T (hex (idx + 1) (Nat.succ_lt_succ hidx)).2.1
    have hb0_not_fst : b0 ∉ rest.map Prod.fst := by
      intro hmem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
      exact (hex (idx + 1) (Nat.succ_lt_succ hidx)).1 (hex0.2.1)
    have hset_eq : (T1 \ (rest.map Prod.snd).toFinset) ∪ (rest.map Prod.fst).toFinset =
        (T \ (((a0, b0) :: rest).map Prod.snd).toFinset) ∪ (((a0, b0) :: rest).map Prod.fst).toFinset := by
      ext e
      simp only [T1, List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_erase, List.mem_toFinset]
      by_cases hea : e = a0
      · subst hea; simp [ha0_not_snd]
      · by_cases heb : e = b0
        · subst heb; simp [hea, hb0_not_fst]
        · simp [hea, heb]
    rw [← hset_eq]
    exact ⟨hFT2, fun p q => (hT2_reach p q).trans (hT1_reach p q)⟩

private def exchEdge {W : Type} [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (T1 T2 : Finset (Fin m)) (e f : Fin m) : Prop :=
  (f ∈ T1 ∧ exch ends T1 e f) ∨ (f ∈ T2 ∧ exch ends T2 e f)

private def AugPathProp {W : Type} [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (T1 T2 : Finset (Fin m)) (L : List (Fin m)) : Prop :=
  ∃ hL : L ≠ [],
    L.head hL ∉ T1 ∧ L.head hL ∉ T2 ∧
    (canAdd ends T1 (L.getLast hL) ∨ canAdd ends T2 (L.getLast hL)) ∧
    ∀ i (hi : i + 1 < L.length), exchEdge ends T1 T2 L[i] L[i + 1]

private lemma min_path_props {W : Type} [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (T1 T2 : Finset (Fin m))
    (L : List (Fin m)) (hL : AugPathProp ends T1 T2 L)
    (hmin : ∀ L', AugPathProp ends T1 T2 L' → L.length ≤ L'.length) :
    L.Nodup ∧
    ∀ i j (hi : i < L.length) (hj : j < L.length), i + 1 < j → ¬ exchEdge ends T1 T2 L[i] L[j] := by
  obtain ⟨hne, hhead1, hhead2, hlast, hchain⟩ := hL
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hhead_eq : L.head hne = L[0] := List.head_eq_getElem_zero hne
  have hlast_eq : L.getLast hne = L[L.length - 1] := List.getLast_eq_getElem hne
  constructor
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    apply Fin.ext
    dsimp only
    by_contra hne_ij
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hne_ij) (by omega)
    let L' := L.take i ++ L.drop j
    have hlen' : L'.length = i + (L.length - j) := by
      simp [L', List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (by omega : i ≤ L.length)]
    have hne' : L' ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hget : ∀ k (hk : k < L'.length),
        L'[k] = if h : k < i then L[k]'(by omega) else L[j + (k - i)]'(by omega) := by
      intro k hk; dsimp only [L']
      by_cases hki : k < i
      · rw [dif_pos hki, List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [dif_neg hki, List.getElem_append_right (by simp; omega), List.getElem_drop]
        congr 1; simp only [List.length_take, Nat.min_eq_left (by omega : i ≤ L.length)]
    have haug' : AugPathProp ends T1 T2 L' := by
      refine ⟨hne', ?_, ?_, ?_, ?_⟩
      · rw [List.head_eq_getElem_zero hne', hget 0 (by omega)]
        by_cases hi0 : 0 < i
        · rw [dif_pos hi0, ← hhead_eq]; exact hhead1
        · rw [dif_neg hi0]
          have heq0 : L[j + (0 - i)]'(by omega) = L[0]'(by omega) := by
            have : i = 0 := by omega
            simpa [this] using heq.symm
          rw [heq0, ← hhead_eq]; exact hhead1
      · rw [List.head_eq_getElem_zero hne', hget 0 (by omega)]
        by_cases hi0 : 0 < i
        · rw [dif_pos hi0, ← hhead_eq]; exact hhead2
        · rw [dif_neg hi0]
          have heq0 : L[j + (0 - i)]'(by omega) = L[0]'(by omega) := by
            have : i = 0 := by omega
            simpa [this] using heq.symm
          rw [heq0, ← hhead_eq]; exact hhead2
      · rw [List.getLast_eq_getElem hne', hget (L'.length - 1) (by omega), dif_neg (by omega)]
        have hEqL : L[j + (L'.length - 1 - i)]'(by omega) = L.getLast hne := by
          rw [hlast_eq]; congr 1; omega
        rw [hEqL]; exact hlast
      · intro k hk
        rw [hget k (by omega), hget (k + 1) hk]
        by_cases hk1 : k + 1 < i
        · rw [dif_pos (by omega), dif_pos hk1]; exact hchain k (by omega)
        · by_cases hki : k + 1 = i
          · rw [dif_pos (by omega), dif_neg (by omega)]
            have hEq1 : L[j + (k + 1 - i)]'(by omega) = L[k + 1]'(by omega) := by
              have h1 : j + (k + 1 - i) = j := by omega
              calc L[j + (k + 1 - i)]'(by omega) = L[j]'(by omega) := by congr 1
                _ = L[i]'(by omega) := heq.symm
                _ = L[k + 1]'(by omega) := by congr 1; omega
            rw [hEq1]; exact hchain k (by omega)
          · rw [dif_neg (by omega), dif_neg (by omega)]
            have hEq1 : j + (k + 1 - i) = j + (k - i) + 1 := by omega
            have hstep := hchain (j + (k - i)) (by omega)
            simpa only [hEq1] using hstep
    have hle := hmin L' haug'
    omega
  · intro i j hi hj hij hstep
    let L' := L.take (i + 1) ++ L.drop j
    have hlen' : L'.length = i + 1 + (L.length - j) := by
      simp [L', List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (by omega : i + 1 ≤ L.length)]
    have hne' : L' ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hget : ∀ k (hk : k < L'.length),
        L'[k] = if h : k ≤ i then L[k]'(by omega) else L[j + (k - (i + 1))]'(by omega) := by
      intro k hk; dsimp only [L']
      by_cases hki : k ≤ i
      · rw [dif_pos hki, List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [dif_neg hki, List.getElem_append_right (by simp; omega), List.getElem_drop]
        congr 1; simp only [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ L.length)]
    have haug' : AugPathProp ends T1 T2 L' := by
      refine ⟨hne', ?_, ?_, ?_, ?_⟩
      · rw [List.head_eq_getElem_zero hne', hget 0 (by omega), dif_pos (Nat.zero_le i), ← hhead_eq]
        exact hhead1
      · rw [List.head_eq_getElem_zero hne', hget 0 (by omega), dif_pos (Nat.zero_le i), ← hhead_eq]
        exact hhead2
      · rw [List.getLast_eq_getElem hne', hget (L'.length - 1) (by omega), dif_neg (by omega)]
        have hEqL : L[j + (L'.length - 1 - (i + 1))]'(by omega) = L.getLast hne := by
          rw [hlast_eq]; congr 1; omega
        rw [hEqL]; exact hlast
      · intro k hk
        rw [hget k (by omega), hget (k + 1) hk]
        by_cases hk1 : k + 1 ≤ i
        · rw [dif_pos (by omega), dif_pos hk1]; exact hchain k (by omega)
        · by_cases hki : k = i
          · subst hki
            rw [dif_pos (le_refl k), dif_neg (by omega)]
            have hEqJ : L[j + (k + 1 - (k + 1))]'(by omega) = L[j]'(by omega) := by congr 1; omega
            rw [hEqJ]; exact hstep
          · rw [dif_neg (by omega), dif_neg (by omega)]
            have hEq1 : j + (k + 1 - (i + 1)) = j + (k - (i + 1)) + 1 := by omega
            have hst := hchain (j + (k - (i + 1))) (by omega)
            simpa only [hEq1] using hst
    have hle := hmin L' haug'
    omega

private lemma apply_side_swaps {W : Type} [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (hdiag : ∀ e, ¬ (ends e).IsDiag)
    (L : List (Fin m)) (hnodup : L.Nodup) (T : Finset (Fin m)) (hFT : IsForest ends T)
    (hstep : ∀ i : Fin (L.length - 1), L[i.val + 1]'(by omega) ∈ T →
      exch ends T (L[i.val]'(by omega)) (L[i.val + 1]'(by omega)))
    (hnochord : ∀ i j (hi : i < L.length) (hj : j < L.length), i + 1 < j →
      L[j] ∈ T → ¬ exch ends T L[i] L[j]) :
    let ps : List (Fin m × Fin m) :=
      ((List.finRange (L.length - 1)).filter (fun i => decide (L[i.val + 1]'(by omega) ∈ T))).map
        (fun i => (L[i.val]'(by omega), L[i.val + 1]'(by omega)))
    let S := (T \ (ps.map Prod.snd).toFinset) ∪ (ps.map Prod.fst).toFinset
    IsForest ends S ∧ (∀ p q, tReach ends S p q ↔ tReach ends T p q) ∧ S.card = T.card := by
  set flt := (List.finRange (L.length - 1)).filter (fun i => decide (L[i.val + 1]'(by omega) ∈ T))
  set ps : List (Fin m × Fin m) := flt.map (fun i => (L[i.val]'(by omega), L[i.val + 1]'(by omega)))
  set S := (T \ (ps.map Prod.snd).toFinset) ∪ (ps.map Prod.fst).toFinset
  have hsorted : flt.Pairwise (fun a b => a.val < b.val) := by
    have hfr : (List.finRange (L.length - 1)).Pairwise (fun a b => a.val < b.val) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij; simp only [List.getElem_finRange]; exact hij
    exact hfr.filter _
  have hlt_flt : ∀ i j (hi : i < flt.length) (hj : j < flt.length), i < j →
      (flt[i]).val < (flt[j]).val := fun i j hi hj hij =>
    List.pairwise_iff_getElem.mp hsorted i j hi hj hij
  have hnodup_L : ∀ i j (hi : i < L.length) (hj : j < L.length), L[i] = L[j] → i = j := fun i j hi hj h =>
    congrArg (fun x : Fin L.length => x.val)
      (List.nodup_iff_injective_getElem.mp hnodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)
  have hps_len : ps.length = flt.length := List.length_map _
  have hnod_fst : (ps.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hi' : i < flt.length := by simpa [hps_len] using hi
    have hj' : j < flt.length := by simpa [hps_len] using hj
    have heq' : L[(flt[i]).val]'(by omega) = L[(flt[j]).val]'(by omega) := by simpa [ps, flt] using heq
    have hval := hnodup_L _ _ (by omega) (by omega) heq'
    apply Fin.ext; by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have := hlt_flt i j hi' hj' hlt; omega
    · have := hlt_flt j i hj' hi' hgt; omega
  have hnod_snd : (ps.map Prod.snd).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hi' : i < flt.length := by simpa [hps_len] using hi
    have hj' : j < flt.length := by simpa [hps_len] using hj
    have heq' : L[(flt[i]).val + 1]'(by omega) = L[(flt[j]).val + 1]'(by omega) := by simpa [ps, flt] using heq
    have hval := hnodup_L _ _ (by omega) (by omega) heq'
    apply Fin.ext; by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have := hlt_flt i j hi' hj' hlt; omega
    · have := hlt_flt j i hj' hi' hgt; omega
  have hsw := swap_seq_isForest ends hdiag ps T hFT hnod_fst hnod_snd (by
    intro k hk
    have hmem : flt[k]'(by omega) ∈ flt := List.getElem_mem (by omega)
    simpa [ps, flt] using hstep _ (of_decide_eq_true (List.mem_filter.mp hmem).2)) (by
    intro i j hi hj hij
    have hlt := hlt_flt i j (by omega) (by omega) hij
    have hmemj : flt[j]'(by omega) ∈ flt := List.getElem_mem (by omega)
    have hjT : L[(flt[j]'(by omega)).val + 1]'(by omega) ∈ T :=
      of_decide_eq_true (List.mem_filter.mp hmemj).2
    simpa [ps, flt] using hnochord (flt[i]'(by omega)).val ((flt[j]'(by omega)).val + 1)
      (by omega) (by omega) (by omega) hjT)
  have hsub : (ps.map Prod.snd).toFinset ⊆ T := by
    intro e he
    simp only [ps, flt, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at he
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := he; exact hi
  have hdisj_u : Disjoint (T \ (ps.map Prod.snd).toFinset) (ps.map Prod.fst).toFinset := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    simp only [ps, flt, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at h2
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := h2
    exact (hstep i hi).1 (Finset.mem_sdiff.mp h1).1
  have hcard : S.card = T.card := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_sdiff_of_subset hsub,
      List.toFinset_card_of_nodup hnod_fst, List.toFinset_card_of_nodup hnod_snd]
    simp only [List.length_map]
    have hle : ps.length ≤ T.card := by
      calc ps.length = (ps.map Prod.snd).length := (List.length_map _).symm
        _ = (ps.map Prod.snd).toFinset.card := (List.toFinset_card_of_nodup hnod_snd).symm
        _ ≤ T.card := Finset.card_le_card hsub
    rw [hps_len] at hle
    omega
  exact ⟨hsw.1, hsw.2, hcard⟩

private lemma augment_of_min_path {W : Type} [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (hdiag : ∀ e, ¬ (ends e).IsDiag)
    (T1 T2 : Finset (Fin m)) (hF1 : IsForest ends T1) (hF2 : IsForest ends T2)
    (hdisj : Disjoint T1 T2)
    (L : List (Fin m)) (hL : AugPathProp ends T1 T2 L)
    (hmin : ∀ L', AugPathProp ends T1 T2 L' → L.length ≤ L'.length) :
    ∃ T1' T2' : Finset (Fin m),
      IsForest ends T1' ∧ IsForest ends T2' ∧ Disjoint T1' T2' ∧
      T1'.card + T2'.card = T1.card + T2.card + 1 := by
  obtain ⟨hnodup, hnochord⟩ := min_path_props ends T1 T2 L hL hmin
  obtain ⟨hne, hhead1, hhead2, hlast, hchain⟩ := hL
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hhead_eq : L.head hne = L[0] := List.head_eq_getElem_zero hne
  have hlast_eq : L.getLast hne = L[L.length - 1] := List.getLast_eq_getElem hne
  have hnodup_L : ∀ i j (hi : i < L.length) (hj : j < L.length), L[i] = L[j] → i = j := fun i j hi hj h =>
    congrArg (fun x : Fin L.length => x.val)
      (List.nodup_iff_injective_getElem.mp hnodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)
  let mkPs (T : Finset (Fin m)) : List (Fin m × Fin m) :=
    ((List.finRange (L.length - 1)).filter (fun i => decide (L[i.val + 1]'(by omega) ∈ T))).map
      (fun i => (L[i.val]'(by omega), L[i.val + 1]'(by omega)))
  set ps1 := mkPs T1
  set ps2 := mkPs T2
  set S1 := (T1 \ (ps1.map Prod.snd).toFinset) ∪ (ps1.map Prod.fst).toFinset
  set S2 := (T2 \ (ps2.map Prod.snd).toFinset) ∪ (ps2.map Prod.fst).toFinset
  have hps1 := apply_side_swaps ends hdiag L hnodup T1 hF1 (fun i h1 => by
    rcases hchain i.val (by omega) with ⟨_, hex1⟩ | ⟨h2, _⟩
    · exact hex1
    · exact absurd h2 (Finset.disjoint_left.mp hdisj h1))
    (fun i j hi hj hij hjT1 hexij => hnochord i j hi hj hij (Or.inl ⟨hjT1, hexij⟩))
  have hps2 := apply_side_swaps ends hdiag L hnodup T2 hF2 (fun i h2 => by
    rcases hchain i.val (by omega) with ⟨h1, _⟩ | ⟨_, hex2⟩
    · exact absurd h2 (Finset.disjoint_left.mp hdisj h1)
    · exact hex2)
    (fun i j hi hj hij hjT2 hexij => hnochord i j hi hj hij (Or.inr ⟨hjT2, hexij⟩))
  have hmem_fst : ∀ (T : Finset (Fin m)) e, e ∈ ((mkPs T).map Prod.fst).toFinset ↔
      ∃ i : Fin (L.length - 1), L[i.val + 1]'(by omega) ∈ T ∧ L[i.val]'(by omega) = e := by
    intro T e
    simp only [mkPs, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨(L[i.val]'(by omega), L[i.val + 1]'(by omega)), ⟨i, hi, rfl⟩, rfl⟩
  have hmem_snd : ∀ (T : Finset (Fin m)) e, e ∈ ((mkPs T).map Prod.snd).toFinset ↔
      ∃ i : Fin (L.length - 1), L[i.val + 1]'(by omega) ∈ T ∧ L[i.val + 1]'(by omega) = e := by
    intro T e
    simp only [mkPs, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨(L[i.val]'(by omega), L[i.val + 1]'(by omega)), ⟨i, hi, rfl⟩, rfl⟩
  have hS1_S2_disj : Disjoint S1 S2 := by
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    rcases Finset.mem_union.mp he1 with h1a | h1b <;> rcases Finset.mem_union.mp he2 with h2a | h2b
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp h1a).1 (Finset.mem_sdiff.mp h2a).1
    · obtain ⟨hT1e, hnot1⟩ := Finset.mem_sdiff.mp h1a
      obtain ⟨i, _, rfl⟩ := (hmem_fst T2 e).mp h2b
      have hi0 : 0 < i.val := by
        by_contra h0; have : i.val = 0 := by omega
        exact hhead1 (by simpa [hhead_eq, this] using hT1e)
      have hidx : L[i.val - 1 + 1]'(by omega) = L[i.val]'(by omega) := by congr 1; omega
      exact hnot1 ((hmem_snd T1 _).mpr ⟨⟨i.val - 1, by omega⟩, hidx.symm ▸ hT1e, hidx⟩)
    · obtain ⟨hT2e, hnot2⟩ := Finset.mem_sdiff.mp h2a
      obtain ⟨i, _, rfl⟩ := (hmem_fst T1 e).mp h1b
      have hi0 : 0 < i.val := by
        by_contra h0; have : i.val = 0 := by omega
        exact hhead2 (by simpa [hhead_eq, this] using hT2e)
      have hidx : L[i.val - 1 + 1]'(by omega) = L[i.val]'(by omega) := by congr 1; omega
      exact hnot2 ((hmem_snd T2 _).mpr ⟨⟨i.val - 1, by omega⟩, hidx.symm ▸ hT2e, hidx⟩)
    · obtain ⟨i, hiT1, rfl⟩ := (hmem_fst T1 e).mp h1b
      obtain ⟨j, hjT2, heq⟩ := (hmem_fst T2 _).mp h2b
      have hij : i.val = j.val := (hnodup_L j.val i.val (by omega) (by omega) heq).symm
      have hEq1 : L[j.val + 1]'(by omega) = L[i.val + 1]'(by omega) := by congr 1; omega
      exact Finset.disjoint_left.mp hdisj hiT1 (hEq1 ▸ hjT2)
  set eLast := L.getLast hne
  have hlast_not : ∀ (T : Finset (Fin m)), L.head hne ∉ T →
      eLast ∉ (T \ ((mkPs T).map Prod.snd).toFinset) ∪ ((mkPs T).map Prod.fst).toFinset := by
    intro T hhd hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · obtain ⟨hTe, hnot⟩ := Finset.mem_sdiff.mp h1
      by_cases hlen1 : L.length = 1
      · have : eLast = L.head hne := by rw [hlast_eq, hhead_eq]; congr 1; omega
        exact hhd (this ▸ hTe)
      · have hidx : L[L.length - 2 + 1]'(by omega) = eLast := by rw [hlast_eq]; congr 1; omega
        exact hnot ((hmem_snd T eLast).mpr ⟨⟨L.length - 2, by omega⟩, hidx.symm ▸ hTe, hidx⟩)
    · obtain ⟨i, _, hi_eq⟩ := (hmem_fst T eLast).mp h2
      have hidx := hnodup_L i.val (L.length - 1) (by omega) (by omega) (hi_eq.trans hlast_eq)
      omega
  have hlast_not_S1 : eLast ∉ S1 := hlast_not T1 hhead1
  have hlast_not_S2 : eLast ∉ S2 := hlast_not T2 hhead2
  obtain ⟨uL, vL, heLast⟩ : ∃ uL vL, ends eLast = s(uL, vL) := ⟨_, _, (sym2_out_eq (ends eLast)).symm⟩
  rcases hlast with hcan1 | hcan2
  · refine ⟨insert eLast S1, S2,
      isForest_insert hps1.1 hlast_not_S1 heLast
        (fun hr => hcan1.2 uL vL heLast ((hps1.2.1 uL vL).mp hr)),
      hps2.1, Finset.disjoint_insert_left.mpr ⟨hlast_not_S2, hS1_S2_disj⟩, ?_⟩
    rw [Finset.card_insert_of_notMem hlast_not_S1, hps1.2.2, hps2.2.2]; omega
  · refine ⟨S1, insert eLast S2, hps1.1,
      isForest_insert hps2.1 hlast_not_S2 heLast
        (fun hr => hcan2.2 uL vL heLast ((hps2.2.1 uL vL).mp hr)),
      Finset.disjoint_insert_right.mpr ⟨hlast_not_S1, hS1_S2_disj⟩, ?_⟩
    rw [Finset.card_insert_of_notMem hlast_not_S2, hps1.2.2, hps2.2.2]; omega

private theorem edmonds_two_trees {W : Type} [Fintype W] [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (hdiag : ∀ e, ¬ (ends e).IsDiag)
    (hW2 : 2 ≤ Fintype.card W)
    (h4ec : ∀ U : Finset W, U.Nonempty → U ≠ Finset.univ →
      4 ≤ (Finset.univ.filter (fun e => myCrosses U (ends e))).card) :
    ∃ T1 T2 : Finset (Fin m),
      IsForest ends T1 ∧ IsForest ends T2 ∧ Disjoint T1 T2 ∧
      (∀ u v : W, tReach ends T1 u v) ∧ (∀ u v : W, tReach ends T2 u v) := by
  have hW_ne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hbuild : ∀ k : ℕ, k ≤ 2 * (Fintype.card W - 1) →
      ∃ T1 T2 : Finset (Fin m),
        IsForest ends T1 ∧ IsForest ends T2 ∧ Disjoint T1 T2 ∧ T1.card + T2.card = k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, ∅, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _), Finset.disjoint_empty_left _, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨T1, T2, hF1, hF2, hdisj, hsum⟩ := ih (by omega)
      by_cases hexP : ∃ n, ∃ L : List (Fin m), AugPathProp ends T1 T2 L ∧ L.length = n
      · obtain ⟨L, hL, hLlen⟩ := Nat.find_spec hexP
        obtain ⟨T1', T2', h1', h2', hd', hs'⟩ := augment_of_min_path ends hdiag T1 T2 hF1 hF2 hdisj L hL
          (fun L' hL' => hLlen ▸ Nat.find_min' hexP ⟨L', hL', rfl⟩)
        exact ⟨T1', T2', h1', h2', hd', by omega⟩
      · exfalso
        let canReachTarget (e : Fin m) : Prop :=
          ∃ L : List (Fin m), ∃ hL : L ≠ [], L.head hL = e ∧
            (canAdd ends T1 (L.getLast hL) ∨ canAdd ends T2 (L.getLast hL)) ∧
            ∀ i (hi : i + 1 < L.length), exchEdge ends T1 T2 L[i] L[i + 1]
        let R : Finset (Fin m) := Finset.univ.filter canReachTarget
        have hR_sub : R ⊆ T1 ∪ T2 := by
          intro e heR; by_contra hnot
          have h1 : e ∉ T1 := fun h => hnot (Finset.mem_union_left T2 h)
          have h2 : e ∉ T2 := fun h => hnot (Finset.mem_union_right T1 h)
          obtain ⟨L, hne, hhd, hlast, hch⟩ := (Finset.mem_filter.mp heR).2
          exact hexP ⟨L.length, L, ⟨hne, hhd.symm ▸ h1, hhd.symm ▸ h2, hlast, hch⟩, rfl⟩
        have hnotR_reach : ∀ e : Fin m, e ∉ R → ∀ u v, ends e = s(u, v) →
            tReach ends (T1 \ R) u v ∧ tReach ends (T2 \ R) u v := by
          intro e heR u v huv
          have hne_uv : u ≠ v := fun h => hdiag e (huv ▸ Sym2.mk_isDiag_iff.mpr h)
          have hno_can1 : ¬ canAdd ends T1 e := fun hc => heR (Finset.mem_filter.mpr ⟨Finset.mem_univ e,
            [e], List.cons_ne_nil _ _, rfl, Or.inl hc, fun i hi => by simp at hi⟩)
          have hno_can2 : ¬ canAdd ends T2 e := fun hc => heR (Finset.mem_filter.mpr ⟨Finset.mem_univ e,
            [e], List.cons_ne_nil _ _, rfl, Or.inr hc, fun i hi => by simp at hi⟩)
          have hno_step : ∀ f : Fin m, exchEdge ends T1 T2 e f → f ∉ R := by
            intro f hef hfR
            obtain ⟨L, hne, hhd, hlast, hch⟩ := (Finset.mem_filter.mp hfR).2
            refine heR (Finset.mem_filter.mpr ⟨Finset.mem_univ e, e :: L, List.cons_ne_nil _ _, rfl, ?_, ?_⟩)
            · rwa [List.getLast_cons hne]
            · intro i hi
              cases i with
              | zero =>
                rw [List.head_eq_getElem_zero hne] at hhd
                simpa [hhd] using hef
              | succ j => exact hch j (by simpa using hi)
          constructor
          · by_cases he1 : e ∈ T1
            · exact Relation.ReflTransGen.single ⟨hne_uv, e, Finset.mem_sdiff.mpr ⟨he1, heR⟩, huv⟩
            · have hT1uv : tReach ends T1 u v := by
                by_contra hno
                refine hno_can1 ⟨he1, fun x y hxy => ?_⟩
                rcases Sym2.eq_iff.mp (hxy.symm.trans huv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hno
                · exact fun h => hno (tReach_symm h)
              exact min_path_sub_sdiff ends T1 R hF1 hT1uv (fun f hfT1 hno_er =>
                hno_step f (Or.inl ⟨hfT1, he1, hfT1, u, v, huv, hT1uv, hno_er⟩))
          · by_cases he2 : e ∈ T2
            · exact Relation.ReflTransGen.single ⟨hne_uv, e, Finset.mem_sdiff.mpr ⟨he2, heR⟩, huv⟩
            · have hT2uv : tReach ends T2 u v := by
                by_contra hno
                refine hno_can2 ⟨he2, fun x y hxy => ?_⟩
                rcases Sym2.eq_iff.mp (hxy.symm.trans huv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hno
                · exact fun h => hno (tReach_symm h)
              exact min_path_sub_sdiff ends T2 R hF2 hT2uv (fun f hfT2 hno_er =>
                hno_step f (Or.inr ⟨hfT2, he2, hfT2, u, v, huv, hT2uv, hno_er⟩))
        have hreach_eq : ∀ x y : W, tReach ends (T1 \ R) x y ↔ tReach ends (T2 \ R) x y := fun x y =>
          ⟨tReach_of_sub_reach (fun e he u v huv => (hnotR_reach e (Finset.mem_sdiff.mp he).2 u v huv).2),
           tReach_of_sub_reach (fun e he u v huv => (hnotR_reach e (Finset.mem_sdiff.mp he).2 u v huv).1)⟩
        have hcomps_eq : comps ends (T1 \ R) = comps ends (T2 \ R) := by
          unfold comps compOf
          congr 1; funext v; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hreach_eq]
        set P := comps ends (T1 \ R)
        have h1_c := forest_card_add_comps ends hdiag (T1 \ R) (isForest_subset Finset.sdiff_subset hF1)
        change (T1 \ R).card + P.card = Fintype.card W at h1_c
        have h2_c := forest_card_add_comps ends hdiag (T2 \ R) (isForest_subset Finset.sdiff_subset hF2)
        rw [← hcomps_eq] at h2_c
        have hR_card : R.card = (T1 ∩ R).card + (T2 ∩ R).card := by
          have heq : R = (T1 ∩ R) ∪ (T2 ∩ R) := by
            ext e; simp only [Finset.mem_union, Finset.mem_inter]
            exact ⟨fun h => (Finset.mem_union.mp (hR_sub h)).elim (fun h1 => Or.inl ⟨h1, h⟩)
              (fun h2 => Or.inr ⟨h2, h⟩), fun h => h.elim And.right And.right⟩
          conv_lhs => rw [heq]
          rw [Finset.card_union_of_disjoint
            (Finset.disjoint_left.mpr fun e h1 h2 => Finset.disjoint_left.mp hdisj
              (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1)]
        have hs1 := Finset.card_sdiff_add_card_inter T1 R
        have hs2 := Finset.card_sdiff_add_card_inter T2 R
        have hR_lt : R.card + 2 < 2 * P.card := by omega
        have hP2 : 2 ≤ P.card := by omega
        have hlb : 4 * P.card ≤ ∑ C ∈ P, (Finset.univ.filter (fun e => myCrosses C (ends e))).card := by
          calc 4 * P.card = ∑ _C ∈ P, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ C ∈ P, (Finset.univ.filter (fun e => myCrosses C (ends e))).card := by
                refine Finset.sum_le_sum fun C hCP => h4ec C ?_ ?_
                · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hCP
                  exact ⟨v, (mem_compOf ends (T1 \ R)).mpr .refl⟩
                · intro hCuniv
                  obtain ⟨C', hC'P, hneC⟩ := Finset.exists_mem_ne hP2 C
                  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hC'P
                  obtain ⟨v, _, hvC⟩ := Finset.mem_image.mp hCP
                  have hwv : w ∈ compOf ends (T1 \ R) v := by rw [hvC, hCuniv]; exact Finset.mem_univ w
                  exact hneC (hvC ▸ ((compOf_eq_iff ends (T1 \ R) v w).mpr ((mem_compOf ends (T1 \ R)).mp hwv)).symm)
        have hub : ∑ C ∈ P, (Finset.univ.filter (fun e => myCrosses C (ends e))).card ≤ 2 * R.card := by
          have hswap : ∑ C ∈ P, (Finset.univ.filter (fun e => myCrosses C (ends e))).card =
              ∑ e ∈ Finset.univ, (P.filter (fun C => myCrosses C (ends e))).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
          rw [hswap]
          have hzero : ∀ e : Fin m, e ∉ R → (P.filter (fun C => myCrosses C (ends e))).card = 0 := by
            intro e heR
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro C hCP hcross
            obtain ⟨u, v, huv⟩ : ∃ u v, ends e = s(u, v) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
            have hru := (hnotR_reach e heR u v huv).1
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hCP
            rw [huv, myCrosses_mk] at hcross
            rcases hcross with ⟨huC, hvC⟩ | ⟨hvC, huC⟩
            · exact hvC ((mem_compOf ends (T1 \ R)).mpr (((mem_compOf ends (T1 \ R)).mp huC).trans hru))
            · exact huC ((mem_compOf ends (T1 \ R)).mpr (((mem_compOf ends (T1 \ R)).mp hvC).trans (tReach_symm hru)))
          have hle2 : ∀ e ∈ R, (P.filter (fun C => myCrosses C (ends e))).card ≤ 2 := by
            intro e _
            obtain ⟨u, v, huv⟩ : ∃ u v, ends e = s(u, v) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
            have hsub : P.filter (fun C => myCrosses C (ends e)) ⊆ {compOf ends (T1 \ R) u, compOf ends (T1 \ R) v} := by
              intro C hC
              obtain ⟨hCP, hcross⟩ := Finset.mem_filter.mp hC
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hCP
              rw [huv, myCrosses_mk] at hcross
              rcases hcross with ⟨huC, _⟩ | ⟨hvC, _⟩
              · rw [(compOf_eq_iff ends (T1 \ R) x u).mpr ((mem_compOf ends (T1 \ R)).mp huC)]
                exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
                  ((compOf_eq_iff ends (T1 \ R) x v).mpr ((mem_compOf ends (T1 \ R)).mp hvC)))
            exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton]))
          calc ∑ e ∈ Finset.univ, (P.filter (fun C => myCrosses C (ends e))).card
              = ∑ e ∈ R, (P.filter (fun C => myCrosses C (ends e))).card := by
                symm; refine Finset.sum_subset (Finset.subset_univ R) fun e _ heR => hzero e heR
            _ ≤ ∑ _e ∈ R, 2 := Finset.sum_le_sum hle2
            _ = 2 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        omega
  obtain ⟨T1, T2, hF1, hF2, hdisj, hsum⟩ := hbuild (2 * (Fintype.card W - 1)) (le_refl _)
  have h1 := forest_card_add_comps ends hdiag T1 hF1
  have h2 := forest_card_add_comps ends hdiag T2 hF2
  have hp1 := comps_card_pos ends T1 hW_ne
  have hp2 := comps_card_pos ends T2 hW_ne
  exact ⟨T1, T2, hF1, hF2, hdisj,
    (comps_eq_one_iff_connected ends T1 hW_ne).mp (by omega),
    (comps_eq_one_iff_connected ends T2 hW_ne).mp (by omega)⟩

private theorem jaeger_of_two_trees {W : Type} [Fintype W] [DecidableEq W] {m : ℕ}
    (ends : Fin m → Sym2 W) (hdiag : ∀ e, ¬ (ends e).IsDiag)
    (T1 T2 : Finset (Fin m))
    (hF1 : IsForest ends T1) (hF2 : IsForest ends T2) (hdisj : Disjoint T1 T2)
    (hconn1 : ∀ u v : W, tReach ends T1 u v) (hconn2 : ∀ u v : W, tReach ends T2 u v) :
    ∃ D1 D2 : Finset (Fin m),
      (∀ v, Even (D1.filter (fun e => v ∈ ends e)).card) ∧
      (∀ v, Even (D2.filter (fun e => v ∈ ends e)).card) ∧
      ∀ e, e ∈ D1 ∨ e ∈ D2 := by
  have hC1 : ∀ C ∈ comps ends T1, C = Finset.univ := fun C hC => by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC
    ext v; simp [mem_compOf, hconn1 u v]
  have hC2 : ∀ C ∈ comps ends T2, C = Finset.univ := fun C hC => by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC
    ext v; simp [mem_compOf, hconn2 u v]
  set S1 := Finset.univ \ T1
  obtain ⟨B1, hB1T1, hD1⟩ := exists_even_correction ends hdiag T1.card T1 S1 rfl hF1
    (fun C hC => hC1 C hC ▸ odd_vertices_even ends hdiag S1)
  set D1 := S1 ∆ B1
  set R1 := T1 \ B1
  obtain ⟨B2, hB2T2, hD2⟩ := exists_even_correction ends hdiag T2.card T2 R1 rfl hF2
    (fun C hC => hC2 C hC ▸ odd_vertices_even ends hdiag R1)
  set D2 := R1 ∆ B2
  refine ⟨D1, D2, hD1, hD2, fun e => ?_⟩
  by_cases heT1 : e ∈ T1
  · by_cases heB1 : e ∈ B1
    · left; exact Finset.mem_symmDiff.mpr (Or.inr ⟨heB1, fun h => (Finset.mem_sdiff.mp h).2 heT1⟩)
    · right
      have heR1 : e ∈ R1 := Finset.mem_sdiff.mpr ⟨heT1, heB1⟩
      have heB2 : e ∉ B2 := fun h => Finset.disjoint_left.mp hdisj heT1 (hB2T2 h)
      exact Finset.mem_symmDiff.mpr (Or.inl ⟨heR1, heB2⟩)
  · left
    have heS1 : e ∈ S1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heT1⟩
    have heB1 : e ∉ B1 := fun h => heT1 (hB1T1 h)
    exact Finset.mem_symmDiff.mpr (Or.inl ⟨heS1, heB1⟩)

/- Section 4: Modular cut reductions and main strong induction -/

private lemma side_cut_valid {V : Type} [DecidableEq V] {m : ℕ}
    (ends : Fin m → Sym2 V)
    (hcut : ∀ X : Finset V,
      (Finset.univ.filter (fun e => myCrosses X (ends e))).card ≠ 1 ∧
      (Finset.univ.filter (fun e => myCrosses X (ends e))).card ≠ 3)
    (U : Finset V) (e1 e2 : Fin m) (he12 : e1 ≠ e2)
    (hUcut : Finset.univ.filter (fun e => myCrosses U (ends e)) = {e1, e2})
    (u1 v1 u2 v2 : V)
    (he1 : ends e1 = s(u1, v1)) (hu1 : u1 ∈ U) (hv1 : v1 ∉ U)
    (he2 : ends e2 = s(u2, v2)) (hu2 : u2 ∈ U) (hv2 : v2 ∉ U)
    (EL : Finset (Fin m))
    (hEL : ∀ e, e ∈ EL ↔ ∀ w ∈ ends e, w ∈ U)
    (mL : ℕ) (endsL : Fin mL → Sym2 V)
    (hmatch : ∀ X : Finset V,
      (Finset.univ.filter (fun e => myCrosses X (endsL e))).card =
      (EL.filter (fun e => myCrosses X (ends e))).card +
        (if u1 ≠ u2 ∧ myCrosses X s(u1, u2) then 1 else 0)) :
    ∀ X : Finset V,
      (Finset.univ.filter (fun e => myCrosses X (endsL e))).card ≠ 1 ∧
      (Finset.univ.filter (fun e => myCrosses X (endsL e))).card ≠ 3 := by
  intro X
  have hEL_sub_U : ∀ e ∈ EL, ∀ x y, ends e = s(x, y) → x ∈ U ∧ y ∈ U := by
    intro e he x y hxy
    have h := (hEL e).mp he
    exact ⟨h x (by rw [hxy]; simp), h y (by rw [hxy]; simp)⟩
  have hEL_no_cut : ∀ e ∈ EL, ¬ myCrosses U (ends e) := by
    intro e he
    obtain ⟨x, y, hxy⟩ : ∃ x y, ends e = s(x, y) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
    obtain ⟨hx, hy⟩ := hEL_sub_U e he x y hxy
    rw [hxy, myCrosses_mk]; simp [hx, hy]
  have hG_of_sub : ∀ Y : Finset V, Y ⊆ U →
      Finset.univ.filter (fun e => myCrosses Y (ends e)) =
        EL.filter (fun e => myCrosses Y (ends e)) ∪
        ({e1, e2} : Finset (Fin m)).filter (fun e => myCrosses Y (ends e)) := by
    intro Y hYU
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hcr
      by_cases heU : myCrosses U (ends e)
      · right
        have hmem : e ∈ ({e1, e2} : Finset (Fin m)) :=
          hUcut ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ e, heU⟩
        exact ⟨(Finset.mem_insert.mp hmem).imp id Finset.mem_singleton.mp, hcr⟩
      · left
        refine ⟨?_, hcr⟩
        rw [hEL]
        obtain ⟨x, y, hxy⟩ : ∃ x y, ends e = s(x, y) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
        rw [hxy, myCrosses_mk] at hcr heU
        intro w hw; rw [hxy, Sym2.mem_iff] at hw
        rcases hcr with ⟨hxY, _⟩ | ⟨hyY, _⟩
        · have hxU : x ∈ U := hYU hxY
          have hyU : y ∈ U := by by_contra h; exact heU (Or.inl ⟨hxU, h⟩)
          exact hw.elim (· ▸ hxU) (· ▸ hyU)
        · have hyU : y ∈ U := hYU hyY
          have hxU : x ∈ U := by by_contra h; exact heU (Or.inr ⟨hyU, h⟩)
          exact hw.elim (· ▸ hxU) (· ▸ hyU)
    · rintro (⟨_, hcr⟩ | ⟨_, hcr⟩) <;> exact hcr
  have hdisj_EL : ∀ Y : Finset V, Disjoint (EL.filter (fun e => myCrosses Y (ends e)))
      (({e1, e2} : Finset (Fin m)).filter (fun e => myCrosses Y (ends e))) := by
    intro Y
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    have he12' : e ∈ ({e1, e2} : Finset (Fin m)) := (Finset.mem_filter.mp h2).1
    have hmemU : e ∈ Finset.univ.filter (fun e => myCrosses U (ends e)) := hUcut.symm ▸ he12'
    exact hEL_no_cut e (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp hmemU).2
  have hL_inter : (Finset.univ.filter (fun e => myCrosses X (endsL e))).card =
      (EL.filter (fun e => myCrosses (X ∩ U) (ends e))).card +
        (if u1 ≠ u2 ∧ myCrosses (X ∩ U) s(u1, u2) then 1 else 0) := by
    rw [hmatch X]
    congr 1
    · congr 1; refine Finset.filter_congr fun e he => ?_
      obtain ⟨x, y, hxy⟩ : ∃ x y, ends e = s(x, y) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
      obtain ⟨hxU, hyU⟩ := hEL_sub_U e he x y hxy
      rw [hxy, myCrosses_mk, myCrosses_mk]; simp [hxU, hyU]
    · simp only [myCrosses_mk, Finset.mem_inter, hu1, hu2, and_true]
  have hL_sdiff : (EL.filter (fun e => myCrosses (X ∩ U) (ends e))).card =
      (EL.filter (fun e => myCrosses (U \ (X ∩ U)) (ends e))).card := by
    congr 1; refine Finset.filter_congr fun e he => ?_
    obtain ⟨x, y, hxy⟩ : ∃ x y, ends e = s(x, y) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
    obtain ⟨hxU, hyU⟩ := hEL_sub_U e he x y hxy
    rw [hxy, myCrosses_mk, myCrosses_mk]
    simp only [Finset.mem_sdiff, Finset.mem_inter, hxU, hyU, and_true, true_and]
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> simp [hx, hy]
  set Y1 := X ∩ U
  set Y2 := U \ Y1
  have hpair_card : ∀ Y : Finset V, Y ⊆ U →
      (({e1, e2} : Finset (Fin m)).filter (fun e => myCrosses Y (ends e))).card =
        (if u1 ∈ Y then 1 else 0) + (if u2 ∈ Y then 1 else 0) := by
    intro Y hYU
    have h1 : myCrosses Y (ends e1) ↔ u1 ∈ Y := by
      rw [he1, myCrosses_mk]; have : v1 ∉ Y := fun h => hv1 (hYU h); simp [this]
    have h2 : myCrosses Y (ends e2) ↔ u2 ∈ Y := by
      rw [he2, myCrosses_mk]; have : v2 ∉ Y := fun h => hv2 (hYU h); simp [this]
    rw [Finset.filter_insert, Finset.filter_singleton]
    by_cases hu1Y : u1 ∈ Y <;> by_cases hu2Y : u2 ∈ Y <;> simp [h1, h2, hu1Y, hu2Y, he12]
  have hG1 := congrArg Finset.card (hG_of_sub Y1 Finset.inter_subset_right)
  rw [Finset.card_union_of_disjoint (hdisj_EL Y1), hpair_card Y1 Finset.inter_subset_right] at hG1
  have hG2 := congrArg Finset.card (hG_of_sub Y2 Finset.sdiff_subset)
  rw [Finset.card_union_of_disjoint (hdisj_EL Y2), hpair_card Y2 Finset.sdiff_subset] at hG2
  by_cases hu1Y : u1 ∈ Y1 <;> by_cases hu2Y : u2 ∈ Y1
  · have h1n : u1 ∉ Y2 := fun h => (Finset.mem_sdiff.mp h).2 hu1Y
    have h2n : u2 ∉ Y2 := fun h => (Finset.mem_sdiff.mp h).2 hu2Y
    have hnc : ¬ myCrosses Y1 s(u1, u2) := by rw [myCrosses_mk]; simp [hu1Y, hu2Y]
    have heq : (Finset.univ.filter (fun e => myCrosses X (endsL e))).card =
        (Finset.univ.filter (fun e => myCrosses Y2 (ends e))).card := by
      rw [hL_inter, if_neg (fun h => hnc h.2), add_zero, hL_sdiff, hG2, if_neg h1n, if_neg h2n]; omega
    rw [heq]; exact hcut Y2
  · have hne : u1 ≠ u2 := fun h => hu2Y (h ▸ hu1Y)
    have hcr : myCrosses Y1 s(u1, u2) := myCrosses_mk.mpr (Or.inl ⟨hu1Y, hu2Y⟩)
    have heq : (Finset.univ.filter (fun e => myCrosses X (endsL e))).card =
        (Finset.univ.filter (fun e => myCrosses Y1 (ends e))).card := by
      rw [hL_inter, if_pos ⟨hne, hcr⟩, hG1, if_pos hu1Y, if_neg hu2Y]
    rw [heq]; exact hcut Y1
  · have hne : u1 ≠ u2 := fun h => hu1Y (h ▸ hu2Y)
    have hcr : myCrosses Y1 s(u1, u2) := myCrosses_mk.mpr (Or.inr ⟨hu2Y, hu1Y⟩)
    have heq : (Finset.univ.filter (fun e => myCrosses X (endsL e))).card =
        (Finset.univ.filter (fun e => myCrosses Y1 (ends e))).card := by
      rw [hL_inter, if_pos ⟨hne, hcr⟩, hG1, if_neg hu1Y, if_pos hu2Y]
    rw [heq]; exact hcut Y1
  · have hnc : ¬ myCrosses Y1 s(u1, u2) := by rw [myCrosses_mk]; simp [hu1Y, hu2Y]
    have heq : (Finset.univ.filter (fun e => myCrosses X (endsL e))).card =
        (Finset.univ.filter (fun e => myCrosses Y1 (ends e))).card := by
      rw [hL_inter, if_neg (fun h => hnc h.2), add_zero, hG1, if_neg hu1Y, if_neg hu2Y]; omega
    rw [heq]; exact hcut Y1

private lemma side_ends_match {V : Type} [DecidableEq V] {m : ℕ}
    (ends : Fin m → Sym2 V) (ES : Finset (Fin m)) (eqS : ES ≃ Fin ES.card) (a b : V) :
    let addS : ℕ := if a = b then 0 else 1
    let endsS : Fin (ES.card + addS) → Sym2 V := fun i =>
      if h : i.val < ES.card then ends (eqS.symm ⟨i.val, h⟩).1 else s(a, b)
    ∀ X : Finset V,
      (Finset.univ.filter (fun i => myCrosses X (endsS i))).card =
      (ES.filter (fun e => myCrosses X (ends e))).card +
        (if a ≠ b ∧ myCrosses X s(a, b) then 1 else 0) := by
  intro addS endsS X
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun i : Fin (ES.card + addS) => myCrosses X (endsS i)))
    (fun i => i.val < ES.card)
  have h1 : ((Finset.univ.filter (fun i : Fin (ES.card + addS) => myCrosses X (endsS i))).filter
      (fun i => i.val < ES.card)).card = (ES.filter (fun e => myCrosses X (ends e))).card := by
    refine Finset.card_bij (fun i hi => (eqS.symm ⟨i.val, (Finset.mem_filter.mp hi).2⟩).1) ?_ ?_ ?_
    · intro i hi
      have hlt := (Finset.mem_filter.mp hi).2
      have hcr := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      dsimp only [endsS] at hcr; rw [dif_pos hlt] at hcr
      exact Finset.mem_filter.mpr ⟨(eqS.symm ⟨i.val, hlt⟩).2, hcr⟩
    · intro i1 h1 i2 h2 heq
      have hlt1 := (Finset.mem_filter.mp h1).2
      have hlt2 := (Finset.mem_filter.mp h2).2
      have hinj := eqS.symm.injective (Subtype.ext heq)
      exact Fin.ext (congrArg (fun x : Fin ES.card => x.val) hinj)
    · intro e he
      have heS := (Finset.mem_filter.mp he).1
      have hcr := (Finset.mem_filter.mp he).2
      let j := eqS ⟨e, heS⟩
      refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, j.isLt⟩, ?_⟩
      · dsimp only [endsS]; rw [dif_pos j.isLt]
        have : eqS.symm ⟨j.val, j.isLt⟩ = ⟨e, heS⟩ := eqS.symm_apply_apply ⟨e, heS⟩
        rwa [this]
      · exact congrArg Subtype.val (eqS.symm_apply_apply ⟨e, heS⟩)
  have h2 : ((Finset.univ.filter (fun i : Fin (ES.card + addS) => myCrosses X (endsS i))).filter
      (fun i => ¬ i.val < ES.card)).card = if a ≠ b ∧ myCrosses X s(a, b) then 1 else 0 := by
    by_cases hab : a = b
    · rw [if_neg (fun h => h.1 hab), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      have hi_lt : i.val < ES.card + addS := i.isLt
      have hadd0 : addS = 0 := if_pos hab
      omega
    · by_cases hcr : myCrosses X s(a, b)
      · rw [if_pos ⟨hab, hcr⟩]
        have hadd1 : addS = 1 := if_neg hab
        let iLast : Fin (ES.card + addS) := ⟨ES.card, by omega⟩
        have hsing : (Finset.univ.filter (fun i : Fin (ES.card + addS) => myCrosses X (endsS i))).filter
            (fun i => ¬ i.val < ES.card) = {iLast} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hge⟩
            have hi_lt : i.val < ES.card + addS := i.isLt
            exact Fin.ext (by dsimp only [iLast]; omega)
          · rintro rfl
            exact ⟨by dsimp only [endsS, iLast]; rw [dif_neg (Nat.lt_irrefl _)]; exact hcr,
              by dsimp only [iLast]; exact Nat.lt_irrefl _⟩
        rw [hsing, Finset.card_singleton]
      · rw [if_neg (fun h => hcr h.2), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi hge
        have hcr' := (Finset.mem_filter.mp hi).2
        dsimp only [endsS] at hcr'; rw [dif_neg hge] at hcr'; exact hcr hcr'
  omega

private lemma lift_side_deg {V : Type} [DecidableEq V] {m : ℕ}
    (ends : Fin m → Sym2 V) (ES : Finset (Fin m)) (eqS : ES ≃ Fin ES.card) (a b : V)
    (DS : Finset (Fin (ES.card + (if a = b then 0 else 1)))) (fl : Bool)
    (hfl : ∀ h : a ≠ b,
      (⟨ES.card, by rw [if_neg h]; omega⟩ : Fin (ES.card + (if a = b then 0 else 1))) ∈ DS ↔ fl = true)
    (v : V) :
    let addS : ℕ := if a = b then 0 else 1
    let endsS : Fin (ES.card + addS) → Sym2 V := fun i =>
      if h : i.val < ES.card then ends (eqS.symm ⟨i.val, h⟩).1 else s(a, b)
    let liftS : Finset (Fin m) :=
      ES.filter (fun e => ∃ he : e ∈ ES, (⟨(eqS ⟨e, he⟩).val, by omega⟩ : Fin (ES.card + addS)) ∈ DS)
    (liftS.filter (fun e => v ∈ ends e)).card +
      (if a ≠ b ∧ fl = true ∧ (v = a ∨ v = b) then 1 else 0) =
    (DS.filter (fun i => v ∈ endsS i)).card := by
  intro addS endsS liftS
  have hpart := Finset.card_filter_add_card_filter_not
    (s := DS.filter (fun i => v ∈ endsS i)) (fun i => i.val < ES.card)
  have h1 : (liftS.filter (fun e => v ∈ ends e)).card =
      ((DS.filter (fun i => v ∈ endsS i)).filter (fun i => i.val < ES.card)).card := by
    refine Finset.card_bij (fun e he =>
        ⟨(eqS ⟨e, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1⟩).val, by omega⟩) ?_ ?_ ?_
    · intro e he
      obtain ⟨heL, hv⟩ := Finset.mem_filter.mp he
      obtain ⟨heS, _, hiDS⟩ := Finset.mem_filter.mp heL
      have hlt : (eqS ⟨e, heS⟩).val < ES.card := (eqS ⟨e, heS⟩).isLt
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hiDS, ?_⟩, hlt⟩
      dsimp only [endsS]; rw [dif_pos hlt]
      have : eqS.symm ⟨(eqS ⟨e, heS⟩).val, hlt⟩ = ⟨e, heS⟩ := eqS.symm_apply_apply ⟨e, heS⟩
      rwa [this]
    · intro e1' h1 e2' h2 heq
      have h1S := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
      have h2S := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
      have hval : eqS ⟨e1', h1S⟩ = eqS ⟨e2', h2S⟩ :=
        Fin.ext (congrArg (fun x : Fin (ES.card + addS) => x.val) heq)
      exact congrArg Subtype.val (eqS.injective hval)
    · intro i hi
      have hlt := (Finset.mem_filter.mp hi).2
      obtain ⟨hiDS, hvi⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hi).1
      dsimp only [endsS] at hvi; rw [dif_pos hlt] at hvi
      set e := (eqS.symm ⟨i.val, hlt⟩).1
      have heS : e ∈ ES := (eqS.symm ⟨i.val, hlt⟩).2
      have heq_idx : eqS ⟨e, heS⟩ = ⟨i.val, hlt⟩ := eqS.apply_symm_apply ⟨i.val, hlt⟩
      have hfin : (⟨(eqS ⟨e, heS⟩).val, by omega⟩ : Fin (ES.card + addS)) = i :=
        Fin.ext (congrArg (fun x : Fin ES.card => x.val) heq_idx)
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heS, heS, hfin.symm ▸ hiDS⟩, hvi⟩, hfin⟩
  have h2 : ((DS.filter (fun i => v ∈ endsS i)).filter (fun i => ¬ i.val < ES.card)).card =
      if a ≠ b ∧ fl = true ∧ (v = a ∨ v = b) then 1 else 0 := by
    by_cases hab : a = b
    · rw [if_neg (fun h => h.1 hab), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      have hi_lt : i.val < ES.card + addS := i.isLt
      have hadd0 : addS = 0 := if_pos hab
      omega
    · have hadd1 : addS = 1 := if_neg hab
      let iLast : Fin (ES.card + addS) := ⟨ES.card, by omega⟩
      by_cases hcond : fl = true ∧ (v = a ∨ v = b)
      · rw [if_pos ⟨hab, hcond⟩]
        have hsing : (DS.filter (fun i => v ∈ endsS i)).filter (fun i => ¬ i.val < ES.card) = {iLast} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hge⟩
            have hi_lt : i.val < ES.card + addS := i.isLt
            exact Fin.ext (by dsimp only [iLast]; omega)
          · rintro rfl
            refine ⟨⟨(hfl hab).mpr hcond.1, ?_⟩, by dsimp only [iLast]; exact Nat.lt_irrefl _⟩
            dsimp only [endsS, iLast]; rw [dif_neg (Nat.lt_irrefl _), Sym2.mem_iff]; exact hcond.2
        rw [hsing, Finset.card_singleton]
      · rw [if_neg (fun h => hcond h.2), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi hge
        obtain ⟨hiDS, hvi⟩ := Finset.mem_filter.mp hi
        have hi_lt : i.val < ES.card + addS := i.isLt
        have hi_eq : i = iLast := Fin.ext (by dsimp only [iLast]; omega)
        subst hi_eq
        dsimp only [endsS, iLast] at hvi; rw [dif_neg (Nat.lt_irrefl _), Sym2.mem_iff] at hvi
        exact hcond ⟨(hfl hab).mp hiDS, hvi⟩
  omega

private lemma jaeger_zero_cut {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (ends : Fin m → Sym2 V) (hdiag : ∀ e, ¬ (ends e).IsDiag)
    (hcut : ∀ X : Finset V,
      (Finset.univ.filter (fun e => myCrosses X (ends e))).card ≠ 1 ∧
      (Finset.univ.filter (fun e => myCrosses X (ends e))).card ≠ 3)
    (ih : ∀ m' < m, ∀ (ends' : Fin m' → Sym2 V), (∀ e, ¬ (ends' e).IsDiag) →
      (∀ X : Finset V,
        (Finset.univ.filter (fun e => myCrosses X (ends' e))).card ≠ 1 ∧
        (Finset.univ.filter (fun e => myCrosses X (ends' e))).card ≠ 3) →
      ∃ D1 D2 : Finset (Fin m'),
        (∀ v, Even (D1.filter (fun e => v ∈ ends' e)).card) ∧
        (∀ v, Even (D2.filter (fun e => v ∈ ends' e)).card) ∧
        ∀ e, e ∈ D1 ∨ e ∈ D2)
    (U : Finset V) (hU0 : (Finset.univ.filter (fun e => myCrosses U (ends e))).card = 0)
    (hELne : (Finset.univ.filter (fun e => ∀ w ∈ ends e, w ∈ U)).Nonempty)
    (hERne : (Finset.univ.filter (fun e => ∀ w ∈ ends e, w ∉ U)).Nonempty) :
    ∃ D1 D2 : Finset (Fin m),
      (∀ v, Even (D1.filter (fun e => v ∈ ends e)).card) ∧
      (∀ v, Even (D2.filter (fun e => v ∈ ends e)).card) ∧
      ∀ e, e ∈ D1 ∨ e ∈ D2 := by
  set EL := Finset.univ.filter (fun e => ∀ w ∈ ends e, w ∈ U)
  set ER := Finset.univ.filter (fun e => ∀ w ∈ ends e, w ∉ U)
  have hdisjLR : Disjoint EL ER := Finset.disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨u, v, he⟩ : ∃ u v, ends e = s(u, v) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
    exact (Finset.mem_filter.mp h2).2 u (by rw [he]; simp) ((Finset.mem_filter.mp h1).2 u (by rw [he]; simp))
  have hunionLR : EL ∪ ER = Finset.univ := by
    ext e; simp only [Finset.mem_union, Finset.mem_univ, iff_true, EL, ER, Finset.mem_filter, true_and]
    obtain ⟨u, v, he⟩ : ∃ u v, ends e = s(u, v) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
    have hnc : ¬ myCrosses U (ends e) := fun hc => by
      have hpos : 0 < (Finset.univ.filter (fun e => myCrosses U (ends e))).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hc⟩⟩
      omega
    rw [he, myCrosses_mk] at hnc
    by_cases hu : u ∈ U
    · have hv : v ∈ U := by by_contra hv; exact hnc (Or.inl ⟨hu, hv⟩)
      left; intro w hw; rw [he, Sym2.mem_iff] at hw; exact hw.elim (· ▸ hu) (· ▸ hv)
    · have hv : v ∉ U := fun hv => hnc (Or.inr ⟨hv, hu⟩)
      right; intro w hw; rw [he, Sym2.mem_iff] at hw; exact hw.elim (· ▸ hu) (· ▸ hv)
  have hsum_card : EL.card + ER.card = m := by
    rw [← Finset.card_union_of_disjoint hdisjLR, hunionLR, Finset.card_univ, Fintype.card_fin]
  have hEL_lt : EL.card < m := by have := Finset.card_pos.mpr hERne; omega
  have hER_lt : ER.card < m := by have := Finset.card_pos.mpr hELne; omega
  let eqL : EL ≃ Fin EL.card := EL.equivFin
  let eqR : ER ≃ Fin ER.card := ER.equivFin
  let endsL : Fin EL.card → Sym2 V := fun i => ends (eqL.symm i).1
  let endsR : Fin ER.card → Sym2 V := fun i => ends (eqR.symm i).1
  have hcut_side : ∀ (S : Finset (Fin m)) (eqS : S ≃ Fin S.card) (W : Finset V),
      (∀ e ∈ S, ∀ w ∈ ends e, w ∈ W) → (∀ e : Fin m, e ∉ S → ∀ w ∈ ends e, w ∉ W) →
      ∀ X : Finset V,
        (Finset.univ.filter (fun i => myCrosses X (ends (eqS.symm i).1))).card ≠ 1 ∧
        (Finset.univ.filter (fun i => myCrosses X (ends (eqS.symm i).1))).card ≠ 3 := by
    intro S eqS W hS_in hS_out X
    have hcard : (Finset.univ.filter (fun i => myCrosses X (ends (eqS.symm i).1))).card =
        (Finset.univ.filter (fun e => myCrosses (X ∩ W) (ends e))).card := by
      refine Finset.card_bij (fun i _ => (eqS.symm i).1) ?_ ?_ ?_
      · intro i hi
        have hcr := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        obtain ⟨x, y, hxy⟩ : ∃ x y, ends (eqS.symm i).1 = s(x, y) := ⟨_, _, (sym2_out_eq (ends (eqS.symm i).1)).symm⟩
        have hxW : x ∈ W := hS_in _ (eqS.symm i).2 x (by rw [hxy]; simp)
        have hyW : y ∈ W := hS_in _ (eqS.symm i).2 y (by rw [hxy]; simp)
        rw [hxy, myCrosses_mk] at hcr ⊢; simp [hxW, hyW, hcr]
      · intro i1 _ i2 _ heq; exact eqS.symm.injective (Subtype.ext heq)
      · intro e he
        have hcr := (Finset.mem_filter.mp he).2
        have heS : e ∈ S := by
          by_contra hnot
          obtain ⟨x, y, hxy⟩ : ∃ x y, ends e = s(x, y) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
          have hx := hS_out e hnot x (by rw [hxy]; simp)
          have hy := hS_out e hnot y (by rw [hxy]; simp)
          rw [hxy, myCrosses_mk] at hcr; simp [hx, hy] at hcr
        refine ⟨eqS ⟨e, heS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          congrArg Subtype.val (eqS.symm_apply_apply ⟨e, heS⟩)⟩
        rw [eqS.symm_apply_apply]
        obtain ⟨x, y, hxy⟩ : ∃ x y, ends e = s(x, y) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
        have hxW : x ∈ W := hS_in e heS x (by rw [hxy]; simp)
        have hyW : y ∈ W := hS_in e heS y (by rw [hxy]; simp)
        rw [hxy, myCrosses_mk] at hcr ⊢; simp [hxW, hyW] at hcr; exact hcr
    rw [hcard]; exact hcut (X ∩ W)
  have hcutL := hcut_side EL eqL U (fun e he => (Finset.mem_filter.mp he).2)
    (fun e he => (Finset.mem_filter.mp ((Finset.mem_union.mp (hunionLR ▸ Finset.mem_univ e)).resolve_left he)).2)
  have hcutR := hcut_side ER eqR Uᶜ
    (fun e he w hw => Finset.mem_compl.mpr ((Finset.mem_filter.mp he).2 w hw))
    (fun e he w hw hc => by
      have heEL : e ∈ EL := (Finset.mem_union.mp (hunionLR ▸ Finset.mem_univ e)).resolve_right he
      exact Finset.mem_compl.mp hc ((Finset.mem_filter.mp heEL).2 w hw))
  obtain ⟨D1L, D2L, p1L, p2L, covL⟩ := ih EL.card hEL_lt endsL (fun i => hdiag _) hcutL
  obtain ⟨D1R, D2R, p1R, p2R, covR⟩ := ih ER.card hER_lt endsR (fun i => hdiag _) hcutR
  let fL : Fin EL.card ↪ Fin m := ⟨fun i => (eqL.symm i).1, fun _ _ h => eqL.symm.injective (Subtype.ext h)⟩
  let fR : Fin ER.card ↪ Fin m := ⟨fun i => (eqR.symm i).1, fun _ _ h => eqR.symm.injective (Subtype.ext h)⟩
  have hdisj_img : ∀ (A : Finset (Fin EL.card)) (B : Finset (Fin ER.card)), Disjoint (A.map fL) (B.map fR) := by
    intro A B; refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨j, _, heq⟩ := Finset.mem_map.mp h2
    have heq' : (eqR.symm j).1 = (eqL.symm i).1 := heq
    exact Finset.disjoint_left.mp hdisjLR (eqL.symm i).2 (heq' ▸ (eqR.symm j).2)
  have hdeg_map : ∀ (A : Finset (Fin EL.card)) (B : Finset (Fin ER.card)) (v : V),
      ((A.map fL ∪ B.map fR).filter (fun e => v ∈ ends e)).card =
      (A.filter (fun i => v ∈ endsL i)).card + (B.filter (fun i => v ∈ endsR i)).card := by
    intro A B v
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (hdisj_img A B)),
      Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]
    rfl
  refine ⟨D1L.map fL ∪ D1R.map fR, D2L.map fL ∪ D2R.map fR,
    fun v => by rw [hdeg_map]; exact (p1L v).add (p1R v),
    fun v => by rw [hdeg_map]; exact (p2L v).add (p2R v), fun e => ?_⟩
  rcases Finset.mem_union.mp (hunionLR ▸ Finset.mem_univ e) with heL | heR
  · rcases covL (eqL ⟨e, heL⟩) with h1 | h2
    · left; exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, h1, congrArg Subtype.val (eqL.symm_apply_apply ⟨e, heL⟩)⟩)
    · right; exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, h2, congrArg Subtype.val (eqL.symm_apply_apply ⟨e, heL⟩)⟩)
  · rcases covR (eqR ⟨e, heR⟩) with h1 | h2
    · left; exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, h1, congrArg Subtype.val (eqR.symm_apply_apply ⟨e, heR⟩)⟩)
    · right; exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, h2, congrArg Subtype.val (eqR.symm_apply_apply ⟨e, heR⟩)⟩)

private lemma jaeger_two_cut {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (ends : Fin m → Sym2 V) (hdiag : ∀ e, ¬ (ends e).IsDiag)
    (hcut : ∀ X : Finset V,
      (Finset.univ.filter (fun e => myCrosses X (ends e))).card ≠ 1 ∧
      (Finset.univ.filter (fun e => myCrosses X (ends e))).card ≠ 3)
    (ih : ∀ m' < m, ∀ (ends' : Fin m' → Sym2 V), (∀ e, ¬ (ends' e).IsDiag) →
      (∀ X : Finset V,
        (Finset.univ.filter (fun e => myCrosses X (ends' e))).card ≠ 1 ∧
        (Finset.univ.filter (fun e => myCrosses X (ends' e))).card ≠ 3) →
      ∃ D1 D2 : Finset (Fin m'),
        (∀ v, Even (D1.filter (fun e => v ∈ ends' e)).card) ∧
        (∀ v, Even (D2.filter (fun e => v ∈ ends' e)).card) ∧
        ∀ e, e ∈ D1 ∨ e ∈ D2)
    (U : Finset V) (hU2 : (Finset.univ.filter (fun e => myCrosses U (ends e))).card = 2) :
    ∃ D1 D2 : Finset (Fin m),
      (∀ v, Even (D1.filter (fun e => v ∈ ends e)).card) ∧
      (∀ v, Even (D2.filter (fun e => v ∈ ends e)).card) ∧
      ∀ e, e ∈ D1 ∨ e ∈ D2 := by
  obtain ⟨e1, e2, he12, hUcut⟩ := Finset.card_eq_two.mp hU2
  have hsplit_e : ∀ e : Fin m, myCrosses U (ends e) → ∃ u v, ends e = s(u, v) ∧ u ∈ U ∧ v ∉ U := by
    intro e hcr
    obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
    rw [hab, myCrosses_mk] at hcr
    rcases hcr with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact ⟨a, b, hab, ha, hb⟩
    · exact ⟨b, a, hab.trans Sym2.eq_swap, hb, ha⟩
  have hU1 : e1 ∈ Finset.univ.filter (fun e => myCrosses U (ends e)) :=
    hUcut.symm ▸ Finset.mem_insert_self e1 {e2}
  have hU2' : e2 ∈ Finset.univ.filter (fun e => myCrosses U (ends e)) :=
    hUcut.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e2)
  obtain ⟨u1, v1, he1, hu1, hv1⟩ := hsplit_e e1 (Finset.mem_filter.mp hU1).2
  obtain ⟨u2, v2, he2, hu2, hv2⟩ := hsplit_e e2 (Finset.mem_filter.mp hU2').2
  set EL := Finset.univ.filter (fun e => ∀ w ∈ ends e, w ∈ U)
  set ER := Finset.univ.filter (fun e => ∀ w ∈ ends e, w ∉ U)
  have hpart : EL.card + ER.card + 2 = m := by
    have hdisj1 : Disjoint EL ER := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
      exact (Finset.mem_filter.mp h2).2 a (by rw [hab]; simp) ((Finset.mem_filter.mp h1).2 a (by rw [hab]; simp))
    have hdisj2 : Disjoint (EL ∪ ER) ({e1, e2} : Finset (Fin m)) :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have hmemU : e ∈ Finset.univ.filter (fun e => myCrosses U (ends e)) := hUcut.symm ▸ h2
        have hcr : myCrosses U (ends e) := (Finset.mem_filter.mp hmemU).2
        obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
        rw [hab, myCrosses_mk] at hcr
        rcases Finset.mem_union.mp h1 with hL | hR
        · have ha := (Finset.mem_filter.mp hL).2 a (by rw [hab]; simp)
          have hb := (Finset.mem_filter.mp hL).2 b (by rw [hab]; simp)
          simp [ha, hb] at hcr
        · have ha := (Finset.mem_filter.mp hR).2 a (by rw [hab]; simp)
          have hb := (Finset.mem_filter.mp hR).2 b (by rw [hab]; simp)
          simp [ha, hb] at hcr
    have hall : (EL ∪ ER) ∪ {e1, e2} = Finset.univ := by
      ext e; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hcr : myCrosses U (ends e)
      · exact Or.inr (hUcut ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ e, hcr⟩)
      · left
        obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
        rw [hab, myCrosses_mk] at hcr
        by_cases ha : a ∈ U
        · have hb : b ∈ U := by by_contra hb; exact hcr (Or.inl ⟨ha, hb⟩)
          exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun w hw => by
            rw [hab, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption⟩)
        · have hb : b ∉ U := fun hb => hcr (Or.inr ⟨hb, ha⟩)
          exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun w hw => by
            rw [hab, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption⟩)
    have hc := congrArg Finset.card hall
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_pair he12, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  let addL : ℕ := if u1 = u2 then 0 else 1
  let addR : ℕ := if v1 = v2 then 0 else 1
  have hmL_lt : EL.card + addL < m := by dsimp only [addL]; split_ifs <;> omega
  have hmR_lt : ER.card + addR < m := by dsimp only [addR]; split_ifs <;> omega
  let eqL : EL ≃ Fin EL.card := EL.equivFin
  let eqR : ER ≃ Fin ER.card := ER.equivFin
  let endsL : Fin (EL.card + addL) → Sym2 V := fun i =>
    if h : i.val < EL.card then ends (eqL.symm ⟨i.val, h⟩).1 else s(u1, u2)
  let endsR : Fin (ER.card + addR) → Sym2 V := fun i =>
    if h : i.val < ER.card then ends (eqR.symm ⟨i.val, h⟩).1 else s(v1, v2)
  have hdiagL : ∀ i, ¬ (endsL i).IsDiag := fun i => by
    dsimp only [endsL]; split_ifs with h
    · exact hdiag _
    · have hu12 : u1 ≠ u2 := fun heq => by
        have hi_lt : i.val < EL.card + addL := i.isLt
        have hadd0 : addL = 0 := if_pos heq
        omega
      exact Sym2.mk_isDiag_iff.not.mpr hu12
  have hdiagR : ∀ i, ¬ (endsR i).IsDiag := fun i => by
    dsimp only [endsR]; split_ifs with h
    · exact hdiag _
    · have hv12 : v1 ≠ v2 := fun heq => by
        have hi_lt : i.val < ER.card + addR := i.isLt
        have hadd0 : addR = 0 := if_pos heq
        omega
      exact Sym2.mk_isDiag_iff.not.mpr hv12
  have hUcut_compl : Finset.univ.filter (fun e => myCrosses Uᶜ (ends e)) = {e1, e2} := by
    rw [← hUcut]; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, myCrosses_compl]
  have hEL_eq : ∀ e, e ∈ EL ↔ ∀ w ∈ ends e, w ∈ U := fun e => by
    simp [EL]
  have hER_compl : ∀ e, e ∈ ER ↔ ∀ w ∈ ends e, w ∈ Uᶜ := fun e => by
    simp [ER, Finset.mem_compl]
  have hcutL := side_cut_valid ends hcut U e1 e2 he12 hUcut u1 v1 u2 v2 he1 hu1 hv1 he2 hu2 hv2
    EL hEL_eq (EL.card + addL) endsL (side_ends_match ends EL eqL u1 u2)
  have hcutR := side_cut_valid ends hcut Uᶜ e1 e2 he12 hUcut_compl v1 u1 v2 u2
    (he1.trans Sym2.eq_swap) (Finset.mem_compl.mpr hv1) (fun h => (Finset.mem_compl.mp h) hu1)
    (he2.trans Sym2.eq_swap) (Finset.mem_compl.mpr hv2) (fun h => (Finset.mem_compl.mp h) hu2)
    ER hER_compl (ER.card + addR) endsR (side_ends_match ends ER eqR v1 v2)
  obtain ⟨D1L, D2L, p1L, p2L, covL⟩ := ih (EL.card + addL) hmL_lt endsL hdiagL hcutL
  obtain ⟨D1R, D2R, p1R, p2R, covR⟩ := ih (ER.card + addR) hmR_lt endsR hdiagR hcutR
  have halign : ∃ (D1L' D2L' : Finset (Fin (EL.card + addL)))
      (D1R' D2R' : Finset (Fin (ER.card + addR))) (b1 b2 : Bool),
      (b1 = true ∨ b2 = true) ∧
      (∀ v, Even (D1L'.filter (fun i => v ∈ endsL i)).card) ∧
      (∀ v, Even (D2L'.filter (fun i => v ∈ endsL i)).card) ∧
      (∀ i, i ∈ D1L' ∨ i ∈ D2L') ∧
      (∀ v, Even (D1R'.filter (fun i => v ∈ endsR i)).card) ∧
      (∀ v, Even (D2R'.filter (fun i => v ∈ endsR i)).card) ∧
      (∀ i, i ∈ D1R' ∨ i ∈ D2R') ∧
      (∀ (h : u1 ≠ u2), (⟨EL.card, by dsimp only [addL]; rw [if_neg h]; omega⟩ : Fin (EL.card + addL)) ∈ D1L' ↔ b1 = true) ∧
      (∀ (h : u1 ≠ u2), (⟨EL.card, by dsimp only [addL]; rw [if_neg h]; omega⟩ : Fin (EL.card + addL)) ∈ D2L' ↔ b2 = true) ∧
      (∀ (h : v1 ≠ v2), (⟨ER.card, by dsimp only [addR]; rw [if_neg h]; omega⟩ : Fin (ER.card + addR)) ∈ D1R' ↔ b1 = true) ∧
      (∀ (h : v1 ≠ v2), (⟨ER.card, by dsimp only [addR]; rw [if_neg h]; omega⟩ : Fin (ER.card + addR)) ∈ D2R' ↔ b2 = true) := by
    by_cases hu : u1 = u2
    · by_cases hv : v1 = v2
      · exact ⟨D1L, D2L, D1R, D2R, true, false, Or.inl rfl, p1L, p2L, covL, p1R, p2R, covR,
          fun h => absurd hu h, fun h => absurd hu h, fun h => absurd hv h, fun h => absurd hv h⟩
      · let iR : Fin (ER.card + addR) := ⟨ER.card, by dsimp only [addR]; rw [if_neg hv]; omega⟩
        let b1 := decide (iR ∈ D1R); let b2 := decide (iR ∈ D2R)
        exact ⟨D1L, D2L, D1R, D2R, b1, b2, (covR iR).imp decide_eq_true decide_eq_true,
          p1L, p2L, covL, p1R, p2R, covR, fun h => absurd hu h, fun h => absurd hu h,
          fun _ => by simp [b1, iR], fun _ => by simp [b2, iR]⟩
    · let iL : Fin (EL.card + addL) := ⟨EL.card, by dsimp only [addL]; rw [if_neg hu]; omega⟩
      let b1 := decide (iL ∈ D1L); let b2 := decide (iL ∈ D2L)
      have hb : b1 = true ∨ b2 = true := (covL iL).imp decide_eq_true decide_eq_true
      by_cases hv : v1 = v2
      · exact ⟨D1L, D2L, D1R, D2R, b1, b2, hb, p1L, p2L, covL, p1R, p2R, covR,
          fun _ => by simp [b1, iL], fun _ => by simp [b2, iL],
          fun h => absurd hv h, fun h => absurd hv h⟩
      · let iR : Fin (ER.card + addR) := ⟨ER.card, by dsimp only [addR]; rw [if_neg hv]; omega⟩
        obtain ⟨D1R', D2R', p1R', p2R', covR', hb1R, hb2R⟩ :=
          relabel_flow endsR D1R D2R p1R p2R covR iR b1 b2 hb
        exact ⟨D1L, D2L, D1R', D2R', b1, b2, hb, p1L, p2L, covL, p1R', p2R', covR',
          fun _ => by simp [b1, iL], fun _ => by simp [b2, iL], fun _ => hb1R, fun _ => hb2R⟩
  obtain ⟨D1L', D2L', D1R', D2R', b1, b2, hb, p1L', p2L', covL', p1R', p2R', covR',
    hL1b, hL2b, hR1b, hR2b⟩ := halign
  let liftL (DL : Finset (Fin (EL.card + addL))) : Finset (Fin m) :=
    EL.filter (fun e => ∃ he : e ∈ EL, (⟨(eqL ⟨e, he⟩).val, by omega⟩ : Fin (EL.card + addL)) ∈ DL)
  let liftR (DR : Finset (Fin (ER.card + addR))) : Finset (Fin m) :=
    ER.filter (fun e => ∃ he : e ∈ ER, (⟨(eqR ⟨e, he⟩).val, by omega⟩ : Fin (ER.card + addR)) ∈ DR)
  let cutSet (b : Bool) : Finset (Fin m) := if b = true then {e1, e2} else ∅
  have hlift_even : ∀ (DL : Finset (Fin (EL.card + addL))) (DR : Finset (Fin (ER.card + addR))) (b : Bool),
      (∀ v, Even (DL.filter (fun i => v ∈ endsL i)).card) →
      (∀ v, Even (DR.filter (fun i => v ∈ endsR i)).card) →
      (∀ h : u1 ≠ u2, (⟨EL.card, by dsimp only [addL]; rw [if_neg h]; omega⟩ : Fin (EL.card + addL)) ∈ DL ↔ b = true) →
      (∀ h : v1 ≠ v2, (⟨ER.card, by dsimp only [addR]; rw [if_neg h]; omega⟩ : Fin (ER.card + addR)) ∈ DR ↔ b = true) →
      ∀ v, Even (((liftL DL ∪ liftR DR ∪ cutSet b).filter (fun e => v ∈ ends e)).card) := by
    intro DL DR b pL pR hLb hRb v
    have hd1 : Disjoint (liftL DL) (liftR DR) := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨a, c, hac⟩ : ∃ a c, ends e = s(a, c) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 a (by rw [hac]; simp)
        ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 a (by rw [hac]; simp))
    have hd2 : Disjoint (liftL DL ∪ liftR DR) (cutSet b) := Finset.disjoint_left.mpr fun e h1 h2 => by
      have hmem : e ∈ ({e1, e2} : Finset (Fin m)) := by
        dsimp only [cutSet] at h2; split_ifs at h2
        · exact h2
        · exact absurd h2 (Finset.notMem_empty e)
      have hmem' : e ∈ Finset.univ.filter (fun e => myCrosses U (ends e)) := hUcut.symm ▸ hmem
      have hcr : myCrosses U (ends e) := (Finset.mem_filter.mp hmem').2
      obtain ⟨a, c, hac⟩ : ∃ a c, ends e = s(a, c) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
      rw [hac, myCrosses_mk] at hcr
      rcases Finset.mem_union.mp h1 with hL | hR
      · have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2 a (by rw [hac]; simp)
        have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2 c (by rw [hac]; simp)
        simp [ha, hc] at hcr
      · have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).2 a (by rw [hac]; simp)
        have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).2 c (by rw [hac]; simp)
        simp [ha, hc] at hcr
    rw [Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2),
      Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1)]
    have hdL' : ((liftL DL).filter (fun e => v ∈ ends e)).card +
        (if u1 ≠ u2 ∧ b = true ∧ (v = u1 ∨ v = u2) then 1 else 0) =
        (DL.filter (fun i => v ∈ endsL i)).card :=
      lift_side_deg ends EL eqL u1 u2 DL b hLb v
    have hdR' : ((liftR DR).filter (fun e => v ∈ ends e)).card +
        (if v1 ≠ v2 ∧ b = true ∧ (v = v1 ∨ v = v2) then 1 else 0) =
        (DR.filter (fun i => v ∈ endsR i)).card :=
      lift_side_deg ends ER eqR v1 v2 DR b hRb v
    have hcut_v : ((cutSet b).filter (fun e => v ∈ ends e)).card =
        if b = true then
          (if v = u1 ∨ v = v1 then 1 else 0) + (if v = u2 ∨ v = v2 then 1 else 0)
        else 0 := by
      dsimp only [cutSet]
      by_cases hb' : b = true
      · simp only [if_pos hb']
        rw [Finset.filter_insert, Finset.filter_singleton]
        have h1 : v ∈ ends e1 ↔ v = u1 ∨ v = v1 := by rw [he1, Sym2.mem_iff]
        have h2 : v ∈ ends e2 ↔ v = u2 ∨ v = v2 := by rw [he2, Sym2.mem_iff]
        by_cases c1 : v = u1 ∨ v = v1 <;> by_cases c2 : v = u2 ∨ v = v2 <;> simp [h1, h2, c1, c2, he12]
      · simp [hb']
    have hpL := pL v; have hpR := pR v
    rw [Nat.even_iff] at hpL hpR ⊢
    rw [hcut_v]
    have hu1_v1 : u1 ≠ v1 := fun h => hv1 (h ▸ hu1)
    have hu2_v2 : u2 ≠ v2 := fun h => hv2 (h ▸ hu2)
    by_cases hbt : b = true
    · rw [if_pos hbt]
      have hLU : ((if u1 ≠ u2 ∧ b = true ∧ (v = u1 ∨ v = u2) then 1 else 0) +
          (if v = u1 then 1 else 0) + (if v = u2 then 1 else 0)) % 2 = 0 := by
        by_cases hu : u1 = u2
        · subst hu; by_cases hv' : v = u1 <;> simp [hv']
        · by_cases h1 : v = u1
          · subst h1; simp [hbt, hu]
          · by_cases h2 : v = u2
            · subst h2; simp [hbt, hu, Ne.symm hu]
            · simp [h1, h2]
      have hRU : ((if v1 ≠ v2 ∧ b = true ∧ (v = v1 ∨ v = v2) then 1 else 0) +
          (if v = v1 then 1 else 0) + (if v = v2 then 1 else 0)) % 2 = 0 := by
        by_cases hv : v1 = v2
        · subst hv; by_cases hv' : v = v1 <;> simp [hv']
        · by_cases h1 : v = v1
          · subst h1; simp [hbt, hv]
          · by_cases h2 : v = v2
            · subst h2; simp [hbt, hv, Ne.symm hv]
            · simp [h1, h2]
      have h1eq : (if v = u1 ∨ v = v1 then 1 else 0) = (if v = u1 then 1 else 0) + (if v = v1 then 1 else 0) := by
        by_cases h1 : v = u1
        · subst h1; simp [hu1_v1]
        · by_cases h2 : v = v1
          · subst h2; simp [Ne.symm hu1_v1]
          · simp [h1, h2]
      have h2eq : (if v = u2 ∨ v = v2 then 1 else 0) = (if v = u2 then 1 else 0) + (if v = v2 then 1 else 0) := by
        by_cases h1 : v = u2
        · subst h1; simp [hu2_v2]
        · by_cases h2 : v = v2
          · subst h2; simp [Ne.symm hu2_v2]
          · simp [h1, h2]
      rw [h1eq, h2eq]; omega
    · rw [if_neg hbt, add_zero]
      rw [if_neg (fun h => hbt h.2.1), add_zero] at hdL' hdR'
      omega
  refine ⟨liftL D1L' ∪ liftR D1R' ∪ cutSet b1, liftL D2L' ∪ liftR D2R' ∪ cutSet b2,
    hlift_even D1L' D1R' b1 p1L' p1R' hL1b hR1b,
    hlift_even D2L' D2R' b2 p2L' p2R' hL2b hR2b, fun e => ?_⟩
  by_cases hcr : myCrosses U (ends e)
  · have hmem : e ∈ ({e1, e2} : Finset (Fin m)) := hUcut ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ e, hcr⟩
    rcases hb with hb1 | hb2
    · left; exact Finset.mem_union_right _ (by simp [cutSet, hb1, hmem])
    · right; exact Finset.mem_union_right _ (by simp [cutSet, hb2, hmem])
  · obtain ⟨a, c, hac⟩ : ∃ a c, ends e = s(a, c) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
    rw [hac, myCrosses_mk] at hcr
    by_cases ha : a ∈ U
    · have hc : c ∈ U := by by_contra hc; exact hcr (Or.inl ⟨ha, hc⟩)
      have heEL : e ∈ EL := Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun w hw =>
        (Sym2.mem_iff.mp (hac ▸ hw)).elim (fun h => by rw [h]; exact ha) (fun h => by rw [h]; exact hc)⟩
      rcases covL' ⟨(eqL ⟨e, heEL⟩).val, by omega⟩ with h1 | h2
      · left; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heEL, heEL, h1⟩))
      · right; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heEL, heEL, h2⟩))
    · have hc : c ∉ U := fun hc => hcr (Or.inr ⟨hc, ha⟩)
      have heER : e ∈ ER := Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun w hw =>
        (Sym2.mem_iff.mp (hac ▸ hw)).elim (fun h => by rw [h]; exact ha) (fun h => by rw [h]; exact hc)⟩
      rcases covR' ⟨(eqR ⟨e, heER⟩).val, by omega⟩ with h1 | h2
      · left; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heER, heER, h1⟩))
      · right; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heER, heER, h2⟩))

private lemma jaeger_four_conn {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm0 : m ≠ 0) (ends : Fin m → Sym2 V) (hdiag : ∀ e, ¬ (ends e).IsDiag)
    (hcut : ∀ X : Finset V,
      (Finset.univ.filter (fun e => myCrosses X (ends e))).card ≠ 1 ∧
      (Finset.univ.filter (fun e => myCrosses X (ends e))).card ≠ 3)
    (h0cut : ¬ ∃ U : Finset V,
      (Finset.univ.filter (fun e => myCrosses U (ends e))).card = 0 ∧
      (Finset.univ.filter (fun e => ∀ w ∈ ends e, w ∈ U)).Nonempty ∧
      (Finset.univ.filter (fun e => ∀ w ∈ ends e, w ∉ U)).Nonempty)
    (h2cut : ¬ ∃ U : Finset V, (Finset.univ.filter (fun e => myCrosses U (ends e))).card = 2) :
    ∃ D1 D2 : Finset (Fin m),
      (∀ v, Even (D1.filter (fun e => v ∈ ends e)).card) ∧
      (∀ v, Even (D2.filter (fun e => v ∈ ends e)).card) ∧
      ∀ e, e ∈ D1 ∨ e ∈ D2 := by
  let Wset : Finset V := Finset.univ.filter (fun v => ∃ e : Fin m, v ∈ ends e)
  let W : Type := {v : V // v ∈ Wset}
  have hend_W : ∀ e : Fin m, ∀ w ∈ ends e, w ∈ Wset := fun e w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, e, hw⟩
  let endsW : Fin m → Sym2 W := fun e =>
    s(⟨(ends e).out.1, hend_W e _ (Sym2.out_fst_mem (ends e))⟩,
      ⟨(ends e).out.2, hend_W e _ (Sym2.out_snd_mem (ends e))⟩)
  have hendsW_map : ∀ e : Fin m, (endsW e).map Subtype.val = ends e := fun e => by
    simp [endsW, sym2_out_eq]
  have hmemW : ∀ (e : Fin m) (v : W), v ∈ endsW e ↔ v.1 ∈ ends e := fun e v => by
    rw [← hendsW_map e]
    exact ⟨fun h => Sym2.mem_map.mpr ⟨v, h, rfl⟩, fun h => by
      obtain ⟨x, hx, hxv⟩ := Sym2.mem_map.mp h; exact (Subtype.ext hxv) ▸ hx⟩
  have hdiagW : ∀ e, ¬ (endsW e).IsDiag := fun e hd => by
    dsimp only [endsW] at hd
    have hEq : (ends e).out.1 = (ends e).out.2 := congrArg Subtype.val (Sym2.mk_isDiag_iff.mp hd)
    exact hdiag e ((sym2_out_eq (ends e)) ▸ Sym2.mk_isDiag_iff.mpr hEq)
  have hW2 : 2 ≤ Fintype.card W := by
    let e0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
    obtain ⟨a, b, hab⟩ : ∃ a b, ends e0 = s(a, b) := ⟨_, _, (sym2_out_eq (ends e0)).symm⟩
    have hne : a ≠ b := fun h => hdiag e0 (hab ▸ Sym2.mk_isDiag_iff.mpr h)
    have haW : a ∈ Wset := hend_W e0 a (by rw [hab]; simp)
    have hbW : b ∈ Wset := hend_W e0 b (by rw [hab]; simp)
    have h2 : ({⟨a, haW⟩, ⟨b, hbW⟩} : Finset W).card = 2 :=
      Finset.card_pair (fun h => hne (congrArg Subtype.val h))
    exact h2 ▸ Finset.card_le_univ _
  have h4ec : ∀ U : Finset W, U.Nonempty → U ≠ Finset.univ →
      4 ≤ (Finset.univ.filter (fun e => myCrosses U (endsW e))).card := by
    intro U hUne hUnuniv
    let UV : Finset V := U.image Subtype.val
    have hcross_eq : ∀ e : Fin m, myCrosses U (endsW e) ↔ myCrosses UV (ends e) := fun e => by
      rw [← hendsW_map e]
      obtain ⟨w1, w2, hew⟩ : ∃ w1 w2 : W, endsW e = s(w1, w2) := ⟨_, _, (sym2_out_eq (endsW e)).symm⟩
      rw [hew, Sym2.map_mk, myCrosses_mk, myCrosses_mk]
      have hmem_UV : ∀ w : W, w.1 ∈ UV ↔ w ∈ U := fun w =>
        ⟨fun h => by obtain ⟨z, hz, hzw⟩ := Finset.mem_image.mp h; exact (Subtype.ext hzw) ▸ hz,
         fun h => Finset.mem_image_of_mem Subtype.val h⟩
      simp only [hmem_UV]
    have hcard_eq : (Finset.univ.filter (fun e => myCrosses U (endsW e))).card =
        (Finset.univ.filter (fun e => myCrosses UV (ends e))).card := by
      congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcross_eq]
    rw [hcard_eq]
    have h13 := hcut UV
    have hne2 : (Finset.univ.filter (fun e => myCrosses UV (ends e))).card ≠ 2 := fun h2 => h2cut ⟨UV, h2⟩
    have hne0 : (Finset.univ.filter (fun e => myCrosses UV (ends e))).card ≠ 0 := by
      intro h0; apply h0cut; refine ⟨UV, h0, ?_, ?_⟩
      · obtain ⟨u, huU⟩ := hUne
        obtain ⟨e, heu⟩ := (Finset.mem_filter.mp u.2).2
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩⟩
        obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
        have hnc : ¬ myCrosses UV (ends e) := fun hc => by
          have hpos : 0 < (Finset.univ.filter (fun e => myCrosses UV (ends e))).card :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hc⟩⟩
          omega
        rw [hab, myCrosses_mk] at hnc
        have hu_in : u.1 ∈ UV := Finset.mem_image_of_mem Subtype.val huU
        rw [hab, Sym2.mem_iff] at heu
        rcases heu with ha | hb
        · have haUV : a ∈ UV := ha ▸ hu_in
          have hbUV : b ∈ UV := by by_contra hb; exact hnc (Or.inl ⟨haUV, hb⟩)
          intro w hw; rw [hab, Sym2.mem_iff] at hw; exact hw.elim (· ▸ haUV) (· ▸ hbUV)
        · have hbUV : b ∈ UV := hb ▸ hu_in
          have haUV : a ∈ UV := by by_contra ha; exact hnc (Or.inr ⟨hbUV, ha⟩)
          intro w hw; rw [hab, Sym2.mem_iff] at hw; exact hw.elim (· ▸ haUV) (· ▸ hbUV)
      · obtain ⟨w, hwU⟩ : ∃ w : W, w ∉ U := by
          by_contra h; apply hUnuniv; ext x; simp only [Finset.mem_univ, iff_true]
          by_contra hx; exact h ⟨x, hx⟩
        obtain ⟨e, hew⟩ := (Finset.mem_filter.mp w.2).2
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩⟩
        obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) := ⟨_, _, (sym2_out_eq (ends e)).symm⟩
        have hnc : ¬ myCrosses UV (ends e) := fun hc => by
          have hpos : 0 < (Finset.univ.filter (fun e => myCrosses UV (ends e))).card :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hc⟩⟩
          omega
        rw [hab, myCrosses_mk] at hnc
        have hw_not : w.1 ∉ UV := fun h => by
          obtain ⟨z, hz, hzw⟩ := Finset.mem_image.mp h; exact hwU ((Subtype.ext hzw) ▸ hz)
        rw [hab, Sym2.mem_iff] at hew
        rcases hew with ha | hb
        · have haUV : a ∉ UV := ha ▸ hw_not
          have hbUV : b ∉ UV := fun hb => hnc (Or.inr ⟨hb, haUV⟩)
          intro x hx; rw [hab, Sym2.mem_iff] at hx; exact hx.elim (· ▸ haUV) (· ▸ hbUV)
        · have hbUV : b ∉ UV := hb ▸ hw_not
          have haUV : a ∉ UV := fun ha => hnc (Or.inl ⟨ha, hbUV⟩)
          intro x hx; rw [hab, Sym2.mem_iff] at hx; exact hx.elim (· ▸ haUV) (· ▸ hbUV)
    omega
  obtain ⟨T1, T2, hF1, hF2, hdisj, hc1, hc2⟩ := edmonds_two_trees endsW hdiagW hW2 h4ec
  obtain ⟨D1, D2, p1, p2, hcov⟩ := jaeger_of_two_trees endsW hdiagW T1 T2 hF1 hF2 hdisj hc1 hc2
  refine ⟨D1, D2, ?_, ?_, hcov⟩
  · intro v
    by_cases hv : v ∈ Wset
    · convert p1 ⟨v, hv⟩ using 2; ext e; simp only [Finset.mem_filter, hmemW]
    · have h0 : D1.filter (fun e => v ∈ ends e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro e _ hve; exact hv (hend_W e v hve)
      rw [h0, Finset.card_empty]; exact ⟨0, rfl⟩
  · intro v
    by_cases hv : v ∈ Wset
    · convert p2 ⟨v, hv⟩ using 2; ext e; simp only [Finset.mem_filter, hmemW]
    · have h0 : D2.filter (fun e => v ∈ ends e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro e _ hve; exact hv (hend_W e v hve)
      rw [h0, Finset.card_empty]; exact ⟨0, rfl⟩

private theorem jaeger_fin {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (ends : Fin m → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
      (∀ U : Finset V,
        (Finset.univ.filter (fun e => myCrosses U (ends e))).card ≠ 1 ∧
        (Finset.univ.filter (fun e => myCrosses U (ends e))).card ≠ 3) →
      ∃ D1 D2 : Finset (Fin m),
        (∀ v, Even (D1.filter (fun e => v ∈ ends e)).card) ∧
        (∀ v, Even (D2.filter (fun e => v ∈ ends e)).card) ∧
        ∀ e, e ∈ D1 ∨ e ∈ D2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro ends hdiag hcut
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨∅, ∅, fun _ => by simp, fun _ => by simp, fun e => Fin.elim0 e⟩
    by_cases h0cut : ∃ U : Finset V,
        (Finset.univ.filter (fun e => myCrosses U (ends e))).card = 0 ∧
        (Finset.univ.filter (fun e => ∀ w ∈ ends e, w ∈ U)).Nonempty ∧
        (Finset.univ.filter (fun e => ∀ w ∈ ends e, w ∉ U)).Nonempty
    · obtain ⟨U, hU0, hL, hR⟩ := h0cut
      exact jaeger_zero_cut ends hdiag hcut ih U hU0 hL hR
    by_cases h2cut : ∃ U : Finset V, (Finset.univ.filter (fun e => myCrosses U (ends e))).card = 2
    · obtain ⟨U, hU2⟩ := h2cut
      exact jaeger_two_cut ends hdiag hcut ih U hU2
    exact jaeger_four_conn hm0 ends hdiag hcut h0cut h2cut

end OMA.J4Flow

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro V E _ _ _ _ ends hdiag hcut
  classical
  let eqE : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  let endsF : Fin (Fintype.card E) → Sym2 V := fun i => ends (eqE.symm i)
  have hcutF : ∀ U : Finset V,
      (Finset.univ.filter (fun i => OMA.J4Flow.myCrosses U (endsF i))).card ≠ 1 ∧
      (Finset.univ.filter (fun i => OMA.J4Flow.myCrosses U (endsF i))).card ≠ 3 := by
    intro U
    have hU := hcut U
    have hcard : (Finset.univ.filter (fun i => OMA.J4Flow.myCrosses U (endsF i))).card =
        (Finset.univ.filter (fun e => OMA.J4Flow.myCrosses U (ends e))).card := by
      refine Finset.card_bij (fun i _ => eqE.symm i) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i1 _ i2 _ heq; exact eqE.symm.injective heq
      · intro e he
        refine ⟨eqE e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eqE.symm_apply_apply e⟩
        dsimp only [endsF]; rw [eqE.symm_apply_apply]; exact (Finset.mem_filter.mp he).2
    rw [hcard]
    refine ⟨fun h1 => hU.1 (Eq.trans (by congr 1) h1),
      fun h3 => hU.2 (Eq.trans (by congr 1) h3)⟩
  obtain ⟨D1F, D2F, p1F, p2F, covF⟩ :=
    OMA.J4Flow.jaeger_fin (Fintype.card E) endsF (fun i => hdiag _) hcutF
  let emb : Fin (Fintype.card E) ↪ E := eqE.symm.toEmbedding
  refine ⟨D1F.map emb, D2F.map emb, ?_, ?_, fun e => ?_⟩
  · intro v
    have hc : ((D1F.map emb).filter (fun e => v ∈ ends e)).card =
        (D1F.filter (fun i => v ∈ endsF i)).card := by
      rw [Finset.filter_map, Finset.card_map]; rfl
    rw [hc]; exact p1F v
  · intro v
    have hc : ((D2F.map emb).filter (fun e => v ∈ ends e)).card =
        (D2F.filter (fun i => v ∈ endsF i)).card := by
      rw [Finset.filter_map, Finset.card_map]; rfl
    rw [hc]; exact p2F v
  · rcases covF (eqE e) with h1 | h2
    · left; exact Finset.mem_map.mpr ⟨eqE e, h1, eqE.symm_apply_apply e⟩
    · right; exact Finset.mem_map.mpr ⟨eqE e, h2, eqE.symm_apply_apply e⟩
