import OMAStatements.S_mo_149349
import Mathlib

-- Problem: mo-149349
-- Upstream: https://mathoverflow.net/questions/149349
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet
open scoped SSet.modelCategoryQuillen


namespace OMA.Aux_mo_149349

open OMA.S_mo_149349

private lemma hom_ext {A B : SSet} {g h : A ⟶ B}
    (eq : ∀ d (x : A.obj d), g.app d x = h.app d x) : g = h := by
  apply NatTrans.ext
  funext d
  exact TypeCat.homEquiv.injective (funext (eq d))

private lemma app_natural {A B : SSet} (g : A ⟶ B) {d e : SimplexCategoryᵒᵖ}
    (s : d ⟶ e) (x : A.obj d) :
    g.app e (A.map s x) = B.map s (g.app d x) :=
  ConcreteCategory.congr_hom (g.naturality s) x

private lemma app_eq {A B : SSet} {g h : A ⟶ B} (eq : g = h)
    (d : SimplexCategoryᵒᵖ) (x : A.obj d) : g.app d x = h.app d x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app eq d) x

private def vertexMap (d : SimplexCategoryᵒᵖ) (k : Fin (d.unop.len + 1)) :
    d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop k).op

private lemma label_at_vertex {A : SSet} {L V : Type} (g : A ⟶ tuples L V)
    {d : SimplexCategoryᵒᵖ} (x : A.obj d) (k : Fin (d.unop.len + 1)) :
    (g.app _ (A.map (vertexMap d k) x)).1 = (g.app d x).1 :=
  congrArg Prod.fst (app_natural g (vertexMap d k) x)

private lemma color_at_vertex {A : SSet} {L V : Type} (g : A ⟶ tuples L V)
    {d : SimplexCategoryᵒᵖ} (x : A.obj d) (k : Fin (d.unop.len + 1)) :
    (g.app _ (A.map (vertexMap d k) x)).2 0 = (g.app d x).2 k :=
  congrArg (fun z : (tuples L V) _⦋0⦌ => z.2 0)
    (app_natural g (vertexMap d k) x)

private lemma horn_omits {n : ℕ} (i : Fin (n + 1)) {d : SimplexCategoryᵒᵖ}
    (z : Δ[n].obj d) :
    z ∈ (horn n i).obj d ↔ ∃ j ≠ i, ∀ k, stdSimplex.asOrderHom z k ≠ j := by
  classical
  simp only [mem_horn_iff, ne_eq, Set.eq_univ_iff_forall]
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
  push Not
  constructor
  · rintro ⟨j, h, hj⟩
    exact ⟨j, hj, h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j, h, hj⟩

private def hornVertex {n : ℕ} (i k : Fin (n + 1))
    (hk : stdSimplex.const n k (op ⦋0⦌) ∈ (horn n i).obj (op ⦋0⦌)) :
    (horn n i : SSet) _⦋0⦌ := ⟨stdSimplex.const n k _, hk⟩

private lemma horn_vertex_eq {n : ℕ} {i : Fin (n + 1)} {d : SimplexCategoryᵒᵖ}
    (x : (horn n i : SSet).obj d) (k : Fin (d.unop.len + 1)) :
    ((horn n i : SSet).map (vertexMap d k) x).val =
      stdSimplex.const n (stdSimplex.asOrderHom x.val k) (op ⦋0⦌) := rfl

private lemma horn_vertex_mem {n : ℕ} (i k j : Fin (n + 1)) (hji : j ≠ i)
    (hkj : k ≠ j) : stdSimplex.const n k (op ⦋0⦌) ∈ (horn n i).obj (op ⦋0⦌) :=
  (horn_omits i _).2 ⟨j, hji, fun _ => hkj⟩

private lemma horn_labels {n : ℕ} {i a b j : Fin (n + 1)} (hab : a ≤ b)
    (hji : j ≠ i) (haj : a ≠ j) (hbj : b ≠ j)
    {L V : Type} (u : (horn n i : SSet) ⟶ tuples L V) :
    (u.app _ (hornVertex i a (horn_vertex_mem i a j hji haj))).1 =
    (u.app _ (hornVertex i b (horn_vertex_mem i b j hji hbj))).1 := by
  let e : (horn n i : SSet) _⦋1⦌ := ⟨stdSimplex.edge n a b hab, (horn_omits i _).2
    ⟨j, hji, by
      intro k
      fin_cases k
      · exact haj
      · exact hbj⟩⟩
  have ha : (horn n i : SSet).map (vertexMap (op ⦋1⦌) 0) e =
      hornVertex i a (horn_vertex_mem i a j hji haj) := by
    apply Subtype.ext
    rfl
  have hb : (horn n i : SSet).map (vertexMap (op ⦋1⦌) 1) e =
      hornVertex i b (horn_vertex_mem i b j hji hbj) := by
    apply Subtype.ext
    rfl
  rw [← ha, ← hb, label_at_vertex, label_at_vertex]

private def tupleSimplex {n : ℕ} {L V : Type} (label : L) (colors : Fin (n + 1) → V) :
    Δ[n] ⟶ tuples L V where
  app _ := ↾fun z => (label, colors ∘ stdSimplex.asOrderHom z)
  naturality _ _ _ := rfl

private lemma fill_horn {n : ℕ} {i : Fin (n + 2)} {L V : Type} [Inhabited V]
    (u : (horn (n + 1) i : SSet) ⟶ tuples L V) :
    ∃ a : Δ[n + 1] ⟶ tuples L V, (horn (n + 1) i).ι ≫ a = u := by
  classical
  let pivot := hornVertex i i (horn_vertex_mem i i (i.succAbove 0)
    (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _).symm)
  let colors : Fin (n + 2) → V := fun k =>
    if h : stdSimplex.const (n + 1) k (op ⦋0⦌) ∈ (horn (n + 1) i).obj (op ⦋0⦌)
    then (u.app _ (hornVertex i k h)).2 0 else default
  refine ⟨tupleSimplex (u.app _ pivot).1 colors, hom_ext (fun d x => ?_)⟩
  let k := stdSimplex.asOrderHom x.val 0
  obtain ⟨j, hj, hjx⟩ := (horn_omits i x.val).1 x.property
  have hkj : k ≠ j := hjx 0
  have hv : (horn (n + 1) i : SSet).map (vertexMap d 0) x =
      hornVertex i k (horn_vertex_mem i k j hj hkj) :=
    Subtype.ext (horn_vertex_eq x 0)
  have hl : (u.app _ pivot).1 = (u.app _ (hornVertex i k (horn_vertex_mem i k j hj hkj))).1 := by
    rcases le_total i k with hik | hki
    · exact horn_labels hik hj hj.symm hkj u
    · exact (horn_labels hki hj hkj hj.symm u).symm
  change ((u.app _ pivot).1, colors ∘ stdSimplex.asOrderHom x.val) = u.app d x
  apply Prod.ext
  · exact hl.trans (hv ▸ label_at_vertex u x 0)
  · funext t
    have hm : stdSimplex.const (n + 1) (stdSimplex.asOrderHom x.val t) (op ⦋0⦌) ∈
        (horn (n + 1) i).obj (op ⦋0⦌) :=
      horn_vertex_mem i _ j hj (hjx t)
    have he : (horn (n + 1) i : SSet).map (vertexMap d t) x = hornVertex i _ hm :=
      Subtype.ext (horn_vertex_eq x t)
    change colors (stdSimplex.asOrderHom x.val t) = (u.app d x).2 t
    simpa only [colors, dif_pos hm, ← he] using color_at_vertex u x t

private lemma fibration_of_lifts {A B : SSet} {g : A ⟶ B}
    (lift_horn : ∀ {n : ℕ} {i : Fin (n + 2)}
      (u : (horn (n + 1) i : SSet) ⟶ A) (b : Δ[n + 1] ⟶ B),
      u ≫ g = (horn (n + 1) i).ι ≫ b →
      ∃ a : Δ[n + 1] ⟶ A, (horn (n + 1) i).ι ≫ a = u ∧ a ≫ g = b) :
    Fibration g := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A' B' m hm
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hm
  obtain ⟨n, ⟨i⟩⟩ := hm
  refine ⟨fun {u b} sq => ?_⟩
  obtain ⟨a, ha, hb⟩ := lift_horn u b sq.w
  exact ⟨⟨{ l := a, fac_left := ha, fac_right := hb }⟩⟩

private lemma tuples_kan (L V : Type) [Inhabited V] : KanComplex (tuples L V) :=
  (isFibrant_iff _).2 (fibration_of_lifts fun u _ _ => by
    obtain ⟨a, ha⟩ := fill_horn u
    exact ⟨a, ha, Subsingleton.elim _ _⟩)

private lemma project_fibration : Fibration project := by
  apply fibration_of_lifts
  intro n i u b h
  obtain ⟨a, ha⟩ := fill_horn (u ≫ retract)
  refine ⟨lift a b, ?_, by simp [project]⟩
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Category.assoc, lift_fst, retract] using ha
  · simpa only [Category.assoc, lift_snd, project] using h.symm

private def interpolate {A : SSet} (p q : A ⟶ Y) : A ⊗ Δ[1] ⟶ Y where
  app d := ↾fun x => ((), fun k =>
    if stdSimplex.asOrderHom x.2 k = 0 then (p.app d x.1).2 k else (q.app d x.1).2 k)
  naturality d e s := by
    apply TypeCat.homEquiv.injective
    funext x
    apply Prod.ext (Subsingleton.elim _ _)
    funext k
    have hp := congrArg (fun z : Y.obj e => z.2 k) (app_natural p s x.1)
    have hq := congrArg (fun z : Y.obj e => z.2 k) (app_natural q s x.1)
    change (p.app e (A.map s x.1)).2 k = (p.app d x.1).2 (s.unop.toOrderHom k) at hp
    change (q.app e (A.map s x.1)).2 k = (q.app d x.1).2 (s.unop.toOrderHom k) at hq
    change (if stdSimplex.asOrderHom x.2 (s.unop.toOrderHom k) = 0
      then (p.app e (A.map s x.1)).2 k else (q.app e (A.map s x.1)).2 k) =
      if stdSimplex.asOrderHom x.2 (s.unop.toOrderHom k) = 0
      then (p.app d x.1).2 (s.unop.toOrderHom k) else (q.app d x.1).2 (s.unop.toOrderHom k)
    rw [hp, hq]

private lemma interpolate_zero {A : SSet} (p q : A ⟶ Y) : ι₀ ≫ interpolate p q = p := by
  apply hom_ext
  intro d x
  apply Prod.ext (Subsingleton.elim _ _)
  funext k
  change (if (0 : Fin 2) = 0 then (p.app d x).2 k else (q.app d x).2 k) = (p.app d x).2 k
  rw [if_pos rfl]

private lemma interpolate_one {A : SSet} (p q : A ⟶ Y) : ι₁ ≫ interpolate p q = q := by
  apply hom_ext
  intro d x
  apply Prod.ext (Subsingleton.elim _ _)
  funext k
  change (if (1 : Fin 2) = 0 then (p.app d x).2 k else (q.app d x).2 k) = (q.app d x).2 k
  rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]

private lemma interpolate_rel {A B : SSet} (m : A ⟶ B) (p q : B ⟶ Y) (r : A ⟶ Y)
    (hp : m ≫ p = r) (hq : m ≫ q = r) :
    (m ▷ Δ[1]) ≫ interpolate p q = fst A Δ[1] ≫ r := by
  apply hom_ext
  intro d x
  apply Prod.ext (Subsingleton.elim _ _)
  funext k
  have hp' := congrArg (fun z : Y.obj d => z.2 k) (app_eq hp d x.1)
  have hq' := congrArg (fun z : Y.obj d => z.2 k) (app_eq hq d x.1)
  change (p.app d (m.app d x.1)).2 k = (r.app d x.1).2 k at hp'
  change (q.app d (m.app d x.1)).2 k = (r.app d x.1).2 k at hq'
  change (if stdSimplex.asOrderHom x.2 k = 0
      then (p.app d (m.app d x.1)).2 k else (q.app d (m.app d x.1)).2 k) = (r.app d x.1).2 k
  rw [hp', hq']
  split <;> rfl

private lemma graph_homotopy : Nonempty (Homotopy (retract ≫ graph) (𝟙 E)) := by
  let h := lift (fst E Δ[1] ≫ retract) (interpolate (retract ≫ f) project)
  refine ⟨{ h := h, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · change ι₀ ≫ h = retract ≫ graph
    simp [h, graph, interpolate_zero]
  · change ι₁ ≫ h = 𝟙 E
    simp [h, retract, project, interpolate_one, lift_fst_snd]
  · apply hom_ext
    rintro d ⟨⟨x, hx⟩, t⟩
    exact False.elim hx

private lemma weak_filling : WeakFilling := by
  intro n i u b comm
  obtain ⟨a, ha⟩ := fill_horn u
  refine ⟨a, interpolate (a ≫ f) b, ha, interpolate_zero _ _, interpolate_one _ _, ?_⟩
  exact interpolate_rel _ _ _ (u ≫ f)
    ((Category.assoc _ a f).symm.trans (congrArg (fun t => t ≫ f) ha)) comm.symm

private lemma graph_project : graph ≫ project = f := by simp [graph, project]

private lemma graph_retract : graph ≫ retract = 𝟙 X := by simp [graph, retract]

private def componentLabel : π₀ X → Bool :=
  π₀.lift (fun x => x.1) (fun {_ _} e => by
    have hs := congrArg (fun x : X _⦋0⦌ => x.1) e.src_eq
    have ht := congrArg (fun x : X _⦋0⦌ => x.1) e.tgt_eq
    exact hs.symm.trans ht)

private lemma strict_label (v : (strictFiber : SSet) _⦋0⦌) : v.val.1 = false := by
  have hm : f.app (op ⦋0⦌) v.val ∈ (Subcomplex.ofSimplex base).obj (op ⦋0⦌) := v.property
  obtain ⟨s, hs⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hm
  exact (congrArg (fun y : Y _⦋0⦌ => y.2 0) hs).symm

private lemma comparison_not_surjective : ¬ Function.Surjective (mapπ₀ comparison) := by
  let v : (homotopyFiber : SSet) _⦋0⦌ :=
    ⟨((true, fun _ => false), base), Subcomplex.mem_ofSimplex_obj base⟩
  let r : (homotopyFiber : SSet) ⟶ X := homotopyFiber.ι ≫ retract
  intro surj
  obtain ⟨c, hc⟩ := surj (π₀.mk v)
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  rw [mapπ₀_mk] at hc
  have he := congrArg (fun z => componentLabel (mapπ₀ r z)) hc
  change (retract.app (op ⦋0⦌) (graph.app (op ⦋0⦌) x.val)).1 = true at he
  have hr : retract.app (op ⦋0⦌) (graph.app (op ⦋0⦌) x.val) = x.val :=
    app_eq graph_retract _ x.val
  rw [hr, strict_label x] at he
  exact Bool.noConfusion he

end OMA.Aux_mo_149349

theorem OMA.solution : type_of% @OMA.S_mo_149349.main := by
  open OMA.Aux_mo_149349 in
  exact ⟨tuples_kan Bool Bool, tuples_kan Unit Bool, project_fibration, graph_project,
    graph_retract, graph_homotopy, weak_filling, comparison_not_surjective⟩
