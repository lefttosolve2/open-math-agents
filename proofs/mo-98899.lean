import OMAStatements.S_mo_98899
import Mathlib
open OMA.S_mo_98899

private theorem path_preserves {V : Type} (r : V → V → Prop) (P : V → Prop)
    (hs : ∀ a b, r a b → P a → P b)
    {u v : V} (h : Relation.ReflTransGen r u v) (hu : P u) : P v := by
  induction h with
  | refl => exact hu
  | tail _ hab ih => exact hs _ _ hab ih

private theorem cross_of_path {V : Type} [Fintype V] [DecidableEq V]
    (T : Finset (V × V)) (hc : UndirConnected T) (X : Finset V)
    (hn : X.Nonempty) (hp : X ≠ Finset.univ) :
    ∃ e ∈ T, (e.1 ∈ X ∧ e.2 ∉ X) ∨ (e.1 ∉ X ∧ e.2 ∈ X) := by
  by_contra hnone
  push_neg at hnone
  obtain ⟨u, hu⟩ := hn
  have hv : ∃ v : V, v ∉ X := by
    by_contra h
    push_neg at h
    apply hp
    exact Finset.eq_univ_of_forall h
  obtain ⟨v,hv⟩ := hv
  have hpres : ∀ a b : V, ((a,b) ∈ T ∨ (b,a) ∈ T) → a ∈ X → b ∈ X := by
    intro a b hab ha
    rcases hab with hab | hab
    · exact (hnone (a,b) hab).1 ha
    · by_contra hb
      exact ((hnone (b,a) hab).2 hb) ha
  exact hv (path_preserves _ (fun x => x ∈ X) hpres (hc u v) hu)

private theorem directed_cross_of_path {V : Type} [Fintype V] [DecidableEq V]
    (E T : Finset (V × V))
    (hc : StrongAfterReversing E T) (X : Finset V)
    (hn : X.Nonempty) (hp : X ≠ Finset.univ) :
    ∃ (a b : V), a ∈ X ∧ b ∉ X ∧
        (((a,b) ∈ E ∧ (a,b) ∉ T) ∨ (b,a) ∈ T) := by
  by_contra hnone
  push_neg at hnone
  obtain ⟨u, hu⟩ := hn
  have hv : ∃ v : V, v ∉ X := by
    by_contra h
    push_neg at h
    apply hp
    exact Finset.eq_univ_of_forall h
  obtain ⟨v,hv⟩ := hv
  have hpres : ∀ a b : V, (((a,b) ∈ E ∧ (a,b) ∉ T) ∨ (b,a) ∈ T) →
      a ∈ X → b ∈ X := by
    intro a b hab ha
    by_contra hb
    obtain ⟨he, ht⟩ := hnone a b ha hb
    rcases hab with ⟨habE,habT⟩ | habT
    · exact habT (he habE)
    · exact ht habT
  exact hv (path_preserves _ (fun x => x ∈ X) hpres (hc u v) hu)

private def witnessE : Finset (Fin 5 × Fin 5) :=
    {(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,0),(4,0)}

private def tree1 : Finset (Fin 5 × Fin 5) :=
    {(0,1),(0,2),(1,3),(2,4)}
private def tree2 : Finset (Fin 5 × Fin 5) := witnessE \ tree1

private def Cut (c : Fin 5 → Bool) : Finset (Fin 5) :=
  Finset.univ.filter (fun v => c v = true)

private def TreeCuts (T : Finset (Fin 5 × Fin 5)) : Prop :=
  ∀ c : Fin 5 → Bool, (∃ v, c v = true) → (∃ v, c v = false) →
    ∃ e ∈ T, c e.1 ≠ c e.2

private def HasOutgoing (E T : Finset (Fin 5 × Fin 5)) : Prop :=
  ∀ c : Fin 5 → Bool, (∃ v, c v = true) → (∃ v, c v = false) →
    ∃ a b : Fin 5, c a = true ∧ c b = false ∧
      (((a,b) ∈ E ∧ (a,b) ∉ T) ∨ (b,a) ∈ T)

private def edge : Fin 8 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,0),(4,0)]

private def selected (f : Fin 8 → Bool) : Finset (Fin 5 × Fin 5) :=
  ((Finset.univ : Finset (Fin 8)).filter (fun i => f i = true)).image edge

private theorem edge_surj :
  witnessE = (Finset.univ : Finset (Fin 8)).image edge := by
  decide

private theorem represent (T : Finset (Fin 5 × Fin 5))
  (hsub : T ⊆ witnessE) :
    ∃ f : Fin 8 → Bool, selected f = T := by
  let f : Fin 8 → Bool := fun i => decide (edge i ∈ T)
  refine ⟨f, ?_⟩
  unfold selected
  ext e
  constructor
  · intro he
    obtain ⟨i,hi,hie⟩ := Finset.mem_image.mp he
    have himem : edge i ∈ T := by
      exact decide_eq_true_iff.mp (Finset.mem_filter.mp hi).2
    simpa [hie] using himem
  · intro he
    have heE : e ∈ (Finset.univ : Finset (Fin 8)).image edge := by
      rw [← edge_surj]
      exact hsub he
    obtain ⟨i,hi,hie⟩ := Finset.mem_image.mp heE
    apply Finset.mem_image.mpr
    refine ⟨i, ?_, hie⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ i, ?_⟩
    exact decide_eq_true (by simpa [hie] using he)

private theorem conn1 : UndirConnected tree1 := by
  let R : Fin 5 → Fin 5 → Prop := fun a b => (a,b) ∈ tree1 ∨ (b,a) ∈ tree1
  have hto : ∀ v : Fin 5, Relation.ReflTransGen R 0 v := by
    intro v
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact (Relation.ReflTransGen.single (show R 0 1 from by decide))
    · exact (Relation.ReflTransGen.single (show R 0 2 from by decide))
    · exact ((Relation.ReflTransGen.single (show R 0 1 from by decide)).trans (Relation.ReflTransGen.single (show R 1 3 from by decide)))
    · exact ((Relation.ReflTransGen.single (show R 0 2 from by decide)).trans (Relation.ReflTransGen.single (show R 2 4 from by decide)))
  have hfrom : ∀ u : Fin 5, Relation.ReflTransGen R u 0 := by
    intro u
    fin_cases u
    · exact Relation.ReflTransGen.refl
    · exact (Relation.ReflTransGen.single (show R 1 0 from by decide))
    · exact (Relation.ReflTransGen.single (show R 2 0 from by decide))
    · exact ((Relation.ReflTransGen.single (show R 3 1 from by decide)).trans (Relation.ReflTransGen.single (show R 1 0 from by decide)))
    · exact ((Relation.ReflTransGen.single (show R 4 2 from by decide)).trans (Relation.ReflTransGen.single (show R 2 0 from by decide)))
  intro u v
  exact (hfrom u).trans (hto v)

private theorem conn2 : UndirConnected tree2 := by
  let R : Fin 5 → Fin 5 → Prop := fun a b => (a,b) ∈ tree2 ∨ (b,a) ∈ tree2
  have hto : ∀ v : Fin 5, Relation.ReflTransGen R 0 v := by
    intro v
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact ((Relation.ReflTransGen.single (show R 0 4 from by decide)).trans (Relation.ReflTransGen.single (show R 4 1 from by decide)))
    · exact ((Relation.ReflTransGen.single (show R 0 3 from by decide)).trans (Relation.ReflTransGen.single (show R 3 2 from by decide)))
    · exact (Relation.ReflTransGen.single (show R 0 3 from by decide))
    · exact (Relation.ReflTransGen.single (show R 0 4 from by decide))
  have hfrom : ∀ u : Fin 5, Relation.ReflTransGen R u 0 := by
    intro u
    fin_cases u
    · exact Relation.ReflTransGen.refl
    · exact ((Relation.ReflTransGen.single (show R 1 4 from by decide)).trans (Relation.ReflTransGen.single (show R 4 0 from by decide)))
    · exact ((Relation.ReflTransGen.single (show R 2 3 from by decide)).trans (Relation.ReflTransGen.single (show R 3 0 from by decide)))
    · exact (Relation.ReflTransGen.single (show R 3 0 from by decide))
    · exact (Relation.ReflTransGen.single (show R 4 0 from by decide))
  intro u v
  exact (hfrom u).trans (hto v)

private theorem witness_decomp :
  (∃ T₁ T₂ : Finset (Fin 5 × Fin 5),
    Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = witnessE ∧
    IsSpanningTree T₁ ∧ IsSpanningTree T₂) := by
  refine ⟨tree1, tree2, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · exact ⟨conn1, by decide⟩
  · exact ⟨conn2, by decide⟩

private theorem witness_no_cuts :
  ¬ ∃ X : Finset (Fin 5),
    (witnessE.filter (fun e => e.1 ∈ X ∧ e.2 ∉ X)).card = 1 ∧
    (witnessE.filter (fun e => e.1 ∉ X ∧ e.2 ∈ X)).card = 1 := by
  have hcomp : ∀ c : Fin 5 → Bool,
    ¬ ((witnessE.filter (fun e => e.1 ∈ Cut c ∧ e.2 ∉ Cut c)).card = 1 ∧
      (witnessE.filter (fun e => e.1 ∉ Cut c ∧ e.2 ∈ Cut c)).card = 1) := by
    decide
  intro ⟨X,hX⟩
  let c : Fin 5 → Bool := fun v => decide (v ∈ X)
  have heq : Cut c = X := by
    ext v
    simp [Cut,c]
  have hbad := hcomp c
  rw [heq] at hbad
  exact hbad hX

private theorem tree_cuts (T : Finset (Fin 5 × Fin 5))
  (h : IsSpanningTree T) : TreeCuts T := by
  intro c hx hy
  let X : Finset (Fin 5) := Cut c
  have hX : X.Nonempty := by
    obtain ⟨v,hv⟩ := hx
    exact ⟨v, by simp [X,Cut,hv]⟩
  have hXne : X ≠ Finset.univ := by
    obtain ⟨v,hv⟩ := hy
    intro heq
    have hm : v ∈ X := by rw [heq]; simp
    have hcv : c v = true := by simpa [X,Cut] using hm
    rw [hv] at hcv
    cases hcv
  obtain ⟨e,he,hcross⟩ := cross_of_path T h.1 X hX hXne
  refine ⟨e,he,?_⟩
  rcases hcross with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hca : c e.1 = true := by simpa [X,Cut] using ha
    have hcb : c e.2 = false := by
      cases hh : c e.2 <;> simp [X,Cut,hh] at hb ⊢
    simp [hca,hcb]
  · have hca : c e.1 = false := by
      cases hh : c e.1 <;> simp [X,Cut,hh] at ha ⊢
    have hcb : c e.2 = true := by simpa [X,Cut] using hb
    simp [hca,hcb]

private theorem strong_outgoing (T : Finset (Fin 5 × Fin 5))
  (h : StrongAfterReversing witnessE T) : HasOutgoing witnessE T := by
  intro c hx hy
  let X : Finset (Fin 5) := Cut c
  have hX : X.Nonempty := by
    obtain ⟨v,hv⟩ := hx
    exact ⟨v, by simp [X,Cut,hv]⟩
  have hXne : X ≠ Finset.univ := by
    obtain ⟨v,hv⟩ := hy
    intro heq
    have hm : v ∈ X := by rw [heq]; simp
    have hcv : c v = true := by simpa [X,Cut] using hm
    rw [hv] at hcv
    cases hcv
  obtain ⟨a,b,ha,hb,hab⟩ := directed_cross_of_path witnessE T h X hX hXne
  refine ⟨a,b,?_,?_,hab⟩
  · simpa [X,Cut] using ha
  · cases hh : c b <;> simp [X,Cut,hh] at hb ⊢

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem finite_bad :
 ∀ T ⊆ witnessE, TreeCuts T →
 TreeCuts (witnessE \ T) → ¬ HasOutgoing witnessE T := by
  have hcomp : ∀ f : Fin 8 → Bool,
      TreeCuts (selected f) → TreeCuts (witnessE \ selected f) →
        ¬ HasOutgoing witnessE (selected f) := by
    letI : DecidablePred (fun f : Fin 8 → Bool => TreeCuts (selected f)) :=
      fun f => by unfold TreeCuts; infer_instance
    letI : DecidablePred (fun f : Fin 8 → Bool => TreeCuts (witnessE \ selected f)) :=
      fun f => by unfold TreeCuts; infer_instance
    letI : DecidablePred (fun f : Fin 8 → Bool => HasOutgoing witnessE (selected f)) :=
      fun f => by unfold HasOutgoing; infer_instance
    decide
  intro T hsub h1 h2
  obtain ⟨f,heq⟩ := represent T hsub
  have hbad := hcomp f
  rw [heq] at hbad
  exact hbad h1 h2


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_98899.main) := by
  intro hmain
  have h := hmain (Fin 5) witnessE witness_decomp witness_no_cuts
  obtain ⟨T, hsub, htree, htree2, hstrong⟩ := h
  have hbad : ¬ HasOutgoing witnessE T :=
    finite_bad T hsub (tree_cuts T htree)
      (tree_cuts (witnessE \ T) htree2)
  exact hbad (strong_outgoing T hstrong)
