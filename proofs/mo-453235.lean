import OMAStatements.S_mo_453235
import Mathlib

-- Problem: mo-453235
-- Upstream: https://mathoverflow.net/questions/453235
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_453235
open OMA.S_mo_453235

variable {D : SmallCat} {X : SetDiagram D} {I : Type}

theorem comp_refl (p : EltsObj X) : InSameComponent X p p :=
  ⟨.nil p.base, ⟨.nil p.elem⟩⟩

theorem comp_trans_aux {a b c : D.Obj} {x : X.obj a} {y : X.obj b} {v : X.obj c}
    {z : ZigZag D a b} (e : EltsZigZag X z x y)
    (h : InSameComponent X ⟨b,y⟩ ⟨c,v⟩) :
    InSameComponent X ⟨a,x⟩ ⟨c,v⟩ := by
  induction e with
  | nil u => exact h
  | fwd f rest ih =>
    obtain ⟨w, ⟨ew⟩⟩ := ih h
    exact ⟨.fwd f w, ⟨.fwd f ew⟩⟩
  | bwd f u hu rest ih =>
    obtain ⟨w, ⟨ew⟩⟩ := ih h
    exact ⟨.bwd f w, ⟨.bwd f u hu ew⟩⟩

theorem comp_trans {p q r : EltsObj X} (h : InSameComponent X p q)
    (k : InSameComponent X q r) : InSameComponent X p r := by
  obtain ⟨z, ⟨e⟩⟩ := h
  exact comp_trans_aux e k

theorem comp_fwd {a b : D.Obj} (f : D.Hom a b) (x : X.obj a) :
    InSameComponent X ⟨a,x⟩ ⟨b,X.map f x⟩ :=
  ⟨.fwd f (.nil b), ⟨.fwd f (.nil _)⟩⟩

theorem comp_bwd {a b : D.Obj} (f : D.Hom a b) (x : X.obj a) :
    InSameComponent X ⟨b,X.map f x⟩ ⟨a,x⟩ :=
  ⟨.bwd f (.nil a), ⟨.bwd f x rfl (.nil x)⟩⟩

theorem comp_symm_aux {a b : D.Obj} {x : X.obj a} {y : X.obj b}
    {z : ZigZag D a b} (e : EltsZigZag X z x y) :
    InSameComponent X ⟨b,y⟩ ⟨a,x⟩ := by
  induction e with
  | nil u => exact comp_refl _
  | fwd f rest ih => exact comp_trans ih (comp_bwd f _)
  | bwd f u hu rest ih =>
    rw [← hu]
    exact comp_trans ih (comp_fwd f u)

theorem comp_symm {p q : EltsObj X} (h : InSameComponent X p q) :
    InSameComponent X q p := by
  obtain ⟨z, ⟨e⟩⟩ := h
  exact comp_symm_aux e

theorem quot_exact {p q : EltsObj X}
    (h : Quot.mk (InSameComponent X) p = Quot.mk (InSameComponent X) q) :
    InSameComponent X p q := by
  have he := Quot.eq.mp h
  clear h
  induction he with
  | rel _ _ hr => exact hr
  | refl p => exact comp_refl p
  | symm _ _ _ ih => exact comp_symm ih
  | trans _ _ _ _ _ ih ih' => exact comp_trans ih ih'

theorem nil_eq {a : D.Obj} {x y : X.obj a} (e : EltsZigZag X (.nil a) x y) : x = y := by
  cases e
  rfl

theorem assemble {a b : D.Obj} (z : ZigZag D a b) (x : I → X.obj a) (y : I → X.obj b)
    (h : ∀ i, Nonempty (EltsZigZag X z (x i) (y i))) :
    Nonempty (EltsZigZag (powerDiagram X I) z x y) := by
  classical
  induction z with
  | nil a =>
    have he : x = y := funext (fun i => by
      obtain ⟨e⟩ := h i
      exact nil_eq e)
    subst y
    exact ⟨EltsZigZag.nil (X := powerDiagram X I) (a := a) x⟩
  | fwd f z ih =>
    have ht : ∀ i, Nonempty (EltsZigZag X z (X.map f (x i)) (y i)) := by
      intro i
      obtain ⟨e⟩ := h i
      cases e with
      | fwd _ rest => exact ⟨rest⟩
    obtain ⟨e⟩ := ih _ _ ht
    exact ⟨.fwd f e⟩
  | bwd f z ih =>
    have ht : ∀ i, ∃ u, X.map f u = x i ∧ Nonempty (EltsZigZag X z u (y i)) := by
      intro i
      obtain ⟨e⟩ := h i
      cases e with
      | bwd _ u hu rest => exact ⟨u, hu, ⟨rest⟩⟩
    choose u hu he using ht
    obtain ⟨e⟩ := ih u y he
    exact ⟨.bwd f u (funext hu) e⟩

noncomputable def project (i : I) : ∀ {a b : D.Obj} {z : ZigZag D a b}
    {x : (powerDiagram X I).obj a} {y : (powerDiagram X I).obj b},
    EltsZigZag (powerDiagram X I) z x y → EltsZigZag X z (x i) (y i) := by
  intro a b z x y e
  induction e with
  | nil u => exact .nil (u i)
  | fwd f _ ih => exact .fwd f ih
  | bwd f u hu _ ih => exact .bwd f (u i) (congrFun hu i) ih

theorem surj_iff : Function.Surjective (comparisonMap X I) ↔ AKVCondition1 X I := by
  classical
  constructor
  · intro h d x
    obtain ⟨q,hq⟩ := h (fun i => Quot.mk (InSameComponent X) ⟨d i,x i⟩)
    obtain ⟨p,rfl⟩ := Quot.exists_rep q
    refine ⟨p.base,p.elem,fun i => quot_exact ?_⟩
    exact (congrFun hq i).symm
  · intro h f
    have hf : ∀ i, ∃ p : EltsObj X, Quot.mk (InSameComponent X) p = f i :=
      fun i => Quot.exists_rep (f i)
    choose p hp using hf
    obtain ⟨e,y,hy⟩ := h (fun i => (p i).base) (fun i => (p i).elem)
    refine ⟨Quot.mk _ ⟨e,y⟩, funext fun i => ?_⟩
    exact (Quot.sound (hy i)).symm.trans (hp i)

theorem inj_iff : Function.Injective (comparisonMap X I) ↔ AKVCondition2 X I := by
  constructor
  · intro h d d' x x' hx
    have he : comparisonMap X I (Quot.mk _ ⟨d,x⟩) =
        comparisonMap X I (Quot.mk _ ⟨d',x'⟩) :=
      funext fun i => Quot.sound (hx i)
    obtain ⟨z,⟨ez⟩⟩ := quot_exact (h he)
    exact ⟨z,fun i => ⟨project i ez⟩⟩
  · intro h a b
    induction a using Quot.inductionOn with
    | _ p =>
      induction b using Quot.inductionOn with
      | _ q =>
        intro he
        have hx : ∀ i, InSameComponent X ⟨p.base,p.elem i⟩ ⟨q.base,q.elem i⟩ :=
          fun i => quot_exact (congrFun he i)
        obtain ⟨z,hz⟩ := h p.base q.base p.elem q.elem hx
        exact Quot.sound ⟨z,assemble z p.elem q.elem hz⟩

theorem bij_iff : IsBijective (comparisonMap X I) ↔ AKVCondition1 X I ∧ AKVCondition2 X I := by
  unfold IsBijective
  rw [inj_iff,surj_iff,and_comm]


theorem collapse (hf : IsFilteredFor I D) {a b : D.Obj} (z : ZigZag D a b) :
    ∃ (c : D.Obj) (f : D.Hom a c) (g : D.Hom b c),
      ∀ (x : X.obj a) (y : X.obj b), Nonempty (EltsZigZag X z x y) →
        X.map f x = X.map g y := by
  induction z with
  | nil a =>
    refine ⟨a,D.id a,D.id a,fun x y h => ?_⟩
    obtain ⟨e⟩ := h
    rw [nil_eq e]
  | fwd f z ih =>
    obtain ⟨c,g,k,h⟩ := ih
    refine ⟨c,D.comp g f,k,fun x y he => ?_⟩
    obtain ⟨e⟩ := he
    cases e with
    | fwd _ rest =>
      rw [X.map_comp]
      exact h _ _ ⟨rest⟩
  | @bwd a b d f z ih =>
    obtain ⟨c,g,k,h⟩ := ih
    obtain ⟨e,⟨u,v⟩⟩ := hf.bin_cocone a c
    obtain ⟨t,w,hw⟩ := hf.bin_coeq (D.comp u f) (D.comp v g)
    refine ⟨t,D.comp w u,D.comp w (D.comp v k),fun x y he => ?_⟩
    obtain ⟨ez⟩ := he
    cases ez with
    | bwd _ x' hx rest =>
      calc
        X.map (D.comp w u) x =
            X.map w (X.map (D.comp u f) x') := by rw [X.map_comp, X.map_comp, hx]
        _ = X.map w (X.map (D.comp v g) x') := by
          rw [← X.map_comp,hw,X.map_comp]
        _ = X.map w (X.map v (X.map k y)) := by
          rw [X.map_comp,h _ _ ⟨rest⟩]
        _ = X.map (D.comp w (D.comp v k)) y := by rw [X.map_comp, X.map_comp]

theorem cospan_of_component (hf : IsFilteredFor I D) {a b : D.Obj}
    {x : X.obj a} {y : X.obj b} (h : InSameComponent X ⟨a,x⟩ ⟨b,y⟩) :
    ∃ (c : D.Obj) (f : D.Hom a c) (g : D.Hom b c), X.map f x = X.map g y := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨c,f,g,hc⟩ := collapse (X := X) hf z
  exact ⟨c,f,g,hc x y hz⟩

theorem uniform_cospan (hf : IsFilteredFor I D) {a b : D.Obj}
    (x : I → X.obj a) (y : I → X.obj b)
    (h : ∀ i, InSameComponent X ⟨a,x i⟩ ⟨b,y i⟩) :
    ∃ (c : D.Obj) (f : D.Hom a c) (g : D.Hom b c), ∀ i, X.map f (x i) = X.map g (y i) := by
  classical
  by_cases hi : Nonempty I
  · obtain ⟨i₀⟩ := hi
    have h' : ∀ i, ∃ (c : D.Obj) (f : D.Hom a c) (g : D.Hom b c),
        X.map f (x i) = X.map g (y i) := fun i => cospan_of_component hf (h i)
    choose c f g hc using h'
    obtain ⟨e,⟨u⟩⟩ := hf.fam_cocone c
    obtain ⟨t,v,hv⟩ := hf.fam_coeq (fun i => D.comp (u i) (f i))
    obtain ⟨s,w,hw⟩ := hf.fam_coeq (fun i => D.comp v (D.comp (u i) (g i)))
    refine ⟨s,D.comp w (D.comp v (D.comp (u i₀) (f i₀))),
      D.comp w (D.comp v (D.comp (u i₀) (g i₀))),fun i => ?_⟩
    rw [hv i₀ i,hw i₀ i]
    simp only [X.map_comp,hc i]
  · obtain ⟨c,⟨f,g⟩⟩ := hf.bin_cocone a b
    exact ⟨c,f,g,fun i => (hi ⟨i⟩).elim⟩

theorem filtered_one (hf : IsFilteredFor I D) : AKVCondition1 X I := by
  intro d x
  obtain ⟨e,⟨f⟩⟩ := hf.fam_cocone d
  exact ⟨e,fun i => X.map (f i) (x i),fun i => comp_fwd (f i) (x i)⟩

theorem filtered_two (hf : IsFilteredFor I D) : UniformLengthTwoZigZag X I := by
  intro a b x y h
  obtain ⟨c,f,g,hc⟩ := uniform_cospan hf x y h
  refine ⟨.fwd f (.bwd g (.nil b)),by exact Nat.le_refl 2,fun i => ?_⟩
  exact ⟨.fwd f (.bwd g (y i) (hc i).symm (.nil (y i)))⟩

theorem filtered_bij (hf : IsFilteredFor I D) : IsBijective (comparisonMap X I) := by
  apply bij_iff.mpr
  refine ⟨filtered_one hf,fun a b x y h => ?_⟩
  obtain ⟨z,_,hz⟩ := filtered_two hf a b x y h
  exact ⟨z,hz⟩


theorem nat_filtered (n : Nat) : IsFilteredFor (Fin n) natPosetCat := by
  constructor
  · exact ⟨(0 : Nat)⟩
  · intro a b
    change Nat at a b
    exact ⟨Nat.max a b,⟨⟨le_max_left a b⟩,⟨le_max_right a b⟩⟩⟩
  · intro a b f g
    exact ⟨b,natPosetCat.id b,rfl⟩
  · intro f
    change Fin n → Nat at f
    refine ⟨(Finset.univ.sup f : Nat),⟨fun i => ⟨?_⟩⟩⟩
    exact Finset.le_sup (Finset.mem_univ i)
  · intro a b u
    exact ⟨b,natPosetCat.id b,fun _ _ => rfl⟩

theorem trunc_to_zero (a x : Nat) :
    InSameComponent truncSubDiagram ⟨a,x⟩ ⟨(0 : Nat),(0 : Nat)⟩ := by
  have f : natPosetCat.Hom a (a+x) := ⟨by omega⟩
  have g : natPosetCat.Hom (0 : Nat) (a+x) := ⟨by omega⟩
  have h : truncSubDiagram.map g (0 : Nat) = truncSubDiagram.map f x := by
    change 0 - (a+x-0) = x - (a+x-a)
    omega
  change ∃ z : ZigZag natPosetCat a (0 : Nat), Nonempty (EltsZigZag truncSubDiagram z x (0 : Nat))
  refine ⟨.fwd f (.bwd g (ZigZag.nil (D := natPosetCat) (0 : Nat))), ?_⟩
  exact ⟨.fwd f (.bwd g (0 : Nat) h (EltsZigZag.nil (X := truncSubDiagram) (a := (0 : Nat)) (0 : Nat)))⟩

theorem trunc_one : AKVCondition1 truncSubDiagram Nat := by
  intro d x
  exact ⟨(0 : Nat),fun _ => (0 : Nat),fun i => trunc_to_zero (d i) (x i)⟩

theorem trunc_not_two : ¬ AKVCondition2 truncSubDiagram Nat := by
  intro h
  obtain ⟨z,hz⟩ := h (0 : Nat) (0 : Nat) (fun i => i) (fun _ => (0 : Nat)) (fun i => trunc_to_zero 0 i)
  obtain ⟨c,f,g,hc⟩ := collapse (X := truncSubDiagram) (nat_filtered 0) z
  change Nat at c
  have hbad := hc (c+1) (0 : Nat) (hz (c+1))
  change c+1-(c-0) = 0-(c-0) at hbad
  omega

end OMA.Aux_mo_453235

open OMA.S_mo_453235 OMA.Aux_mo_453235 in
theorem OMA.solution : type_of% @OMA.S_mo_453235.main := by
  refine ⟨fun D X I => surj_iff,fun D X I => inj_iff,fun D X I => bij_iff,
    fun D X I h => ⟨filtered_two h,filtered_bij h⟩, ?_⟩
  refine ⟨fun n X => filtered_bij (nat_filtered n),
    trunc_one,surj_iff.mpr trunc_one,trunc_not_two,?_,?_⟩
  · exact fun h => trunc_not_two (inj_iff.mp h)
  · exact fun h => trunc_not_two (inj_iff.mp h.1)
