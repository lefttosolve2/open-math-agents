import OMAStatements.S_mo_149349

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet OMA.S_mo_149349
open scoped SSet.modelCategoryQuillen

namespace OMA.P_mo_149349

lemma pointwise {A B : SSet} {p q : A ⟶ B}
    (h : ∀ d (x : A.obj d), p.app d x = q.app d x) : p = q := by
  apply NatTrans.ext
  funext d
  apply TypeCat.homEquiv.injective
  exact funext (h d)

def vertex {A : SSet} {d : SimplexCategoryᵒᵖ} (x : A.obj d)
    (k : Fin (d.unop.len + 1)) : A _⦋0⦌ :=
  A.map (SimplexCategory.const ⦋0⦌ d.unop k).op x

lemma vertex_natural {A B : SSet} (p : A ⟶ B) {d : SimplexCategoryᵒᵖ}
    (x : A.obj d) (k : Fin (d.unop.len + 1)) :
    p.app _ (vertex x k) = vertex (p.app d x) k :=
  ConcreteCategory.congr_hom (p.naturality _) x

lemma vertex_std {n : ℕ} {d : SimplexCategoryᵒᵖ} (x : Δ[n].obj d)
    (k : Fin (d.unop.len + 1)) :
    vertex x k = stdSimplex.const n (stdSimplex.asOrderHom x k) _ := by
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext_zero_left
  rfl

lemma const_mem {n : ℕ} {i j k : Fin (n + 2)} (hji : j ≠ i) (hjk : j ≠ k) :
    stdSimplex.const (n + 1) k (op ⦋0⦌) ∈ Λ[n + 1, i].obj (op ⦋0⦌) := by
  apply (mem_horn_iff_notMem_range _ _).2
  exact ⟨j, hji, fun ⟨_, h⟩ => hjk h.symm⟩

lemma hornFill {L V : Type} [Inhabited V] {n : ℕ} {i : Fin (n + 2)}
    (u : (Λ[n + 1, i] : SSet) ⟶ tuples L V) :
    ∃ a : Δ[n + 1] ⟶ tuples L V, Λ[n + 1, i].ι ≫ a = u := by
  classical
  obtain ⟨j, hj⟩ := exists_ne i
  let c : (Λ[n + 1, i] : SSet) _⦋0⦌ :=
    ⟨stdSimplex.const (n + 1) i _, const_mem hj hj⟩
  let val (k : Fin (n + 2)) : V :=
    if h : stdSimplex.const (n + 1) k (op ⦋0⦌) ∈ Λ[n + 1, i].obj (op ⦋0⦌)
    then (u.app _ ⟨_, h⟩).2 0 else default
  refine ⟨yonedaEquiv.symm ((u.app _ c).1, val), pointwise ?_⟩
  intro d x
  have hv (k : Fin (d.unop.len + 1)) :
      (vertex x k).val = stdSimplex.const (n + 1) (stdSimplex.asOrderHom x.val k) _ :=
    vertex_std x.val k
  have hl (w : (Λ[n + 1, i] : SSet) _⦋0⦌) : (u.app _ w).1 = (u.app _ c).1 := by
    let k := stdSimplex.asOrderHom w.val 0
    have hw : w.val = stdSimplex.const (n + 1) k _ := by
      apply stdSimplex.objEquiv.injective
      exact SimplexCategory.Hom.ext_zero_left _ _
    obtain ⟨l, hli, hlk⟩ := (mem_horn_iff_notMem_range w.val i).1 w.2
    have hlk' : l ≠ k := fun h => hlk ⟨0, h.symm⟩
    suffices edge : ∀ (a b : Fin (n + 2)) (hab : a ≤ b) (ha : l ≠ a) (hb : l ≠ b),
        (u.app _ ⟨stdSimplex.const (n + 1) a _, const_mem hli ha⟩).1 =
        (u.app _ ⟨stdSimplex.const (n + 1) b _, const_mem hli hb⟩).1 by
      have he : w = ⟨stdSimplex.const (n + 1) k _, const_mem hli hlk'⟩ :=
        Subtype.ext hw
      rw [he]
      rcases le_total k i with h | h
      · exact edge k i h hlk' hli
      · exact (edge i k h hli hlk').symm
    intro a b hab ha hb
    let s : Δ[n + 1] _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a b hab)
    let e : (Λ[n + 1, i] : SSet) _⦋1⦌ := ⟨s, (mem_horn_iff_notMem_range s i).2
      ⟨l, hli, by rintro ⟨m, hm⟩; fin_cases m; exact ha hm.symm; exact hb hm.symm⟩⟩
    have e₀ : vertex e 0 = ⟨_, const_mem hli ha⟩ := Subtype.ext (vertex_std s 0)
    have e₁ : vertex e 1 = ⟨_, const_mem hli hb⟩ := Subtype.ext (vertex_std s 1)
    rw [← e₀, ← e₁, vertex_natural, vertex_natural]
    rfl
  change ((u.app _ c).1, val ∘ stdSimplex.asOrderHom x.val) = u.app d x
  apply Prod.ext
  · exact (hl (vertex x 0)).symm.trans (congrArg Prod.fst (vertex_natural u x 0))
  · funext k
    have hm := (vertex x k).property
    rw [hv k] at hm
    have he : vertex x k = ⟨_, hm⟩ := Subtype.ext (hv k)
    change val (stdSimplex.asOrderHom x.val k) = (u.app _ x).2 k
    simp only [val, dif_pos hm, ← he]
    exact congrArg (fun z => z.2 0) (vertex_natural u x k)

lemma kanTuples (L V : Type) [Inhabited V] : KanComplex (tuples L V) := by
  apply KanComplex.iff.2
  intro n i g hg
  obtain ⟨a, ha⟩ := hornFill hg.desc
  refine ⟨a, fun j hj => ?_⟩
  rw [← horn.ι_ι i j hj, Category.assoc, ha]
  exact hg.ι_desc j hj

def mix {A : SSet} (p q : A ⟶ Y) : A ⊗ Δ[1] ⟶ Y where
  app d := ↾fun x => ((), fun k => if stdSimplex.asOrderHom x.2 k = 0
    then (p.app d x.1).2 k else (q.app d x.1).2 k)
  naturality d e g := by
    apply TypeCat.homEquiv.injective
    funext x
    apply congrArg (Prod.mk ())
    funext k
    have hp := ConcreteCategory.congr_hom (p.naturality g) x.1
    have hq := ConcreteCategory.congr_hom (q.naturality g) x.1
    change p.app e (A.map g x.1) = ((), _) at hp
    change q.app e (A.map g x.1) = ((), _) at hq
    change (if _ then (p.app e (A.map g x.1)).2 k else (q.app e (A.map g x.1)).2 k) = _
    rw [hp, hq]
    rfl

lemma mix_zero {A : SSet} (p q : A ⟶ Y) : ι₀ ≫ mix p q = p := by
  apply pointwise
  intro d x
  apply Prod.ext (Subsingleton.elim _ _)
  funext k
  change (if (0 : Fin 2) = 0 then (p.app d x).2 k else (q.app d x).2 k) = _
  simp

lemma mix_one {A : SSet} (p q : A ⟶ Y) : ι₁ ≫ mix p q = q := by
  apply pointwise
  intro d x
  apply Prod.ext (Subsingleton.elim _ _)
  funext k
  change (if (1 : Fin 2) = 0 then (p.app d x).2 k else (q.app d x).2 k) = _
  simp

lemma mix_rel {A B : SSet} (g : B ⟶ A) (p q : A ⟶ Y) (h : g ≫ p = g ≫ q) :
    g ▷ Δ[1] ≫ mix p q = fst B Δ[1] ≫ g ≫ p := by
  apply pointwise
  intro d x
  apply Prod.ext (Subsingleton.elim _ _)
  funext k
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app h d) x.1
  change p.app d (g.app d x.1) = q.app d (g.app d x.1) at hx
  change (if _ then (p.app d (g.app d x.1)).2 k else (q.app d (g.app d x.1)).2 k) = _
  rw [← hx]
  split <;> rfl

lemma weak : WeakFilling := by
  intro n i u b h
  obtain ⟨a, ha⟩ := hornFill u
  refine ⟨a, mix (a ≫ f) b, ha, mix_zero _ _, mix_one _ _, ?_⟩
  rw [mix_rel _ _ _ (by rw [← Category.assoc, ha, h]), ← Category.assoc Λ[n + 1, i].ι, ha]

lemma project_fibration [KanComplex X] : Fibration project := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B g hg
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hg
  obtain ⟨n, ⟨i⟩⟩ := hg
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨a, ha⟩ := hornFill (t ≫ retract)
  refine ⟨⟨{ l := lift a b, fac_left := ?_, fac_right := by simp [project] }⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · simpa [retract] using ha
  · simpa [project] using sq.w.symm

lemma graph_homotopy : Nonempty (Homotopy (retract ≫ graph) (𝟙 E)) := by
  refine ⟨{ h := lift (fst E Δ[1] ≫ retract) (mix (retract ≫ f) project)
            h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · change ι₀ ≫ _ = retract ≫ graph
    apply CartesianMonoidalCategory.hom_ext
    · simp [graph, retract]
    · simp [graph, project, mix_zero, Category.assoc]
  · change ι₁ ≫ _ = 𝟙 E
    apply CartesianMonoidalCategory.hom_ext
    · simp [retract]
    · simp [project, mix_one, Category.assoc]
  · apply pointwise
    intro d x
    exact False.elim x.1.2

lemma no_surj : ¬ Function.Surjective (mapπ₀ comparison) := by
  let label : π₀ (homotopyFiber : SSet) → Bool :=
    π₀.lift (fun x => x.val.1.1) (by
      intro x y e
      exact (congrArg (fun z => z.val.1.1) e.src_eq).symm.trans
        (congrArg (fun z => z.val.1.1) e.tgt_eq))
  let w : (homotopyFiber : SSet) _⦋0⦌ :=
    ⟨((true, fun _ => false), base), Subcomplex.mem_ofSimplex_obj base⟩
  intro h
  obtain ⟨c, hc⟩ := h (π₀.mk w)
  obtain ⟨v, rfl⟩ := π₀.mk_surjective c
  rw [mapπ₀_mk] at hc
  have he := congrArg label hc
  change v.val.1 = true at he
  have hm : f.app _ v.val ∈ (Subcomplex.ofSimplex base).obj (op ⦋0⦌) := v.2
  obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hm
  have hz := congrArg (fun z => z.2 0) hg
  change false = v.val.1 at hz
  exact Bool.noConfusion (hz.trans he)

end OMA.P_mo_149349

open OMA.P_mo_149349

theorem OMA.solution : type_of% @OMA.S_mo_149349.main := by
  letI : KanComplex X := kanTuples Bool Bool
  exact ⟨inferInstance, kanTuples Unit Bool, project_fibration, by simp [graph, project],
    by simp [graph, retract], graph_homotopy, weak, no_surj⟩
