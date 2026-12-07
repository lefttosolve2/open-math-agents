import OMAStatements.S_mo_188003
import Mathlib

/-! For the obstruction, compare Simon Henry's dunce-cap example:
https://mathoverflow.net/a/313665. Here the witness is instead the full
nerve of the two-element monoid with zero. Its absorbing element supplies
a simplicial contraction, while a first horn cannot introduce a simplex. -/

open CategoryTheory CategoryTheory.Limits Opposite Simplicial MonoidalCategory
open SSet
universe u
namespace AbsorbingNerve

noncomputable section

abbrev M := WithZero (ULift.{u,0} PUnit.{1})
abbrev C := SingleObj M.{u}
abbrev E := ULift.{u} (Fin 2)
abbrev D := nerve C.{u}

private lemma c_eqToHom {X Y : C.{u}} (h : X = Y) :
    (eqToHom h : M.{u}) = (1 : M.{u}) := by
  cases h
  rfl

private def vertex : D.{u} _⦋0⦌ := ComposableArrows.mk₀ (default : C.{u})

def incl : (Δ[0] : SSet.{u}) ⟶ D := yonedaEquiv.symm vertex

def erase : D.{u} ⟶ Δ[0] := (SSet.stdSimplex.isTerminalObj₀).from _

private def gate {x y : E.{u}} (_ : x ⟶ y) (a : M.{u}) : M.{u} :=
  if x < y then 0 else if x.down = 0 then 1 else a

private def cylinderFunctor : (C.{u} × E.{u}) ⥤ C.{u} where
  obj _ := default
  map f := gate f.2 f.1
  map_id := by
    intro x
    change gate (𝟙 x.2) 1 = 1
    simp [gate]
  map_comp := by
    rintro ⟨_, ⟨x⟩⟩ ⟨_, ⟨y⟩⟩ ⟨_, ⟨z⟩⟩ f g
    have hxy : x ≤ y := leOfHom (X := E.{u}) (x := ULift.up x) (y := ULift.up y) f.2
    have hyz : y ≤ z := leOfHom (X := E.{u}) (x := ULift.up y) (y := ULift.up z) g.2
    have H (a b : M.{u}) :
        (if x < z then 0 else if x = 0 then 1 else b * a) =
          (if y < z then 0 else if y = 0 then 1 else b) *
          (if x < y then 0 else if x = 0 then 1 else a) := by
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
    exact H f.1 g.1

private def joinNerves : D.{u} ⊗ nerve E.{u} ⟶ nerve (C.{u} × E.{u}) where
  app _ := ↾fun p => p.1.prod' p.2
  naturality _ _ _ := rfl

private def cylinderNerveMap : nerve (C.{u} × E.{u}) ⟶ D.{u} where
  app n := ↾fun X => (cylinderFunctor.{u}.mapComposableArrows n.unop.len).obj X
  naturality _ _ _ := rfl

def cylinder : D.{u} ⊗ Δ[1] ⟶ D.{u} :=
  (D ◁ (stdSimplex.isoNerve 1).hom) ≫ joinNerves ≫ cylinderNerveMap

lemma cylinder_one : ι₁ ≫ cylinder.{u} = 𝟙 D.{u} := by
  ext d ar
  rcases d with ⟨⟨n⟩⟩
  apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
  intro i hi
  change i < n at hi
  simp only [SingleObj.comp_as_mul, c_eqToHom]
  let k : Fin (n+1) := ⟨i, by omega⟩
  let l : Fin (n+1) := ⟨i+1, by omega⟩
  let m : k ⟶ l := homOfLE (by exact Nat.le_succ i)
  let z := (stdSimplex.isoNerve.{u} 1).hom.app (op ⦋n⦌) ((ι₁.app (op ⦋n⦌) ar).2)
  change gate (z.map m) (ar.map m) = (1 : M.{u}) * (ar.map m : M.{u}) * (1 : M.{u})
  have hz (t : Fin (n+1)) : (z.obj t).down = 1 := ι₁_app_snd_apply ar t
  have hlt : ¬ z.obj k < z.obj l := by
    change ¬ (z.obj k).down < (z.obj l).down
    simp [hz]
  simp [gate, hlt, hz]

lemma cylinder_zero : ι₀ ≫ cylinder.{u} = erase.{u} ≫ incl := by
  ext d ar
  rcases d with ⟨⟨n⟩⟩
  apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
  intro i hi
  change i < n at hi
  simp only [SingleObj.comp_as_mul, c_eqToHom]
  let k : Fin (n+1) := ⟨i, by omega⟩
  let l : Fin (n+1) := ⟨i+1, by omega⟩
  let m : k ⟶ l := homOfLE (by exact Nat.le_succ i)
  let z := (stdSimplex.isoNerve.{u} 1).hom.app (op ⦋n⦌) ((ι₀.app (op ⦋n⦌) ar).2)
  let f := erase.app (op ⦋n⦌) ar
  change gate (z.map m) (ar.map m) = (incl.app (op ⦋n⦌) f).map m
  have hz (t : Fin (n+1)) : (z.obj t).down = 0 := ι₀_app_snd_apply ar t
  have hlt : ¬ z.obj k < z.obj l := by
    change ¬ (z.obj k).down < (z.obj l).down
    simp [hz]
  simp [gate, hlt, hz]
  obtain ⟨g, hg⟩ := stdSimplex.objEquiv.symm.surjective f
  rw [← hg, incl, yonedaEquiv_symm_app_objEquiv_symm]
  rfl

private def edgeMap {n : ℕ} (a b : Fin (n+1)) (h : a ≤ b) : ⦋1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i = 0 then a else b, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma read_edge {n : ℕ} (g : (Δ[n] : SSet.{u}) ⟶ D)
    (a b : Fin (n+1)) (h : a ≤ b) :
    let x := g.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (edgeMap a b h))
    (x.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) : M.{u}) =
      (yonedaEquiv g).map (homOfLE h) := by
  dsimp only
  conv_lhs => rw [← yonedaEquiv.symm_apply_apply g]
  rw [yonedaEquiv_symm_app_objEquiv_symm]
  rfl

private lemma incl_maps {n : ℕ} (z : (Δ[0] : SSet.{u}) _⦋n⦌)
    {a b : Fin (n+1)} (h : a ≤ b) :
    ((incl.app (op ⦋n⦌) z).map (homOfLE h) : M.{u}) = (1 : M.{u}) := by
  obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective z
  rw [incl, yonedaEquiv_symm_app_objEquiv_symm]
  rfl

private lemma edge_mem_horn_of_omits {n : ℕ} (i j a b : Fin (n+1))
    (hj : j ≠ i) (ha : j ≠ a) (hb : j ≠ b) (h : a ≤ b) :
    stdSimplex.objEquiv.{u}.symm (edgeMap a b h) ∈ Λ[n,i].obj (op ⦋1⦌) := by
  apply (mem_horn_iff_notMem_range _ _).mpr
  refine ⟨j, hj, ?_⟩
  rintro ⟨k, hk⟩
  change (if k = 0 then a else b) = j at hk
  split at hk <;> aesop

private lemma constant_of_horn {n : ℕ} (hn : 2 ≤ n) (i : Fin (n+1))
    (f : (Λ[n,i] : SSet.{u}) ⟶ Δ[0]) (g : (Δ[n] : SSet.{u}) ⟶ D)
    (h : Λ[n,i].ι ≫ g = f ≫ incl) :
    g = stdSimplex.isTerminalObj₀.from _ ≫ incl := by
  let F := yonedaEquiv g
  let F' := yonedaEquiv (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) ≫ incl)
  have he (a b : Fin (n+1)) (hab : a ≤ b)
      (hm : stdSimplex.objEquiv.{u}.symm (edgeMap a b hab) ∈ Λ[n,i].obj (op ⦋1⦌)) :
      (F.map (homOfLE hab) : M.{u}) = (1 : M.{u}) := by
    rw [← read_edge g]
    let z : Λ[n,i].obj (op ⦋1⦌) := ⟨_, hm⟩
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) z
    change g.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (edgeMap a b hab)) =
      incl.app (op ⦋1⦌) (f.app (op ⦋1⦌) z) at he
    rw [he]
    exact incl_maps _ _
  have hF'n : ∀ {a b : Fin (n+1)} (hab : a ≤ b), (F'.map (homOfLE hab) : M.{u}) = (1 : M.{u}) := by
    intro a b hab
    rw [← read_edge (stdSimplex.isTerminalObj₀.from _ ≫ incl)]
    exact incl_maps _ _
  apply SSet.yonedaEquiv.injective
  change F = F'
  apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
  intro j hj
  change j < n at hj
  simp only [SingleObj.comp_as_mul, c_eqToHom]
  let a : Fin (n+1) := ⟨j, by omega⟩
  let b : Fin (n+1) := ⟨j+1, by omega⟩
  have hab : a ≤ b := Nat.le_succ j
  change (F.map (homOfLE hab) : M.{u}) = (F'.map (homOfLE hab) : M.{u})
  rw [hF'n hab]
  by_cases hn' : 2 < n
  · apply he a b hab
    rw [horn_obj_eq_univ i 1 hn']
    trivial
  · have hn2 : n = 2 := by omega
    subst n
    have h01 : (0 : Fin 3) ≤ 1 := by decide
    have h12 : (1 : Fin 3) ≤ 2 := by decide
    have h02 : (0 : Fin 3) ≤ 2 := by decide
    have hc : (F.map (homOfLE h02) : M.{u}) =
        @Mul.mul M.{u} inferInstance (F.map (homOfLE h12)) (F.map (homOfLE h01)) := by
      exact F.map_comp (homOfLE h01) (homOfLE h12)
    have hleft : (F.map (homOfLE h01) : M.{u}) = (1 : M.{u}) := by
      by_cases hi2 : i = 2
      · subst i
        have hv1 := he 1 2 h12 (edge_mem_horn_of_omits 2 0 1 2 (by decide) (by decide) (by decide) h12)
        have hv2 := he 0 2 h02 (edge_mem_horn_of_omits 2 1 0 2 (by decide) (by decide) (by decide) h02)
        rw [hv1, hv2] at hc
        exact (@one_mul M.{u} inferInstance (F.map (homOfLE h01))).symm.trans hc.symm
      · exact he 0 1 h01 (edge_mem_horn_of_omits i 2 0 1 (Ne.symm hi2) (by decide) (by decide) h01)
    have hright : (F.map (homOfLE h12) : M.{u}) = (1 : M.{u}) := by
      by_cases hi0 : i = 0
      · subst i
        have hv2 := he 0 2 h02 (edge_mem_horn_of_omits 0 1 0 2 (by decide) (by decide) (by decide) h02)
        rw [hleft, hv2] at hc
        exact (@mul_one M.{u} inferInstance (F.map (homOfLE h12))).symm.trans hc.symm
      · exact he 1 2 h12 (edge_mem_horn_of_omits i 0 1 2 (Ne.symm hi0) (by decide) (by decide) h12)
    have hj2 : j < 2 := hj
    interval_cases j
    · exact hleft
    · exact hright

private lemma newPoint {X Y Z : SSet.{u}} {p : X ⟶ Y} {k : Y ⟶ Z} [Mono k]
    {n : ℕ} (i : Fin (n + 1)) {f : (Λ[n,i] : SSet) ⟶ X} {g : Δ[n] ⟶ Y}
    (h : IsPushout f Λ[n,i].ι p g) (d : SimplexCategoryᵒᵖ) (x : X.obj d)
    (s : (Δ[n] : SSet.{u}).obj d) (hs : s ∉ Λ[n,i].obj d) :
    (g ≫ k).app d s ≠ (p ≫ k).app d x := by
  intro he
  have hk := (CategoryTheory.mono_iff_injective (k.app d)).mp inferInstance
  have he' : g.app d s = p.app d x := hk he
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  have hh : IsPushout (Λ[n,i].ι.app d) (f.app d) (g.app d) (p.app d) := h.flip.map ev
  have hi : Function.Injective (Λ[n,i].ι.app d) := Subtype.val_injective
  obtain ⟨z, hz, _⟩ :=
    (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit hh.isColimit hi s x).mp he'
  exact hs (hz ▸ z.2)

/-- The categorical obstruction from the very first attachment. -/
lemma noRelativeHornChain {X Y : SSet.{u}} (f : X ⟶ Y) (hnot : ¬ IsIso f)
    (hfirst : ∀ (T : SSet.{u}) (d : X ⟶ T) (k : T ⟶ Y),
      Mono k → SSet.modelCategoryQuillen.J.pushouts d → d ≫ k = f → False) :
    ¬ MorphismProperty.transfiniteCompositions.{u} SSet.modelCategoryQuillen.J.pushouts f := by
  intro hc
  obtain ⟨J, _, _, _, _, ⟨c⟩⟩ := (MorphismProperty.transfiniteCompositions_iff _ _).mp hc
  have hmono : SSet.modelCategoryQuillen.J.pushouts ≤ MorphismProperty.monomorphisms SSet.{u} := by
    intro X Y g hg
    obtain ⟨A, B, l, a, b, hl, hpo⟩ := hg
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hl
    obtain ⟨n, ⟨i⟩⟩ := hl
    apply (NatTrans.mono_iff_mono_app g).mpr
    intro d
    have he := hpo.flip.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
    exact Types.pushoutCocone_inr_mono_of_isColimit he.isColimit
  by_cases hb : IsMax (⊥ : J)
  · have hJ : ∀ a : J, a = ⊥ := fun a => le_antisymm (hb (bot_le : ⊥ ≤ a)) bot_le
    have ht : IsTerminal (⊥ : J) := IsTerminal.ofUniqueHom
      (fun a => homOfLE (by rw [hJ a])) (fun _ _ => Subsingleton.elim _ _)
    let hc' := colimitOfDiagramTerminal ht c.F
    have hIso : IsIso (c.incl.app ⊥) := by
      let e := IsColimit.coconePointUniqueUpToIso hc' c.isColimit
      have he : e.hom = c.incl.app ⊥ := by
        have this := hc'.comp_coconePointUniqueUpToIso_hom c.isColimit (⊥ : J)
        simpa [e, coconeOfDiagramTerminal] using this
      exact he ▸ inferInstanceAs (IsIso e.hom)
    exact hnot (c.fac ▸ inferInstanceAs (IsIso (c.isoBot.inv ≫ c.incl.app ⊥)))
  · let j := Order.succ (⊥ : J)
    let q := c.F.map (homOfLE (Order.le_succ (⊥ : J)))
    let g := c.isoBot.inv ≫ q
    have hq := c.map_mem ⊥ hb
    have hg : SSet.modelCategoryQuillen.J.pushouts g :=
      MorphismProperty.RespectsIso.precomp _ _ _ hq
    have hk : Mono (c.incl.app j) := by
      exact MorphismProperty.transfiniteCompositionsOfShape_le (MorphismProperty.monomorphisms SSet.{u})
        (Set.Ici j) _
        ((c.ici j).ofLE hmono).mem
    apply hfirst _ g (c.incl.app j) hk hg
    dsimp [g, q, j]
    rw [Category.assoc, c.incl.naturality]
    simp



lemma incl_mono : Mono incl.{u} := ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩

lemma incl_not_iso : ¬ IsIso incl.{u} := by
  intro h
  let : IsIso incl.{u} := h
  let t : D.{u} _⦋1⦌ := ComposableArrows.mk₁ (show (default : C.{u}) ⟶ default from (0 : M.{u}))
  have he : Function.Surjective (incl.app (op ⦋1⦌)) :=
    (CategoryTheory.epi_iff_surjective _).1 inferInstance
  obtain ⟨z, hz⟩ := he t
  have h := incl_maps z (show (0 : Fin 2) ≤ 1 by decide)
  rw [hz] at h
  change (0 : M.{u}) = (1 : M.{u}) at h
  exact zero_ne_one h

lemma noFirst (T : SSet.{u}) (d : (Δ[0] : SSet.{u}) ⟶ T) (k : T ⟶ D)
    (hk : Mono k) (hd : modelCategoryQuillen.J.pushouts d) (he : d ≫ k = incl) : False := by
  let : Mono k := hk
  obtain ⟨A, B, l, a, b, hl, hpo⟩ := hd
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hl
  obtain ⟨n, ⟨i⟩⟩ := hl
  have hg : Λ[n+1,i].ι ≫ b ≫ k = a ≫ incl := by
    rw [← Category.assoc, ← hpo.w, Category.assoc, he]
  cases n with
  | zero =>
    let x := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1)
    let s := stdSimplex.obj₀Equiv.{u}.symm i.rev
    have hs : s ∉ Λ[1,i].obj (op ⦋0⦌) := by
      intro hm
      obtain ⟨j, hj, hj'⟩ := (mem_horn_iff_notMem_range s i).mp hm
      have hjr : j = i.rev := by fin_cases i <;> fin_cases j <;> simp_all
      exact hj' ⟨0, by change i.rev = j; exact hjr.symm⟩
    apply newPoint (k := k) i hpo _ x s hs
    exact (CategoryTheory.nerveEquiv (C := C.{u})).injective (Subsingleton.elim _ _)
  | succ n =>
    have hb := constant_of_horn (by omega : 2 ≤ n+1+1) i a (b ≫ k) hg
    let s := stdSimplex.objEquiv.{u}.symm (𝟙 ⦋n+1+1⦌)
    let x := (stdSimplex.isTerminalObj₀.from (Δ[n+1+1] : SSet.{u})).app (op ⦋n+1+1⦌) s
    have hs : s ∉ Λ[n+1+1,i].obj (op ⦋n+1+1⦌) :=
      objEquiv_symm_notMem_horn_of_isIso i (𝟙 _)
    apply newPoint (k := k) i hpo _ x s hs
    rw [hb, he]
    rfl

end
end AbsorbingNerve

namespace AbsorbingNerve

lemma endpoint_anodyne (i : Fin 2) :
    anodyneExtensions (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  have hi : i ≠ i.rev := by fin_cases i <;> decide
  have uniqueFace : ∀ j : Fin 2, j ≠ i.rev → j = i := by
    fin_cases i <;> decide
  have hornFace : Λ[1, i.rev] = stdSimplex.face.{u} {i}ᶜ := by
    refine le_antisymm ?_ (face_le_horn i i.rev hi)
    rw [horn_eq_iSup]
    refine iSup_le (fun ⟨j, hj⟩ => ?_)
    change stdSimplex.face.{u} {j}ᶜ ≤ stdSimplex.face.{u} {i}ᶜ
    rw [uniqueFace j hj]
  have h := anodyneExtensions.horn_ι.{u} (n := 1) i.rev
  rw [hornFace] at h
  simpa only [stdSimplex.faceSingletonComplIso_hom_ι] using
    (anodyneExtensions.cancel_left_of_respectsIso
      (stdSimplex.faceSingletonComplIso.{u} i).hom (stdSimplex.face {i}ᶜ).ι).mpr h

end AbsorbingNerve

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory
open Simplicial SSet


namespace AbsorbingNerve

private abbrev Point := (Δ[0] : SSet.{u})

private lemma whisker_time_zero (X : SSet.{u}) :
    X ◁ (stdSimplex.δ 1 : Point.{u} ⟶ Δ[1]) = fst X Point.{u} ≫ ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const]

private lemma whisker_time_one (X : SSet.{u}) :
    X ◁ (stdSimplex.δ 0 : Point.{u} ⟶ Δ[1]) = fst X Point.{u} ≫ ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const]

/-- A homotopy from a constant map to the identity makes the chosen vertex anodyne. -/
lemma anodyne_of_vertex_contraction {X : SSet.{u}} (i : Point.{u} ⟶ X) [Mono i]
    (r : X ⟶ Point.{u}) (H : X ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ H = r ≫ i) (h₁ : ι₁ ≫ H = 𝟙 X) : anodyneExtensions i := by
  intro E B p hp
  constructor
  intro a b sq
  let d₀ : Point.{u} ⟶ Δ[1] := stdSimplex.δ 1
  let d₁ : Point.{u} ⟶ Δ[1] := stdSimplex.δ 0
  let path : Point.{u} ⊗ Δ[1] ⟶ B := (i ▷ Δ[1]) ≫ H ≫ b
  have h₀b : ι₀ ≫ H ≫ b = r ≫ i ≫ b := by rw [← Category.assoc, h₀, Category.assoc]
  have h₁b : ι₁ ≫ H ≫ b = b := by rw [← Category.assoc, h₁, Category.id_comp]
  have sq₁ : CommSq (fst Point.{u} Point.{u} ≫ a) (Point.{u} ◁ d₁) p path := ⟨by
    simp only [path, d₁, whisker_time_one, Category.assoc, ι₁_comp_assoc, h₁b]
    rw [sq.w]⟩
  let _ : HasLiftingProperty (Point.{u} ◁ d₁) p :=
    (endpoint_anodyne.{u} 0).whiskerLeft Point.{u} p hp
  let k := sq₁.lift
  have hk₁ : (Point.{u} ◁ d₁) ≫ k = fst Point.{u} Point.{u} ≫ a := sq₁.fac_left
  have hkP : k ≫ p = path := sq₁.fac_right
  have hka : (ι₁ : Point.{u} ⟶ _) ≫ k = a := by
    have hh := congrArg (fun t => lift (𝟙 Point.{u}) (𝟙 Point.{u}) ≫ t) hk₁
    simpa only [d₁, whisker_time_one, ← Category.assoc, lift_fst, Category.id_comp] using hh
  have hir : i ≫ r = 𝟙 Point.{u} := stdSimplex.ext₀
  let start : X ⊗ Point.{u} ⟶ E := fst X Point.{u} ≫ r ≫ ι₀ ≫ k
  let push : (curriedTensor SSet.{u}).PushoutObjObj i d₀ := .ofHasPushout _ _ _
  have glue : ((curriedTensor SSet.{u}).map i).app Point.{u} ≫ start =
      ((curriedTensor SSet.{u}).obj Point.{u}).map d₀ ≫ k := by
    change (i ▷ Point.{u}) ≫ start = (Point.{u} ◁ d₀) ≫ k
    simp only [start, d₀, whisker_time_zero, Category.assoc, whiskerRight_fst_assoc]
    rw [← Category.assoc i r, hir, Category.id_comp]
  have startP : start ≫ p = (X ◁ d₀) ≫ H ≫ b := by
    simp only [start, d₀, whisker_time_zero, Category.assoc, hkP, path, ι₀_comp_assoc, h₀b]
    rw [← Category.assoc i r, hir, Category.id_comp]
  let together := push.isPushout.desc start k glue
  have togetherₗ : push.inl ≫ together = start := push.isPushout.inl_desc _ _ _
  have togetherᵣ : push.inr ≫ together = k := push.isPushout.inr_desc _ _ _
  have sq₂ : CommSq together push.ι p (H ≫ b) := ⟨by
    apply push.hom_ext
    · simpa only [← Category.assoc, togetherₗ, push.inl_ι,
        curriedTensor_obj_obj, curriedTensor_obj_map] using startP
    · simpa only [← Category.assoc, togetherᵣ, push.inr_ι, path,
        curriedTensor_obj_obj, curriedTensor_map_app] using hkP⟩
  let _ : HasLiftingProperty push.ι p :=
    anodyneExtensions_pushoutObjObjι push (endpoint_anodyne.{u} 1) p hp
  have hpiece : (i ▷ Δ[1]) ≫ sq₂.lift = k := by
    change ((curriedTensor SSet.{u}).map i).app Δ[1] ≫ sq₂.lift = k
    rw [← push.inr_ι, Category.assoc, sq₂.fac_left, togetherᵣ]
  exact CommSq.HasLift.mk' {
    l := ι₁ ≫ sq₂.lift
    fac_left := by rw [← ι₁_comp_assoc, hpiece, hka]
    fac_right := by simp only [Category.assoc, sq₂.fac_right, h₁b] }

end AbsorbingNerve


namespace AbsorbingNerve

private lemma incl_anodyne : anodyneExtensions incl.{u} := by
  let : Mono incl.{u} := incl_mono
  exact anodyne_of_vertex_contraction incl.{u} erase cylinder cylinder_zero cylinder_one

end AbsorbingNerve

open AbsorbingNerve

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188003.main) := by
  intro h
  exact noRelativeHornChain incl incl_not_iso noFirst (h _ _ incl incl_anodyne)
