import OMAStatements.S_mo_488846

namespace OMA.MO488846Exit

noncomputable section

open CategoryTheory
open scoped unitInterval

universe u v

variable {X : Type u} {P : Type v} [TopologicalSpace X] [PartialOrder P]

variable {label : X → P}

abbrev exitQuotient (label : X → P) : Word label ⥤ Exit label :=
  CategoryTheory.Quotient.functor (ExitRel label)

def exitEdge {a b : Vertex label} (p : a ⟶ b) :
    (exitQuotient label).obj (pointAsWord a) ⟶ (exitQuotient label).obj (pointAsWord b) :=
  (exitQuotient label).map (edge p)

/-- Quotienting respects the actual endpoint-fixed exit homotopies. -/
theorem exitEdge_eq_of_homotopy {a b : Vertex label} (p q : a ⟶ b)
    (H : p.val.Homotopy q.val) (h : ∀ t, Monotone (label ∘ H.eval t)) :
    exitEdge p = exitEdge q :=
  CategoryTheory.Quotient.sound (ExitRel label) (ExitRel.homotopy p q H h)

private theorem word_as_exitEdge {a b : Vertex label} (g : Quiver.Path a b) :
    ∃ p : a ⟶ b, exitEdge p =
      (exitQuotient label).map (show pointAsWord a ⟶ pointAsWord b from g) := by
  induction g with
  | nil =>
    exact ⟨constantPath a,
      CategoryTheory.Quotient.sound (ExitRel label) (ExitRel.constant a)⟩
  | @cons b c g q ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨joinPath p q, ?_⟩
    change exitEdge (joinPath p q) =
      (exitQuotient label).map ((show pointAsWord a ⟶ pointAsWord b from g) ≫ edge q)
    calc
      _ = (exitQuotient label).map (edge p ≫ edge q) :=
        (CategoryTheory.Quotient.sound (ExitRel label) (ExitRel.join p q)).symm
      _ = exitEdge p ≫ exitEdge q := (exitQuotient label).map_comp _ _
      _ = _ := by
        rw [hp]
        exact ((exitQuotient label).map_comp
          (show pointAsWord a ⟶ pointAsWord b from g) (edge q)).symm

/-- Each morphism really is represented by a single continuous exit path. -/
theorem exitEdge_surjective {a b : Vertex label}
    (f : (exitQuotient label).obj (pointAsWord a) ⟶
      (exitQuotient label).obj (pointAsWord b)) :
    ∃ p : a ⟶ b, exitEdge p = f := by
  obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.full_functor (ExitRel label)).map_surjective f
  exact word_as_exitEdge g

private theorem edge_label_le {a b : Vertex label} (p : a ⟶ b) :
    label a.point ≤ label b.point := by
  simpa only [Function.comp_apply, Path.source, Path.target] using
    p.property (unitInterval.nonneg' (t := 1))

private def fiberPath {ℓ : P} {x y : {x : X // label x = ℓ}} (p : Path x y) :
    (Vertex.mk x.val : Vertex label) ⟶ Vertex.mk y.val := by
  refine ⟨p.map continuous_subtype_val, ?_⟩
  intro s t _
  change label (p s).val ≤ label (p t).val
  rw [(p s).property, (p t).property]

private theorem fiber_join {ℓ : P} {x y z : {x : X // label x = ℓ}}
    (p : Path x y) (q : Path y z) :
    joinPath (fiberPath p) (fiberPath q) = fiberPath (p.trans q) := by
  apply Subtype.ext
  exact (p.map_trans q continuous_subtype_val).symm

private theorem fiber_homotopy {ℓ : P} {x y : {x : X // label x = ℓ}}
    {p q : Path x y} (F : p.Homotopy q) :
    exitEdge (fiberPath p) = exitEdge (fiberPath q) := by
  apply CategoryTheory.Quotient.sound
  let incl : C({x : X // label x = ℓ}, X) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ExitRel.homotopy _ _ (F.map incl) ?_
  intro t a b _
  change label (F (t, a)).val ≤ label (F (t, b)).val
  rw [(F (t, a)).property, (F (t, b)).property]

private theorem fiber_inverse_right {ℓ : P} {x y : {x : X // label x = ℓ}} (p : Path x y) :
    exitEdge (fiberPath p) ≫ exitEdge (fiberPath p.symm) = 𝟙 _ := by
  change (exitQuotient label).map (edge (fiberPath p)) ≫
    (exitQuotient label).map (edge (fiberPath p.symm)) = _
  rw [← Functor.map_comp]
  have hj := CategoryTheory.Quotient.sound (ExitRel label)
    (ExitRel.join (label := label) (fiberPath p) (fiberPath p.symm))
  rw [hj]
  change exitEdge (joinPath (fiberPath p) (fiberPath p.symm)) = _
  rw [fiber_join, fiber_homotopy (Path.Homotopy.reflTransSymm p).symm]
  change (exitQuotient label).map (edge (constantPath _)) = _
  rw [CategoryTheory.Quotient.sound (ExitRel label) (ExitRel.constant (label := label) (Vertex.mk x.val))]
  simp [exitQuotient]

private theorem fiber_iso {ℓ : P} {x y : {x : X // label x = ℓ}} (p : Path x y) :
    IsIso (exitEdge (fiberPath p)) := by
  refine ⟨⟨exitEdge (fiberPath p.symm), fiber_inverse_right p, ?_⟩⟩
  simpa only [Path.symm_symm] using fiber_inverse_right p.symm

theorem edge_iso_of_equal_label {a b : Vertex label} (p : a ⟶ b)
    (h : label a.point = label b.point) : IsIso (exitEdge p) := by
  have hp (t : unitInterval) : label (p.val t) = label a.point := by
    apply le_antisymm
    · have ht := p.property (show t ≤ (1 : unitInterval) from t.property.2)
      simpa only [Function.comp_apply, Path.target, ← h] using ht
    · have ht := p.property (show (0 : unitInterval) ≤ t from t.property.1)
      simpa only [Function.comp_apply, Path.source] using ht
  let r : Path (⟨a.point, rfl⟩ : {x : X // label x = label a.point}) ⟨b.point, h.symm⟩ :=
    ⟨⟨fun t => ⟨p.val t, hp t⟩, p.val.continuous.subtype_mk hp⟩,
      Subtype.ext p.val.source, Subtype.ext p.val.target⟩
  have hr : fiberPath r = p := by
    apply Subtype.ext
    ext t
    rfl
  rw [← hr]
  exact fiber_iso r

private theorem word_label_le {a b : Vertex label} (p : pointAsWord a ⟶ pointAsWord b) :
    label a.point ≤ label b.point := by
  change Quiver.Path a b at p
  induction p with
  | nil => exact le_rfl
  | cons p q ih => exact ih.trans (edge_label_le q)

private theorem word_iso_of_equal_label {a b : Vertex label} (p : pointAsWord a ⟶ pointAsWord b)
    (h : label a.point = label b.point) : IsIso ((exitQuotient label).map p) := by
  change Quiver.Path a b at p
  induction p with
  | nil =>
    change IsIso ((exitQuotient label).map (𝟙 (pointAsWord a)))
    exact (exitQuotient label).map_isIso (𝟙 (pointAsWord a))
  | @cons b c p q ih =>
    have hab := word_label_le p
    have hbc := edge_label_le q
    have h₁ : label a.point = label b.point := le_antisymm hab (h ▸ hbc)
    have h₂ : label b.point = label c.point := h₁.symm.trans h
    have hp := ih h₁
    have hq := edge_iso_of_equal_label q h₂
    change IsIso ((exitQuotient label).map (p ≫ edge q))
    let F := exitQuotient label
    have hc := F.map_comp (show pointAsWord a ⟶ pointAsWord b from p) (edge q)
    exact hc.symm ▸ IsIso.comp_isIso' hp hq

/-- Every endomorphism of the exit path category of any poset-labelled space
is invertible. No condition is needed on the local topology of its strata. -/
theorem exits_are_EI (label : X → P) (a : Exit label) (f : a ⟶ a) : IsIso f := by
  cases a with
  | mk x =>
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.full_functor (ExitRel label)).map_surjective f
    change IsIso ((exitQuotient label).map g)
    exact word_iso_of_equal_label g rfl

end
end OMA.MO488846Exit

namespace OMA.MO488846Exit

open CategoryTheory Set
open scoped unitInterval

noncomputable section

universe u v

variable {X : Type u} {P : Type v} [TopologicalSpace X] [PartialOrder P]
variable {label : X → P}

/-- Ordinary exit-path homotopy, with the endpoints fixed and each time slice
nondecreasing in the poset of strata. -/
def DirectedRel {a b : Vertex label} (p q : a ⟶ b) : Prop :=
  ∃ H : p.val.Homotopy q.val, ∀ s, Monotone (label ∘ H.eval s)

private def directedSetoid (a b : Vertex label) : Setoid (a ⟶ b) where
  r := DirectedRel
  iseqv := by
    constructor
    · intro p
      exact ⟨Path.Homotopy.refl p.val, fun _ => p.property⟩
    · rintro p q ⟨H, hH⟩
      refine ⟨H.symm, ?_⟩
      intro s r t hrt
      exact hH (unitInterval.symm s) hrt
    · rintro p q r ⟨H, hH⟩ ⟨K, hK⟩
      refine ⟨H.trans K, ?_⟩
      intro s a b hab
      change label ((H.trans K) (s, a)) ≤ label ((H.trans K) (s, b))
      simp only [Path.Homotopy.trans_apply]
      split_ifs
      · exact hH _ hab
      · exact hK _ hab

private theorem join_rel {a b c : Vertex label} {p p' : a ⟶ b} {q q' : b ⟶ c}
    (hp : DirectedRel p p') (hq : DirectedRel q q') :
    DirectedRel (joinPath p q) (joinPath p' q') := by
  obtain ⟨H, hH⟩ := hp
  obtain ⟨K, hK⟩ := hq
  refine ⟨H.hcomp K, ?_⟩
  intro s r t hrt
  let e : a ⟶ b := ⟨H.eval s, hH s⟩
  let f : b ⟶ c := ⟨K.eval s, hK s⟩
  have he (x : unitInterval) : (H.hcomp K) (s, x) = (joinPath e f).val x := by
    change (H.hcomp K) (s, x) = ((H.eval s).trans (K.eval s)) x
    rw [Path.Homotopy.hcomp_apply, Path.trans_apply]
  change label ((H.hcomp K) (s, r)) ≤ label ((H.hcomp K) (s, t))
  rw [he r, he t]
  exact (joinPath e f).property hrt

private def interpolation (f : unitInterval → unitInterval) (s t : unitInterval) : unitInterval :=
  ⟨unitInterval.symm s * t + s * f t,
    show (unitInterval.symm s : ℝ) • (t : ℝ) + (s : ℝ) • (f t : ℝ) ∈ Set.Icc 0 1 from
      convex_Icc _ _ t.property (f t).property (by unit_interval) (by unit_interval) (by simp)⟩

private theorem interpolation_mono {f : unitInterval → unitInterval} (hf : Monotone f)
    (s : unitInterval) : Monotone (interpolation f s) := by
  intro a b hab
  change (unitInterval.symm s : ℝ) * (a : ℝ) + (s : ℝ) * (f a : ℝ) ≤
    (unitInterval.symm s : ℝ) * (b : ℝ) + (s : ℝ) * (f b : ℝ)
  exact add_le_add (mul_le_mul_of_nonneg_left hab (unitInterval.nonneg _))
    (mul_le_mul_of_nonneg_left (hf hab) (unitInterval.nonneg _))

private theorem refl_reparam_mono :
    Monotone (fun t : unitInterval => (⟨Path.Homotopy.transReflReparamAux t,
      Path.Homotopy.transReflReparamAux_mem_I t⟩ : unitInterval)) := by
  intro a b hab
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  change Path.Homotopy.transReflReparamAux a ≤ Path.Homotopy.transReflReparamAux b
  unfold Path.Homotopy.transReflReparamAux
  split_ifs <;> linarith

private theorem assoc_reparam_mono :
    Monotone (fun t : unitInterval => (⟨Path.Homotopy.transAssocReparamAux t,
      Path.Homotopy.transAssocReparamAux_mem_I t⟩ : unitInterval)) := by
  intro a b hab
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  change Path.Homotopy.transAssocReparamAux a ≤ Path.Homotopy.transAssocReparamAux b
  unfold Path.Homotopy.transAssocReparamAux
  split_ifs <;> linarith

private theorem join_right_identity {a b : Vertex label} (p : a ⟶ b) :
    DirectedRel (joinPath p (constantPath b)) p := by
  refine ⟨Path.Homotopy.transRefl p.val, ?_⟩
  intro s r t hrt
  exact p.property (interpolation_mono refl_reparam_mono (unitInterval.symm s) hrt)

private theorem join_left_identity {a b : Vertex label} (p : a ⟶ b) :
    DirectedRel (joinPath (constantPath a) p) p := by
  refine ⟨Path.Homotopy.reflTrans p.val, ?_⟩
  intro s r t hrt
  exact p.property (unitInterval.strictAnti_symm.antitone
    (interpolation_mono refl_reparam_mono (unitInterval.symm s)
      (unitInterval.strictAnti_symm.antitone hrt)))

private theorem join_assoc {a b c d : Vertex label} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) :
    DirectedRel (joinPath (joinPath p q) r) (joinPath p (joinPath q r)) := by
  refine ⟨Path.Homotopy.transAssoc p.val q.val r.val, ?_⟩
  intro s t₁ t₂ ht
  exact (joinPath p (joinPath q r)).property
    (interpolation_mono assoc_reparam_mono (unitInterval.symm s) ht)

/-- The ordinary exit category, with its homs directly quotiented by
endpoint-fixed homotopies through exit paths. -/
structure DirectExit (label : X → P) where
  vertex : Vertex label

instance (label : X → P) : Category (DirectExit label) where
  Hom a b := _root_.Quotient (directedSetoid a.vertex b.vertex)
  id a := _root_.Quotient.mk _ (constantPath a.vertex)
  comp := _root_.Quotient.map₂ joinPath (fun _ _ hp _ _ hq => join_rel hp hq)
  id_comp := by
    rintro a b ⟨p⟩
    exact _root_.Quotient.sound (join_left_identity p)
  comp_id := by
    rintro a b ⟨p⟩
    exact _root_.Quotient.sound (join_right_identity p)
  assoc := by
    rintro a b c d ⟨p⟩ ⟨q⟩ ⟨r⟩
    exact _root_.Quotient.sound (join_assoc p q r)

private def directEdge {a b : Vertex label} (p : a ⟶ b) :
    (DirectExit.mk a : DirectExit label) ⟶ DirectExit.mk b :=
  _root_.Quotient.mk _ p

private def directPrefunctor (label : X → P) : Vertex label ⥤q DirectExit label where
  obj := DirectExit.mk
  map := directEdge

private abbrev directWord (label : X → P) : Word label ⥤ DirectExit label :=
  Paths.lift (directPrefunctor label)

private theorem directWord_edge {a b : Vertex label} (p : a ⟶ b) :
    (directWord label).map (edge p) = directEdge p :=
  Paths.lift_toPath (directPrefunctor label) p

private def toDirect (label : X → P) : Exit label ⥤ DirectExit label :=
  CategoryTheory.Quotient.lift (ExitRel label) (directWord label) (by
    intro a b p q h
    cases h with
    | constant a =>
      rw [directWord_edge]
      exact ((directWord label).map_id (pointAsWord a)).symm
    | join p q =>
      rw [Functor.map_comp]
      simp only [directWord_edge]
      rfl
    | homotopy p q H hH =>
      rw [directWord_edge, directWord_edge]
      exact _root_.Quotient.sound (show DirectedRel p q from ⟨H, hH⟩))

private theorem toDirect_edge {a b : Vertex label} (p : a ⟶ b) :
    (toDirect label).map (exitEdge p) = directEdge p :=
  directWord_edge p

/-- The presentation identifies paths exactly by exit homotopy, rather than
adding any further equalities of paths. -/
theorem exits_exact {a b : Vertex label} (p q : a ⟶ b) :
    exitEdge p = exitEdge q ↔ DirectedRel p q := by
  constructor
  · intro h
    have hh := congrArg (fun f => (toDirect label).map f) h
    rw [toDirect_edge, toDirect_edge] at hh
    exact _root_.Quotient.exact hh
  · rintro ⟨H, hH⟩
    exact CategoryTheory.Quotient.sound (ExitRel label) (ExitRel.homotopy p q H hH)

end
end OMA.MO488846Exit

open CategoryTheory

namespace OMA.Orbit488846

/-- Every nonempty transitive bundled action is equivariantly isomorphic to
the coset action of the stabilizer of any chosen point. The forward map
is the standard orbit-stabilizer map sending the class of g to g acting on that point. -/
theorem exists_cosetAction_iso {G : Type} [Group G] (A : Action Type G)
    (x : A.V) (htrans : ∀ y z : A.V, ∃ g : G, A.ρ g y = z) :
    ∃ H : Subgroup G, Nonempty (cosetAction H ≅ A) := by
  letI : MulAction G A.V := Action.instMulAction A
  letI : MulAction.IsPretransitive G A.V := ⟨htrans⟩
  let H := MulAction.stabilizer G x
  let f : (G ⧸ H) → A.V := MulAction.ofQuotientStabilizer G x
  have hf : Function.Bijective f := by
    refine ⟨MulAction.injective_ofQuotientStabilizer G x, ?_⟩
    intro y
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    exact ⟨QuotientGroup.mk g, hg⟩
  refine ⟨H, ⟨Action.mkIso (Equiv.ofBijective f hf).toIso ?_⟩⟩
  intro g
  ext a
  exact MulAction.ofQuotientStabilizer_smul G x g a

/-- Translation by −1, acting as a permutation of the integers. -/
def shift : Equiv.Perm ℤ where
  toFun x := x - 1
  invFun x := x + 1
  left_inv x := by
    change x - 1 + 1 = x
    omega
  right_inv x := by
    change x + 1 - 1 = x
    omega

/-- Fix every negative integer pointwise. This is not a normal subgroup. -/
def negFix : Subgroup (Equiv.Perm ℤ) where
  carrier := {f | ∀ x : ℤ, x < 0 → f x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro f g hf hg x hx
    rw [Equiv.Perm.mul_apply, hg x hx, hf x hx]
  inv_mem' := by
    intro f hf x hx
    change f.symm x = x
    apply f.injective
    rw [f.apply_symm_apply, hf x hx]

theorem shift_conjugate_mem (h : Equiv.Perm ℤ) (hh : h ∈ negFix) :
    shift⁻¹ * h * shift ∈ negFix := by
  intro x hx
  change h (x - 1) + 1 = x
  rw [hh (x - 1) (by omega)]
  omega

/-- An equivariant map from the coset space to itself, defined by multiplying
a representative on the right by the shift. -/
def shiftOrbit (a : Equiv.Perm ℤ ⧸ negFix) : Equiv.Perm ℤ ⧸ negFix :=
  Quotient.liftOn' a (fun g => QuotientGroup.mk (g * shift)) (by
    intro x y h
    apply QuotientGroup.eq.mpr
    have hxy : x⁻¹ * y ∈ negFix := QuotientGroup.leftRel_apply.mp h
    have heq : (x * shift)⁻¹ * (y * shift) = shift⁻¹ * (x⁻¹ * y) * shift := by
      group
    rw [heq]
    exact shift_conjugate_mem _ hxy)

@[simp]
theorem shiftOrbit_mk (g : Equiv.Perm ℤ) :
    shiftOrbit (QuotientGroup.mk g) = QuotientGroup.mk (g * shift) :=
  rfl

theorem shiftOrbit_smul (g : Equiv.Perm ℤ) (a : Equiv.Perm ℤ ⧸ negFix) :
    shiftOrbit (g • a) = g • shiftOrbit a := by
  refine QuotientGroup.induction_on a fun h => ?_
  simp only [MulAction.Quotient.smul_mk, smul_eq_mul, shiftOrbit_mk, mul_assoc]

theorem shiftOrbit_not_injective : ¬Function.Injective shiftOrbit := by
  intro hi
  let k : Equiv.Perm ℤ := Equiv.swap (-1) 0
  have hk : k ∉ negFix := by
    intro h
    have hmove : k (-1) = -1 := h (-1) (by omega)
    rw [show k (-1) = 0 from Equiv.swap_apply_left (-1) (0 : ℤ)] at hmove
    omega
  have hconj : shift⁻¹ * k * shift ∈ negFix := by
    intro x hx
    change k (x - 1) + 1 = x
    have heq : k (x - 1) = x - 1 :=
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    rw [heq]
    omega
  have hcollapse :
      shiftOrbit (QuotientGroup.mk 1) = shiftOrbit (QuotientGroup.mk k) := by
    simp only [shiftOrbit_mk, one_mul, QuotientGroup.eq]
    simpa only [mul_assoc] using hconj
  have hequal := QuotientGroup.eq.mp (hi hcollapse)
  exact hk (by simpa using hequal)

def witnessObject : OrbitCategory (Equiv.Perm ℤ) :=
  negFix

def witnessArrow : witnessObject ⟶ witnessObject :=
  InducedCategory.homMk
    { hom := TypeCat.ofHom shiftOrbit
      comm := by
        intro g
        ext a
        exact shiftOrbit_smul g a }

theorem witnessArrow_not_iso : ¬IsIso witnessArrow := by
  intro hi
  let F : OrbitCategory (Equiv.Perm ℤ) ⥤ Type :=
    inducedFunctor cosetAction ⋙ Action.forget Type (Equiv.Perm ℤ)
  have hm : IsIso (F.map witnessArrow) := Functor.map_isIso F _
  change IsIso (TypeCat.ofHom shiftOrbit) at hm
  exact shiftOrbit_not_injective ((bijective_iff_isIso_ofHom shiftOrbit).mpr hm).injective

end OMA.Orbit488846

open CategoryTheory OMA.MO488846Exit OMA.Orbit488846

theorem OMA.solution : type_of% @OMA.S_mo_488846.main := by
  intro X P _ _ label _
  constructor
  intro e
  have : IsIso (e.functor.map witnessArrow) :=
    exits_are_EI label (e.functor.obj witnessObject) _
  exact witnessArrow_not_iso (isIso_of_reflects_iso witnessArrow e.functor)
