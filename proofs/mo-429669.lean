import OMAStatements.S_mo_429669

open CategoryTheory OMA.S_mo_429669
namespace OMA.Counter

abbrev Edge (V : Type) [Quiver.{0} V] := Σ a : V, Σ b : V, a ⟶ b

def codeP {V : Type} [Quiver.{0} V] {a b : V} (p : Quiver.Path a b) : List (Edge V) :=
  match p with
  | .nil => []
  | .cons p f => ⟨_, _, f⟩ :: codeP p

lemma codeP_inj {V : Type} [Quiver.{0} V] {a b : V} (p : Quiver.Path a b) :
    ∀ q : Quiver.Path a b, codeP p = codeP q → p = q := by
  induction p with
  | nil => intro q; cases q <;> simp [codeP]
  | @cons b c p f ih =>
    intro q
    cases q with
    | @cons d _ q g =>
      intro h
      obtain ⟨he, hp⟩ := List.cons.inj h
      have eq : b = d := congrArg Sigma.fst he
      subst d
      have he' : f = g := by simpa using he
      rw [ih q hp, he']
    | nil => simp [codeP]

lemma countBound (K : Type*) (V : Type) [Field K] [Countable K] [Quiver.{0} V] [Fintype V]
    (hf : ∀ a b : V, Finite (a ⟶ b)) (I : TwoSidedIdeal (PathAlgebra K V)) :
    Countable (BoundQuiverAlgebra K V I) := by
  have : ∀ a b : V, Countable (Quiver.Path a b) := fun a b =>
    Function.Injective.countable (f := @codeP V _ a b) (fun p q => codeP_inj p q)
  have : Countable (AllPaths V) := by unfold AllPaths; infer_instance
  have : Countable (FreeAlgebra K (AllPaths V)) := by
    apply Cardinal.mk_le_aleph0_iff.mp
    apply (FreeAlgebra.cardinalMk_le_max_lift K (AllPaths V)).trans
    apply sup_le _ le_rfl
    apply sup_le <;> apply Cardinal.lift_le_aleph0.mpr <;> exact Cardinal.mk_le_aleph0_iff.mpr inferInstance
  have : Countable (PathAlgebra K V) := (RingQuot.mkRingHom_surjective _).countable
  exact (RingQuot.mkRingHom_surjective _).countable

lemma countAC (F : Type*) [Field F] [Countable F] : Countable (AlgebraicClosure F) := by
  have h := Algebraic.countable F (AlgebraicClosure F)
  rwa [show {x : AlgebraicClosure F | IsAlgebraic F x} = Set.univ from
    Set.eq_univ_of_forall (Algebra.IsAlgebraic.isAlgebraic), Set.countable_univ_iff] at h

universe u v

lemma sepReg (B : Type u) [Ring B] : IsSeparator (ModuleCat.of B (ULift.{v} B)) := by
  rw [isSeparator_def]
  intro X Y f g h
  ext x
  let φ : ModuleCat.of B (ULift.{v} B) ⟶ X := ModuleCat.ofHom
    ((LinearMap.toSpanSingleton B X x).comp ULift.moduleEquiv.toLinearMap)
  have eq := congrArg (fun ψ : ModuleCat.of B (ULift.{v} B) ⟶ Y => ψ.hom (ULift.up 1)) (h φ)
  simpa [φ] using eq

lemma countEndReg (B : Type u) [Ring B] [Countable B] :
    Countable (End (ModuleCat.of B (ULift.{v} B))) := by
  apply Function.Injective.countable (f := fun f : End (ModuleCat.of B (ULift.{v} B)) => (f.hom (ULift.up 1)).down)
  intro f g h
  have eq : f.hom (ULift.up 1) = g.hom (ULift.up 1) := ULift.ext _ _ h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  have hx : ULift.up x = x • (ULift.up 1 : ULift.{v} B) := by change ULift.up x = ULift.up (x * 1); rw [mul_one]
  rw [hx, map_smul, map_smul, eq]

lemma countMorita (K : Type*) (R : Type u) (B : Type v) [Field K] [CommRing R] [Ring B] [Algebra K R] [Algebra K B]
    [Countable B] (h : IsMoritaEquivalent K R B) : Countable R := by
  obtain ⟨e⟩ := h.cond
  let T := ModuleCat.of B (ULift.{u} B)
  let M := e.eqv.inverse.obj T
  have hM : IsSeparator M := (sepReg B).of_equivalence e.eqv.symm
  have : Countable (T ⟶ T) := countEndReg B
  have : Countable (End M) := (e.eqv.inverse.map_surjective (X := T) (Y := T)).countable
  let μ (X : ModuleCat.{max u v} R) (a : R) : End X := ModuleCat.ofHom (a • (LinearMap.id : X →ₗ[R] X))
  apply Function.Injective.countable (f := μ M)
  intro a b hab
  let N := ModuleCat.of R (ULift.{v} R)
  have eq : μ N a = μ N b := by
    apply hM.def
    intro g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change a • g.hom x = b • g.hom x
    rw [← map_smul, ← map_smul]
    exact congrArg g.hom (congrArg (fun f : End M => f.hom x) hab)
  have hh := congrArg (fun f : End N => (f.hom (ULift.up 1)).down) eq
  change a * 1 = b * 1 at hh
  simpa using hh

lemma notAll : ¬ (∀ (G : Type u) [Group G] (K : Type v) [Field K] [IsAlgClosed K],
      HasSignedPresentation K (fun A [Ring A] [Algebra K A] => IsMoritaEquivalent K (MonoidAlgebra K G) A)) := by
  classical
  intro h
  let G := ULift.{u} (Multiplicative ℝ)
  let K := AlgebraicClosure (ULift.{v} ℚ)
  have hs := h G K
  obtain ⟨V, Q, fV, hf, S, _, _, hM⟩ := hs
  letI : Quiver V := Q
  letI : Fintype V := fV
  let I := TwoSidedIdeal.span (pathCombination K V '' S)
  have : Countable K := countAC _
  have := countBound K V hf I
  have := countMorita K (MonoidAlgebra K G) (BoundQuiverAlgebra K V I) hM
  have : Countable G := (MonoidAlgebra.of_injective (R := K) (M := G)).countable
  exact not_countable (α := ℝ) (Function.Injective.countable (f := (ULift.up : Multiplicative ℝ → G)) ULift.up_injective)

end OMA.Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429669.main) := by
  intro h
  exact OMA.Counter.notAll h.2