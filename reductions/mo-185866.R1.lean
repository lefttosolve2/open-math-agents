import OMAStatements.S_mo_185866

/-!
For centerless, directly indecomposable factors, the images of the two source
factors under each projected automorphism form a direct decomposition of the
target factor. Consequently an automorphism is coordinatewise or interchanges
the two factors. The coordinatewise subgroup has finite index, and taking
normal cores extends separation in it to separation in the whole group.
-/

namespace OMA.R_mo_185866_R1

open OMA.S_mo_185866

/-- An internal direct decomposition of `G` must have a trivial factor. -/
private abbrev DirectlyIndecomposable (G : Type) [Group G] : Prop :=
  ∀ H K : Subgroup G, Disjoint H K →
    (∀ x ∈ H, ∀ y ∈ K, Commute x y) →
    (∀ z : G, ∃ x ∈ H, ∃ y ∈ K, x * y = z) → H = ⊥ ∨ K = ⊥

private theorem map_kills_factor {A B G : Type} [Group A] [Group B] [Group G]
    (hZ : Subgroup.center G = ⊥) (hI : DirectlyIndecomposable G)
    (f : A × B →* G) (surj : Function.Surjective f) :
    (∀ a : A, f (a, 1) = 1) ∨ (∀ b : B, f (1, b) = 1) := by
  let H := (f.comp (MonoidHom.inl A B)).range
  let K := (f.comp (MonoidHom.inr A B)).range
  have product (a : A) (b : B) : f (a, 1) * f (1, b) = f (a, b) := by
    rw [← map_mul]
    simp
  have commute : ∀ x ∈ H, ∀ y ∈ K, Commute x y := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact (show Commute ((a, 1) : A × B) (1, b) by simp [Commute, SemiconjBy]).map f
  have split (z : G) : ∃ x ∈ H, ∃ y ∈ K, x * y = z := by
    obtain ⟨⟨a, b⟩, rfl⟩ := surj z
    exact ⟨f (a, 1), ⟨a, rfl⟩, f (1, b), ⟨b, rfl⟩, product a b⟩
  have disj : Disjoint H K := by
    rw [disjoint_iff_inf_le]
    intro z hz
    have hz' : z ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr (fun g => by
      obtain ⟨x, hx, y, hy, rfl⟩ := split g
      calc
        (x * y) * z = x * (y * z) := mul_assoc ..
        _ = x * (z * y) := congrArg (x * ·) (commute z hz.1 y hy).eq.symm
        _ = (x * z) * y := (mul_assoc ..).symm
        _ = (z * x) * y := congrArg (· * y) (commute x hx z hz.2).eq
        _ = z * (x * y) := mul_assoc ..)
    simpa only [hZ] using hz'
  rcases hI H K disj commute split with h | h
  · left
    intro a
    have hm : f (a, 1) ∈ H := ⟨a, rfl⟩
    simpa [h] using hm
  · right
    intro b
    have hm : f (1, b) ∈ K := ⟨b, rfl⟩
    simpa [h] using hm

private theorem equiv_of_diagonal {A B C D : Type} [Group A] [Group B] [Group C] [Group D]
    (φ : A × B ≃* C × D) (hC : ∀ b : B, (φ (1, b)).1 = 1)
    (hD : ∀ a : A, (φ (a, 1)).2 = 1) : ∃ f : A ≃* C, ∃ g : B ≃* D, φ = f.prodCongr g := by
  let f : A →* C := (MonoidHom.fst C D).comp (φ.toMonoidHom.comp (MonoidHom.inl A B))
  let g : B →* D := (MonoidHom.snd C D).comp (φ.toMonoidHom.comp (MonoidHom.inr A B))
  have app (a : A) (b : B) : φ (a, b) = (f a, g b) := by
    calc
      φ (a, b) = φ (a, 1) * φ (1, b) := by rw [← map_mul]; simp
      _ = (f a, g b) := by
        apply Prod.ext
        · change f a * (φ (1, b)).1 = f a
          rw [hC, mul_one]
        · change (φ (a, 1)).2 * g b = g b
          rw [hD, one_mul]
  have hf : Function.Bijective f := by
    constructor
    · intro a a' he
      have eq : φ (a, 1) = φ (a', 1) := by rw [app, app, he]
      exact congrArg Prod.fst (φ.injective eq)
    · intro c
      obtain ⟨⟨a, b⟩, he⟩ := φ.surjective (c, 1)
      rw [app] at he
      exact ⟨a, congrArg Prod.fst he⟩
  have hg : Function.Bijective g := by
    constructor
    · intro b b' he
      have eq : φ (1, b) = φ (1, b') := by rw [app, app, he]
      exact congrArg Prod.snd (φ.injective eq)
    · intro d
      obtain ⟨⟨a, b⟩, he⟩ := φ.surjective (1, d)
      rw [app] at he
      exact ⟨b, congrArg Prod.snd he⟩
  refine ⟨MulEquiv.ofBijective f hf, MulEquiv.ofBijective g hg, ?_⟩
  exact MulEquiv.ext fun x => app x.1 x.2

private def coordinate {A B : Type} [Group A] [Group B] :
    MulAut A × MulAut B →* MulAut (A × B) where
  toFun p := p.1.prodCongr p.2
  map_one' := MulEquiv.ext fun _ => rfl
  map_mul' _ _ := MulEquiv.ext fun _ => rfl

private theorem coordinate_injective {A B : Type} [Group A] [Group B] :
    Function.Injective (coordinate (A := A) (B := B)) := by
  intro p q h
  apply Prod.ext
  · exact MulEquiv.ext fun a => congrArg (fun e : MulAut (A × B) => (e (a, 1)).1) h
  · exact MulEquiv.ext fun b => congrArg (fun e : MulAut (A × B) => (e (1, b)).2) h

private theorem coordinate_conj {A B : Type} [Group A] [Group B] (x : A × B) :
    coordinate (MulAut.conj x.1, MulAut.conj x.2) = MulAut.conj x := by
  exact MulEquiv.ext fun _ => rfl

private theorem coordinate_or_swap {A B : Type} [Group A] [Group B]
    (hAZ : Subgroup.center A = ⊥) (hBZ : Subgroup.center B = ⊥)
    (hAI : DirectlyIndecomposable A) (hBI : DirectlyIndecomposable B)
    (φ : MulAut (A × B)) : φ ∈ coordinate.range ∨
      ∃ f : A ≃* B, ∃ g : B ≃* A, ∀ a b, φ (a, b) = (g b, f a) := by
  have hA := map_kills_factor hAZ hAI ((MonoidHom.fst A B).comp φ.toMonoidHom)
    (show Function.Surjective (fun x => (φ x).1) from fun a => by
      obtain ⟨x, hx⟩ := φ.surjective (a, 1)
      exact ⟨x, congrArg Prod.fst hx⟩)
  have hB := map_kills_factor hBZ hBI ((MonoidHom.snd A B).comp φ.toMonoidHom)
    (show Function.Surjective (fun x => (φ x).2) from fun b => by
      obtain ⟨x, hx⟩ := φ.surjective (1, b)
      exact ⟨x, congrArg Prod.snd hx⟩)
  have diag (hC : ∀ b : B, (φ (1, b)).1 = 1) (hD : ∀ a : A, (φ (a, 1)).2 = 1) :
      φ ∈ coordinate.range := by
    obtain ⟨f, g, h⟩ := equiv_of_diagonal φ hC hD
    exact ⟨(f, g), h.symm⟩
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · left
    refine diag ?_ hB
    intro b
    have all (a : A) : a = 1 := by
      have h : φ (a, 1) = φ (1, 1) := by
        rw [show ((1, 1) : A × B) = 1 from rfl, map_one]
        exact Prod.ext (hA a) (hB a)
      exact congrArg Prod.fst (φ.injective h)
    exact all _
  · right
    obtain ⟨f, g, h⟩ := equiv_of_diagonal (φ.trans MulEquiv.prodComm) hB hA
    refine ⟨f, g, fun a b => ?_⟩
    have hh := DFunLike.congr_fun h (a, b)
    exact Prod.ext (congrArg Prod.snd hh) (congrArg Prod.fst hh)
  · exact Or.inl (diag hA hB)
  · left
    refine diag hA ?_
    intro a
    have all (b : B) : b = 1 := by
      have h : φ (1, b) = φ (1, 1) := by
        rw [show ((1, 1) : A × B) = 1 from rfl, map_one]
        exact Prod.ext (hA b) (hB b)
      exact congrArg Prod.snd (φ.injective h)
    exact all _

private theorem finiteIndex_coordinate {A B : Type} [Group A] [Group B]
    (hAZ : Subgroup.center A = ⊥) (hBZ : Subgroup.center B = ⊥)
    (hAI : DirectlyIndecomposable A) (hBI : DirectlyIndecomposable B) :
    (coordinate (A := A) (B := B)).range.FiniteIndex := by
  let K := (coordinate (A := A) (B := B)).range
  have shape := coordinate_or_swap hAZ hBZ hAI hBI
  by_cases hs : ∃ ψ : MulAut (A × B), ∃ f : A ≃* B, ∃ g : B ≃* A,
      ∀ a b, ψ (a, b) = (g b, f a)
  · obtain ⟨ψ, f, g, hψ⟩ := hs
    let reps : Bool → (MulAut (A × B) ⧸ K) := fun b =>
      if b then QuotientGroup.mk ψ⁻¹ else QuotientGroup.mk 1
    have onto : Function.Surjective reps := by
      intro q
      obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective q
      rcases shape φ with hφ | ⟨f', g', hφ⟩
      · refine ⟨false, QuotientGroup.eq.mpr ?_⟩
        rwa [inv_one, one_mul]
      · refine ⟨true, QuotientGroup.eq.mpr ?_⟩
        have hp : ψ * φ = coordinate (f'.trans g, g'.trans f) := by
          apply MulEquiv.ext
          rintro ⟨a, b⟩
          change ψ (φ (a, b)) = (g (f' a), f (g' b))
          rw [hφ, hψ]
        change (ψ⁻¹)⁻¹ * φ ∈ K
        rw [inv_inv, hp]
        exact ⟨_, rfl⟩
    let := Finite.of_surjective reps onto
    exact Subgroup.finiteIndex_of_finite_quotient
  · have eq : K = ⊤ := by
      apply top_unique
      intro φ _
      rcases shape φ with h | ⟨f, g, h⟩
      · exact h
      · exact (hs ⟨φ, f, g, h⟩).elim
    change K.FiniteIndex
    rw [eq]
    infer_instance

private theorem inner_normal (G : Type) [Group G] : (MulAut.conj : G →* MulAut G).range.Normal := by
  constructor
  rintro _ ⟨x, rfl⟩ e
  refine ⟨e x, MulEquiv.ext fun y => ?_⟩
  change e x * y * (e x)⁻¹ = e (x * e⁻¹ y * x⁻¹)
  simp

/-- Outer residual finiteness passes to the product of centerless directly indecomposable groups. -/
theorem out_residually_finite_centerless_indecomposable {A B : Type} [Group A] [Group B]
    (hAZ : Subgroup.center A = ⊥) (hBZ : Subgroup.center B = ⊥)
    (hAI : DirectlyIndecomposable A) (hBI : DirectlyIndecomposable B)
    (hA : OutResiduallyFinite A) (hB : OutResiduallyFinite B) : OutResiduallyFinite (A × B) := by
  classical
  let F := coordinate (A := A) (B := B)
  let K := F.range
  let Inn := (MulAut.conj : A × B →* MulAut (A × B)).range
  let : Inn.Normal := inner_normal (A × B)
  let : K.FiniteIndex := finiteIndex_coordinate hAZ hBZ hAI hBI
  have innerK : Inn ≤ K := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, coordinate_conj x⟩
  have core (L : Subgroup (MulAut (A × B))) [L.FiniteIndex] (hL : Inn ≤ L)
      (φ : MulAut (A × B)) (hφ : φ ∉ L) :
      ∃ M : Subgroup (MulAut (A × B)), M.Normal ∧ M.FiniteIndex ∧ Inn ≤ M ∧ φ ∉ M :=
    ⟨L.normalCore, inferInstance, inferInstance, Subgroup.normal_le_normalCore.mpr hL,
      fun h => hφ (L.normalCore_le h)⟩
  intro φ hφ
  by_cases hk : φ ∈ K
  · obtain ⟨⟨a, b⟩, rfl⟩ := hk
    have separate (U : Subgroup (MulAut A)) (V : Subgroup (MulAut B))
        (hUi : U.FiniteIndex) (hVi : V.FiniteIndex)
        (hU : (MulAut.conj : A →* MulAut A).range ≤ U)
        (hV : (MulAut.conj : B →* MulAut B).range ≤ V)
        (hn : (a, b) ∉ U.prod V) :
        ∃ M : Subgroup (MulAut (A × B)), M.Normal ∧ M.FiniteIndex ∧ Inn ≤ M ∧ F (a, b) ∉ M := by
      have hproduct : (U.prod V).index ≠ 0 := by
        rw [Subgroup.index_prod]
        exact mul_ne_zero hUi.index_ne_zero hVi.index_ne_zero
      let L := (U.prod V).map F
      let : L.FiniteIndex := by
        rw [Subgroup.finiteIndex_iff, Subgroup.index_map_of_injective _ coordinate_injective]
        exact mul_ne_zero hproduct
          (Subgroup.finiteIndex_iff.mp (show K.FiniteIndex from inferInstance))
      refine core L (fun _ h => ?_) _ (fun h => ?_)
      · obtain ⟨x, rfl⟩ := h
        exact ⟨_, ⟨hU ⟨x.1, rfl⟩, hV ⟨x.2, rfl⟩⟩, coordinate_conj x⟩
      · obtain ⟨p, hp, eq⟩ := h
        exact hn (coordinate_injective eq ▸ hp)
    by_cases ha : a ∈ (MulAut.conj : A →* MulAut A).range
    · by_cases hb : b ∈ (MulAut.conj : B →* MulAut B).range
      · obtain ⟨x, rfl⟩ := ha
        obtain ⟨y, rfl⟩ := hb
        exact (hφ ⟨(x, y), (coordinate_conj (x, y)).symm⟩).elim
      · obtain ⟨V, _, hV, hInn, hn⟩ := hB b hb
        exact separate ⊤ V inferInstance hV le_top hInn (fun h => hn h.2)
    · obtain ⟨U, _, hU, hInn, hn⟩ := hA a ha
      exact separate U ⊤ hU inferInstance hInn le_top (fun h => hn h.1)
  · exact core K innerK φ hk

/-- The residual case where at least one factor has nontrivial center. -/
def H1 : Prop := ∀ (A B : Type) [Group A] [Group B], Group.FG A → Group.FG B →
  ResiduallyFinite A → ResiduallyFinite B → OutResiduallyFinite A → OutResiduallyFinite B →
  (Subgroup.center A ≠ ⊥ ∨ Subgroup.center B ≠ ⊥) → OutResiduallyFinite (A × B)

/-- The residual case where both factors are centerless and at least one splits directly. -/
def H2 : Prop := ∀ (A B : Type) [Group A] [Group B], Group.FG A → Group.FG B →
  ResiduallyFinite A → ResiduallyFinite B → OutResiduallyFinite A → OutResiduallyFinite B →
  Subgroup.center A = ⊥ → Subgroup.center B = ⊥ →
  ((∃ H K : Subgroup A, Disjoint H K ∧ (∀ x ∈ H, ∀ y ∈ K, Commute x y) ∧
      (∀ z : A, ∃ x ∈ H, ∃ y ∈ K, x * y = z) ∧ H ≠ ⊥ ∧ K ≠ ⊥) ∨
    (∃ H K : Subgroup B, Disjoint H K ∧ (∀ x ∈ H, ∀ y ∈ K, Commute x y) ∧
      (∀ z : B, ∃ x ∈ H, ∃ y ∈ K, x * y = z) ∧ H ≠ ⊥ ∧ K ≠ ⊥)) →
  OutResiduallyFinite (A × B)

theorem main : H1 → H2 → type_of% @OMA.S_mo_185866.main := by
  classical
  intro center split A B _ _ fgA fgB rfA rfB outA outB
  have witness (G : Type) [Group G] (h : ¬ DirectlyIndecomposable G) :
      ∃ H K : Subgroup G, Disjoint H K ∧ (∀ x ∈ H, ∀ y ∈ K, Commute x y) ∧
        (∀ z : G, ∃ x ∈ H, ∃ y ∈ K, x * y = z) ∧ H ≠ ⊥ ∧ K ≠ ⊥ := by
    simpa only [DirectlyIndecomposable, not_forall, Classical.not_imp, not_or, exists_prop] using h
  by_cases hAZ : Subgroup.center A = ⊥
  · by_cases hBZ : Subgroup.center B = ⊥
    · by_cases hAI : DirectlyIndecomposable A
      · by_cases hBI : DirectlyIndecomposable B
        · exact out_residually_finite_centerless_indecomposable hAZ hBZ hAI hBI outA outB
        · exact split A B fgA fgB rfA rfB outA outB hAZ hBZ (Or.inr (witness B hBI))
      · exact split A B fgA fgB rfA rfB outA outB hAZ hBZ (Or.inl (witness A hAI))
    · exact center A B fgA fgB rfA rfB outA outB (Or.inr hBZ)
  · exact center A B fgA fgB rfA rfB outA outB (Or.inl hAZ)

end OMA.R_mo_185866_R1
