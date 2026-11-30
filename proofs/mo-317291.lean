import OMAStatements.S_mo_317291

namespace ZetaAux317291

open Set Filter
open scoped Topology Cardinal OnePoint
open OMA.S_mo_317291

section Projection

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] [CompactSpace Y]

abbrev Fiber (p : C(Y, X)) (x : X) := ↥(p ⁻¹' {x})

instance fiberCompact (p : C(Y, X)) (x : X) : CompactSpace (Fiber p x) :=
  isCompact_iff_compactSpace.mp (isClosed_singleton.preimage p.continuous).isCompact

noncomputable def restrictSections (p : C(Y, X)) :
    C(Y, ℂ) →⋆ₙₐ[ℂ] (∀ x, C(Fiber p x, ℂ)) where
  toFun f x := f.restrict (p ⁻¹' {x})
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

lemma projectionField (p : C(Y, X)) : IsUpperField (NonUnitalStarAlgHom.range (restrictSections p)) := by
  constructor
  · intro x
    have hsurj : Function.Surjective (fun s : (NonUnitalStarAlgHom.range (restrictSections p)) => s.1 x) := by
      intro a
      obtain ⟨f, hf⟩ := a.exists_restrict_eq (isClosed_singleton.preimage p.continuous)
      exact ⟨⟨restrictSections p f, ⟨f, rfl⟩⟩, hf⟩
    rw [hsurj.range_eq]
    exact dense_univ
  constructor
  · rintro s ⟨f, rfl⟩
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro r
    change IsClosed ((fun x => ‖restrictSections p f x‖) ⁻¹' Ici r)
    by_cases hr : 0 < r
    · have hset : (fun x => ‖restrictSections p f x‖) ⁻¹' Ici r =
          p '' (fun y => ‖f y‖) ⁻¹' Ici r := by
        ext x
        simp only [mem_preimage, mem_Ici, mem_image]
        change r ≤ ‖f.restrict (p ⁻¹' {x})‖ ↔ ∃ y, r ≤ ‖f y‖ ∧ p y = x
        rw [← not_lt, ContinuousMap.norm_lt_iff _ hr]
        push Not
        exact ⟨fun ⟨y, hy⟩ => ⟨y, hy, y.2⟩, fun ⟨y, hy, hpy⟩ => ⟨⟨y, hpy⟩, hy⟩⟩
      rw [hset]
      exact p.continuous.isClosedMap _ (isClosed_Ici.preimage f.continuous.norm)
    · have heq : (fun x => ‖restrictSections p f x‖) ⁻¹' Ici r = univ := by
        ext x
        simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
        exact (le_of_not_gt hr).trans (norm_nonneg _)
      rw [heq]
      exact isClosed_univ
  · intro s hs
    let F : Y → ℂ := fun y => s (p y) ⟨y, rfl⟩
    have hF : Continuous F := by
      apply continuous_iff_continuousAt.mpr
      intro y
      apply Metric.continuousAt_iff'.mpr
      intro ε hε
      obtain ⟨t, ⟨g, rfl⟩, ht⟩ := hs (p y) (ε / 3) (by positivity)
      have hy := mem_of_mem_nhds ht
      have htg : ∀ᶠ z in 𝓝 y, ‖s (p z) - restrictSections p g (p z)‖ < ε / 3 :=
        p.continuous.continuousAt.eventually ht
      have hgg : ∀ᶠ z in 𝓝 y, dist (g z) (g y) < ε / 3 :=
        Metric.continuousAt_iff'.mp g.continuous.continuousAt (ε / 3)
        (show 0 < ε / 3 by positivity)
      filter_upwards [htg, hgg] with z hz hzy
      have h1 : dist (F z) (g z) < ε / 3 := by
        rw [dist_eq_norm]
        exact ((s (p z) - restrictSections p g (p z)).norm_coe_le_norm ⟨z, rfl⟩).trans_lt hz
      have h2 : dist (F y) (g y) < ε / 3 := by
        rw [dist_eq_norm]
        exact ((s (p y) - restrictSections p g (p y)).norm_coe_le_norm ⟨y, rfl⟩).trans_lt hy
      have h3 := dist_triangle (F z) (g z) (F y)
      have h4 := dist_triangle (g z) (g y) (F y)
      rw [dist_comm (g y) (F y)] at h4
      linarith
    refine ⟨⟨F, hF⟩, ?_⟩
    funext x
    ext y
    change F y.1 = s x y
    rcases y with ⟨y, hy⟩
    change p y = x at hy
    subst x
    rfl

end Projection

lemma rank_fiber {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] (p : C(Y, X)) (x : X) (n : ℕ) (e : Fiber p x ≃ Fin n) :
    Module.rank ℂ C(Fiber p x, ℂ) = n := by
  let : Fintype (Fiber p x) := Fintype.ofEquiv _ e.symm
  let L : C(Fiber p x, ℂ) ≃ₗ[ℂ] (Fiber p x → ℂ) :=
    { ContinuousMap.coeFnLinearMap ℂ with
      invFun := fun f => ⟨f, continuous_of_discreteTopology⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : FiniteDimensional ℂ C(Fiber p x, ℂ) := FiniteDimensional.of_injective L.toLinearMap L.injective
  rw [← Module.finrank_eq_rank, L.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_congr e, Fintype.card_fin]

abbrev T := OnePoint ℕ
abbrev Base := T × T
def sheet : Set (Base × T) := {q | q.2 = ∞ ∨ q.1.2 = ∞ ∧ q.2 = q.1.1}
abbrev Total := ↥sheet

lemma sheetClosed : IsClosed sheet := by
  exact (isClosed_eq continuous_snd continuous_const).union
    ((isClosed_eq (continuous_snd.comp continuous_fst) continuous_const).inter
      (isClosed_eq continuous_snd (continuous_fst.comp continuous_fst)))

instance totalCompact : CompactSpace Total := isCompact_iff_compactSpace.mp sheetClosed.isCompact

def projection : C(Total, Base) := ⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩

abbrev Tip (x : Base) := {z : T // z = ∞ ∨ x.2 = ∞ ∧ z = x.1}

def fiberTip (x : Base) : Fiber projection x ≃ Tip x where
  toFun := fun ⟨⟨⟨q, z⟩, hz⟩, hq⟩ => by
    change q = x at hq
    subst q
    exact ⟨z, hz⟩
  invFun := fun z => ⟨⟨(x, z.1), z.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨q, z⟩, hz⟩, hq⟩
    change q = x at hq
    subst q
    rfl
  right_inv := fun _ => rfl

def singleFibers : Set Base := {x | x.2 ≠ ∞ ∨ x.1 = ∞}

lemma singleTip (x : Base) (hx : x ∈ singleFibers) : Nonempty (Tip x ≃ Fin 1) := by
  have h (z : Tip x) : z.1 = ∞ := by
    rcases z.2 with hz | ⟨hx₂, hz⟩
    · exact hz
    · rcases hx with h | h
      · exact (h hx₂).elim
      · exact hz.trans h
  exact ⟨{ toFun := fun _ => 0
           invFun := fun _ => ⟨∞, Or.inl rfl⟩
           left_inv := fun z => Subtype.ext (h z).symm
           right_inv := fun _ => Subsingleton.elim _ _ }⟩

lemma doubleTip (x : Base) (hx : x ∉ singleFibers) : Nonempty (Tip x ≃ Fin 2) := by
  classical
  have hx2 : x.2 = ∞ := by
    by_contra h
    exact hx (Or.inl h)
  have hx1 : x.1 ≠ ∞ := fun h => hx (Or.inr h)
  let inv (i : Fin 2) : Tip x := if i = 0 then ⟨∞, Or.inl rfl⟩ else
    ⟨x.1, Or.inr ⟨hx2, rfl⟩⟩
  refine ⟨{ toFun := fun z => if z.1 = ∞ then 0 else 1
            invFun := inv
            left_inv := ?_
            right_inv := ?_ }⟩
  · intro z
    rcases z.2 with hz | ⟨_, hz⟩
    · apply Subtype.ext
      simp [inv, hz]
    · apply Subtype.ext
      simp [inv, hz, hx1]
  · intro i
    fin_cases i <;> simp [inv, hx1]

lemma denseSingleFibers : Dense singleFibers := by
  have h : Dense (univ ×ˢ ({(∞ : T)}ᶜ) : Set Base) :=
    dense_univ.prod (dense_compl_singleton _)
  exact h.mono fun _ hx => Or.inl hx.2

lemma notOpenSingleFibers : ¬ IsOpen singleFibers := by
  intro h
  have hpre : (fun x : T => (x, (∞ : T))) ⁻¹' singleFibers = {∞} := by
    ext x
    change (∞ ≠ (∞ : T) ∨ x = ∞) ↔ x = ∞
    simp
  have hopen := h.preimage (continuous_id.prodMk (continuous_const (y := (∞ : T))))
  change IsOpen ((fun x : T => (x, (∞ : T))) ⁻¹' singleFibers) at hopen
  rw [hpre] at hopen
  exact not_isOpen_singleton _ hopen

end ZetaAux317291

open Set ZetaAux317291 OMA.S_mo_317291
open scoped Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_317291.main := by
  refine ⟨Base, inferInstance, inferInstance, inferInstance,
    fun x => C(Fiber projection x, ℂ), fun _ => inferInstance,
    (NonUnitalStarAlgHom.range (restrictSections projection)), singleFibers, projectionField projection,
    denseSingleFibers, notOpenSingleFibers, ?_, ?_⟩
  · intro x hx
    obtain ⟨e⟩ := singleTip x hx
    simpa using rank_fiber projection x 1 ((fiberTip x).trans e)
  · intro x hx
    obtain ⟨e⟩ := doubleTip x hx
    rw [rank_fiber projection x 2 ((fiberTip x).trans e)]
    norm_num
