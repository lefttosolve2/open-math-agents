import OMAStatements.S_mo_507075
import Mathlib

open OMA.S_mo_507075

lemma omaQuotientKerHomeomorphOfClosed
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (hclosed : IsClosedMap f) :
    Nonempty (Quotient (Setoid.ker f) ≃ₜ Set.range f) := by
  classical
  let F : X → Set.range f := fun x => ⟨f x, ⟨x, rfl⟩⟩
  have hF : Continuous F := hf.subtype_mk _
  let g : Quotient (Setoid.ker f) → Set.range f :=
    Quotient.lift F (fun _ _ h => Subtype.ext h)
  have hg : Continuous g := by
    exact hF.quotient_lift (fun _ _ h => Subtype.ext h)
  let s : Set.range f → X := fun y => Classical.choose y.property
  have hs : ∀ y, f (s y) = y.1 := by
    intro y
    exact Classical.choose_spec y.property
  let t : Set.range f → Quotient (Setoid.ker f) :=
    fun y => Quotient.mk _ (s y)
  have hleft : Function.LeftInverse t g := by
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    apply Quotient.sound
    change f (s (F x)) = f x
    rw [hs]
  have hright : Function.RightInverse t g := by
    intro y
    apply Subtype.ext
    exact hs y
  refine ⟨{
    toFun := g
    invFun := t
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hg
    continuous_invFun := ?_ }⟩
  rw [continuous_iff_isClosed]
  intro C hC
  have hq : Continuous (Quotient.mk (Setoid.ker f)) := continuous_quotient_mk'
  let A : Set X := Quotient.mk (Setoid.ker f) ⁻¹' C
  have hA : IsClosed A := hC.preimage hq
  have hEq : t ⁻¹' C = Subtype.val ⁻¹' (f '' A) := by
    ext y
    constructor
    · intro hy
      refine ⟨s y, ?_, hs y⟩
      exact hy
    · rintro ⟨x, hx, hxy⟩
      have hrel : f (s y) = f x := (hs y).trans hxy.symm
      change Quotient.mk (Setoid.ker f) (s y) ∈ C
      rw [Quotient.sound hrel]
      exact hx
  rw [hEq]
  exact (hclosed A hA).preimage continuous_subtype_val

theorem OMA.solution : type_of% @OMA.S_mo_507075.main := by
  constructor
  · intro X Y _ _ f hf hproper _
    exact omaQuotientKerHomeomorphOfClosed f hf hproper.isClosedMap
  · intro h
    let : TopologicalSpace (ULift Bool) := ⊥
    let : DiscreteTopology (ULift Bool) := ⟨rfl⟩
    let : TopologicalSpace Bool := ⊤
    let f : ULift Bool → Bool := ULift.down
    have hf : Continuous f := by
      rw [continuous_def]
      intro U hU
      exact isOpen_discrete _
    have hc : ∀ K : Set Bool, IsCompact K → IsCompact (f ⁻¹' K) := by
      intro K hK
      exact (Set.toFinite _).isCompact
    have hfin : ∀ y : Bool, (f ⁻¹' {y}).Finite := by
      intro y
      exact Set.toFinite _
    rcases h (ULift Bool) Bool f hf hc hfin with ⟨e⟩
    let y0 : Set.range f := ⟨false, ⟨ULift.up false, rfl⟩⟩
    let y1 : Set.range f := ⟨true, ⟨ULift.up true, rfl⟩⟩
    have hy : y1 ≠ y0 := by
      intro heq
      have hv := congrArg Subtype.val heq
      change true = false at hv
      cases hv
    let p : Quotient (Setoid.ker f) := e.symm y0
    have hp : IsOpen ({p} : Set (Quotient (Setoid.ker f))) := by
      change IsOpen (Quotient.mk (Setoid.ker f) ⁻¹'
        ({p} : Set (Quotient (Setoid.ker f))))
      exact isOpen_discrete _
    have heopen : IsOpen (e '' ({p} : Set (Quotient (Setoid.ker f)))) :=
      e.isOpenMap _ hp
    have himage : e '' ({p} : Set (Quotient (Setoid.ker f))) = {y0} := by
      simp [p]
    have hy0open : IsOpen ({y0} : Set (Set.range f)) := by
      rw [← himage]
      exact heopen
    rcases isOpen_induced_iff.mp hy0open with ⟨U, hU, hpre⟩
    have hfalse : false ∈ U := by
      have hm : y0 ∈ Subtype.val ⁻¹' U := by
        rw [hpre]
        simp
      exact hm
    have htrue : true ∉ U := by
      intro ht
      have hm : y1 ∈ Subtype.val ⁻¹' U := ht
      rw [hpre] at hm
      have heq : y1 = y0 := by simpa using hm
      exact hy heq
    have hU' : U = ∅ ∨ U = Set.univ := by
      simpa only [TopologicalSpace.isOpen_top_iff] using hU
    rcases hU' with rfl | rfl
    · simp at hfalse
    · exact htrue (Set.mem_univ true)
