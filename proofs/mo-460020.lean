import OMAStatements.S_mo_460020

namespace D8Partial
open Set

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
local instance liftedTopology : TopologicalSpace (Option Y) := OMA.S_mo_460020.partialTarget Y

lemma some_open (V : Set Y) (hV : IsOpen V) : IsOpen (Option.some '' V) := by
  change IsOpen (Option.some ⁻¹' (Option.some '' V)) ∧ _
  have he : Option.some ⁻¹' (Option.some '' V)=V := by
    ext y
    simp
  refine ⟨by simpa only [he] using hV,?_⟩
  intro hn
  obtain ⟨y,hy,he⟩ := hn
  cases he

lemma continuous_total_iff (D : Set X) (f : D → Y) :
    Continuous (OMA.S_mo_460020.totalize D f) ↔ IsOpen D ∧ Continuous f := by
  classical
  constructor
  · intro h
    have ho : IsOpen (Set.range (@Option.some Y)) := by
      simpa using some_open (Set.univ : Set Y) isOpen_univ
    have he : OMA.S_mo_460020.totalize D f ⁻¹' Set.range Option.some=D := by
      ext x
      by_cases hx : x ∈ D <;> simp [OMA.S_mo_460020.totalize,hx]
    refine ⟨he ▸ h.isOpen_preimage _ ho,?_⟩
    have hc := h.comp (continuous_subtype_val : Continuous (Subtype.val : D → X))
    apply continuous_def.2
    intro V hV
    have hv := hc.isOpen_preimage (Option.some '' V) (some_open V hV)
    convert hv using 1
    ext x
    simp [Function.comp_def,OMA.S_mo_460020.totalize,x.property]
  · rintro ⟨hD,hf⟩
    apply continuous_def.2
    intro U hU
    change IsOpen (Option.some ⁻¹' U) ∧ (none ∈ U → U=Set.univ) at hU
    by_cases hn : none ∈ U
    · rw [hU.2 hn]
      simp
    · have ho := hf.isOpen_preimage (Option.some ⁻¹' U) hU.1
      have him := hD.isOpenMap_subtype_val _ ho
      convert him using 1
      ext x
      by_cases hx : x ∈ D
      · simp only [Set.mem_preimage,OMA.S_mo_460020.totalize,dif_pos hx,Set.mem_image]
        constructor
        · intro hxu
          exact ⟨⟨x,hx⟩,hxu,rfl⟩
        · rintro ⟨y,hy,he⟩
          have hye : y=⟨x,hx⟩ := Subtype.ext he
          simpa only [hye,Set.mem_preimage] using hy
      · simp [OMA.S_mo_460020.totalize,hx,hn]

lemma constraint_iff (D : Set X) (f : D → Y) (K : Set X) (U : Set (Option Y))
    (hU : IsOpen U) :
    OMA.S_mo_460020.totalize D f '' K ⊆ U ↔ U=Set.univ ∨
      ∀ x,x ∈ K → ∃ hx : x ∈ D,f ⟨x,hx⟩ ∈ Option.some ⁻¹' U := by
  classical
  constructor
  · intro h
    by_cases hu : U=Set.univ
    · exact Or.inl hu
    · refine Or.inr ?_
      intro x hx
      have hv : OMA.S_mo_460020.totalize D f x ∈ U := h ⟨x,hx,rfl⟩
      by_cases hd : x ∈ D
      · exact ⟨hd,by simpa only [OMA.S_mo_460020.totalize,dif_pos hd,Set.mem_preimage] using hv⟩
      · have hn : none ∈ U := by simpa only [OMA.S_mo_460020.totalize,dif_neg hd] using hv
        exact (hu (hU.2 hn)).elim
  · rintro (hu | h)
    · rw [hu]
      exact Set.subset_univ _
    · rintro y ⟨x,hx,rfl⟩
      obtain ⟨hd,hval⟩ := h x hx
      simpa only [OMA.S_mo_460020.totalize,dif_pos hd,Set.mem_preimage] using hval

end

lemma whole :
    ∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (D : Set X) (f : D → Y),
      let _ : TopologicalSpace (Option Y) := OMA.S_mo_460020.partialTarget Y
      (Continuous (OMA.S_mo_460020.totalize D f) ↔ IsOpen D ∧ Continuous f) ∧
      (∀ K : Set X,IsCompact K → ∀ U : Set (Option Y),IsOpen U →
        (OMA.S_mo_460020.totalize D f '' K ⊆ U ↔
          U=Set.univ ∨ ∀ x,x ∈ K → ∃ hx : x ∈ D,f ⟨x,hx⟩ ∈ Option.some ⁻¹' U)) := by
  intro X Y _ _ D f
  letI : TopologicalSpace (Option Y) := OMA.S_mo_460020.partialTarget Y
  exact ⟨continuous_total_iff D f,fun K hK U hU => constraint_iff D f K U hU⟩

end D8Partial

theorem OMA.solution : type_of% @OMA.S_mo_460020.main := D8Partial.whole
