import OMAStatements.S_mo_336116
import Mathlib
open OMA.S_mo_336116 Set

private theorem test {X Y P : Type} [tx : TopologicalSpace X] [TopologicalSpace Y]
    [p : TopologicalSpace P] [CompactSpace P] [T2Space P] (hx : kTop tx = tx)
    (g : P → C(X,Y)) : @Continuous _ _ p (probeTop X Y) g ↔ Continuous g := by
  rw [probeTop, continuous_generateFrom_iff]
  constructor
  · intro hg
    let b (x : X) : C(P,Y) := ⟨fun z => g z x, by
      apply continuous_def.mpr
      intro A hA
      let u : C(PUnit,X) := ContinuousMap.const _ x
      have h := hg _ ⟨PUnit, inferInstance, inferInstance, inferInstance, u, A, hA, rfl⟩
      change IsOpen {z : P | g z x ∈ A}
      simpa [u, MapsTo] using h⟩
    have hb : Continuous b := by
      apply continuous_def.mpr
      intro V hV
      change tx.IsOpen (b ⁻¹' V)
      rw [← hx]
      intro L l c d u hu
      let v : C(L,X) := ⟨u,hu⟩
      have hpre : Continuous (fun z => (g z).comp v) := by
        apply ContinuousMap.continuous_compactOpen.mpr
        intro K hK A hA
        letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
        let w : C(K,X) := v.comp ⟨Subtype.val, continuous_subtype_val⟩
        have h := hg _ ⟨K, inferInstance, inferInstance, inferInstance, w, A, hA, rfl⟩
        convert h using 1
        ext z
        change MapsTo _ K A ↔ MapsTo _ (range w) A
        constructor
        · rintro h _ ⟨i,rfl⟩; exact h i.property
        · intro h i hi; exact h ⟨⟨i,hi⟩,rfl⟩
      let a : C(L × P,Y) := ⟨fun q => g q.2 (u q.1), by
        exact continuous_eval.comp ((hpre.comp continuous_snd).prodMk continuous_fst)⟩
      exact a.curry.continuous.isOpen_preimage V hV
    let a : C(P × X,Y) := ⟨fun q => g q.1 q.2, by
      exact continuous_eval.comp ((hb.comp continuous_snd).prodMk continuous_fst)⟩
    exact a.curry.continuous
  · intro hg S hS
    obtain ⟨L,l,c,d,u,A,hA,rfl⟩ := hS
    exact ContinuousMap.continuous_compactOpen.mp hg _ (isCompact_range u.continuous) A hA

theorem OMA.solution : type_of% @OMA.S_mo_336116.main := by
  intro X Y tx ty hx _ _ _
  apply TopologicalSpace.ext
  funext S
  apply propext
  constructor
  · intro h P p c d g hg
    exact h P g ((test hx g).mpr hg)
  · intro h P p c d g hg
    exact h P g ((test hx g).mp hg)
