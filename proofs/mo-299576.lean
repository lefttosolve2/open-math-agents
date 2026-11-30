import OMAStatements.S_mo_299576

-- Problem: quasicomponents of βY and ultrafilters of clopen sets (MathOverflow 299576, Edit).
-- For clopen B ⊆ Y the indicator Y → Bool extends to βY, giving a clopen B̂ ⊆ βY with
-- unit⁻¹ B̂ = B; for clopen K ⊆ βY, closure (unit '' unit⁻¹ K) = K (unit has dense range).
-- So clopenTrace p = {B | p ∈ B̂}, B ↦ B̂ preserves ∩ and complements, which gives the ultrafilter
-- property; compactness of βY realizes every clopen ultrafilter; and clopen sets of βY are
-- exactly the B̂, which gives the quasicomponent criterion. (The compact-components hypothesis
-- is not needed.)

open Set

namespace OMA.P299576

open OMA.S_mo_299576

variable {Y : Type*} [TopologicalSpace Y]

theorem cl_eq {K : Set (StoneCech Y)} (hK : IsClopen K) :
    closure (stoneCechUnit '' (stoneCechUnit ⁻¹' K)) = K := by
  apply le_antisymm
  · exact closure_minimal (image_preimage_subset _ _) hK.isClosed
  · have := denseRange_stoneCechUnit.open_subset_closure_inter hK.isOpen
    rwa [inter_comm, ← image_preimage_eq_range_inter] at this

theorem hat {B : Set Y} (hB : IsClopen B) :
    ∃ K : Set (StoneCech Y), IsClopen K ∧ stoneCechUnit ⁻¹' K = B := by
  classical
  let χ : Y → Bool := fun y => decide (y ∈ B)
  have hχ : Continuous χ := by
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have : χ ⁻¹' {false} = Bᶜ := by ext y; simp [χ]
      rw [this]; exact hB.compl.isOpen
    · have : χ ⁻¹' {true} = B := by ext y; simp [χ]
      rw [this]; exact hB.isOpen
  refine ⟨stoneCechExtend hχ ⁻¹' {true}, ?_, ?_⟩
  · exact (isClopen_discrete {true}).preimage (continuous_stoneCechExtend hχ)
  · ext y
    have := congrFun (stoneCechExtend_extends hχ) y
    simp only [Function.comp_apply] at this
    simp [this, χ]

theorem trace_iff {B : Set Y} (hB : IsClopen B) {K : Set (StoneCech Y)} (hK : IsClopen K)
    (hKB : stoneCechUnit ⁻¹' K = B) (p : StoneCech Y) : B ∈ clopenTrace p ↔ p ∈ K := by
  simp only [clopenTrace, mem_ofPred_eq, hB, true_and]
  rw [← hKB, cl_eq hK]

theorem trace_ultra (p : StoneCech Y) : IsClopenUltrafilter (clopenTrace p) := by
  refine ⟨fun B hB => hB.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [trace_iff isClopen_univ isClopen_univ preimage_univ]; trivial
  · intro h
    rw [trace_iff isClopen_empty isClopen_empty preimage_empty] at h
    exact h
  · intro B hB C hC
    have hB1 := hB.1
    have hC1 := hC.1
    obtain ⟨K, hK, hKB⟩ := hat hB1
    obtain ⟨L, hL, hLC⟩ := hat hC1
    rw [trace_iff hB1 hK hKB] at hB
    rw [trace_iff hC1 hL hLC] at hC
    rw [trace_iff (hB1.inter hC1) (hK.inter hL) (by rw [preimage_inter, hKB, hLC])]
    exact ⟨hB, hC⟩
  · intro B hB C hC hBC
    have hB1 := hB.1
    obtain ⟨K, hK, hKB⟩ := hat hB1
    obtain ⟨L, hL, hLC⟩ := hat hC
    rw [trace_iff hB1 hK hKB] at hB
    rw [trace_iff hC hL hLC]
    by_contra hp
    have hKL : K ∩ Lᶜ = ∅ := by
      rw [← cl_eq (hK.inter hL.compl), preimage_inter, preimage_compl, hKB, hLC,
        ← diff_eq, sdiff_eq_empty.2 hBC]
      simp
    have : p ∈ K ∩ Lᶜ := ⟨hB, hp⟩
    rw [hKL] at this
    exact this
  · intro B hB
    obtain ⟨K, hK, hKB⟩ := hat hB
    rw [trace_iff hB hK hKB, trace_iff hB.compl hK.compl (by rw [preimage_compl, hKB])]
    exact em _


theorem realize (F : Set (Set Y)) (hF : IsClopenUltrafilter F) :
    ∃ p : StoneCech Y, clopenTrace p = F := by
  obtain ⟨hcl, huniv, hempty, hinter, hsup, hcompl⟩ := hF
  choose K hK hKB using fun B : F => hat (hcl B.1 B.2)
  have : Nonempty F := ⟨⟨univ, huniv⟩⟩
  have hdir : Directed (· ⊇ ·) K := by
    intro B C
    refine ⟨⟨B.1 ∩ C.1, hinter _ B.2 _ C.2⟩, ?_, ?_⟩
    · show K ⟨B.1 ∩ C.1, _⟩ ⊆ K B
      rw [← cl_eq (hK _), ← cl_eq (hK B), hKB, hKB]
      exact closure_mono (image_mono inter_subset_left)
    · show K ⟨B.1 ∩ C.1, _⟩ ⊆ K C
      rw [← cl_eq (hK _), ← cl_eq (hK C), hKB, hKB]
      exact closure_mono (image_mono inter_subset_right)
  have hne : ∀ B, (K B).Nonempty := by
    intro B
    have : B.1.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      exact hempty (h ▸ B.2)
    obtain ⟨y, hy⟩ := this
    refine ⟨stoneCechUnit y, ?_⟩
    show y ∈ stoneCechUnit ⁻¹' K B
    rw [hKB]; exact hy
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hdir hne
    (fun B => (hK B).isClosed.isCompact) (fun B => (hK B).isClosed)
  rw [mem_iInter] at hp
  refine ⟨p, ?_⟩
  ext B
  constructor
  · intro hB
    have hB1 := hB.1
    obtain ⟨L, hL, hLB⟩ := hat hB1
    rw [trace_iff hB1 hL hLB] at hB
    rcases hcompl B hB1 with h | h
    · exact h
    · exfalso
      have hp2 := hp ⟨Bᶜ, h⟩
      have e : K ⟨Bᶜ, h⟩ = Lᶜ := by
        rw [← cl_eq (hK _), ← cl_eq hL.compl, hKB, preimage_compl, hLB]
      rw [e] at hp2
      exact hp2 hB
  · intro hB
    rw [trace_iff (hcl B hB) (hK ⟨B, hB⟩) (hKB ⟨B, hB⟩)]
    exact hp ⟨B, hB⟩

theorem quasi (p q : StoneCech Y) : clopenTrace p = clopenTrace q ↔ q ∈ quasiComponent p := by
  constructor
  · intro h
    simp only [quasiComponent, mem_sInter, mem_ofPred_eq]
    rintro A ⟨hA, hpA⟩
    have hB : IsClopen (stoneCechUnit ⁻¹' A) := hA.preimage continuous_stoneCechUnit
    have h1 : stoneCechUnit ⁻¹' A ∈ clopenTrace p := (trace_iff hB hA rfl p).2 hpA
    rw [h] at h1
    exact (trace_iff hB hA rfl q).1 h1
  · intro hq
    simp only [quasiComponent, mem_sInter, mem_ofPred_eq] at hq
    have sub : ∀ B, B ∈ clopenTrace p → B ∈ clopenTrace q := by
      intro B hB
      have hB1 := hB.1
      obtain ⟨K, hK, hKB⟩ := hat hB1
      rw [trace_iff hB1 hK hKB] at hB ⊢
      exact hq K ⟨hK, hB⟩
    ext B
    refine ⟨sub B, fun hB => ?_⟩
    have hB1 := hB.1
    obtain ⟨K, hK, hKB⟩ := hat hB1
    rcases (trace_ultra p).2.2.2.2.2 B hB1 with h | h
    · exact h
    · exfalso
      have h2 := sub _ h
      rw [trace_iff hB1.compl hK.compl (by rw [preimage_compl, hKB])] at h2
      rw [trace_iff hB1 hK hKB] at hB
      exact h2 hB

end OMA.P299576

theorem OMA.solution : type_of% @OMA.S_mo_299576.main := by
  intro Y _ _ _
  exact ⟨OMA.P299576.trace_ultra, OMA.P299576.realize, OMA.P299576.quasi⟩
