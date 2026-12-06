import OMAStatements.S_mo_91928
import Mathlib

/-!
# Proof for mo-91928: O-minimal structures yield semialgebraic ultrafilters at 0⁺

For any semialgebraic subset `s ⊆ R × R`, its intersection with the graph of `f`
projects to a definable subset `A ⊆ R`. By o-minimality `(R, f)`, `A` is a finite
union of order-convex subsets, each either containing or disjoint from some `(0, ε)`.
-/

namespace OMA.P_mo_91928

open OMA.S_mo_91928

private def toFin2 {R : Type*} (s : Set (R × R)) : Set (Fin 2 → R) :=
  {z | (z 0, z 1) ∈ s}

private lemma semialgebraic_to_definable {R : Type*} [Field R] [LinearOrder R]
    (f : R → R) {s : Set (R × R)} (hs : Semialgebraic s) :
    Definable f 2 (toFin2 s) := by
  induction hs with
  | zero p =>
    have hEq : toFin2 {z : R × R | MvPolynomial.eval ![z.1, z.2] p = 0} =
        {x : Fin 2 → R | MvPolynomial.eval x p = 0} := by
      ext x
      have hx : ![x 0, x 1] = x := by
        ext i
        fin_cases i <;> rfl
      simp [toFin2, hx]
    rw [hEq]
    exact Definable.zero p
  | pos p =>
    have hEq : toFin2 {z : R × R | 0 < MvPolynomial.eval ![z.1, z.2] p} =
        {x : Fin 2 → R | 0 < MvPolynomial.eval x p} := by
      ext x
      have hx : ![x 0, x 1] = x := by
        ext i
        fin_cases i <;> rfl
      simp [toFin2, hx]
    rw [hEq]
    exact Definable.pos p
  | compl _ ih => exact Definable.compl ih
  | inter _ _ ih1 ih2 => exact Definable.inter ih1 ih2

private lemma definable_pullback_graph {R : Type*} [Field R] [LinearOrder R]
    (f : R → R) {s : Set (R × R)} (hs : Semialgebraic s) :
    Definable f 1 {x : Fin 1 → R | (x 0, f (x 0)) ∈ s} := by
  have hs2 : Definable f 2 (toFin2 s) := semialgebraic_to_definable f hs
  have hg2 : Definable f 2 {z : Fin 2 → R | z 1 = f (z 0)} := Definable.graph 1 0
  have hinter : Definable f 2 (toFin2 s ∩ {z : Fin 2 → R | z 1 = f (z 0)}) :=
    Definable.inter hs2 hg2
  have hproj := Definable.proj hinter
  have hsnoc0 : ∀ (x : Fin 1 → R) (y : R), Fin.snoc (α := fun _ => R) x y 0 = x 0 :=
    fun x y => by simp [Fin.snoc]
  have hsnoc1 : ∀ (x : Fin 1 → R) (y : R), Fin.snoc (α := fun _ => R) x y 1 = y :=
    fun x y => by simp [Fin.snoc]
  have hEq : {x : Fin 1 → R | (x 0, f (x 0)) ∈ s} =
      {x : Fin 1 → R | ∃ y : R, Fin.snoc (α := fun _ => R) x y ∈
        toFin2 s ∩ {z : Fin 2 → R | z 1 = f (z 0)}} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, toFin2]
    constructor
    · intro hx
      refine ⟨f (x 0), ?_, ?_⟩
      · simpa only [hsnoc0, hsnoc1] using hx
      · simp only [hsnoc0, hsnoc1]
    · rintro ⟨y, hy1, hy2⟩
      simp only [hsnoc0, hsnoc1] at hy1 hy2
      rwa [← hy2]
  rwa [hEq]

private lemma ordConnected_dichotomy {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (I : Set R) (hI : I.OrdConnected) :
    (∃ ε : R, 0 < ε ∧ Set.Ioo 0 ε ⊆ I) ∨ (∃ ε : R, 0 < ε ∧ Disjoint (Set.Ioo 0 ε) I) := by
  by_cases hdisj : ∃ ε : R, 0 < ε ∧ Disjoint (Set.Ioo 0 ε) I
  · exact Or.inr hdisj
  · push Not at hdisj
    have hmeet : ∀ ε : R, 0 < ε → ∃ x : R, x ∈ Set.Ioo 0 ε ∧ x ∈ I := by
      intro ε hε
      exact Set.not_disjoint_iff.mp (hdisj ε hε)
    obtain ⟨b, hb_ioo, hbI⟩ := hmeet 1 zero_lt_one
    refine Or.inl ⟨b, hb_ioo.1, fun a ha => ?_⟩
    obtain ⟨c, hc_ioo, hcI⟩ := hmeet a ha.1
    exact hI.out hcI hbI ⟨hc_ioo.2.le, ha.2.le⟩

private lemma finset_disjoint_Ioo {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (T : Finset (Set R)) (hT : ∀ I ∈ T, ∃ ε : R, 0 < ε ∧ Disjoint (Set.Ioo 0 ε) I) :
    ∃ ε : R, 0 < ε ∧ ∀ I ∈ T, Disjoint (Set.Ioo 0 ε) I := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert I S _ ih =>
    obtain ⟨ε₁, hε₁, hdisj₁⟩ := hT I (Finset.mem_insert_self I S)
    obtain ⟨ε₂, hε₂, hdisj₂⟩ := ih fun J hJ => hT J (Finset.mem_insert_of_mem hJ)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun J hJ => ?_⟩
    rcases Finset.mem_insert.mp hJ with rfl | hJS
    · exact hdisj₁.mono_left (Set.Ioo_subset_Ioo_right (min_le_left _ _))
    · exact (hdisj₂ J hJS).mono_left (Set.Ioo_subset_Ioo_right (min_le_right _ _))

end OMA.P_mo_91928

/-- Proof of `OMA.S_mo_91928.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_91928.main := by
  intro R _ _ _ _ f hOmin s hs
  open OMA.P_mo_91928 OMA.S_mo_91928 in
  obtain ⟨T, hTconn, hTeq⟩ := hOmin {x : Fin 1 → R | (x 0, f (x 0)) ∈ s}
    (definable_pullback_graph f hs)
  have hmem : ∀ t : R, (t, f t) ∈ s ↔ t ∈ ⋃ I ∈ T, I := by
    intro t
    have ht := Set.ext_iff.mp hTeq (fun _ => t)
    simpa using ht
  by_cases hex : ∃ I ∈ T, ∃ ε : R, 0 < ε ∧ Set.Ioo 0 ε ⊆ I
  · obtain ⟨I, hIT, ε, hε, hsub⟩ := hex
    left
    refine ⟨ε, hε, fun t ht0 hte => ?_⟩
    rw [hmem]
    exact Set.mem_biUnion hIT (hsub ⟨ht0, hte⟩)
  · push Not at hex
    have hdisj : ∀ I ∈ T, ∃ ε : R, 0 < ε ∧ Disjoint (Set.Ioo 0 ε) I := by
      intro I hIT
      rcases ordConnected_dichotomy I (hTconn I hIT) with ⟨ε, hε, hsub⟩ | h
      · exact absurd hsub (hex I hIT ε hε)
      · exact h
    obtain ⟨ε, hε, hdisjAll⟩ := finset_disjoint_Ioo T hdisj
    right
    refine ⟨ε, hε, fun t ht0 hte ht_mem => ?_⟩
    rw [hmem, Set.mem_iUnion₂] at ht_mem
    obtain ⟨I, hIT, htI⟩ := ht_mem
    exact Set.disjoint_left.mp (hdisjAll I hIT) ⟨ht0, hte⟩ htI
