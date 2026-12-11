import OMAReductions.R_opg_black_and_white_cycle_conjecture_R1_H2_R1

/-!
Two parallel edges form an even nonempty set of removable edges. A spanning
2-factor contains at least one of them. If it contains just one, they can be
exchanged. If it contains both, remove both from the factor and move one of
its two endpoints when checking cuts. The endpoint has even degree after
one edge is deleted, so the move preserves cut parity. The remaining simple
graph cases distinguish whether a cut has exactly two crossing edges.
-/

open private OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.degIn_insert_of_notMem
  OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.edge_degree
  OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.edge_closed
  OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.degIn_singleton
  OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.no_incidence
  OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.degree_mono
  OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.positive_factor_degree
  OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.cut_parity_erase_balanced
  OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.change_even_degree
  from OMAReductions.R_opg_black_and_white_cycle_conjecture_R1_H2_R1

namespace OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1_H1_R1

open OMA.S_opg_black_and_white_cycle_conjecture
open Finset

/-- The simple bipartite cubic case without a two-edge cut. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (s t : E → V), Nonempty V → (∀ v, degIn s t univ v = 3) →
    (∃ χ : V → Bool, ∀ e, χ (s e) ≠ χ (t e)) →
    (∀ a b, ((s a = s b ∧ t a = t b) ∨ (s a = t b ∧ t a = s b)) → a = b) →
    (∀ S : Finset V, (univ.filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card ≠ 2) →
    ∀ P : Finset E → Prop, (∀ D, P D ↔
      ∃ A ⊆ D, (∀ v, Even (degIn s t A v)) ∧
        ∀ S : Finset V, (∀ e ∈ A, s e ∈ S ↔ t e ∈ S) →
          Even ((D.filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card)) →
    P univ → ∃ W : Finset E, W.Nonempty ∧ (∀ v, Even (degIn s t W v)) ∧
      ∀ e ∈ W, P (univ.erase e)

/-- The simple bipartite cubic case with a two-edge cut. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (s t : E → V), Nonempty V → (∀ v, degIn s t univ v = 3) →
    (∃ χ : V → Bool, ∀ e, χ (s e) ≠ χ (t e)) →
    (∀ a b, ((s a = s b ∧ t a = t b) ∨ (s a = t b ∧ t a = s b)) → a = b) →
    (∃ S : Finset V, (univ.filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card = 2) →
    ∀ P : Finset E → Prop, (∀ D, P D ↔
      ∃ A ⊆ D, (∀ v, Even (degIn s t A v)) ∧
        ∀ S : Finset V, (∀ e ∈ A, s e ∈ S ↔ t e ∈ S) →
          Even ((D.filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card)) →
    P univ → ∃ W : Finset E, W.Nonempty ∧ (∀ v, Even (degIn s t W v)) ∧
      ∀ e ∈ W, P (univ.erase e)

section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
variable (s t : E → V)

private theorem parallel_removable (A : Finset E)
    (h3 : ∀ v, degIn s t univ v = 3) (hA : ∀ v, Even (degIn s t A v))
    (hcuts : ∀ S : Finset V, (∀ e ∈ A, s e ∈ S ↔ t e ∈ S) →
      Even ((univ.filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card))
    {a b : E} (hab : a ≠ b) {x y : V} (hxy : x ≠ y)
    (ha : (s a = x ∧ t a = y) ∨ (s a = y ∧ t a = x))
    (hb : (s b = x ∧ t b = y) ∨ (s b = y ∧ t b = x)) :
    ∃ B ⊆ univ.erase a, (∀ v, Even (degIn s t B v)) ∧
      ∀ S : Finset V, (∀ e ∈ B, s e ∈ S ↔ t e ∈ S) →
        Even (((univ.erase a).filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card) := by
  classical
  have add_a (D : Finset E) (hn : a ∉ D) (v : V) :
      degIn s t (insert a D) v = degIn s t D v + ((if x = v then 1 else 0) + (if y = v then 1 else 0)) := by
    rw [OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.degIn_insert_of_notMem s t hn,
      ← OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.degIn_singleton,
      OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.edge_degree s t ha]
  have add_b (D : Finset E) (hn : b ∉ D) (v : V) :
      degIn s t (insert b D) v = degIn s t D v + ((if x = v then 1 else 0) + (if y = v then 1 else 0)) := by
    rw [OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.degIn_insert_of_notMem s t hn,
      ← OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.degIn_singleton,
      OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.edge_degree s t hb]
  have hdeg := OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.positive_factor_degree s t A h3 hA hcuts
  have hDy : degIn s t (univ.erase a) y = 2 := by
    have he := add_a (univ.erase a) (notMem_erase _ _) y
    rw [insert_erase (mem_univ a), h3] at he
    simp [hxy] at he
    omega
  have align (S : Finset V) : (s a ∈ S ↔ t a ∈ S) ↔ (s b ∈ S ↔ t b ∈ S) :=
    (OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.edge_closed s t ha S).trans
      (OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.edge_closed s t hb S).symm
  by_cases haa : a ∈ A
  · by_cases hba : b ∈ A
    · let R := (A.erase a).erase b
      have hRa : a ∉ R := by simp [R]
      have hRb : b ∉ R := notMem_erase _ _
      have hAR : insert a (insert b R) = A := by
        rw [insert_erase (mem_erase.mpr ⟨hab.symm, hba⟩), insert_erase haa]
      have eqA (v : V) : degIn s t A v =
          degIn s t R v + ((if x = v then 1 else 0) + (if y = v then 1 else 0)) +
            ((if x = v then 1 else 0) + (if y = v then 1 else 0)) := by
        rw [← hAR, add_a _ (by simp [hab, hRa]), add_b R hRb]
      have hy0 : degIn s t R y = 0 := by
        have he := eqA y
        simp [hdeg, hxy] at he
        omega
      refine ⟨R, (erase_subset b (A.erase a)).trans (erase_subset_erase _ (subset_univ A)), ?_, ?_⟩
      · intro v
        obtain ⟨k, hk⟩ := hA v
        rw [eqA] at hk
        exact ⟨k - ((if x = v then 1 else 0) + (if y = v then 1 else 0)), by omega⟩
      · intro S hclose
        let U := if x ∈ S then insert y S else S.erase y
        have hu (v : V) (hv : v ≠ y) : v ∈ U ↔ v ∈ S := by
          unfold U
          split <;> simp [hv]
        have hyu : y ∈ U ↔ x ∈ S := by
          unfold U
          split <;> simp_all
        have haU := (OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.edge_closed s t ha U).mpr
          ((hu x hxy).trans hyu.symm)
        have hbU := (align U).mp haU
        have hcut := hcuts U (fun e he => by
          rw [← hAR] at he
          rcases mem_insert.mp he with rfl | he
          · exact haU
          rcases mem_insert.mp he with rfl | he
          · exact hbU
          obtain ⟨hs, ht⟩ := OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.no_incidence s t hy0 he
          exact (hu _ hs).trans ((hclose e he).trans (hu _ ht).symm))
        have hdel : Even (((univ.erase a).filter fun e =>
            decide (s e ∈ U) != decide (t e ∈ U)).card) := by
          rw [OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.cut_parity_erase_balanced s t haU]
          exact hcut
        have he := OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.change_even_degree s t
          (D := univ.erase a) S y (by simp [hDy])
        unfold U at hdel
        split at hdel
        · exact he.1.mp hdel
        · exact he.2.mp hdel
    · let R := A.erase a
      have hAR : insert a R = A := insert_erase haa
      have hRb : b ∉ R := fun h => hba (mem_erase.mp h).2
      refine ⟨insert b R, ?_, ?_, ?_⟩
      · intro e he
        rcases mem_insert.mp he with rfl | he
        · exact mem_erase.mpr ⟨hab.symm, mem_univ _⟩
        · exact mem_erase.mpr ⟨(mem_erase.mp he).1, mem_univ _⟩
      · intro v
        rw [show degIn s t (insert b R) v = degIn s t A v by
          rw [add_b R hRb, ← hAR, add_a R (notMem_erase _ _)]]
        exact hA v
      · intro S hclose
        have haS := (align S).mpr (hclose b (mem_insert_self _ _))
        rw [OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.cut_parity_erase_balanced s t haS]
        apply hcuts S
        intro e he
        rw [← hAR] at he
        rcases mem_insert.mp he with rfl | he
        · exact haS
        · exact hclose e (mem_insert_of_mem he)
  · have hba : b ∈ A := by
      by_contra hbA
      let R := (univ.erase a).erase b
      have hsub : A ⊆ R := by
        intro e he
        refine mem_erase.mpr ⟨fun h => hbA (h ▸ he), ?_⟩
        exact mem_erase.mpr ⟨fun h => haa (h ▸ he), mem_univ _⟩
      have ht := OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.degree_mono s t hsub y
      have he := add_b R (notMem_erase _ _) y
      rw [show insert b R = univ.erase a from insert_erase (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), hDy] at he
      simp [hxy, hdeg] at ht he
      omega
    refine ⟨A, fun e he => mem_erase.mpr ⟨fun h => haa (h ▸ he), mem_univ _⟩, hA, ?_⟩
    intro S hclose
    rw [OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.cut_parity_erase_balanced s t
      ((align S).mpr (hclose b hba))]
    exact hcuts S hclose

end

theorem main : H1 → H2 → OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.H1 := by
  classical
  intro noTwo hasTwo V E _ _ _ _ s t hV h3 _ hBip P hP hfull
  by_cases hsimple : ∀ a b, ((s a = s b ∧ t a = t b) ∨ (s a = t b ∧ t a = s b)) → a = b
  · by_cases hcut : ∃ S : Finset V, (univ.filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card = 2
    · exact hasTwo V E s t hV h3 hBip hsimple hcut P hP hfull
    · exact noTwo V E s t hV h3 hBip hsimple (fun S h => hcut ⟨S, h⟩) P hP hfull
  · push Not at hsimple
    obtain ⟨a, b, hb, hab⟩ := hsimple
    obtain ⟨χ, hχ⟩ := hBip
    have hxy : s a ≠ t a := fun h => hχ a (congrArg χ h)
    have ha : (s a = s a ∧ t a = t a) ∨ (s a = t a ∧ t a = s a) := Or.inl ⟨rfl, rfl⟩
    have hb' : (s b = s a ∧ t b = t a) ∨ (s b = t a ∧ t b = s a) :=
      hb.elim (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩) (fun h => Or.inr ⟨h.2.symm, h.1.symm⟩)
    obtain ⟨A, _, hA, hcuts⟩ := (hP univ).mp hfull
    refine ⟨{a, b}, ⟨a, by simp⟩, ?_, ?_⟩
    · intro v
      rw [OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.degIn_insert_of_notMem s t
        (show a ∉ ({b} : Finset E) by simp [hab]),
        OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.edge_degree s t hb' v]
      exact ⟨(if s a = v then 1 else 0) + (if t a = v then 1 else 0), by omega⟩
    · intro e he
      apply (hP _).mpr
      rcases mem_insert.mp he with rfl | he
      · exact parallel_removable s t A h3 hA hcuts hab hxy ha hb'
      · obtain rfl := mem_singleton.mp he
        exact parallel_removable s t A h3 hA hcuts hab.symm hxy hb' ha

end OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1_H1_R1
