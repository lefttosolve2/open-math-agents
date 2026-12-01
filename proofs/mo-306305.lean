import OMAStatements.S_mo_306305
import Mathlib
open MvPolynomial
private theorem sep {K : Type} [Field K] (x y : Fin 3 → K) (hy : y ≠ 0) (h : ∀ a : K, x ≠ a • y) : ∃ f : MvPolynomial (Fin 3) K, f.IsHomogeneous 1 ∧ eval x f ≠ 0 ∧ eval y f = 0 := by
  classical
  obtain ⟨b,hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra! hh
    exact hy (funext hh)
  obtain ⟨a,ha⟩ : ∃ a, y b * x a - x b * y a ≠ 0 := by
    by_contra! hh
    apply h (x b / y b)
    funext a
    change x a = x b / y b * y a
    field_simp
    linear_combination hh a
  refine ⟨C (y b) * X a - C (y a) * X b, ?_, ?_, ?_⟩
  · apply IsHomogeneous.sub <;> simpa using (isHomogeneous_C (Fin 3) _).mul (isHomogeneous_X K _)
  · simpa [mul_comm] using ha
  · simp [mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_306305.main := by
  classical
  intro K _ s p hn hd v
  have basis (i : Fin s) : ∃ f : MvPolynomial (Fin 3) K, f.IsHomogeneous (s-1) ∧ eval (p i) f = v i ∧ ∀ j, j ≠ i → eval (p j) f = 0 := by
    have build (t : Finset (Fin s)) (ht : i ∉ t) : ∃ g : MvPolynomial (Fin 3) K, g.IsHomogeneous t.card ∧ eval (p i) g ≠ 0 ∧ ∀ j ∈ t, eval (p j) g = 0 := by
      induction t using Finset.induction_on with
      | empty => exact ⟨1, by simpa using (isHomogeneous_C (Fin 3) (1:K)), by simp, by simp⟩
      | @insert j t hj ih =>
        obtain ⟨g,hg,hgi,hgt⟩ := ih (fun h => ht (Finset.mem_insert_of_mem h))
        obtain ⟨f,hf,hfi,hfj⟩ := sep (p i) (p j) (hn j) (hd i j (by rintro rfl; simp at ht))
        refine ⟨g*f, by simpa [Finset.card_insert_of_notMem hj] using hg.mul hf, by simpa using mul_ne_zero hgi hfi, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · simp [hfj]
        · simp [hgt _ hk]
    obtain ⟨g,hg,hi,hj⟩ := build (Finset.univ.erase i) (by simp)
    refine ⟨C (v i / eval (p i) g) * g, ?_, by simp [hi], ?_⟩
    · simpa using (isHomogeneous_C (Fin 3) (v i / eval (p i) g)).mul hg
    · intro j h
      simp [hj j (by simpa using h)]
  choose f hf he hz using basis
  refine ⟨∑ i, f i, ?_, ?_⟩
  · exact (homogeneousSubmodule (Fin 3) K (s-1)).sum_mem (fun i _ => hf i)
  · intro i
    rw [map_sum, Finset.sum_eq_single i]
    · exact he i
    · intro j _ h
      exact hz j i h.symm
    · simp