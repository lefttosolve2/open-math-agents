import OMAStatements.S_mo_511509
import Mathlib

-- Problem: mo-511509
-- Upstream: https://mathoverflow.net/questions/511509
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_511509

open OMA.S_mo_511509

private theorem support_bound {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    (l11 A) ^ 2 ≤ (suppSize A : ℝ) * frobSq A := by
  classical
  let s := Finset.univ.filter (fun p : Fin M × Fin M => A p.1 p.2 ≠ 0)
  have restrict_sum (f : ℝ → ℝ) (hf : f 0 = 0) :
      ∑ p ∈ s, f (A p.1 p.2) = ∑ p : Fin M × Fin M, f (A p.1 p.2) := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro p _ hp
    have hz : A p.1 p.2 = 0 := by
      by_contra h
      exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simpa only [hz] using hf
  unfold l11 frobSq suppSize
  rw [← restrict_sum abs (abs_zero), ← restrict_sum (fun x => x ^ 2) (by simp)]
  simpa only [sq_abs] using
    _root_.sq_sum_le_card_mul_sum_sq (s := s) (f := fun p => |A p.1 p.2|)

private theorem frobSq_nonneg {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    0 ≤ frobSq A :=
  Finset.sum_nonneg fun p _ => sq_nonneg (A p.1 p.2)

private theorem coord_support {M K : ℕ} {P Q : Matrix (Fin M) (Fin M) ℝ}
    (hP : IsCoordProj K P) (hQ : IsCoordProj K Q) :
    suppSize (P - Q) ≤ 2 * K := by
  classical
  obtain ⟨S, hS, hP⟩ := hP
  obtain ⟨T, hT, hQ⟩ := hQ
  let diag : Fin M → Fin M × Fin M := fun i => (i, i)
  have hsub :
      (Finset.univ.filter (fun p : Fin M × Fin M => (P - Q) p.1 p.2 ≠ 0)) ⊆
        (S ∪ T).image diag := by
    rintro ⟨i, j⟩ h
    have hn := (Finset.mem_filter.mp h).2
    change P i j - Q i j ≠ 0 at hn
    rw [hP i j, hQ i j] at hn
    have hij : i = j := by
      by_contra hne
      simp [hne] at hn
    subst j
    have hi : i ∈ S ∪ T := by
      by_contra hnmem
      have hs : i ∉ S := fun hs => hnmem (Finset.mem_union.mpr (Or.inl hs))
      have ht : i ∉ T := fun ht => hnmem (Finset.mem_union.mpr (Or.inr ht))
      simp [hs, ht] at hn
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  calc
    suppSize (P - Q) ≤ ((S ∪ T).image diag).card := Finset.card_le_card hsub
    _ ≤ (S ∪ T).card := Finset.card_image_le
    _ ≤ S.card + T.card := Finset.card_union_le S T
    _ = 2 * K := by rw [hS, hT, two_mul]

end OMA.Aux_mo_511509

theorem OMA.solution : type_of% @OMA.S_mo_511509.main := by
  open OMA.S_mo_511509 OMA.Aux_mo_511509 in
  intro M
  refine ⟨support_bound, ?_, ?_⟩
  · intro A
    have h : suppSize A ≤ M * M := by
      unfold suppSize
      simpa using
        (Finset.card_filter_le Finset.univ (fun p : Fin M × Fin M => A p.1 p.2 ≠ 0))
    have hcast : (suppSize A : ℝ) ≤ (M : ℝ) * M := by exact_mod_cast h
    exact (support_bound A).trans (mul_le_mul_of_nonneg_right hcast (frobSq_nonneg A))
  · intro K P Q hP hQ
    have hcast : (suppSize (P - Q) : ℝ) ≤ 2 * (K : ℝ) := by
      exact_mod_cast coord_support hP hQ
    exact (support_bound (P - Q)).trans
      (mul_le_mul_of_nonneg_right hcast (frobSq_nonneg (P - Q)))
