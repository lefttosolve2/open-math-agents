-- Upstream: statements/mo-511509.lean (declaration OMA.S_mo_511509.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_511509
import Mathlib

open OMA.S_mo_511509

namespace SB511509

lemma part1 {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    (l11 A) ^ 2 ≤ (suppSize A : ℝ) * frobSq A := by
  classical
  set s := Finset.univ.filter (fun p : Fin M × Fin M => A p.1 p.2 ≠ 0)
  have h1 : l11 A = ∑ p ∈ s, (1 : ℝ) * |A p.1 p.2| := by
    unfold l11
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : A p.1 p.2 = 0 <;> simp [h]
  have h2 : frobSq A = ∑ p ∈ s, |A p.1 p.2| ^ 2 := by
    unfold frobSq
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : A p.1 p.2 = 0 <;> simp [h, sq_abs]
  have h3 : (suppSize A : ℝ) = ∑ p ∈ s, (1 : ℝ) ^ 2 := by
    simp [suppSize, s]
  rw [h1, h2, h3]
  exact Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun p => |A p.1 p.2|)

lemma frob_nonneg {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun p _ => sq_nonneg _

lemma supp_le {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : (suppSize A : ℝ) ≤ (M : ℝ) * M := by
  have : suppSize A ≤ M * M := by
    unfold suppSize
    calc _ ≤ (Finset.univ : Finset (Fin M × Fin M)).card := Finset.card_filter_le _ _
      _ = M * M := by simp
  exact_mod_cast this

lemma supp_proj {M K : ℕ} (P Q : Matrix (Fin M) (Fin M) ℝ) (hP : IsCoordProj K P)
    (hQ : IsCoordProj K Q) : (suppSize (P - Q) : ℝ) ≤ 2 * (K : ℝ) := by
  classical
  obtain ⟨S, hS, hPS⟩ := hP
  obtain ⟨T, hT, hQT⟩ := hQ
  have hsub : Finset.univ.filter (fun p : Fin M × Fin M => (P - Q) p.1 p.2 ≠ 0) ⊆
      (S ∪ T).image (fun i => (i, i)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.sub_apply, hPS, hQT] at hp
    simp only [Finset.mem_image, Finset.mem_union]
    by_cases hij : p.1 = p.2
    · by_cases h1 : p.1 ∈ S
      · exact ⟨p.1, Or.inl h1, Prod.ext rfl hij⟩
      · by_cases h2 : p.1 ∈ T
        · exact ⟨p.1, Or.inr h2, Prod.ext rfl hij⟩
        · simp [h1, h2] at hp
    · simp [hij] at hp
  have : suppSize (P - Q) ≤ 2 * K := by
    unfold suppSize
    calc _ ≤ ((S ∪ T).image (fun i => (i, i))).card := Finset.card_le_card hsub
      _ ≤ (S ∪ T).card := Finset.card_image_le
      _ ≤ S.card + T.card := Finset.card_union_le _ _
      _ = 2 * K := by omega
  exact_mod_cast this

end SB511509

open SB511509 in
theorem OMA.solution : type_of% @OMA.S_mo_511509.main := by
  intro M
  refine ⟨part1, fun A => (part1 A).trans ?_, fun K P Q hP hQ => (part1 _).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (supp_le A) (frob_nonneg A)
  · exact mul_le_mul_of_nonneg_right (supp_proj P Q hP hQ) (frob_nonneg _)
