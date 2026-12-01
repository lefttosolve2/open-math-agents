import OMAStatements.S_arxiv_2603_17618
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_17618.main := by
  intro Q I _ product leftDiv rightDiv K _ ρ mapProduct separates
  -- associativity, by separation
  have hassoc : ∀ x y z, product (product x y) z = product x (product y z) := by
    intro x y z
    apply separates
    intro i
    rw [mapProduct, mapProduct, mapProduct, mapProduct, mul_assoc]
  -- a right-neutral element for one point is sent to 1 by every map
  obtain ⟨a⟩ := ‹Nonempty Q›
  obtain ⟨e, he⟩ := (leftDiv a).2 a
  have hρe : ∀ i, ρ i e = 1 := by
    intro i
    have h := mapProduct i a e
    rw [he] at h
    have h2 : ρ i a * ρ i e = ρ i a * 1 := by rw [mul_one]; exact h.symm
    exact mul_left_cancel h2
  have hone_mul : ∀ x, product e x = x := by
    intro x
    apply separates
    intro i
    rw [mapProduct, hρe, one_mul]
  -- left inverses
  have hinvex : ∀ x, ∃ y, product y x = e := by
    intro x
    obtain ⟨y, hy⟩ := (leftDiv x).2 e
    refine ⟨y, ?_⟩
    apply separates
    intro i
    have h := mapProduct i x y
    rw [hy, hρe] at h
    rw [mapProduct, hρe]
    have h3 : ρ i y = (ρ i x)⁻¹ := eq_inv_of_mul_eq_one_right h.symm
    rw [h3, inv_mul_cancel]
  choose inv hinv using hinvex
  refine ⟨hassoc, ?_⟩
  letI : Mul Q := ⟨product⟩
  letI : One Q := ⟨e⟩
  letI : Inv Q := ⟨inv⟩
  exact ⟨Group.ofLeftAxioms hassoc hone_mul hinv, fun _ _ => rfl⟩
