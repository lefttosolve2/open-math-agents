import OMAStatements.S_mo_171803
import Mathlib

namespace MO171803Aux

open OMA.S_mo_171803

theorem height_sq (i : Fin 3) (b : Bool) (y : Point) : (height i b y) ^ 2 = (y i) ^ 2 := by
  unfold height
  split_ifs <;> ring

theorem cone_off (i : Fin 3) (b : Bool) (y : Point) (h : cone i b y) (j : Fin 3) (hj : j ≠ i) :
    (y j) ^ 2 < (y i) ^ 2 := by
  obtain ⟨_, _, h3⟩ := h
  rw [height_sq] at h3
  have := Finset.single_le_sum (f := fun k => (y k) ^ 2) (fun k _ => sq_nonneg (y k))
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  linarith

theorem cone_lt_one (i : Fin 3) (b : Bool) (y : Point) (h : cone i b y) (j : Fin 3) :
    (y j) ^ 2 < 1 := by
  have hi : (y i) ^ 2 < 1 := by
    obtain ⟨h1, h2, _⟩ := h
    rw [← height_sq i b y]
    nlinarith
  by_cases hj : j = i
  · subst hj; exact hi
  · exact (cone_off i b y h j hj).trans hi

theorem cone_sign (i : Fin 3) (b : Bool) (y : Point) (h : cone i b y) :
    (b = true → 0 < y i) ∧ (b = false → y i < 0) := by
  obtain ⟨h1, _, _⟩ := h
  unfold height at h1
  constructor
  · intro hb; subst hb; simpa using h1
  · intro hb; subst hb; simp at h1; linarith

theorem int_eq (x : ℝ) (a b : ℤ) (ha : (x - 2 * (a : ℝ)) ^ 2 < 1) (hb : (x - 2 * (b : ℝ)) ^ 2 < 1) :
    a = b := by
  have ha' : -1 < x - 2 * (a : ℝ) ∧ x - 2 * (a : ℝ) < 1 := ⟨by nlinarith, by nlinarith⟩
  have hb' : -1 < x - 2 * (b : ℝ) ∧ x - 2 * (b : ℝ) < 1 := ⟨by nlinarith, by nlinarith⟩
  have h1 : ((a - b : ℤ) : ℝ) < 1 := by push_cast; linarith [ha'.1, ha'.2, hb'.1, hb'.2]
  have h2 : (-1 : ℝ) < ((a - b : ℤ) : ℝ) := by push_cast; linarith [ha'.1, ha'.2, hb'.1, hb'.2]
  have h3 : a - b < 1 := by exact_mod_cast h1
  have h4 : -1 < a - b := by exact_mod_cast h2
  omega

theorem disjoint_part : ∀ c d : Label, c ≠ d → ∀ x : Point, ¬ (translated c x ∧ translated d x) := by
  rintro ⟨cc, i, b⟩ ⟨dd, i', b'⟩ hne x ⟨hc, hd⟩
  unfold translated at hc hd
  simp only at hc hd
  have hcell : cc = dd := by
    funext j
    exact int_eq (x j) (cc j) (dd j) (cone_lt_one i b _ hc j) (cone_lt_one i' b' _ hd j)
  subst hcell
  have hi : i = i' := by
    by_contra hii
    have e1 := cone_off i b _ hc i' (Ne.symm hii)
    have e2 := cone_off i' b' _ hd i hii
    linarith
  subst hi
  have hb : b = b' := by
    have s1 := cone_sign i b _ hc
    have s2 := cone_sign i b' _ hd
    cases b <;> cases b'
    · rfl
    · have := s1.2 rfl; have := s2.1 rfl; linarith
    · have := s1.1 rfl; have := s2.2 rfl; linarith
    · rfl
  subst hb
  exact hne rfl

end MO171803Aux

theorem OMA.solution : type_of% @OMA.S_mo_171803.main := by
  refine ⟨MO171803Aux.disjoint_part, ?_⟩
  rw [intervalIntegral.integral_const_mul, integral_pow]
  ring
