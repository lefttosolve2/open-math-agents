import OMAStatements.S_arxiv_1903_01420
import Mathlib

-- Problem: fibers of type A Chevalley exponentiation maps lie on a simplex (arXiv 1903.01420)
-- Every x_j(t) is upper unitriangular, and for unitriangular A, B the first superdiagonal of
-- A B is the sum of those of A and B. Hence the sum of the first superdiagonal of f_Q(t) equals
-- ∑ t_k, so every t in a fiber has the same coordinate sum K; K > 0 since t = 0 gives p = 1.

namespace OMA.P1903_01420

open OMA.S_arxiv_1903_01420

theorem cs_lt {n : ℕ} (j : Fin n) : j.castSucc < j.succ := Fin.castSucc_lt_succ

def UT {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  (∀ i j : Fin (n + 1), j < i → A i j = 0) ∧ ∀ i, A i i = 1

/-- The sum of the first superdiagonal. -/
def sd {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  ∑ j : Fin n, A j.castSucc j.succ

theorem UT_one (n : ℕ) : UT (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  ⟨fun i j h => Matrix.one_apply_ne (ne_of_gt h), fun i => Matrix.one_apply_eq i⟩

theorem UT_mul {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : UT A) (hB : UT B) :
    UT (A * B) := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases lt_or_ge l i with hl | hl
    · rw [hA.1 i l hl, zero_mul]
    · rw [hB.1 l j (lt_of_lt_of_le h hl), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.2, hB.2, one_mul]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with hl | hl
      · rw [hA.1 i l hl, zero_mul]
      · rw [hB.1 l i hl, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem sd_entry_mul {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : UT A) (hB : UT B)
    (j : Fin n) : (A * B) j.castSucc j.succ = A j.castSucc j.succ + B j.castSucc j.succ := by
  rw [Matrix.mul_apply, Finset.sum_eq_add j.castSucc j.succ (cs_lt j).ne]
  · rw [hA.2, hB.2, one_mul, mul_one, add_comm]
  · intro l _ ⟨h1, h2⟩
    rcases lt_or_ge l j.castSucc with hl | hl
    · rw [hA.1 _ l hl, zero_mul]
    · have : j.succ < l := by
        rw [Fin.lt_def]; rw [Fin.le_def] at hl
        have h1' : l.val ≠ j.castSucc.val := fun h => h1 (Fin.ext h)
        have h2' : l.val ≠ j.succ.val := fun h => h2 (Fin.ext h)
        simp only [Fin.coe_castSucc, Fin.val_succ] at hl h1' h2' ⊢
        omega
      rw [hB.1 l _ this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sd_mul {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : UT A) (hB : UT B) :
    sd (A * B) = sd A + sd B := by
  unfold sd
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => sd_entry_mul hA hB j

theorem x_UT (n : ℕ) (j : Fin n) (t : ℝ) : UT (x n j t) := by
  refine ⟨fun a b h => ?_, fun a => ?_⟩
  · unfold x
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt h), zero_add]
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl, rfl⟩
    exact absurd h (not_lt.2 (cs_lt j).le)
  · unfold x
    rw [Matrix.add_apply, Matrix.one_apply_eq, add_eq_left]
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl, h⟩
    exact (cs_lt j).ne h.symm

theorem x_sd (n : ℕ) (j : Fin n) (t : ℝ) : sd (x n j t) = t := by
  unfold sd x
  have : ∀ i : Fin n, (1 + Matrix.single j.castSucc j.succ t : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      i.castSucc i.succ = if j = i then t else 0 := by
    intro i
    rw [Matrix.add_apply, Matrix.one_apply_ne (cs_lt i).ne, zero_add]
    by_cases h : j = i
    · subst h; rw [if_pos rfl, Matrix.single_apply_same]
    · rw [if_neg h]
      apply Matrix.single_apply_of_ne
      rintro ⟨h1, -⟩
      exact h (Fin.castSucc_injective _ h1)
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem f_UT_sd (n : ℕ) : ∀ (d : ℕ) (Q : Fin d → Fin n) (t : Fin d → ℝ),
    UT (f n d Q t) ∧ sd (f n d Q t) = ∑ k, t k := by
  intro d
  induction d with
  | zero =>
    intro Q t
    simp only [f, List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.sum_empty]
    refine ⟨UT_one n, ?_⟩
    unfold sd
    exact Finset.sum_eq_zero fun j _ => Matrix.one_apply_ne (cs_lt j).ne
  | succ d ih =>
    intro Q t
    have e : f n (d + 1) Q t = x n (Q 0) (t 0) * f n d (fun k => Q k.succ) (fun k => t k.succ) := by
      simp only [f, List.ofFn_succ, List.prod_cons]
    obtain ⟨h1, h2⟩ := ih (fun k => Q k.succ) (fun k => t k.succ)
    rw [e]
    refine ⟨UT_mul (x_UT n _ _) h1, ?_⟩
    rw [sd_mul (x_UT n _ _) h1, x_sd, h2, Fin.sum_univ_succ]

end OMA.P1903_01420

open OMA.S_arxiv_1903_01420 OMA.P1903_01420 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_01420.main := by
  intro n d Q p hp
  by_cases hne : ∃ t0 : Fin d → ℝ, (∀ k, 0 ≤ t0 k) ∧ f n d Q t0 = p
  · obtain ⟨t0, ht0, hf0⟩ := hne
    refine ⟨∑ k, t0 k, ?_, ?_⟩
    · rcases (Finset.sum_nonneg fun k _ => ht0 k).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz : ∀ k, t0 k = 0 := fun k =>
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ => ht0 k).1 h.symm k (Finset.mem_univ k)
        apply hp
        rw [← hf0]
        simp only [f, x, hz, Matrix.single_zero, add_zero]
        simp
    · ext t
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨ht, hft⟩
        refine ⟨⟨ht, ?_⟩, hft⟩
        rw [← (f_UT_sd n d Q t).2, ← (f_UT_sd n d Q t0).2, hft, hf0]
      · rintro ⟨⟨ht, -⟩, hft⟩
        exact ⟨ht, hft⟩
  · refine ⟨1, one_pos, ?_⟩
    ext t
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨ht, hft⟩
      exact absurd ⟨t, ht, hft⟩ hne
    · rintro ⟨⟨ht, -⟩, hft⟩
      exact ⟨ht, hft⟩
