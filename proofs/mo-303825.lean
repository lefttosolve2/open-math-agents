import OMAStatements.S_mo_303825
import Mathlib

/-!
Following the comment of fedja on the question: write the diagonal intersection as
`(1 - s) P + s R = (1 - t) Q + t S` for vertices `P, Q, R, S` in cyclic order. When
`t ≤ min (s, 1 - s)` the fourth vertex `P + R - Q` of the parallelogram on the sides at `Q` is
the convex combination `((s - t) P + (1 - s - t) R + t S) / (1 - t)`, so it lies in the
quadrilateral, and `P + Q + R + S = (P + R - Q) + 2 Q + S`. Relabelling the vertices, one of
four such inequalities always holds.
-/

namespace OMA.P303825

open OMA.S_mo_303825

lemma toR_add (p q : ℤ × ℤ) : toR (p + q) = toR p + toR q := by
  ext <;> simp [toR]

lemma toR_sub (p q : ℤ × ℤ) : toR (p - q) = toR p - toR q := by
  ext <;> simp [toR]

lemma combo3 {E : Type*} [AddCommGroup E] [Module ℝ E] {T : Set E} {p q r : E}
    (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) : a • p + b • q + c • r ∈ convexHull ℝ T := by
  have := (convex_convexHull ℝ T).sum_mem (t := Finset.univ) (w := ![a, b, c]) (z := ![p, q, r])
    (by intro i _; fin_cases i <;> simp [ha, hb, hc])
    (by simp [Fin.sum_univ_three, h])
    (by
      intro i _
      fin_cases i
      · exact subset_convexHull ℝ T hp
      · exact subset_convexHull ℝ T hq
      · exact subset_convexHull ℝ T hr)
  simpa [Fin.sum_univ_three] using this

lemma corner {E : Type*} [AddCommGroup E] [Module ℝ E] {T : Set E} {P Q R S : E}
    (hP : P ∈ T) (hR : R ∈ T) (hS : S ∈ T) {s t : ℝ} (ht0 : 0 ≤ t) (h1 : t ≤ s)
    (h2 : t ≤ 1 - s) (H : (1 - s) • P + s • R = (1 - t) • Q + t • S) :
    P + R - Q ∈ convexHull ℝ T := by
  have hpos : 0 < 1 - t := by linarith
  have e : (1 - t) • (P + R - Q) = (s - t) • P + (1 - s - t) • R + t • S := by
    linear_combination (norm := module) H
  have key : P + R - Q =
      ((s - t) / (1 - t)) • P + ((1 - s - t) / (1 - t)) • R + (t / (1 - t)) • S := by
    calc P + R - Q = (1 - t)⁻¹ • ((1 - t) • (P + R - Q)) := by
          rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      _ = _ := by rw [e]; simp only [smul_add, smul_smul, div_eq_inv_mul]
  rw [key]
  refine combo3 hP hR hS (div_nonneg (by linarith) hpos.le) (div_nonneg (by linarith) hpos.le)
    (div_nonneg ht0 hpos.le) ?_
  field_simp
  ring

lemma build (x : Fin 4 → ℤ × ℤ) (a b c d : ℤ × ℤ) (hsum : ∑ i, x i = a + b + c + d)
    (hb : toR b ∈ Set.range (fun i => toR (x i))) (hd : toR d ∈ Set.range (fun i => toR (x i)))
    (hc : toR a + toR c - toR b ∈ convexHull ℝ (Set.range (fun i => toR (x i)))) :
    ∃ (y : Fin 3 → ℤ × ℤ) (c : Fin 3 → ℕ),
      (∀ j, toR (y j) ∈ convexHull ℝ (Set.range (fun i => toR (x i)))) ∧
      ∑ i, x i = ∑ j, c j • y j := by
  refine ⟨![a + c - b, b, d], ![1, 2, 1], ?_, ?_⟩
  · intro j
    fin_cases j
    · simpa [toR_sub, toR_add] using hc
    · exact subset_convexHull ℝ _ hb
    · exact subset_convexHull ℝ _ hd
  · rw [hsum, Fin.sum_univ_three]
    change a + b + c + d = 1 • (a + c - b) + 2 • b + 1 • d
    abel

lemma cases4 {s t : ℝ} :
    (t ≤ s ∧ t ≤ 1 - s) ∨ (1 - t ≤ s ∧ 1 - t ≤ 1 - s) ∨ (s ≤ t ∧ s ≤ 1 - t) ∨
      (1 - s ≤ t ∧ 1 - s ≤ 1 - t) := by
  rcases le_total t (1 - t) with h1 | h1 <;> rcases le_total s (1 - s) with h2 | h2 <;>
    rcases le_total t s with h3 | h3 <;> rcases le_total t (1 - s) with h4 | h4 <;>
    first
    | exact Or.inl ⟨by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

end OMA.P303825

open OMA.S_mo_303825 OMA.P303825 in
theorem OMA.solution : type_of% @OMA.S_mo_303825.main := by
  intro x _ ⟨σ, s, t, hs0, hs1, ht0, ht1, H⟩
  have mem : ∀ i, toR (x (σ i)) ∈ Set.range (fun i => toR (x i)) := fun i => ⟨σ i, rfl⟩
  have hsum : ∑ i, x i = x (σ 0) + x (σ 1) + x (σ 2) + x (σ 3) := by
    rw [← Equiv.sum_comp σ x, Fin.sum_univ_four]
  rcases cases4 (s := s) (t := t) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact build x (x (σ 0)) (x (σ 1)) (x (σ 2)) (x (σ 3)) hsum (mem 1) (mem 3)
      (corner (mem 0) (mem 2) (mem 3) ht0 h1 h2 H)
  · refine build x (x (σ 0)) (x (σ 3)) (x (σ 2)) (x (σ 1)) (by rw [hsum]; abel) (mem 3) (mem 1)
      (corner (mem 0) (mem 2) (mem 1) (t := 1 - t) (by linarith) h1 h2 ?_)
    rw [H]; simp only [sub_sub_cancel]; abel
  · exact build x (x (σ 1)) (x (σ 0)) (x (σ 3)) (x (σ 2)) (by rw [hsum]; abel) (mem 0) (mem 2)
      (corner (mem 1) (mem 3) (mem 2) hs0 h1 h2 H.symm)
  · refine build x (x (σ 1)) (x (σ 2)) (x (σ 3)) (x (σ 0)) (by rw [hsum]; abel) (mem 2) (mem 0)
      (corner (mem 1) (mem 3) (mem 0) (s := t) (t := 1 - s) (by linarith) h1 h2 ?_)
    rw [← H]; simp only [sub_sub_cancel]; abel
