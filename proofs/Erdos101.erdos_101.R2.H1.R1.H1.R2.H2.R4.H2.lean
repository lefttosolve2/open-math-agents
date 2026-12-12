import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R4
import Mathlib

/-
A row of a bipartite graph of density ρ sees columns that support at least
ρ² times the square of the side length in edges. Keep these edges, deleting
the row's entire colour class. Unless that class was popular, this leaves
at least half of the guarantee and we can repeat. Running the construction
in the other direction within the surviving edges supplies the columns.
-/

open Finset
open scoped Classical

namespace ColouredGrid

variable {V E : Type} {S : Finset V} {T : Finset E} {x y : E → V}

private theorem star {ρ : ℝ} (hρ : 0 < ρ) (hs : 0 < S.card)
    (ht : ρ * (S.card : ℝ)^2 ≤ T.card)
    (hmem : ∀ e ∈ T, x e ∈ S ∧ y e ∈ S)
    (hinj : (T : Set E).InjOn (fun e => (x e, y e))) :
    ∃ a : V, ∃ U ⊆ T, ρ^2 * (S.card : ℝ)^2 ≤ U.card ∧
      ∀ e ∈ U, ∃ f ∈ T, x f = a ∧ y f = y e := by
  let d := fun b : V => (T.filter fun e => y e = b).card
  have hx : ∀ e ∈ T, x e ∈ S := fun e he => (hmem e he).1
  have hy : ∀ e ∈ T, y e ∈ S := fun e he => (hmem e he).2
  have hd : ∑ b ∈ S, d b = T.card := by
    simpa [d] using sum_fiberwise_of_maps_to hy (fun _ => (1 : ℕ))
  have hcs : (T.card : ℝ)^2 ≤ S.card * (∑ b ∈ S, (d b : ℝ)^2) := by
    have h := sum_mul_sq_le_sq_mul_sq S (fun _ => 1 : V → ℝ) (fun b => (d b : ℝ))
    have hd' : ∑ b ∈ S, (d b : ℝ) = T.card := by exact_mod_cast hd
    simpa [hd'] using h
  have hmass : (∑ _a ∈ S, ρ^2 * (S.card : ℝ)^2) ≤
      ∑ a ∈ S, ∑ f ∈ T with x f = a, (d (y f) : ℝ) := by
    rw [sum_fiberwise_of_maps_to hx, ← sum_fiberwise_of_maps_to' hy (fun b => (d b : ℝ))]
    simp only [sum_const, nsmul_eq_mul]
    change (S.card : ℝ) * _ ≤ ∑ b ∈ S, (d b : ℝ) * d b
    simp only [← sq]
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < S.card by exact_mod_cast hs)
    calc
      _ = (ρ * (S.card : ℝ)^2)^2 := by ring
      _ ≤ (T.card : ℝ)^2 := pow_le_pow_left₀ (by positivity) ht 2
      _ ≤ _ := hcs
  obtain ⟨a, _, ha⟩ := exists_le_of_sum_le (card_pos.mp hs) hmass
  let row := T.filter fun e => x e = a
  have hi : Set.InjOn y ↑row := by
    intro e he f hf heq
    obtain ⟨heT, he'⟩ := mem_filter.mp he
    obtain ⟨hfT, hf'⟩ := mem_filter.mp hf
    exact hinj heT hfT (Prod.ext (he'.trans hf'.symm) heq)
  refine ⟨a, T.filter (fun e => y e ∈ row.image y), filter_subset _ _, ?_, ?_⟩
  · have hsum := sum_card_fiberwise_eq_card_filter T (row.image y) y
    rw [sum_image hi] at hsum
    rw [← hsum, Nat.cast_sum]
    exact ha
  · intro e he
    obtain ⟨f, hf, hfe⟩ := mem_image.mp (mem_filter.mp he).2
    exact ⟨f, (mem_filter.mp hf).1, (mem_filter.mp hf).2, hfe⟩

private theorem dense_nonempty {U : Finset E} {δ : ℝ} (hδ : 0 < δ)
    (hs : 0 < S.card) (hu : δ * (S.card : ℝ)^2 ≤ U.card) : U.Nonempty := by
  have hp : (0 : ℝ) < U.card := lt_of_lt_of_le (by positivity) hu
  exact card_pos.mp (by exact_mod_cast hp)

private theorem rows (k : ℕ) : ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧
    ∀ (V E : Type) (S : Finset V) (T : Finset E) (x y : E → V) (u : V → ℝ),
    0 < S.card → ρ * (S.card : ℝ)^2 ≤ T.card →
    (∀ e ∈ T, x e ∈ S ∧ y e ∈ S) →
    (T : Set E).InjOn (fun e => (x e, y e)) →
    (∀ A ⊆ T, ∀ c : ℝ, (∀ e ∈ A, u (x e) = c) → (A.card : ℝ) < δ * (S.card : ℝ)^2) →
    ∃ r : Fin k → V, Function.Injective (u ∘ r) ∧
      ∃ U ⊆ T, δ * (S.card : ℝ)^2 ≤ U.card ∧
        ∀ i, ∀ e ∈ U, ∃ f ∈ T, x f = r i ∧ y f = y e := by
  induction k with
  | zero =>
    intro ρ hρ
    refine ⟨ρ, hρ, ?_⟩
    intro V E S T x y u _ ht _ _ _
    exact ⟨Fin.elim0, Function.injective_of_subsingleton _, T, le_rfl, ht, fun i => i.elim0⟩
  | succ k ih =>
    intro ρ hρ
    obtain ⟨δ, hδ, step⟩ := ih (ρ^2 / 2) (by positivity)
    refine ⟨min (ρ^2 / 2) δ, by positivity, ?_⟩
    intro V E S T x y u hs ht hmem hinj hsmall
    obtain ⟨a, U, hUT, hu, ha⟩ := star hρ hs ht hmem hinj
    let W := U.filter fun e => ¬u (x e) = u a
    have hWU : W ⊆ U := filter_subset _ _
    have hWT := hWU.trans hUT
    have hw : ρ^2 / 2 * (S.card : ℝ)^2 ≤ W.card := by
      let A := U.filter fun e => u (x e) = u a
      have hA := hsmall A ((filter_subset _ _).trans hUT) (u a) (fun _ he => (mem_filter.mp he).2)
      have hA' := hA.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      have hsum : A.card + W.card = U.card := card_filter_add_card_filter_not _
      have hsum' : (A.card : ℝ) + W.card = U.card := by exact_mod_cast hsum
      linarith
    obtain ⟨r, hr, B, hBW, hb, hrB⟩ := step V E S W x y u hs hw
      (fun e he => hmem e (hWT he)) (hinj.mono hWT) (by
        intro A hA c hc
        exact (hsmall A (hA.trans hWT) c hc).trans_le
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
    refine ⟨Fin.cons a r, ?_, B, hBW.trans hWT,
      le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) hb, ?_⟩
    · rw [show u ∘ Fin.cons a r = Fin.cons (u a) (u ∘ r) by
        funext i; cases i using Fin.cases <;> simp]
      refine Fin.cons_injective_iff.mpr ⟨?_, hr⟩
      rintro ⟨i, hi⟩
      obtain ⟨e, he⟩ := dense_nonempty hδ hs hb
      obtain ⟨f, hf, hxf, _⟩ := hrB i e he
      exact (mem_filter.mp hf).2 ((congrArg u hxf).trans hi)
    · intro i e he
      cases i using Fin.cases with
      | zero => simpa using ha e (hWU (hBW he))
      | succ i =>
        obtain ⟨f, hf, hx, hy⟩ := hrB i e he
        exact ⟨f, hWT hf, by simpa using hx, hy⟩

end ColouredGrid

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R4.H2 := by
  intro ρ hρ
  obtain ⟨α, hα, row⟩ := ColouredGrid.rows 3 ρ hρ
  obtain ⟨β, hβ, col⟩ := ColouredGrid.rows 3 α hα
  refine ⟨min α β, by positivity, ?_⟩
  intro S E T x y u v hs ht hmem hinj
  by_cases h : ∃ U ⊆ T, min α β * (S.card : ℝ)^2 ≤ U.card ∧
      ∃ c : ℝ, (∀ e ∈ U, u (x e) = c) ∨ (∀ e ∈ U, v (y e) = c)
  · exact Or.inl h
  right
  obtain ⟨r, hr, U, hUT, hu, hrU⟩ := row _ E S T x y u hs ht hmem hinj (by
    intro A hA c hc
    apply lt_of_not_ge
    intro hle
    exact h ⟨A, hA, (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hle,
      c, Or.inl hc⟩)
  obtain ⟨s, hs', B, _, hb, hsB⟩ := col _ E S U y x v hs hu
    (fun e he => (hmem e (hUT he)).symm)
    (fun _ he _ hf hxy => hinj (hUT he) (hUT hf) (congrArg Prod.swap hxy)) (by
      intro A hA c hc
      apply lt_of_not_ge
      intro hle
      exact h ⟨A, hA.trans hUT,
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hle, c, Or.inr hc⟩)
  obtain ⟨e, he⟩ := ColouredGrid.dense_nonempty hβ hs hb
  refine ⟨r, s, hr, hs', ?_⟩
  intro i j
  obtain ⟨f, hf, hy, _⟩ := hsB j e he
  obtain ⟨g, hg, hx, hgf⟩ := hrU i f hf
  exact ⟨g, hg, hx, hgf.trans hy⟩
