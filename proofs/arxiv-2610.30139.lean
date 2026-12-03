import OMAStatements.S_arxiv_2610_30139
import Mathlib

open OMA.S_arxiv_2610_30139

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_30139.main := by
  intro P E K V _ _ _ _ _ commodity roads transit d W f c C hC hc x hx
  have hx0 := hx.1
  have hload : ∀ e, 0 ≤ edgeLoad roads x e := by
    intro e
    unfold edgeLoad
    exact Finset.sum_nonneg (fun p _ => hx0 p)
  have hswap : ∑ e, c e * (edgeLoad roads x e / C) =
      ∑ p, x p * ((∑ e ∈ roads p, c e) / C) := by
    unfold edgeLoad
    simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_div, mul_div_assoc']
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    simp only [mul_ite, mul_zero, ite_div, zero_div]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have h1 : ∑ p, x p * ((∑ e ∈ roads p, c e) / C + ∑ v ∈ transit p, f v) =
      ∑ e, c e * (edgeLoad roads x e / C) + ∑ p, x p * ∑ v ∈ transit p, f v := by
    rw [hswap, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  refine ⟨fun e => ⟨div_nonneg (hload e) hC.le, by field_simp⟩, ?_, ?_⟩
  · simp only
    rw [h1]
  · intro y hy
    simp only
    rw [h1]
    have hs : ∑ e, c e * (edgeLoad roads x e / C) ≤ ∑ e, c e * y e :=
      Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hC).2 (by linarith [hy e])) (hc e)
    linarith
