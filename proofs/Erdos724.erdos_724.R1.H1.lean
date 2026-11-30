import OMAReductions.R_Erdos724_erdos_724_R1
import Mathlib

open Filter

namespace OMA.Aux_Erdos724_erdos_724_R1_H1

/-- A family of `t` pairwise orthogonal Latin matrices of order `n ≥ 2` gives `t ≤ maxMOLS n`. -/
lemma le_maxMOLS {n t : ℕ} (hn : 2 ≤ n) (L : Fin t → Fin n → Fin n → Fin n)
    (hrow : ∀ a i, Function.Injective (fun j => L a i j))
    (hcol : ∀ a j, Function.Injective (fun i => L a i j))
    (hort : ∀ a b : Fin t, a ≠ b →
      Function.Injective (fun p : Fin n × Fin n => (L a p.1 p.2, L b p.1 p.2))) :
    t ≤ Erdos724.maxMOLS n := by
  classical
  let F : Fin t → LatinSquare n := fun a =>
    { mat := L a
      row_injective := fun i => hrow a i
      col_injective := fun j => hcol a j }
  have hFmat : ∀ a, (F a).mat = L a := fun a => rfl
  have hFinj : Function.Injective F := by
    intro a b hab
    by_contra hne
    have hLab : L a = L b := congrArg LatinSquare.mat hab
    have hinj := hort a b hne
    rw [hLab] at hinj
    have hinj' : Function.Injective (fun p : Fin n × Fin n => L b p.1 p.2) := by
      intro p q hpq
      apply hinj
      simp only [Prod.mk.injEq]
      exact ⟨hpq, hpq⟩
    have hcard := Fintype.card_le_of_injective _ hinj'
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard
    nlinarith
  unfold Erdos724.maxMOLS
  refine le_csSup ⟨Fintype.card (LatinSquare n), ?_⟩ ⟨Finset.univ.image F, ?_, ?_⟩
  · rintro k ⟨S, rfl, -⟩
    exact Finset.card_le_univ S
  · rw [Finset.card_image_of_injective _ hFinj, Finset.card_univ, Fintype.card_fin]
  · intro x hx y hy hxy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    have hab : a ≠ b := fun h => hxy (by rw [h])
    exact hort a b hab

end OMA.Aux_Erdos724_erdos_724_R1_H1

open OMA.Aux_Erdos724_erdos_724_R1_H1 in
theorem OMA.solution : OMA.R_Erdos724_erdos_724_R1.H1 := by
  rintro ⟨C, N₀, hC, h⟩
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  refine ⟨1 / (C : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N₀ 2)] with n hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨t, hnt, L, hrow, hcol, hort⟩ := h n hn0
  have ht : t ≤ Erdos724.maxMOLS n := le_maxMOLS hn2 L hrow hcol hort
  have htR : (t : ℝ) ≤ (Erdos724.maxMOLS n : ℝ) := by exact_mod_cast ht
  have hntR : (n : ℝ) ≤ ((C : ℝ) * (t : ℝ)) ^ 2 := by
    have : (n : ℝ) ≤ ((C ^ 2 * t ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnt
    push_cast at this
    nlinarith
  have hsqrt : Real.sqrt (n : ℝ) ≤ (C : ℝ) * (t : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, hntR⟩
  calc 1 / (C : ℝ) * Real.sqrt (n : ℝ) ≤ 1 / (C : ℝ) * ((C : ℝ) * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = (t : ℝ) := by field_simp
    _ ≤ (Erdos724.maxMOLS n : ℝ) := htR
