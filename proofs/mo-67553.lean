import OMAStatements.S_mo_67553

namespace OMA.S_mo_67553

private lemma main_aux :
    (∀ (R : Type) [CommRing R] (fx gx a b : R),
      (fx - a) * (gx - b) + a * (gx - b) + b * (fx - a) = fx * gx - a * b) ∧
    (∀ (n : ℕ), 0 < n → ∀ f g : Fin n → ℝ,
      (∑ i, (f i - (∑ j, f j) / n) * (g i - (∑ j, g j) / n)) / n =
        (∑ i, f i * g i) / n - ((∑ j, f j) / n) * ((∑ j, g j) / n)) := by
  refine ⟨?_, ?_⟩
  · intro R _ fx gx a b
    ring
  · intro n hn f g
    set Sf : ℝ := ∑ j, f j with hSf
    set Sg : ℝ := ∑ j, g j with hSg
    set Sfg : ℝ := ∑ i, f i * g i with hSfg
    have hn' : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      linarith
    have expand : (∑ i, (f i - Sf / n) * (g i - Sg / n)) =
        Sfg - (Sf / n) * Sg - (Sg / n) * Sf + n * ((Sf / n) * (Sg / n)) := by
      have h1 : (∑ i, (f i - Sf / n) * (g i - Sg / n)) =
          ∑ i, (f i * g i - (Sf / n) * g i - (Sg / n) * f i + (Sf / n) * (Sg / n)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        hSfg, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin]
      simp only [hSf, hSg, nsmul_eq_mul]
    rw [expand]
    field_simp
    ring

end OMA.S_mo_67553

theorem OMA.solution : type_of% @OMA.S_mo_67553.main := OMA.S_mo_67553.main_aux
