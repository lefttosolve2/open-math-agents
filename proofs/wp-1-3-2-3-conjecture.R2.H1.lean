import OMAReductions.R_wp_1_3_2_3_conjecture_R2

-- Step wp-1-3-2-3-conjecture.R2.H1: hypothesis H1 of reduction wp-1-3-2-3-conjecture.R2
-- n <= 3: the strict order is read off as a Boolean matrix; for n = 2, 3 every irreflexive
-- transitive non-total matrix has a pair with probability in [1/3, 2/3] (kernel check over all
-- matrices and all 6 permutations); n = 0, 1 admit no incomparable pair.

namespace OMAHelp_wp1323

def Good (n : ℕ) (M : Fin n → Fin n → Bool) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧
      0 < (Finset.univ.filter (fun σ : Fin n ≃ Fin n => ∀ a b, M a b = true → σ a < σ b)).card ∧
      (Finset.univ.filter (fun σ : Fin n ≃ Fin n => ∀ a b, M a b = true → σ a < σ b)).card ≤
        3 * ((Finset.univ.filter (fun σ : Fin n ≃ Fin n => ∀ a b, M a b = true → σ a < σ b)).filter
          (fun σ => σ i < σ j)).card ∧
      3 * ((Finset.univ.filter (fun σ : Fin n ≃ Fin n => ∀ a b, M a b = true → σ a < σ b)).filter
          (fun σ => σ i < σ j)).card ≤
        2 * (Finset.univ.filter (fun σ : Fin n ≃ Fin n => ∀ a b, M a b = true → σ a < σ b)).card

instance (n : ℕ) (M : Fin n → Fin n → Bool) : Decidable (Good n M) := by
  unfold Good; infer_instance

set_option maxRecDepth 100000 in
theorem core3 : ∀ M : Fin 3 → Fin 3 → Bool, (∀ a, M a a = false) →
    (∀ a b c, M a b = true → M b c = true → M a c = true) →
    (∃ i j, i ≠ j ∧ M i j = false ∧ M j i = false) → Good 3 M := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem core2 : ∀ M : Fin 2 → Fin 2 → Bool, (∀ a, M a a = false) →
    (∀ a b c, M a b = true → M b c = true → M a c = true) →
    (∃ i j, i ≠ j ∧ M i j = false ∧ M j i = false) → Good 2 M := by
  decide +kernel

open scoped Classical in
theorem transport (n : ℕ) (po : PartialOrder (Fin n))
    (hg : Good n (fun a b => decide (@LT.lt (Fin n) po.toLT a b))) :
    ∃ i j : Fin n, i ≠ j ∧
      let extensions : Finset (Fin n ≃ Fin n) :=
        Finset.univ.filter
          (fun rank => ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b)
      let before := (extensions.filter (fun rank => rank i < rank j)).card
      let prob : ℚ := (before : ℚ) / (extensions.card : ℚ)
      1 / 3 ≤ prob ∧ prob ≤ 2 / 3 := by
  obtain ⟨i, j, hij, hpos, h1, h2⟩ := hg
  refine ⟨i, j, hij, ?_⟩
  have hE : (Finset.univ.filter
          (fun rank : Fin n ≃ Fin n => ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b)) =
      (Finset.univ.filter (fun σ : Fin n ≃ Fin n =>
        ∀ a b, (fun a b => decide (@LT.lt (Fin n) po.toLT a b)) a b = true → σ a < σ b)) := by
    apply Finset.filter_congr
    intro σ _
    simp only [decide_eq_true_eq]
  simp only
  rw [hE]
  set E := (Finset.univ.filter (fun σ : Fin n ≃ Fin n =>
        ∀ a b, (fun a b => decide (@LT.lt (Fin n) po.toLT a b)) a b = true → σ a < σ b))
  have hB : (E.filter (fun rank => rank i < rank j)) = (E.filter (fun σ => σ i < σ j)) := by
    apply Finset.filter_congr; intro σ _; exact Iff.rfl
  rw [hB]
  set B := (E.filter (fun σ => σ i < σ j)).card
  have hEq : (0 : ℚ) < (E.card : ℚ) := by exact_mod_cast hpos
  have h1' : (E.card : ℚ) ≤ 3 * (B : ℚ) := by exact_mod_cast h1
  have h2' : 3 * (B : ℚ) ≤ 2 * (E.card : ℚ) := by exact_mod_cast h2
  constructor
  · rw [le_div_iff₀ hEq]; linarith
  · rw [div_le_iff₀ hEq]; linarith

end OMAHelp_wp1323

open scoped Classical in
open OMAHelp_wp1323 in
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R2.H1 := by
  intro n hn po hnt
  apply transport
  simp only [not_forall, not_or] at hnt
  obtain ⟨i, j, hij, hji⟩ := hnt
  have hne : i ≠ j := by
    rintro rfl; exact hij (@le_refl _ po.toPreorder i)
  have hirr : ∀ a, (fun a b => decide (@LT.lt (Fin n) po.toLT a b)) a a = false := by
    intro a; simp only [decide_eq_false_iff_not]; exact @lt_irrefl _ po.toPreorder a
  have htr : ∀ a b c, (fun a b => decide (@LT.lt (Fin n) po.toLT a b)) a b = true →
      (fun a b => decide (@LT.lt (Fin n) po.toLT a b)) b c = true →
      (fun a b => decide (@LT.lt (Fin n) po.toLT a b)) a c = true := by
    intro a b c; simp only [decide_eq_true_eq]; exact @lt_trans _ po.toPreorder a b c
  have hinc : ∃ i j, i ≠ j ∧ (fun a b => decide (@LT.lt (Fin n) po.toLT a b)) i j = false ∧
      (fun a b => decide (@LT.lt (Fin n) po.toLT a b)) j i = false := by
    refine ⟨i, j, hne, ?_, ?_⟩ <;> simp only [decide_eq_false_iff_not]
    · exact fun h => hij (@le_of_lt _ po.toPreorder _ _ h)
    · exact fun h => hji (@le_of_lt _ po.toPreorder _ _ h)
  interval_cases n
  · exact absurd i.2 (by omega)
  · exact absurd (Subsingleton.elim i j) hne
  · exact core2 _ hirr htr hinc
  · exact core3 _ hirr htr hinc
