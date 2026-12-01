import OMAReductions.R_oeis_a356591_R1
import Mathlib

/-!
# Proof of `oeis-a356591.R1.H1`

Proves that if the odd terms of `OEIS A356591` have relative density `φ⁻¹`, then the
even terms have relative density `φ⁻² = 1 - φ⁻¹`.
-/

open Filter Topology

private lemma ncard_even_add_odd (S : Set ℕ) (N : ℕ) :
    {k | k ∈ S ∧ k ≤ N ∧ Even k}.ncard + {k | k ∈ S ∧ k ≤ N ∧ Odd k}.ncard =
      {k | k ∈ S ∧ k ≤ N}.ncard := by
  have hfin : {k | k ∈ S ∧ k ≤ N}.Finite :=
    (Set.finite_le_nat N).subset fun _ hk => hk.2
  have heven_fin : {k | k ∈ S ∧ k ≤ N ∧ Even k}.Finite :=
    hfin.subset fun _ hk => ⟨hk.1, hk.2.1⟩
  have hodd_fin : {k | k ∈ S ∧ k ≤ N ∧ Odd k}.Finite :=
    hfin.subset fun _ hk => ⟨hk.1, hk.2.1⟩
  have hdisj : Disjoint {k | k ∈ S ∧ k ≤ N ∧ Even k} {k | k ∈ S ∧ k ≤ N ∧ Odd k} := by
    rw [Set.disjoint_left]
    intro k hke hko
    exact (Nat.not_even_iff_odd.mpr hko.2.2) hke.2.2
  have hunion :
      {k | k ∈ S ∧ k ≤ N ∧ Even k} ∪ {k | k ∈ S ∧ k ≤ N ∧ Odd k} = {k | k ∈ S ∧ k ≤ N} := by
    ext k
    simp only [Set.mem_union, Set.mem_setOf]
    constructor
    · rintro (⟨hS, hN, _⟩ | ⟨hS, hN, _⟩) <;> exact ⟨hS, hN⟩
    · rintro ⟨hS, hN⟩
      rcases Nat.even_or_odd k with he | ho
      · exact Or.inl ⟨hS, hN, he⟩
      · exact Or.inr ⟨hS, hN, ho⟩
  rw [← Set.ncard_union_eq hdisj heven_fin hodd_fin, hunion]

private lemma one_sub_inv_of_sq {x : ℝ} (hx : x ≠ 0) (hsq : x ^ 2 = x + 1) :
    1 - x⁻¹ = x⁻¹ ^ 2 := by
  field_simp [hx]
  linarith

private lemma one_sub_inv_goldenRatio :
    1 - Real.goldenRatio⁻¹ = Real.goldenRatio⁻¹ ^ 2 :=
  one_sub_inv_of_sq Real.goldenRatio_pos.ne' Real.goldenRatio_sq

theorem OMA.solution : OMA.R_oeis_a356591_R1.H1 := by
  intro hodd
  have hinv_ne : Real.goldenRatio⁻¹ ≠ 0 := inv_ne_zero Real.goldenRatio_pos.ne'
  have hne_zero :
      ∀ᶠ N : ℕ in atTop,
        ({k | k ∈ OMA.S_oeis_a356591.S ∧ k ≤ N ∧ Odd k}.ncard : ℝ) /
          ({k | k ∈ OMA.S_oeis_a356591.S ∧ k ≤ N}.ncard : ℝ) ≠ 0 :=
    hodd.eventually_ne hinv_ne
  have heq :
      (fun N : ℕ =>
        ({k | k ∈ OMA.S_oeis_a356591.S ∧ k ≤ N ∧ Even k}.ncard : ℝ) /
          ({k | k ∈ OMA.S_oeis_a356591.S ∧ k ≤ N}.ncard : ℝ)) =ᶠ[atTop]
      (fun N : ℕ =>
        1 - ({k | k ∈ OMA.S_oeis_a356591.S ∧ k ≤ N ∧ Odd k}.ncard : ℝ) /
          ({k | k ∈ OMA.S_oeis_a356591.S ∧ k ≤ N}.ncard : ℝ)) := by
    filter_upwards [hne_zero] with N hN
    have hden_ne : ({k | k ∈ OMA.S_oeis_a356591.S ∧ k ≤ N}.ncard : ℝ) ≠ 0 := by
      intro hz
      rw [hz, div_zero] at hN
      exact hN rfl
    have hsum :
        ({k | k ∈ OMA.S_oeis_a356591.S ∧ k ≤ N ∧ Even k}.ncard : ℝ) +
          ({k | k ∈ OMA.S_oeis_a356591.S ∧ k ≤ N ∧ Odd k}.ncard : ℝ) =
        ({k | k ∈ OMA.S_oeis_a356591.S ∧ k ≤ N}.ncard : ℝ) := by
      exact_mod_cast ncard_even_add_odd OMA.S_oeis_a356591.S N
    field_simp [hden_ne]
    linarith
  rw [← one_sub_inv_goldenRatio]
  exact (tendsto_const_nhds.sub hodd).congr' heq.symm
