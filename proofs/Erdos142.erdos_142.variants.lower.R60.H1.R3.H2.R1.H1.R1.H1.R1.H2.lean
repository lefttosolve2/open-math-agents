import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1_H1_R1_H1_R1

import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Tactic

open scoped BigOperators

theorem m1_symmetric_grid (m N : ℕ) (_hN : 0 < N)
    (A : Finset (Fin m → ℕ)) (hA : ∀ a ∈ A, ∀ j, a j < N) :
    ∃ B : Finset (Fin m → ℕ), B ⊆ A ∧
      (A.card : ℝ) ^ 2 ≤ (2 : ℝ) ^ m * (N : ℝ) ^ m * B.card ∧
      ∃ t : Fin m → ℕ, ∀ b ∈ B, ∃ c ∈ B, ∀ i, b i + c i = t i := by
  classical
  by_cases hne : A.Nonempty
  · let P := A ×ˢ A
    let T := P.image (fun p => p.1 + p.2)
    let F : (Fin m → ℕ) → ℕ := fun t =>
      (P.filter (fun p => p.1 + p.2 = t)).card
    obtain ⟨a, ha⟩ := hne
    have hTne : T.Nonempty := by
      refine ⟨a + a, ?_⟩
      apply Finset.mem_image.mpr
      exact ⟨(a, a), Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩
    obtain ⟨t, _ht, hmax⟩ := T.exists_max_image F hTne
    have hsum : ∑ u ∈ T, F u = A.card ^ 2 := by
      calc
        _ = ∑ p ∈ P, ∑ u ∈ T, if p.1 + p.2 = u then (1 : ℕ) else 0 := by
          simp only [F, Finset.card_filter]
          rw [Finset.sum_comm]
        _ = ∑ _p ∈ P, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro p hp
          have hm : p.1 + p.2 ∈ T := Finset.mem_image_of_mem _ hp
          simp [hm]
        _ = A.card ^ 2 := by simp [P, pow_two]
    have hsub : T ⊆ Behrend.box m (2 * N) := by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      apply Behrend.mem_box.mpr
      intro i
      have h1 := hA p.1 hp1 i
      have h2 := hA p.2 hp2 i
      change p.1 i + p.2 i < 2 * N
      omega
    have hTcard : T.card ≤ (2 * N) ^ m := by
      simpa only [Behrend.card_box] using Finset.card_le_card hsub
    let Q := P.filter (fun p => p.1 + p.2 = t)
    let B := Q.image (fun p => p.1)
    have hBc : B.card = F t := by
      change (Q.image (fun p => p.1)).card = Q.card
      apply Finset.card_image_of_injOn
      intro p hp q hq he
      have hpt := (Finset.mem_filter.mp hp).2
      have hqt := (Finset.mem_filter.mp hq).2
      change p.1 = q.1 at he
      apply Prod.ext he
      funext i
      have hp' := congrFun hpt i
      have hq' := congrFun hqt i
      have he' := congrFun he i
      change p.1 i + p.2 i = t i at hp'
      change q.1 i + q.2 i = t i at hq'
      omega
    have hBsub : B ⊆ A := by
      intro b hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hnat : A.card ^ 2 ≤ (2 * N) ^ m * B.card := by
      calc
        _ = ∑ u ∈ T, F u := hsum.symm
        _ ≤ ∑ _u ∈ T, F t := Finset.sum_le_sum hmax
        _ = T.card * B.card := by rw [← hBc]; simp
        _ ≤ (2 * N) ^ m * B.card := Nat.mul_le_mul_right _ hTcard
    refine ⟨B, hBsub, ?_, t, ?_⟩
    · rw [mul_pow] at hnat
      exact_mod_cast hnat
    · intro b hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      have hpA := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hpt := (Finset.mem_filter.mp hp).2
      refine ⟨p.2, ?_, ?_⟩
      · apply Finset.mem_image.mpr
        refine ⟨(p.2, p.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hpA.2, hpA.1⟩, ?_⟩, rfl⟩
        exact (add_comm p.2 p.1).trans hpt
      · intro i
        exact congrFun hpt i
  · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst A
    refine ⟨∅, by simp, by simp, 0, ?_⟩
    simp
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1_H1_R1_H1_R1.H2 := by
  intro m N hN A hA
  exact m1_symmetric_grid m N hN A hA
