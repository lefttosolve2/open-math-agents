import OMAStatements.S_mo_78205
import Mathlib

theorem mo78205_key {m : ℕ} (a c x : Fin m → ℝ) (i : Fin m) :
    ∑ j, a j * (OMA.S_mo_78205.axis x i j - c j) ^ 2 =
      a i * x i ^ 2 + 2 * (-(a i * c i)) * x i + ∑ j, a j * c j ^ 2 := by
  have h : ∀ j, a j * (OMA.S_mo_78205.axis x i j - c j) ^ 2 =
      (if i = j then a i * x i ^ 2 + 2 * (-(a i * c i)) * x i else 0) + a j * c j ^ 2 := by
    intro j
    unfold OMA.S_mo_78205.axis
    by_cases hj : j = i
    · subst hj; simp; ring
    · have : ¬ i = j := fun h => hj h.symm
      simp [hj, this]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_78205.main := by
  intro n x u hx hu
  constructor
  · rintro ⟨a, c, t, r, hr, ha, h⟩
    refine ⟨a, fun j => -(a j * c j), t, r - ∑ j, a j * c j ^ 2, ha, fun i => ?_⟩
    obtain ⟨ht, hs, hl⟩ := h i
    refine ⟨ht, ?_, fun j => ?_⟩
    · rw [← hs, mo78205_key]; ring
    · rw [← hl j]; ring
  · rintro ⟨a, b, t, s, ha, h⟩
    set c : Fin (n + 1) → ℝ := fun j => -(b j / a j) with hc
    have hb : ∀ j, -(a j * c j) = b j := by
      intro j; simp only [hc]; field_simp [(ha j).ne']
    have hsum : ∀ i, ∑ j, a j * (OMA.S_mo_78205.axis x i j - c j) ^ 2 =
        s + ∑ j, a j * c j ^ 2 := by
      intro i
      rw [mo78205_key, hb, (h i).2.1]
    have hlin : ∀ i j, a j * (OMA.S_mo_78205.axis x i j - c j) = t i * u i j := by
      intro i j
      rw [← (h i).2.2 j, ← hb j]; ring
    refine ⟨a, c, t, s + ∑ j, a j * c j ^ 2, ?_, ha, fun i => ⟨(h i).1, hsum i, hlin i⟩⟩
    rw [← hsum 0]
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ a j * (OMA.S_mo_78205.axis x 0 j - c j) ^ 2 :=
      fun j _ => mul_nonneg (ha j).le (sq_nonneg _)
    rcases (Finset.sum_nonneg hnn).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 heq.symm
      have hu0 : ∀ j, u 0 j = 0 := by
        intro j
        have h1 := hz j (Finset.mem_univ j)
        have h2 : OMA.S_mo_78205.axis x 0 j - c j = 0 := by
          rcases mul_eq_zero.1 h1 with h3 | h3
          · exact absurd h3 (ha j).ne'
          · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
        have h4 := hlin 0 j
        rw [h2, mul_zero] at h4
        rcases mul_eq_zero.1 h4.symm with h5 | h5
        · exact absurd h5 (h 0).1.ne'
        · exact h5
      have := hu 0
      simp [hu0] at this
