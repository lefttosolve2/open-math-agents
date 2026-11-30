import OMAStatements.S_mo_288505
import Mathlib

open OMA.S_mo_288505 MvPolynomial

theorem OMA.mo288505_deg {K : Type} [Field K] (u v : K) :
    (C u * X 0 + C v * X 1 - 1 : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
  have h1 : (C u * X 0 : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
    refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, totalDegree_X]
  have h2 : (C v * X 1 : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
    refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, totalDegree_X]
  refine le_trans (totalDegree_sub _ _) ?_
  rw [totalDegree_one]
  refine max_le ?_ (by norm_num)
  exact le_trans (totalDegree_add _ _) (max_le h1 h2)

theorem OMA.mo288505_lower (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (B : Finset (K × K)) (hB : IsBlocking B) : 2 * Fintype.card K - 1 ≤ B.card := by
  obtain ⟨b, hbB, -⟩ := hB 1 0 0 (Or.inl one_ne_zero)
  set B0 := (B.erase b).image (fun w => w - b) with hB0
  have hcard0 : B0.card = B.card - 1 := by
    rw [hB0, Finset.card_image_of_injective _ (sub_left_injective), Finset.card_erase_of_mem hbB]
  set P : MvPolynomial (Fin 2) K := ∏ w ∈ B0, (C w.1 * X 0 + C w.2 * X 1 - 1) with hP
  have hdeg : P.totalDegree ≤ B0.card := by
    refine le_trans (totalDegree_finsetProd _ _) ?_
    calc ∑ w ∈ B0, (C w.1 * X 0 + C w.2 * X 1 - 1 : MvPolynomial (Fin 2) K).totalDegree
        ≤ ∑ w ∈ B0, 1 := Finset.sum_le_sum (fun w _ => OMA.mo288505_deg w.1 w.2)
      _ = B0.card := by simp
  have heval : ∀ x : Fin 2 → K, eval x P = ∏ w ∈ B0, (w.1 * x 0 + w.2 * x 1 - 1) := by
    intro x
    rw [hP, map_prod]
    simp
  have hzero : ∀ x : Fin 2 → K, x ≠ 0 → eval x P = 0 := by
    intro x hx
    have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push_neg at h
      apply hx
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    obtain ⟨p, hpB, hp⟩ := hB (x 0) (x 1) (1 + x 0 * b.1 + x 1 * b.2) hx'
    have hpb : p ≠ b := by
      rintro rfl
      have : (1 : K) = 0 := by linear_combination -hp
      exact one_ne_zero this
    rw [heval]
    apply Finset.prod_eq_zero (i := p - b)
    · rw [hB0]
      exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hpb, hpB⟩)
    · simp only [Prod.fst_sub, Prod.snd_sub]
      linear_combination hp
  have hsum : ∑ x : Fin 2 → K, eval x P = eval 0 P := by
    apply Finset.sum_eq_single 0
    · intro x _ hx
      exact hzero x hx
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h0 : eval 0 P ≠ 0 := by
    rw [heval]
    simp
  by_contra hlt
  have hlt' : P.totalDegree < (Fintype.card K - 1) * Fintype.card (Fin 2) := by
    rw [Fintype.card_fin]
    omega
  have := MvPolynomial.sum_eval_eq_zero P hlt'
  rw [hsum] at this
  exact h0 this

theorem OMA.mo288505_upper (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    ∃ B : Finset (K × K), IsBlocking B ∧ B.card = 2 * Fintype.card K - 1 := by
  set A1 : Finset (K × K) := Finset.univ.image (fun x : K => (x, 0)) with hA1
  set A2 : Finset (K × K) := Finset.univ.image (fun y : K => (0, y)) with hA2
  refine ⟨A1 ∪ A2, ?_, ?_⟩
  · intro a b c hab
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        rcases hab with h | h
        · exact absurd ha h
        · exact h
      refine ⟨(0, c / b), Finset.mem_union_right _ ?_, ?_⟩
      · rw [hA2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · simp only
        field_simp
        rw [ha]; ring
    · refine ⟨(c / a, 0), Finset.mem_union_left _ ?_, ?_⟩
      · rw [hA1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · simp only
        field_simp
        ring
  · have c1 : A1.card = Fintype.card K := by
      rw [hA1, Finset.card_image_of_injective]
      · rfl
      · intro x y h; simpa using h
    have c2 : A2.card = Fintype.card K := by
      rw [hA2, Finset.card_image_of_injective]
      · rfl
      · intro x y h; simpa using h
    have hint : A1 ∩ A2 = {(0, 0)} := by
      ext ⟨u, v⟩
      simp only [hA1, hA2, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.mk.injEq, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, hx1, hx2⟩, ⟨y, hy1, hy2⟩⟩
        exact ⟨hy1.symm, hx2.symm⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩
    have := Finset.card_union_add_card_inter A1 A2
    rw [hint, Finset.card_singleton, c1, c2] at this
    omega

theorem OMA.solution : type_of% @OMA.S_mo_288505.main := by
  intro K _ _ _
  exact ⟨OMA.mo288505_lower K, OMA.mo288505_upper K⟩
