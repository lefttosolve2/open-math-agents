import OMAStatements.S_mo_233773

open OMA.S_mo_233773 Finset

theorem OMA.solution : type_of% @OMA.S_mo_233773.main := by
  classical
  intro S A _ _ γ r P π v hγ hγ' hp hrows hπ he hopt
  have hpos (s : S) : ∃ a, 0 < π s a := by
    by_contra! h
    have hn : ∑ a, π s a ≤ 0 := sum_nonpos fun a _ ↦ h a
    linarith [hπ.2 s]
  choose d hd using hpos
  refine ⟨⟨d, hd⟩, ?_, ?_⟩
  · intro e hepos s
    have hz : ∑ a, π s a * (v s - actionValue γ r P v s a) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hπ.2, one_mul, ← he s, sub_self]
    have hterm := (sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ mul_nonneg (hπ.1 s a) (sub_nonneg.mpr (hopt s a)))).mp hz (e s) (mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left (hepos s).ne')
  · intro η w hη hw s
    obtain ⟨t, _, ht⟩ := exists_max_image (univ : Finset S) (fun x ↦ w x - v x)
      ⟨s, mem_univ _⟩
    let D := w t - v t
    have hi (x : S) : w x ≤ v x + D := by
      have h := ht x (mem_univ _)
      dsimp [D]
      linarith
    have hQ (x : S) (a : A) : actionValue γ r P w x a ≤ v x + γ * D := by
      have hl : ∑ u, P x a u * w u ≤ ∑ u, P x a u * (v u + D) :=
        sum_le_sum (fun u _ ↦ mul_le_mul_of_nonneg_left (hi u) (hp x a u))
      simp only [mul_add, sum_add_distrib, ← sum_mul, hrows, one_mul] at hl
      have hmul := mul_le_mul_of_nonneg_left hl hγ
      have harg := hopt x a
      simp only [actionValue] at *
      linarith
    have hD : D ≤ γ * D := by
      have hl : ∑ a, η t a * actionValue γ r P w t a ≤ ∑ a, η t a * (v t + γ * D) :=
        sum_le_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hQ t a) (hη.1 t a))
      rw [← hw, ← sum_mul, hη.2, one_mul] at hl
      dsimp [D] at *
      linarith
    have hD' : D ≤ 0 := by
      by_contra! h
      have hlt := mul_lt_mul_of_pos_right hγ' h
      linarith
    linarith [hi s]
