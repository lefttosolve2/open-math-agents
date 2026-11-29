import OMAStatements.S_mo_294241

open OMA.S_mo_294241 Finset

private theorem score_assignment {n : ℕ} (b : Fin n → Bool) (l : Fin n × Bool) (t : ℝ) :
    score (fun i => if b i then t else -t) l = if b l.1 = l.2 then t else -t := by
  rcases l with ⟨i, s⟩
  cases hb : b i <;> cases s <;> simp [score, hb]

theorem OMA.solution : type_of% @OMA.S_mo_294241.main := by
  classical
  intro n m C
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨1, fun i => if b i then 1 else -1, zero_le_one, Or.inl one_ne_zero, ?_, ?_⟩
    · intro i
      cases hb' : b i <;> norm_num [hb']
    · intro c
      obtain ⟨j, hj⟩ := hb c
      simp_rw [score_assignment]
      let a (i : Fin 3) : ℝ := if b (C c i).1 = (C c i).2 then 1 else -1
      change 0 ≤ 1 + ∑ i, a i
      have hnon (i : Fin 3) : -1 ≤ a i := by
        dsimp [a]
        split <;> norm_num
      have hj' : a j = 1 := if_pos hj
      have hsum : -2 ≤ ∑ i ∈ univ.erase j, a i := calc
        (-2 : ℝ) = ∑ _i ∈ (univ : Finset (Fin 3)).erase j, (-1 : ℝ) := by
          norm_num [Finset.sum_const]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => hnon i)
      rw [← Finset.sum_erase_add _ a (mem_univ j), hj']
      linarith
  · rintro ⟨t, v, ht, hne, hv, hc⟩
    have hsq (i : Fin n) : (v i)^2 = t^2 := by linarith [(hv i).1, (hv i).2]
    have ht' : 0 < t := by
      rcases ht.eq_or_lt with h | h
      · exfalso
        have hv0 : v = 0 := by
          funext i
          change v i = (0 : ℝ)
          have h' := hsq i
          rw [← h, zero_pow (by decide : 2 ≠ 0)] at h'
          exact sq_eq_zero_iff.mp h'
        exact hne.elim (fun hne' => hne' h.symm) (fun hne' => hne' hv0)
      · exact h
    let b : Fin n → Bool := fun i => decide (v i = t)
    have he : v = fun i => if b i then t else -t := by
      funext i
      by_cases hi : v i = t
      · simp [b, hi]
      · have hprod : (v i - t) * (v i + t) = 0 := by nlinarith [hsq i]
        have hneg : v i = -t := eq_neg_iff_add_eq_zero.mpr
          ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hi))
        simp only [b, hi, decide_false, Bool.false_eq_true, if_false]
        exact hneg
    refine ⟨b, fun c => ?_⟩
    by_contra! h
    have h' := hc c
    rw [he] at h'
    simp only [score_assignment, if_neg (h _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h'
    norm_num at h'
    linarith
