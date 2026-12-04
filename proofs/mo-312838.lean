import OMAStatements.S_mo_312838

theorem OMA.solution : type_of% @OMA.S_mo_312838.main := by
  intro B _ _ h
  classical
  let T := { x : B // x ≠ ⊥ }
  let next (x : T) : T :=
    ⟨(h x.1 x.2).choose, (h x.1 x.2).choose_spec.1.ne'⟩
  let b (n : ℕ) : T := next^[n] ⟨⊤, top_ne_bot⟩
  have step (n : ℕ) : (b (n + 1)).1 < (b n).1 := by
    rw [show b (n + 1) = next (b n) by simp [b, Function.iterate_succ_apply']]
    exact (h (b n).1 (b n).2).choose_spec.2
  let lower := ⨅ n, (b n).1
  have hl (n : ℕ) : lower ≤ (b n).1 := iInf_le _ n
  let a (n : ℕ) := (b n).1 \ lower
  have ha (n : ℕ) : a (n + 1) < a n := sdiff_lt_sdiff_right (step n) (hl (n + 1))
  refine ⟨a, strictAnti_nat_of_succ_lt ha, fun n hn => ?_, fun c hc => ?_⟩
  · simpa [hn] using not_lt_of_ge (bot_le : ⊥ ≤ a (n + 1))
      (show a (n + 1) < ⊥ from hn ▸ ha n)
  · have hle : c ≤ lower := le_iInf fun n => (hc n).trans sdiff_le
    have hc' : c ≤ lowerᶜ := (hc 0).trans (by simp [a, sdiff_eq])
    exact bot_unique (by simpa using le_inf hle hc')
