import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1

-- Step CasasAlvero.casas_alvero_conjecture.R1.H1.R1.H2
-- Credit: @kmcooke22

open Polynomial

/-- Core fact: for a nodup multiset `s` of field elements containing `0`, the
coefficient of `X^1` in `∏ r ∈ s, (X - r)` is, up to the factored-out `X`, the
product of the nonzero elements of `s`; in particular it is nonzero. -/
theorem coeff_one_prod_ne_zero {K : Type} [Field K] (s : Multiset K)
    (hnd : s.Nodup) (h0 : 0 ∈ s) :
    ((s.map (fun r => X - C r)).prod : K[X]).coeff 1 ≠ 0 := by
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h0
  have h0t : 0 ∉ t := by
    rw [ht] at hnd
    exact (Multiset.nodup_cons.mp hnd).1
  rw [ht, Multiset.map_cons, Multiset.prod_cons]
  simp only [C_0, sub_zero]
  rw [coeff_X_mul]
  -- goal: ((t.map fun r => X - C r).prod).coeff 0 ≠ 0
  rw [coeff_zero_eq_eval_zero, eval_multiset_prod]
  apply Multiset.prod_ne_zero
  intro hmem
  obtain ⟨p, hp, hfr⟩ := Multiset.mem_map.mp hmem
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
  simp only [eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at hfr
  exact h0t (hfr ▸ hr)

theorem OMA.solution : OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1.H2 := by
  intro K _ _ s _hsum h0 hex hnd
  obtain ⟨a, ha, b, hb, ha0, hb0, hab⟩ := hex
  refine ⟨1, ?_, coeff_one_prod_ne_zero s hnd h0, ?_⟩
  · -- 1 < s.card, since 0, a, b are three distinct elements of the nodup s
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h0
    have hat : a ∈ t := by
      rw [ht] at ha
      exact (Multiset.mem_cons.mp ha).resolve_left ha0
    have hbt : b ∈ t := by
      rw [ht] at hb
      exact (Multiset.mem_cons.mp hb).resolve_left hb0
    obtain ⟨t₁, ht₁⟩ := Multiset.exists_cons_of_mem hat
    have hbt₁ : b ∈ t₁ := by
      rw [ht₁] at hbt
      exact (Multiset.mem_cons.mp hbt).resolve_left (Ne.symm hab)
    obtain ⟨t₂, ht₂⟩ := Multiset.exists_cons_of_mem hbt₁
    rw [ht, ht₁, ht₂]
    simp only [Multiset.card_cons]
    omega
  · intro z hz _
    -- rewrite the shifted product as a product over the multiset s.map (· - z)
    have hfac : (fun r => (X + C (z - r) : K[X])) = (fun w => X - C w) ∘ (fun r => r - z) := by
      funext r
      simp only [Function.comp_apply]
      rw [show z - r = -(r - z) by ring, map_neg]
      exact sub_eq_add_neg X (C (r - z)) ▸ rfl
    rw [hfac, ← Multiset.map_map]
    apply coeff_one_prod_ne_zero
    · apply Multiset.Nodup.map_on (fun x _ y _ h => by
        have := congrArg (· + z) h
        simpa using this) hnd
    · rw [Multiset.mem_map]
      exact ⟨z, hz, sub_self z⟩
