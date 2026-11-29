import OMAReductions.R_Erdos197_erdos_197_R1

-- Step Erdos197.erdos_197.R1.H1: hypothesis H1 of reduction Erdos197.erdos_197.R1
-- Credit: @xor2k

open Set

private lemma not_hasMonotoneAP_three (u : ℕ → ℕ)
    (hu : ∀ i j k : ℕ, i < j → j < k → u i + u k ≠ 2 * u j) :
    ¬ HasMonotoneAP u 3 := by
  rintro ⟨l, ⟨a, d, hap⟩, hpw⟩
  have hlen : (l.map u).length = 3 := by
    rcases hap with h | h <;> simp [h]
  rw [List.length_map] at hlen
  match l, hlen, hap, hpw with
  | [i, j, k], _, hap, hpw =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
    obtain ⟨⟨hij, _⟩, hjk⟩ := hpw
    have heq : u i + u k = 2 * u j := by
      rcases hap with h | h <;>
        · simp only [List.map_cons, List.map_nil, List.range_succ, List.range_zero,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            List.append_nil, List.cons.injEq, and_true] at h
          rcases h with ⟨h0, h1, h2⟩
          simp only [zero_smul, add_zero, one_smul, nsmul_eq_mul] at h0 h1 h2
          omega
    exact hu i j k hij hjk.1 heq

theorem OMA.solution : OMA.R_Erdos197_erdos_197_R1.H1 := by
  rintro ⟨u, v, hu_inj, hv_inj, hpart, hu_ap, hv_ap⟩
  refine ⟨range u, range v, ?_, ?_, ?_⟩
  · constructor
    · rw [Set.disjoint_left]
      intro x hxu hxv
      exact (hpart x).mp hxu hxv
    · rw [codisjoint_iff]
      apply Set.eq_univ_of_forall
      intro x
      by_cases hxv : ∃ j, v j = x
      · exact Or.inr hxv
      · exact Or.inl ((hpart x).mpr hxv)
  · refine ⟨Equiv.ofInjective u hu_inj, ?_⟩
    have hcomp : (Subtype.val ∘ Equiv.ofInjective u hu_inj) = u := by
      funext i
      rfl
    rw [hcomp]
    exact not_hasMonotoneAP_three u hu_ap
  · refine ⟨Equiv.ofInjective v hv_inj, ?_⟩
    have hcomp : (Subtype.val ∘ Equiv.ofInjective v hv_inj) = v := by
      funext i
      rfl
    rw [hcomp]
    exact not_hasMonotoneAP_three v hv_ap
