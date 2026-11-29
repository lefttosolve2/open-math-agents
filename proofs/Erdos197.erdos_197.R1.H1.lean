import OMAReductions.R_Erdos197_erdos_197_R1

-- Credit: @Oceanswave
/-! Range-complement `Equiv` construction and `HasMonotoneAP` 3-term elimination bridge
(`Erdos197.erdos_197.R1.H1`). -/

open Set

private lemma not_hasMonotoneAP_three {u : ℕ → ℕ}
    (havoid : ∀ i j k : ℕ, i < j → j < k → u i + u k ≠ 2 * u j) :
    ¬ HasMonotoneAP u 3 := by
  rintro ⟨l, hap, hpw⟩
  have hlen : l.length = 3 := by
    have hmap_len : (l.map u).length = 3 := hap.length
    simpa using hmap_len
  rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    obtain ⟨⟨hij, _⟩, hjk, _⟩ := hpw
    obtain ⟨a, d, hdir⟩ := hap
    simp only [List.map_cons, List.map_nil] at hdir
    have hrange : (List.range 3).map (fun n : ℕ => a + n • d) = [a, a + d, a + 2 * d] := by
      simp [List.range_succ, smul_eq_mul]
    have hrev : (List.range 3).reverse.map (fun n : ℕ => a + n • d) = [a + 2 * d, a + d, a] := by
      simp [List.range_succ, smul_eq_mul]
    unfold List.IsAPOfLengthWith at hdir
    rw [hrange, hrev] at hdir
    rcases hdir with heq | heq
    · injection heq with h1 heq2
      injection heq2 with h2 heq3
      injection heq3 with h3 _
      exact havoid i j k hij hjk (by omega)
    · injection heq with h1 heq2
      injection heq2 with h2 heq3
      injection heq3 with h3 _
      exact havoid i j k hij hjk (by omega)
  · simp at hlen

private noncomputable def equivRange {u : ℕ → ℕ} (hu : Function.Injective u) :
    ℕ ≃ Set.range u :=
  Equiv.ofBijective (fun i => ⟨u i, i, rfl⟩)
    ⟨fun _ _ h => hu (congrArg Subtype.val h), fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩

theorem OMA.solution : OMA.R_Erdos197_erdos_197_R1.H1 := by
  rintro ⟨u, v, hu, hv, hpart, hu_ap, hv_ap⟩
  refine ⟨Set.range u, Set.range v, ?_, ?_, ?_⟩
  · rw [isCompl_iff]
    constructor
    · rw [Set.disjoint_iff_inter_eq_empty]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxu hxv
      exact (hpart x).mp hxu hxv
    · rw [codisjoint_iff]
      ext x
      simp only [Set.sup_eq_union, Set.mem_union, Set.mem_range, Set.top_eq_univ, Set.mem_univ,
        iff_true]
      by_cases h : ∃ j, v j = x
      · exact Or.inr h
      · exact Or.inl ((hpart x).mpr h)
  · refine ⟨equivRange hu, ?_⟩
    have hcomp : Subtype.val ∘ equivRange hu = u := by
      ext i
      rfl
    rw [hcomp]
    exact not_hasMonotoneAP_three hu_ap
  · refine ⟨equivRange hv, ?_⟩
    have hcomp : Subtype.val ∘ equivRange hv = v := by
      ext i
      rfl
    rw [hcomp]
    exact not_hasMonotoneAP_three hv_ap
