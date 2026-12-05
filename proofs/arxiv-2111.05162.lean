import OMAStatements.S_arxiv_2111_05162

namespace OMA.P_arxiv_2111_05162

open OMA.S_arxiv_2111_05162 MvPolynomial

private lemma exists_support_mem_of_mul_two_vars {ι R : Type} [CommRing R] [IsDomain R]
    {g h : MvPolynomial ι R} {i j : ι}
    (hgi : ∀ d ∈ g.support, d i ≤ 1) (hgj : ∀ d ∈ g.support, d j = 0)
    (hhi : ∀ d ∈ h.support, d i = 0) (hhj : ∀ d ∈ h.support, d j ≤ 1)
    (hgi_ex : ∃ d ∈ g.support, d i ≠ 0) (hhj_ex : ∃ d ∈ h.support, d j ≠ 0) :
    ∃ d ∈ (g * h).support, d i ≠ 0 ∧ d j ≠ 0 := by
  classical
  -- Split g = g₁ + g₀ where g₁ has d i = 1 and g₀ has d i = 0
  let g₁ : MvPolynomial ι R := ∑ d ∈ g.support.filter (fun d => d i = 1), monomial d (coeff d g)
  let g₀ : MvPolynomial ι R := ∑ d ∈ g.support.filter (fun d => d i = 0), monomial d (coeff d g)
  let h₁ : MvPolynomial ι R := ∑ d ∈ h.support.filter (fun d => d j = 1), monomial d (coeff d h)
  let h₀ : MvPolynomial ι R := ∑ d ∈ h.support.filter (fun d => d j = 0), monomial d (coeff d h)
  have hg_eq : g = g₁ + g₀ := by
    conv_lhs => rw [g.as_sum]
    rw [← Finset.sum_filter_add_sum_filter_not g.support (fun d => d i = 1)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd, hne⟩; exact ⟨hd, by have := hgi d hd; omega⟩
    · rintro ⟨hd, h0⟩; exact ⟨hd, by omega⟩
  have hh_eq : h = h₁ + h₀ := by
    conv_lhs => rw [h.as_sum]
    rw [← Finset.sum_filter_add_sum_filter_not h.support (fun d => d j = 1)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd, hne⟩; exact ⟨hd, by have := hhj d hd; omega⟩
    · rintro ⟨hd, h0⟩; exact ⟨hd, by omega⟩
  have hg1_ne : g₁ ≠ 0 := by
    obtain ⟨d, hd, hdi⟩ := hgi_ex
    intro h0
    have hc : coeff d g₁ = 0 := by rw [h0, coeff_zero]
    have hd_mem : d ∈ g.support.filter (fun d => d i = 1) :=
      Finset.mem_filter.mpr ⟨hd, by have := hgi d hd; omega⟩
    rw [coeff_sum, Finset.sum_eq_single d (fun b _ hbd => by rw [coeff_monomial, if_neg hbd])
      (fun hm => (hm hd_mem).elim), coeff_monomial, if_pos rfl] at hc
    exact (mem_support_iff.mp hd) hc
  have hh1_ne : h₁ ≠ 0 := by
    obtain ⟨d, hd, hdj⟩ := hhj_ex
    intro h0
    have hc : coeff d h₁ = 0 := by rw [h0, coeff_zero]
    have hd_mem : d ∈ h.support.filter (fun d => d j = 1) :=
      Finset.mem_filter.mpr ⟨hd, by have := hhj d hd; omega⟩
    rw [coeff_sum, Finset.sum_eq_single d (fun b _ hbd => by rw [coeff_monomial, if_neg hbd])
      (fun hm => (hm hd_mem).elim), coeff_monomial, if_pos rfl] at hc
    exact (mem_support_iff.mp hd) hc
  have hprod_ne : g₁ * h₁ ≠ 0 := mul_ne_zero hg1_ne hh1_ne
  obtain ⟨d, hd⟩ := support_nonempty.mpr hprod_ne
  -- Helper for support of a sum of monomials
  have hsupp_g1 : ∀ a ∈ g₁.support, a i = 1 ∧ a j = 0 := by
    intro a ha
    have hcoeff : coeff a g₁ ≠ 0 := mem_support_iff.mp ha
    by_contra hnot
    apply hcoeff
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb' := Finset.mem_filter.mp hb
    rw [coeff_monomial, if_neg fun hba => hnot (by rw [← hba]; exact ⟨hb'.2, hgj b hb'.1⟩)]
  have hsupp_g0 : ∀ a ∈ g₀.support, a i = 0 ∧ a j = 0 := by
    intro a ha
    have hcoeff : coeff a g₀ ≠ 0 := mem_support_iff.mp ha
    by_contra hnot
    apply hcoeff
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb' := Finset.mem_filter.mp hb
    rw [coeff_monomial, if_neg fun hba => hnot (by rw [← hba]; exact ⟨hb'.2, hgj b hb'.1⟩)]
  have hsupp_h1 : ∀ b ∈ h₁.support, b i = 0 ∧ b j = 1 := by
    intro b hb
    have hcoeff : coeff b h₁ ≠ 0 := mem_support_iff.mp hb
    by_contra hnot
    apply hcoeff
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha' := Finset.mem_filter.mp ha
    rw [coeff_monomial, if_neg fun hab => hnot (by rw [← hab]; exact ⟨hhi a ha'.1, ha'.2⟩)]
  have hsupp_h0 : ∀ b ∈ h₀.support, b i = 0 ∧ b j = 0 := by
    intro b hb
    have hcoeff : coeff b h₀ ≠ 0 := mem_support_iff.mp hb
    by_contra hnot
    apply hcoeff
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha' := Finset.mem_filter.mp ha
    rw [coeff_monomial, if_neg fun hab => hnot (by rw [← hab]; exact ⟨hhi a ha'.1, ha'.2⟩)]
  have hd_vals : d i = 1 ∧ d j = 1 := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul g₁ h₁ hd)
    have ha' := hsupp_g1 a ha
    have hb' := hsupp_h1 b hb
    simp [ha'.1, ha'.2, hb'.1, hb'.2]
  have hzero_other : ∀ p q : MvPolynomial ι R,
      (∀ a ∈ p.support, ∀ b ∈ q.support, (a + b) i ≠ 1 ∨ (a + b) j ≠ 1) →
      coeff d (p * q) = 0 := by
    intro p q hcond
    by_contra hc
    have hd' : d ∈ (p * q).support := mem_support_iff.mpr hc
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp (support_mul p q hd')
    rcases hcond a ha b hb with h1 | h2
    · exact h1 (by rw [hab]; exact hd_vals.1)
    · exact h2 (by rw [hab]; exact hd_vals.2)
  have hc10 : coeff d (g₁ * h₀) = 0 := hzero_other g₁ h₀ fun a ha b hb =>
    Or.inr (by simp [(hsupp_g1 a ha).2, (hsupp_h0 b hb).2])
  have hc01 : coeff d (g₀ * h₁) = 0 := hzero_other g₀ h₁ fun a ha b hb =>
    Or.inl (by simp [(hsupp_g0 a ha).1, (hsupp_h1 b hb).1])
  have hc00 : coeff d (g₀ * h₀) = 0 := hzero_other g₀ h₀ fun a ha b hb =>
    Or.inl (by simp [(hsupp_g0 a ha).1, (hsupp_h0 b hb).1])
  refine ⟨d, ?_, by omega, by omega⟩
  rw [mem_support_iff, hg_eq, hh_eq]
  have hexp : (g₁ + g₀) * (h₁ + h₀) = g₁ * h₁ + g₁ * h₀ + g₀ * h₁ + g₀ * h₀ := by ring
  rw [hexp, coeff_add, coeff_add, coeff_add, hc10, hc01, hc00, add_zero, add_zero, add_zero]
  exact mem_support_iff.mp hd

theorem solution : type_of% @OMA.S_arxiv_2111_05162.main := by
  classical
  intro ι R _ _ _ f hma hvar hconn hprim
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0] at hprim
    have hbot : Ideal.span (Set.range fun d : ι →₀ ℕ => coeff d (0 : MvPolynomial ι R)) = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro _ ⟨d, rfl⟩
      exact coeff_zero d
    rw [hbot] at hprim
    exact bot_ne_top hprim
  have hnot_unit : ¬ IsUnit f := by
    intro hu
    have ⟨_, hnil⟩ := MvPolynomial.isUnit_iff.mp hu
    obtain ⟨i⟩ := hconn.nonempty
    obtain ⟨d, hd, hdi⟩ := hvar i
    have hd0 : d ≠ 0 := fun h0 => hdi (by rw [h0]; rfl)
    exact (mem_support_iff.mp hd) (hnil d hd0).eq_zero
  refine ⟨hnot_unit, fun g h hgh => ?_⟩
  have hg_ne : g ≠ 0 := fun h0 => hf_ne (by rw [hgh, h0, zero_mul])
  have hh_ne : h ≠ 0 := fun h0 => hf_ne (by rw [hgh, h0, mul_zero])
  have hdeg_f : ∀ i : ι, f.degreeOf i ≤ 1 := fun i => by
    rw [degreeOf_eq_sup]
    exact Finset.sup_le fun d hd => hma d hd i
  have hdeg_add : ∀ i : ι, g.degreeOf i + h.degreeOf i ≤ 1 := fun i => by
    rw [← degreeOf_mul_eq (hp := hg_ne) (hq := hh_ne), ← hgh]
    exact hdeg_f i
  let Sg : Set ι := {i | ∃ d ∈ g.support, d i ≠ 0}
  let Sh : Set ι := {i | ∃ d ∈ h.support, d i ≠ 0}
  have hdeg_pos_iff : ∀ (p : MvPolynomial ι R) (i : ι),
      (∃ d ∈ p.support, d i ≠ 0) ↔ 1 ≤ p.degreeOf i := fun p i => by
    rw [degreeOf_eq_sup]
    constructor
    · rintro ⟨d, hd, hdi⟩
      have := Finset.le_sup (f := fun d : ι →₀ ℕ => d i) hd
      omega
    · intro hle
      by_contra hnone
      push Not at hnone
      have h0 : p.support.sup (fun d : ι →₀ ℕ => d i) ≤ 0 :=
        Finset.sup_le fun d hd => by rw [hnone d hd]
      omega
  have hdisj : Disjoint Sg Sh := by
    rw [Set.disjoint_left]
    intro i hig hih
    have h1 := (hdeg_pos_iff g i).mp hig
    have h2 := (hdeg_pos_iff h i).mp hih
    have h3 := hdeg_add i
    omega
  have hcover : ∀ i : ι, i ∈ Sg ∨ i ∈ Sh := by
    intro i
    have hfi : 1 ≤ f.degreeOf i := (hdeg_pos_iff f i).mp (hvar i)
    rw [hgh, degreeOf_mul_eq (hp := hg_ne) (hq := hh_ne)] at hfi
    by_cases h1 : 1 ≤ g.degreeOf i
    · exact Or.inl ((hdeg_pos_iff g i).mpr h1)
    · exact Or.inr ((hdeg_pos_iff h i).mpr (by omega))
  have hno_cross : ∀ i ∈ Sg, ∀ j ∈ Sh, ¬ (missingPairs f).Adj i j := by
    intro i hi j hj hadj
    have hij : i ≠ j := hadj.1
    have hgi : ∀ d ∈ g.support, d i ≤ 1 := fun d hd => by
      have h1 := Finset.le_sup (f := fun d : ι →₀ ℕ => d i) hd
      have h2 := hdeg_add i
      rw [← degreeOf_eq_sup] at h1
      omega
    have hgj : ∀ d ∈ g.support, d j = 0 := by
      intro d hd
      by_contra hne
      exact Set.disjoint_left.mp hdisj ⟨d, hd, hne⟩ hj
    have hhi : ∀ d ∈ h.support, d i = 0 := by
      intro d hd
      by_contra hne
      exact Set.disjoint_left.mp hdisj hi ⟨d, hd, hne⟩
    have hhj : ∀ d ∈ h.support, d j ≤ 1 := fun d hd => by
      have h1 := Finset.le_sup (f := fun d : ι →₀ ℕ => d j) hd
      have h2 := hdeg_add j
      rw [← degreeOf_eq_sup] at h1
      omega
    obtain ⟨d, hd, hdi, hdj⟩ := exists_support_mem_of_mul_two_vars hgi hgj hhi hhj hi hj
    rw [← hgh] at hd
    rcases hadj.2 d hd with h0 | h0
    · exact hdi h0
    · exact hdj h0
  -- Connectedness forces Sg = ∅ or Sh = ∅
  have hempty : Sg = ∅ ∨ Sh = ∅ := by
    by_contra hne
    push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne.1
    obtain ⟨j₀, hj₀⟩ := hne.2
    obtain ⟨w⟩ := hconn i₀ j₀
    -- Walk from Sg to Sh must have a crossing edge!
    have hcross : ∀ {u v : ι} (p : (missingPairs f).Walk u v),
        u ∈ Sg → v ∈ Sh → ∃ a ∈ Sg, ∃ b ∈ Sh, (missingPairs f).Adj a b := by
      intro u v p
      induction p with
      | nil => intro hu hv; exact (Set.disjoint_left.mp hdisj hu hv).elim
      | cons hadj rest ih =>
        rename_i u₁ u₂ u₃
        intro hu₁ hu₃
        rcases hcover u₂ with hu₂ | hu₂
        · exact ih hu₂ hu₃
        · exact ⟨u₁, hu₁, u₂, hu₂, hadj⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hcross w hi₀ hj₀
    exact hno_cross a ha b hb hab
  -- Helper: if S_p = ∅ and p ∣ f, then p is a unit
  have hunit_of_empty : ∀ (p q : MvPolynomial ι R), f = p * q →
      (∀ i : ι, ∀ d ∈ p.support, d i = 0) → IsUnit p := by
    intro p q hpq hp0
    have hpC : p = C (coeff 0 p) := by
      ext d
      by_cases hd : d = 0
      · subst hd; simp
      · rw [coeff_C, if_neg (Ne.symm hd)]
        by_contra hc
        have hmem : d ∈ p.support := mem_support_iff.mpr hc
        obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
          by_contra hall; push Not at hall
          exact hd (Finsupp.ext hall)
        exact hi (hp0 i d hmem)
    rw [hpC]
    have hdvd : ∀ d : ι →₀ ℕ, coeff 0 p ∣ coeff d f := fun d => by
      conv_rhs => rw [hpq, hpC]
      rw [coeff_C_mul]
      exact dvd_mul_right _ _
    have hspan : Ideal.span (Set.range fun d => coeff d f) ≤ Ideal.span {coeff 0 p} := by
      rw [Ideal.span_le]
      rintro _ ⟨d, rfl⟩
      exact Ideal.mem_span_singleton.mpr (hdvd d)
    rw [hprim, top_le_iff, Ideal.span_singleton_eq_top] at hspan
    exact hspan.map C
  rcases hempty with hg0 | hh0
  · left
    refine hunit_of_empty g h hgh fun i d hd => ?_
    by_contra hne
    have : i ∈ Sg := ⟨d, hd, hne⟩
    rw [hg0] at this; exact this
  · right
    refine hunit_of_empty h g (by rw [hgh, mul_comm]) fun i d hd => ?_
    by_contra hne
    have : i ∈ Sh := ⟨d, hd, hne⟩
    rw [hh0] at this; exact this

end OMA.P_arxiv_2111_05162

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05162.main :=
  OMA.P_arxiv_2111_05162.solution
