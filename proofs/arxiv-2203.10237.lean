import OMAStatements.S_arxiv_2203_10237

open OMA.S_arxiv_2203_10237 MvPolynomial
open scoped Classical

private noncomputable def evalMatching {R ι κ : Type*} [CommRing R]
    {s : Finset (ι × κ)} (hs : IsMatching s) :
    (MvPolynomial (ι × κ) R ⧸ matchingIdeal R ι κ) →ₐ[R] R := by
  classical
  let f : MvPolynomial (ι × κ) R →ₐ[R] R := aeval fun e => if e ∈ s then 1 else 0
  refine Ideal.Quotient.liftₐ _ f ?_
  have hker : matchingIdeal R ι κ ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ (⟨e, rfl⟩ | ⟨e, e', hne, hc, rfl⟩)
    · change f (X e ^ 2 - X e) = 0
      by_cases he : e ∈ s <;> simp [f, he]
    · change f (X e * X e') = 0
      by_cases he : e ∈ s
      · have hn : e' ∉ s := fun he' => hc.elim (hs e he e' he' hne).1 (hs e he e' he' hne).2
        simp [f, he, hn]
      · simp [f, he]
  exact fun p hp => hker hp

private theorem evalMatching_monomial {R ι κ : Type*} [CommRing R]
    {s : Finset (ι × κ)} (hs : IsMatching s) (u : Finset (ι × κ)) :
    evalMatching (R := R) hs (matchingMonomial (R := R) u) = if u ⊆ s then 1 else 0 := by
  classical
  change (aeval (fun e : ι × κ => if e ∈ s then (1 : R) else 0)) (∏ e ∈ u, X e) = _
  simp only [map_prod, aeval_X]
  by_cases h : u ⊆ s
  · rw [if_pos h]
    exact Finset.prod_eq_one fun e he => if_pos (h he)
  · rw [if_neg h]
    have hx : ∃ e ∈ u, e ∉ s := by
      by_contra! hnone
      exact h (fun _ he => hnone _ he)
    obtain ⟨e, he, hes⟩ := hx
    exact Finset.prod_eq_zero he (if_neg hes)

private theorem match_idem {R ι κ : Type*} [CommRing R] (e : ι × κ) :
    (Ideal.Quotient.mk (matchingIdeal R ι κ) (X e)) ^ 2 =
      Ideal.Quotient.mk (matchingIdeal R ι κ) (X e) := by
  apply sub_eq_zero.mp
  rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inl ⟨e, rfl⟩)

private theorem match_conflict {R ι κ : Type*} [CommRing R] {e f : ι × κ}
    (hne : e ≠ f) (h : e.1 = f.1 ∨ e.2 = f.2) :
    (Ideal.Quotient.mk (matchingIdeal R ι κ) (X e)) *
      (Ideal.Quotient.mk (matchingIdeal R ι κ) (X f)) = 0 := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inr ⟨e, f, hne, h, rfl⟩)

private theorem pow_pos_of_idem {R : Type*} [Monoid R] {x : R} (h : x ^ 2 = x) (n : ℕ)
    (hn : n ≠ 0) : x ^ n = x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  clear hn
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih]; simpa [pow_two] using h

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10237.main := by
  intro R ι κ _ _ _ _ t
  classical
  let I := matchingIdeal R ι κ
  let Q := MvPolynomial (ι × κ) R ⧸ I
  let π := Ideal.Quotient.mkₐ R I
  let S := {s : Finset (ι × κ) // IsMatching s ∧ s.card ≤ t}
  let v (s : S) : Q := matchingMonomial s.val
  change LinearIndependent R v ∧
    Submodule.span R (Set.range v) = (restrictTotalDegree (ι × κ) R t).map π.toLinearMap
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc s
    by_contra hne
    let A := Finset.univ.filter (fun u : S => c u ≠ 0)
    have hA : A.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image A (fun u => u.val.card) hA
    have huv : c u ≠ 0 := (Finset.mem_filter.mp hu).2
    have h := congrArg (evalMatching (R := R) u.property.1) hc
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h
    change (∑ s : S, c s * evalMatching u.property.1 (matchingMonomial s.val)) = 0 at h
    simp only [evalMatching_monomial] at h
    rw [Finset.sum_eq_single u] at h
    · exact huv (by simpa using h)
    · intro w _ hwu
      by_cases hsub : w.val ⊆ u.val
      · have hcard : w.val.card < u.val.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub, fun he => hwu (Subtype.ext he)⟩)
        have hw : c w = 0 := by
          by_contra hwn
          exact (not_lt_of_ge (hmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwn⟩))) hcard
        simp [hw]
      · simp [hsub]
    · simp
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨s, rfl⟩
      refine ⟨∏ e ∈ s.val, X e, ?_, rfl⟩
      apply (mem_restrictTotalDegree _ _ _).mpr
      exact (totalDegree_finsetProd _ _).trans (by simpa using s.property.2)
    · rintro _ ⟨p, hp, rfl⟩
      have hdeg := (mem_restrictTotalDegree _ _ _).mp hp
      let W : Submodule R Q := Submodule.span R (Set.range v)
      change π p ∈ W
      rw [p.as_sum, map_sum]
      apply Submodule.sum_mem
      intro d hd
      have hcard : d.support.card ≤ t := calc
        d.support.card = ∑ e ∈ d.support, 1 := by simp
        _ ≤ ∑ e ∈ d.support, d e :=
          Finset.sum_le_sum fun e he => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp he)
        _ ≤ t := (le_totalDegree hd).trans hdeg
      let x (e : ι × κ) : Q := π (X e)
      have hm : π (monomial d (coeff d p)) =
          coeff d p • (∏ e ∈ d.support, x e) := by
        rw [← show C (coeff d p) * monomial d 1 = monomial d (coeff d p) by
          rw [C_mul_monomial, mul_one], ← prod_X_pow_eq_monomial, map_mul, map_prod]
        have hpow : (∏ e ∈ d.support, π (X e ^ d e)) = ∏ e ∈ d.support, x e := by
          apply Finset.prod_congr rfl
          intro e he
          rw [map_pow]
          exact pow_pos_of_idem (match_idem e) _ (Finsupp.mem_support_iff.mp he)
        rw [hpow, Algebra.smul_def (coeff d p) (∏ e ∈ d.support, x e)]
        rfl
      rw [hm]
      apply W.smul_mem
      by_cases hmatch : IsMatching d.support
      · have hv : v ⟨d.support, hmatch, hcard⟩ = ∏ e ∈ d.support, x e := by
          unfold v matchingMonomial
          rw [map_prod]
          rfl
        rw [← hv]
        exact Submodule.subset_span ⟨_, rfl⟩
      · unfold IsMatching at hmatch
        push Not at hmatch
        obtain ⟨e, he, f, hf, hne, hc⟩ := hmatch
        have hfe : f ∈ d.support.erase e := Finset.mem_erase.mpr ⟨Ne.symm hne, hf⟩
        rw [← Finset.mul_prod_erase _ x he, ← Finset.mul_prod_erase _ x hfe, ← mul_assoc]
        have hzero : x e * x f = 0 := by
          apply match_conflict hne
          by_cases hrow : e.1 = f.1
          · exact Or.inl hrow
          · exact Or.inr (hc hrow)
        rw [hzero, zero_mul]
        exact W.zero_mem
