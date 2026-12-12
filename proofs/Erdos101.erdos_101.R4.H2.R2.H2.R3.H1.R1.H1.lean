import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R3_H1_R1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R3_H1_R1.H1 := by
  intro d S F hF0 hFdeg hS_zero A hA_ne hA_3
  classical
  have hirred_deg : ∀ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q → 1 ≤ Q.totalDegree := by
    intro Q hQ
    by_contra hlt
    have hdeg0 : Q.totalDegree = 0 := by omega
    have hQC : Q = MvPolynomial.C (Q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc0 : Q.coeff 0 ≠ 0 := by
      intro hc
      apply hQ.ne_zero
      rw [hQC, hc, map_zero]
    have hunit : IsUnit (MvPolynomial.C (Q.coeff 0) : MvPolynomial (Fin 2) ℝ) :=
      (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
    rw [← hQC] at hunit
    exact hQ.not_isUnit hunit
  have hprod_ne_and_deg : ∀ s : Multiset (MvPolynomial (Fin 2) ℝ),
      (∀ Q ∈ s, Irreducible Q) → s.prod ≠ 0 ∧ s.card ≤ s.prod.totalDegree := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons Q s ih =>
      have hQ : Irreducible Q := hs Q (Multiset.mem_cons_self Q s)
      have hs' : ∀ R ∈ s, Irreducible R := fun R hR => hs R (Multiset.mem_cons_of_mem hR)
      obtain ⟨hs0, hs_deg⟩ := ih hs'
      have hQ0 : Q ≠ 0 := hQ.ne_zero
      have hQ_deg : 1 ≤ Q.totalDegree := hirred_deg Q hQ
      refine ⟨(Multiset.prod_cons Q s).symm ▸ mul_ne_zero hQ0 hs0, ?_⟩
      rw [Multiset.prod_cons, MvPolynomial.totalDegree_mul_of_isDomain hQ0 hs0, Multiset.card_cons]
      omega
  have heval_prod_zero : ∀ (s : Multiset (MvPolynomial (Fin 2) ℝ)) (v : Fin 2 → ℝ),
      MvPolynomial.eval v s.prod = 0 → ∃ Q ∈ s, MvPolynomial.eval v Q = 0 := by
    intro s v hv
    induction s using Multiset.induction_on with
    | empty => simp only [Multiset.prod_zero, map_one, one_ne_zero] at hv
    | @cons Q s ih =>
      rw [Multiset.prod_cons, map_mul, mul_eq_zero] at hv
      rcases hv with hQ | hs
      · exact ⟨Q, Multiset.mem_cons_self Q s, hQ⟩
      · obtain ⟨R, hRs, hRv⟩ := ih hs
        exact ⟨R, Multiset.mem_cons_of_mem hRs, hRv⟩
  let fs : Multiset (MvPolynomial (Fin 2) ℝ) := UniqueFactorizationMonoid.factors F
  have hfs_irred : ∀ Q ∈ fs, Irreducible Q :=
    fun Q hQ => UniqueFactorizationMonoid.irreducible_of_factor Q hQ
  obtain ⟨hfs_prod0, hfs_card_le⟩ := hprod_ne_and_deg fs hfs_irred
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hF0
  have hu0 : (u : MvPolynomial (Fin 2) ℝ) ≠ 0 := Units.ne_zero u
  have hfs_prod_deg : fs.prod.totalDegree ≤ F.totalDegree := by
    rw [← hu, MvPolynomial.totalDegree_mul_of_isDomain hfs_prod0 hu0]
    exact Nat.le_add_right _ _
  let C : Finset (MvPolynomial (Fin 2) ℝ) := fs.toFinset
  have hC_card : C.card ≤ d :=
    (Multiset.toFinset_card_le fs).trans (hfs_card_le.trans (hfs_prod_deg.trans hFdeg))
  have hC_props : ∀ Q ∈ C, Irreducible Q ∧ Q.totalDegree ≤ d := by
    intro Q hQ
    have hQfs : Q ∈ fs := Multiset.mem_toFinset.mp hQ
    have hQdvdF : Q ∣ F :=
      (Multiset.dvd_prod hQfs).trans ⟨(u : MvPolynomial (Fin 2) ℝ), hu.symm⟩
    exact ⟨hfs_irred Q hQfs, (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hQdvdF hF0).trans hFdeg⟩
  have hC_cover : ∀ p ∈ S, ∃ Q ∈ C, MvPolynomial.eval (fun i => p i) Q = 0 := by
    intro p hp
    have hpF := hS_zero p hp
    have hprod_eval : MvPolynomial.eval (fun i => p i) fs.prod = 0 := by
      have h1 : MvPolynomial.eval (fun i => p i) fs.prod *
          MvPolynomial.eval (fun i => p i) (u : MvPolynomial (Fin 2) ℝ) = 0 := by
        rw [← map_mul, hu]
        exact hpF
      have hu_eval_ne : MvPolynomial.eval (fun i => p i) (u : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
        intro h0
        have h2 := congrArg (MvPolynomial.eval (fun i => p i)) u.mul_inv
        rw [map_mul, h0, zero_mul, map_one] at h2
        exact zero_ne_one h2
      exact (mul_eq_zero.mp h1).resolve_right hu_eval_ne
    obtain ⟨Q, hQfs, hQp⟩ := heval_prod_zero fs (fun i => p i) hprod_eval
    exact ⟨Q, Multiset.mem_toFinset.mpr hQfs, hQp⟩
  have hC_ne : C.Nonempty := by
    obtain ⟨L₀, hL₀⟩ := hA_ne
    have hpos : (S.filter (fun p => p ∈ L₀)).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) (hA_3 L₀ hL₀))
    obtain ⟨p₀, hp₀⟩ := hpos
    obtain ⟨Q₀, hQ₀, _⟩ := hC_cover p₀ (Finset.mem_filter.mp hp₀).1
    exact ⟨Q₀, hQ₀⟩
  have h_pts : ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), L ∈ A →
      ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 2), Function.Injective x ∧ ∀ i, x i ∈ S ∧ x i ∈ L := by
    intro L hL
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (hA_3 L hL)
    let e : T ≃ Fin 3 := T.equivFinOfCardEq hTcard
    refine ⟨fun i => (e.symm i).val, ?_, fun i => ?_⟩
    · intro i j hij
      exact e.symm.injective (Subtype.ext hij)
    · have hmem : (e.symm i).val ∈ S.filter (fun p => p ∈ L) := hTsub (e.symm i).property
      exact Finset.mem_filter.mp hmem
  let x_of : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun L =>
    if h : L ∈ A then (h_pts L h).choose else 0
  have hx_inj : ∀ L ∈ A, Function.Injective (x_of L) := by
    intro L hL
    simpa [x_of, hL] using (h_pts L hL).choose_spec.1
  have hx_mem : ∀ L ∈ A, ∀ i, x_of L i ∈ S ∧ x_of L i ∈ L := by
    intro L hL i
    simpa [x_of, hL] using (h_pts L hL).choose_spec.2 i
  let tag : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 → MvPolynomial (Fin 2) ℝ := fun L i =>
    if h : L ∈ A then (hC_cover (x_of L i) (hx_mem L h i).1).choose else hC_ne.choose
  have htag_C : ∀ L ∈ A, ∀ i, tag L i ∈ C := by
    intro L hL i
    simpa [tag, hL] using (hC_cover (x_of L i) (hx_mem L hL i).1).choose_spec.1
  have htag_eval : ∀ L ∈ A, ∀ i,
      MvPolynomial.eval (fun j => x_of L i j) (tag L i) = 0 := by
    intro L hL i
    simpa [tag, hL] using (hC_cover (x_of L i) (hx_mem L hL i).1).choose_spec.2
  let triple : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) →
      MvPolynomial (Fin 2) ℝ × (MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ) :=
    fun L => (tag L 0, (tag L 1, tag L 2))
  let T3 := C ×ˢ (C ×ˢ C)
  have hT3_ne : T3.Nonempty := ⟨(hC_ne.choose, (hC_ne.choose, hC_ne.choose)),
    Finset.mem_product.mpr ⟨hC_ne.choose_spec, Finset.mem_product.mpr ⟨hC_ne.choose_spec, hC_ne.choose_spec⟩⟩⟩
  have h_maps : ∀ L ∈ A, triple L ∈ T3 := fun L hL =>
    Finset.mem_product.mpr ⟨htag_C L hL 0,
      Finset.mem_product.mpr ⟨htag_C L hL 1, htag_C L hL 2⟩⟩
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ :=
    Finset.exists_max_image T3 (fun q => (A.filter (fun L => triple L = q)).card) hT3_ne
  let Q : Fin 3 → MvPolynomial (Fin 2) ℝ := ![q₀.1, q₀.2.1, q₀.2.2]
  let B : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
    A.filter (fun L => triple L = q₀)
  refine ⟨Q, fun i => ?_, B, Finset.filter_subset _ _, ?_, ?_⟩
  · have hq0 : q₀.1 ∈ C := (Finset.mem_product.mp hq₀_mem).1
    have hq1 : q₀.2.1 ∈ C := (Finset.mem_product.mp (Finset.mem_product.mp hq₀_mem).2).1
    have hq2 : q₀.2.2 ∈ C := (Finset.mem_product.mp (Finset.mem_product.mp hq₀_mem).2).2
    match i with
    | 0 => exact hC_props _ hq0
    | 1 => exact hC_props _ hq1
    | 2 => exact hC_props _ hq2
  · have h_fib : A.card = ∑ q ∈ T3, (A.filter (fun L => triple L = q)).card :=
      Finset.card_eq_sum_card_fiberwise h_maps
    have h_sum_le : ∑ q ∈ T3, (A.filter (fun L => triple L = q)).card ≤ T3.card * B.card := by
      calc
        ∑ q ∈ T3, (A.filter (fun L => triple L = q)).card
          ≤ ∑ _q ∈ T3, B.card := Finset.sum_le_sum fun q hq => hq₀_max q hq
        _ = T3.card * B.card := by simp
    have hT3_card : T3.card ≤ (d + 1) ^ 3 := by
      simp only [T3, Finset.card_product]
      have hd : C.card ≤ d + 1 := hC_card.trans (Nat.le_succ d)
      calc
        C.card * (C.card * C.card) ≤ (d + 1) * ((d + 1) * (d + 1)) :=
          Nat.mul_le_mul hd (Nat.mul_le_mul hd hd)
        _ = (d + 1) ^ 3 := by ring
    calc
      A.card ≤ T3.card * B.card := h_fib ▸ h_sum_le
      _ ≤ (d + 1) ^ 3 * B.card := Nat.mul_le_mul_right B.card hT3_card
  · intro L hL
    have hL' := Finset.mem_filter.mp hL
    have htr : triple L = q₀ := hL'.2
    refine ⟨x_of L, hx_inj L hL'.1, fun i => ⟨(hx_mem L hL'.1 i).1, (hx_mem L hL'.1 i).2, ?_⟩⟩
    have hQi : tag L i = Q i := by
      match i with
      | 0 => exact congrArg Prod.fst htr
      | 1 => exact congrArg (fun p => p.2.1) htr
      | 2 => exact congrArg (fun p => p.2.2) htr
    rw [← hQi]
    exact htag_eval L hL'.1 i
