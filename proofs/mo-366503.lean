import OMAStatements.S_mo_366503

open OMA.S_mo_366503 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_366503.main := by
  classical
  intro n P hp m g hg
  let I := Ideal.span (circuitPolys P)
  let J := testIdeal P g
  have leP : I ≤ P := by
    apply Ideal.span_le.mpr
    rintro _ ⟨S, q, eq, rfl⟩
    change q ∈ P.comap (rename ((↑) : S → Fin n)).toRingHom
    rw [eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have zeroI (x : Fin n → ℂ) :
      x ∈ zeroLocus ℂ I ↔ ∀ p ∈ circuitPolys P, aeval x p = 0 := by
    rw [show I = Ideal.span (circuitPolys P) from rfl, zeroLocus_span]; rfl
  have zeroJ (z : Fin n ⊕ Fin m → ℂ) :
      z ∈ zeroLocus ℂ J ↔ (1 - ∑ j, z (.inr j) * aeval (z ∘ Sum.inl) (g j) = 0) ∧
        (z ∘ Sum.inl) ∈ zeroLocus ℂ I := by
    rw [zeroI, show J = Ideal.span _ from rfl, zeroLocus_span]
    change (∀ p ∈ insert (separator g) (rename Sum.inl '' circuitPolys P), aeval z p = 0) ↔ _
    simp [Set.forall_mem_insert, Set.forall_mem_image, separator, aeval_rename, eval_rename]
  have nozero : (1 : _) ∈ J ↔ zeroLocus ℂ J = ∅ := by
    constructor
    · intro h
      rw [(Ideal.eq_top_iff_one J).2 h, zeroLocus_top]; rfl
    · intro h
      apply (Ideal.eq_top_iff_one J).1
      apply (Ideal.radical_eq_top).1
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), h, vanishingIdeal_empty]
  change I.radical = P ↔ (1 : _) ∈ J
  rw [nozero]
  constructor
  · intro radical
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hb, hx⟩ := (zeroJ z).mp hz
    have hgen (j : Fin m) : g j ∈ I.radical := by
      rw [radical, ← hg]; exact Ideal.subset_span ⟨j, rfl⟩
    have hvan (j : Fin m) : aeval (z ∘ Sum.inl) (g j) = 0 :=
      (radical_le_vanishingIdeal_zeroLocus (K := ℂ) I (hgen j)) _ hx
    simp [hvan] at hb
  · intro hj
    refine le_antisymm ((Ideal.radical_mono leP).trans_eq hp.radical) ?_
    rw [← hg]
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro x hx
    by_contra hn
    let z : Fin n ⊕ Fin m → ℂ := Sum.elim x (fun i => if i = j then (aeval x (g j))⁻¹ else 0)
    have zx : z ∘ Sum.inl = x := rfl
    have hz : z ∈ zeroLocus ℂ J := by
      apply (zeroJ z).2
      rw [zx]
      refine ⟨?_, hx⟩
      change 1 - ∑ i, (if i = j then (aeval x (g j))⁻¹ else 0) * aeval x (g i) = 0
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, inv_mul_cancel₀ hn, sub_self]
    rw [hj] at hz
    exact hz
