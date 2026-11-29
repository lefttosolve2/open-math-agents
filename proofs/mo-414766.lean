import OMAStatements.S_mo_414766

open Set PrimeSpectrum OMA.S_mo_414766

private lemma powerCombination_iff {R : Type*} [CommRing R] {n : ℕ} {a : Fin n → R} {x : R} :
    PowerCombination x a ↔ ∀ q : PrimeSpectrum R, (∀ i, a i ∈ q.asIdeal) → x ∈ q.asIdeal := by
  have hr : PowerCombination x a ↔ x ∈ (Ideal.span (range a)).radical := by
    simp only [PowerCombination, Ideal.mem_radical_iff, Ideal.mem_span_range_iff_exists_fun]
  rw [hr, ← vanishingIdeal_zeroLocus_eq_radical, zeroLocus_span, mem_vanishingIdeal]
  simp [mem_zeroLocus, Set.range_subset_iff]

private lemma tupleCriterion {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B}
    {b : B} {n : ℕ} {a : Fin n → A} :
    (PowerCombination b (f ∘ a) ∧ ∀ i, PowerCombination (f (a i)) (fun _ : Fin 1 => b)) ↔
      ∀ q : PrimeSpectrum B, b ∈ q.asIdeal ↔ ∀ i, f (a i) ∈ q.asIdeal := by
  simp only [powerCombination_iff, Function.comp_apply, forall_const]
  constructor
  · rintro ⟨h, h'⟩ q
    exact ⟨fun hb i => h' i q hb, h q⟩
  · intro h
    exact ⟨fun q => (h q).2, fun i q hb => (h q).1 hb i⟩

theorem OMA.solution : type_of% @OMA.S_mo_414766.main := by
  classical
  intro A B _ _ f
  constructor
  · intro h
    constructor
    · intro n a x hx
      apply powerCombination_iff.mpr
      intro p hp
      obtain ⟨q, rfl⟩ := h.surjective p
      exact powerCombination_iff.mp hx q hp
    · intro b
      obtain ⟨t, ht⟩ := isCompact_isOpen_iff.mp
        ⟨(isCompact_basicOpen b).image h.continuous, h.isOpenMap _ isOpen_basicOpen⟩
      let e := Fintype.equivFin t
      let a (i : Fin (Fintype.card t)) : A := (e.symm i).val
      refine ⟨_, a, tupleCriterion.mpr ?_⟩
      intro q
      have hh := Set.ext_iff.mp ht (comap f q)
      have him : comap f q ∈ comap f '' (basicOpen b : Set (PrimeSpectrum B)) ↔
          q ∈ basicOpen b := h.injective.mem_set_image
      rw [him] at hh
      change (¬ (↑t : Set A) ⊆ (comap f q).asIdeal) ↔ b ∉ q.asIdeal at hh
      have hh' := not_iff_not.mp hh
      rw [← hh']
      constructor
      · intro h i
        exact h (e.symm i).property
      · intro h z hz
        simpa [a] using h (e ⟨z,hz⟩)
  · rintro ⟨reflect, cover⟩
    have surj : Function.Surjective (comap f) := by
      intro p
      apply (PrimeSpectrum.mem_range_comap_iff f).mpr
      apply le_antisymm _ Ideal.le_comap_map
      intro x hx
      change f x ∈ Submodule.span B (f '' (p.asIdeal : Set A)) at hx
      obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun B).mp hx
      let e := Fintype.equivFin t
      let a (i : Fin (Fintype.card t)) : A := (e.symm i).val
      have hb : PowerCombination (f x) (f ∘ a) := by
        refine ⟨1, c ∘ e.symm, ?_⟩
        rw [pow_one]
        simpa [a, Function.comp_def, smul_eq_mul] using
          (e.symm.sum_comp (fun j : t => c j * f j.val)).trans hc
      exact powerCombination_iff.mp (reflect _ a x hb) p fun i => ht (e.symm i).property
    have inj : Function.Injective (comap f) := by
      intro p q hpq
      apply PrimeSpectrum.ext
      ext b
      obtain ⟨n, a, ha⟩ := cover b
      have hc := tupleCriterion.mp ha
      rw [hc p, hc q]
      change (∀ i, a i ∈ (comap f p).asIdeal) ↔ ∀ i, a i ∈ (comap f q).asIdeal
      rw [hpq]
    refine ⟨continuous_comap f, ?_, inj, surj⟩
    rw [isTopologicalBasis_basic_opens.isOpenMap_iff]
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, a, ha⟩ := cover b
    have he : comap f '' (basicOpen b : Set (PrimeSpectrum B)) = (zeroLocus (range a))ᶜ := by
      ext p
      obtain ⟨q, rfl⟩ := surj p
      rw [inj.mem_set_image]
      change b ∉ q.asIdeal ↔ ¬ (range a ⊆ (comap f q).asIdeal)
      rw [Set.range_subset_iff]
      exact not_congr (tupleCriterion.mp ha q)
    rw [he]
    exact (isClosed_zeroLocus _).isOpen_compl
