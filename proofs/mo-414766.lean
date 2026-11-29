import OMAStatements.S_mo_414766

open OMA.S_mo_414766 PrimeSpectrum Set

private theorem combo_iff {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) (x : R) :
    RadicalCombination a x ↔ x ∈ (Ideal.span (Set.range a)).radical := by
  simp only [RadicalCombination, Ideal.mem_radical_iff, Ideal.mem_span_range_iff_exists_fun]

private theorem cover_iff {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) (x : R) :
    RadicalCombination a x ↔
      (basicOpen x : Set (PrimeSpectrum R)) ⊆ ⋃ i, (basicOpen (a i) : Set (PrimeSpectrum R)) := by
  rw [combo_iff, ← vanishingIdeal_zeroLocus_eq_radical, mem_vanishingIdeal]
  simp only [zeroLocus_span, mem_zeroLocus, Set.subset_def, Set.mem_iUnion]
  constructor
  · intro h p hp
    by_contra! hn
    exact hp (h p (by
      rintro _ ⟨i, rfl⟩
      exact of_not_not fun hh => hn i hh))
  · intro h p hp
    by_contra hn
    obtain ⟨i, hi⟩ := h p hn
    exact hi (hp _ (Set.mem_range_self i))

private theorem surj_iff {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    Function.Surjective (comap f) ↔ ReflectsCombinations f := by
  classical
  constructor
  · intro hs n a x h
    rw [cover_iff] at h ⊢
    rintro p hp
    obtain ⟨q, rfl⟩ := hs p
    simpa [mem_basicOpen] using h (show q ∈ basicOpen (f x) from hp)
  · intro href p
    let P := p.asIdeal
    let : P.IsPrime := p.isPrime
    have hle : (P.map f).comap f ≤ P := by
      intro x hx
      change f x ∈ P.map f at hx
      have hs : f x ∈ Ideal.span (Set.range fun u : P => f u) := by
        have he : (Set.range fun u : P => f u) = f '' (P : Set A) := by
          ext y
          exact ⟨fun ⟨u, hu⟩ => ⟨u, u.property, hu⟩,
            fun ⟨z, hz, he⟩ => ⟨⟨z, hz⟩, he⟩⟩
        rwa [he]
      obtain ⟨u, hu⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hs
      let e := u.support.equivFin
      let a : Fin u.support.card → A := fun i => ((e.symm i : u.support).val : A)
      have ha : ∀ i, a i ∈ P := fun i => ((e.symm i : u.support).val).property
      have hsum : RadicalCombination (f ∘ a) (f x) := by
        refine ⟨1, fun i => u ((e.symm i : u.support).val), ?_⟩
        rw [pow_one, ← hu, Finsupp.sum]
        change (∑ i : Fin u.support.card, u ((e.symm i : u.support).val) * f (a i)) = _
        calc
          _ = ∑ i : u.support, u i.val * f i.val :=
            Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
          _ = _ := by
            rw [← Finset.sum_attach (s := u.support)]
            rfl
      have hrad := (combo_iff a x).mp (href _ a x hsum)
      exact (Ideal.IsPrime.radical_le_iff p.isPrime |>.mpr
        (Ideal.span_le.mpr (Set.range_subset_iff.mpr ha))) hrad
    obtain ⟨Q, hQ, hQprime, hQP⟩ := P.exists_ideal_comap_le_prime (P.map f) hle
    refine ⟨⟨Q, hQprime⟩, PrimeSpectrum.ext ?_⟩
    exact le_antisymm hQP (Ideal.le_comap_of_map_le hQ)

private theorem preimage_basic {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (a : A) :
    comap f ⁻¹' (basicOpen a : Set (PrimeSpectrum A)) = (basicOpen (f a) : Set (PrimeSpectrum B)) :=
  rfl

private theorem open_decomposition {R : Type*} [CommRing R] (U : Set (PrimeSpectrum R))
    (ho : IsOpen U) (hc : IsCompact U) :
    ∃ (n : ℕ) (a : Fin n → R), U = ⋃ i, (basicOpen (a i) : Set (PrimeSpectrum R)) := by
  classical
  let I := {a : R // (basicOpen a : Set (PrimeSpectrum R)) ⊆ U}
  let W : I → Set (PrimeSpectrum R) := fun a => basicOpen a.val
  have hcover : U ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨_, ⟨a, rfl⟩, ha, hau⟩ :=
      isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx ho
    exact mem_iUnion.mpr ⟨⟨a, hau⟩, ha⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover W (fun _ => isOpen_basicOpen) hcover
  let e := s.equivFin
  refine ⟨s.card, fun i => (e.symm i).val.val, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨har, hax⟩ := mem_iUnion.mp ha
    refine mem_iUnion.mpr ⟨e ⟨a, har⟩, ?_⟩
    change x ∈ W (e.symm (e ⟨a, har⟩))
    rwa [e.symm_apply_apply]
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (e.symm i).val.property hi

theorem OMA.solution : type_of% @OMA.S_mo_414766.main := by
  classical
  intro A B _ _ f
  refine ⟨surj_iff f, ?_⟩
  constructor
  · rintro ⟨e, he⟩
    have hf : (e : PrimeSpectrum B → PrimeSpectrum A) = comap f := funext he
    refine ⟨(surj_iff f).mp (hf ▸ e.surjective), ?_⟩
    intro b
    obtain ⟨n, a, ha⟩ := open_decomposition (e '' (basicOpen b : Set (PrimeSpectrum B)))
      (e.isOpenMap _ isOpen_basicOpen) ((isCompact_basicOpen b).image e.continuous)
    have heq : (basicOpen b : Set (PrimeSpectrum B)) =
        ⋃ i, (basicOpen (f (a i)) : Set (PrimeSpectrum B)) := by
      have h := congrArg (fun U : Set (PrimeSpectrum A) => comap f ⁻¹' U) ha
      rw [← hf, Set.preimage_image_eq _ e.injective, Set.preimage_iUnion, hf] at h
      simpa only [preimage_basic] using h
    refine ⟨n, a, (cover_iff _ _).mpr heq.le, fun i => ?_⟩
    apply (cover_iff _ _).mpr
    rw [Set.iUnion_const, heq]
    exact (subset_iUnion (fun i => (basicOpen (f (a i)) : Set (PrimeSpectrum B))) i)
  · rintro ⟨href, hgen⟩
    have hs := (surj_iff f).mpr href
    have hgen' (b : B) : ∃ U : Set (PrimeSpectrum A), IsOpen U ∧
        (basicOpen b : Set (PrimeSpectrum B)) = comap f ⁻¹' U := by
      obtain ⟨n, a, hb, ha⟩ := hgen b
      refine ⟨⋃ i, (basicOpen (a i) : Set (PrimeSpectrum A)),
        isOpen_iUnion (fun _ => isOpen_basicOpen), ?_⟩
      rw [Set.preimage_iUnion]
      simp only [preimage_basic]
      refine le_antisymm ((cover_iff _ _).mp hb) (iUnion_subset fun i => ?_)
      have e := (cover_iff _ _).mp (ha i)
      rwa [Set.iUnion_const] at e
    have hi : Function.Injective (comap f) := by
      intro p q hpq
      apply PrimeSpectrum.ext
      ext b
      obtain ⟨U, -, hU⟩ := hgen' b
      have ep : b ∉ p.asIdeal ↔ comap f p ∈ U := by
        change p ∈ (basicOpen b : Set (PrimeSpectrum B)) ↔ _
        rw [hU]; rfl
      have eq : b ∉ q.asIdeal ↔ comap f q ∈ U := by
        change q ∈ (basicOpen b : Set (PrimeSpectrum B)) ↔ _
        rw [hU]; rfl
      exact not_iff_not.mp (ep.trans (hpq ▸ eq.symm))
    have ho : IsOpenMap (comap f) := by
      refine isTopologicalBasis_basic_opens.isOpenMap_iff.mpr ?_
      rintro _ ⟨b, rfl⟩
      obtain ⟨U, hU, hEq⟩ := hgen' b
      change IsOpen (comap f '' (basicOpen b : Set (PrimeSpectrum B)))
      rw [hEq, Set.image_preimage_eq _ hs]
      exact hU
    let e := Equiv.ofBijective (comap f) ⟨hi, hs⟩
    refine ⟨⟨e, continuous_comap f, e.continuous_symm_iff.mpr ho⟩, fun _ => rfl⟩
