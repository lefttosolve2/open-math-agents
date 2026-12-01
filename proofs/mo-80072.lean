import OMAStatements.S_mo_80072

open OMA.S_mo_80072 MvPolynomial

section

variable {k : Type*} [Field k] {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}

private theorem invariants_finite_type : Algebra.FiniteType k (invariants k H) := by
  let P := MvPolynomial (Fin n) k
  let A := invariants k H
  let e (g : H) := rename (R := k) (g.val : Fin n → Fin n)
  let _ : MulSemiringAction H P :=
    { smul := fun g p => e g p
      one_smul := fun p => rename_id_apply p
      mul_smul := fun g h p => (rename_rename h.val g.val p).symm
      smul_zero := fun g => map_zero (e g)
      smul_add := fun g => map_add (e g)
      smul_one := fun g => map_one (e g)
      smul_mul := fun g => map_mul (e g) }
  let _ : Algebra.IsInvariant A P H := ⟨fun p hp => ⟨⟨p, hp⟩, rfl⟩⟩
  let _ : Algebra.IsIntegral A P := Algebra.IsInvariant.isIntegral A P H
  let _ : Algebra.FiniteType A P := Algebra.FiniteType.of_restrictScalars_finiteType k A P
  let _ : Module.Finite A P := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨inferInstance, inferInstance⟩
  exact ⟨fg_of_fg_of_fg k A P Algebra.FiniteType.out Module.Finite.fg_top Subtype.val_injective⟩

private theorem quot_symmetric_zero {p : invariants k H} (hp : p.val.IsSymmetric) :
    (relations k H).mkQ p = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Or.inl hp))

private theorem span_quot_of_adjoin (s : Finset (invariants k H))
    (hs : Algebra.adjoin k (symmetricElements k H ∪ (s : Set (invariants k H))) = ⊤) :
    Submodule.span k ((relations k H).mkQ '' (s : Set (invariants k H))) = ⊤ := by
  let A := invariants k H
  let q := (relations k H).mkQ
  let T := Submodule.span k (q '' (s : Set A))
  let e : A →+* k := constantCoeff.comp (invariants k H).val.toRingHom
  apply top_unique
  intro v hv
  clear hv
  obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective (relations k H) v
  have hp : p ∈ Algebra.adjoin k (symmetricElements k H ∪ (s : Set A)) :=
    by rw [hs]; trivial
  change q p ∈ T
  induction hp using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ha | ha
    · change a.val.IsSymmetric at ha
      rw [quot_symmetric_zero ha]
      exact T.zero_mem
    · exact Submodule.subset_span ⟨a, ha, rfl⟩
  | algebraMap r =>
    rw [quot_symmetric_zero (IsSymmetric.C r)]
    exact T.zero_mem
  | add a b _ _ ha hb => simpa only [map_add] using T.add_mem ha hb
  | mul a b _ _ ha hb =>
    let ca : A := algebraMap k A (e a)
    let cb : A := algebraMap k A (e b)
    have hea : e (a - ca) = 0 := by simp [e, ca]
    have heb : e (b - cb) = 0 := by simp [e, cb]
    have hprod : q ((a - ca) * (b - cb)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.subset_span (Or.inr ⟨a - ca, b - cb, hea, heb, rfl⟩))
    have hc : q (ca * cb) = 0 :=
      quot_symmetric_zero ((IsSymmetric.C (e a)).mul (IsSymmetric.C (e b)))
    have h : a * b = (a - ca) * (b - cb) + e a • b + e b • a - ca * cb := by
      simp only [Algebra.smul_def, ca, cb]
      ring
    rw [h, map_sub, map_add, map_add, map_smul, map_smul, hprod, hc, zero_add, sub_zero]
    exact T.add_mem (T.smul_mem _ hb) (T.smul_mem _ ha)

private noncomputable def component (d : ℕ) : invariants k H →ₗ[k] invariants k H :=
  ((homogeneousComponent d).comp (invariants k H).val.toLinearMap).codRestrict (invariants k H).toSubmodule fun p => by
    intro g
    change rename (g.val : Fin n → Fin n) (homogeneousComponent d p.val) =
      homogeneousComponent d p.val
    rw [rename_homogeneousComponent, p.property g]

private theorem component_homogeneous (d : ℕ) (p : invariants k H) :
    (component d p).val.IsHomogeneous d := homogeneousComponent_isHomogeneous d p.val

private theorem decomposition_sum (p : invariants k H) :
    ∑ d ∈ Finset.range (p.val.totalDegree + 1), component d p = p := by
  apply Subtype.ext
  change (invariants k H).val (∑ d ∈ Finset.range (p.val.totalDegree + 1), component d p) = _
  rw [map_sum]
  exact sum_homogeneousComponent p.val

private theorem component_of_homogeneous {a : invariants k H} {i : ℕ}
    (hi : a.val.IsHomogeneous i) (d : ℕ) :
    component d a = if d = i then a else 0 := by
  apply Subtype.ext
  change homogeneousComponent d a.val = _
  rw [homogeneousComponent_of_mem hi]
  split_ifs <;> rfl

private theorem component_zero_of_constantCoeff_zero {a : invariants k H}
    (ha : constantCoeff a.val = 0) : component 0 a = 0 := by
  apply Subtype.ext
  change homogeneousComponent 0 a.val = 0
  rw [homogeneousComponent_zero, ← congrFun constantCoeff_eq a.val, ha, map_zero]

private theorem adjoin_of_homogeneous_span (s : Finset (invariants k H))
    (hs : ∀ a ∈ s, ∃ i, a.val.IsHomogeneous i)
    (hspan : Submodule.span k ((relations k H).mkQ '' (s : Set (invariants k H))) = ⊤) :
    Algebra.adjoin k (symmetricElements k H ∪ (s : Set (invariants k H))) = ⊤ := by
  let A := invariants k H
  let q := (relations k H).mkQ
  let T := Algebra.adjoin k (symmetricElements k H ∪ (s : Set A))
  have hgen : ∀ a : A, a ∈ (symmetricElements k H ∪ (s : Set A)) → a ∈ T :=
    fun _ ha => Algebra.subset_adjoin ha
  have hDegree : ∀ d (p : A), p.val.IsHomogeneous d → p ∈ T := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro p hp
      have hprod (a b : A) (ha : constantCoeff a.val = 0) (hb : constantCoeff b.val = 0) :
          component d (a * b) ∈ T := by
        conv in a * b => rw [← decomposition_sum a, ← decomposition_sum b]
        rw [Finset.sum_mul, map_sum]
        apply T.sum_mem
        intro i _
        rw [Finset.mul_sum, map_sum]
        apply T.sum_mem
        intro j _
        rw [component_of_homogeneous ((component_homogeneous i a).mul (component_homogeneous j b))]
        split_ifs with hij
        · by_cases hi : i = 0
          · subst i
            simp [component_zero_of_constantCoeff_zero ha]
          by_cases hj : j = 0
          · subst j
            simp [component_zero_of_constantCoeff_zero hb]
          exact T.mul_mem (ih i (by omega) _ (component_homogeneous i a))
            (ih j (by omega) _ (component_homogeneous j b))
        · exact T.zero_mem
      have hrel : ∀ a ∈ relations k H, component d a ∈ T := by
        intro a ha
        induction ha using Submodule.span_induction with
        | mem z hz =>
          rcases hz with hz | ⟨u, v, hu, hv, rfl⟩
          · apply hgen
            left
            change (homogeneousComponent d z.val).IsSymmetric
            intro g
            rw [rename_homogeneousComponent, hz g]
          · exact hprod u v hu hv
        | zero => simpa only [map_zero] using T.zero_mem
        | add x y _ _ hx hy => simpa only [map_add] using T.add_mem hx hy
        | smul r x _ hx => simpa only [map_smul] using T.smul_mem hx r
      have hmap : (Submodule.span k (s : Set A)).map q = ⊤ := by
        rw [Submodule.map_span]
        exact hspan
      obtain ⟨t, ht, he⟩ := Submodule.mem_map.mp
        (show q p ∈ (Submodule.span k (s : Set A)).map q by rw [hmap]; trivial)
      have hrel' : p - t ∈ relations k H := (Submodule.Quotient.mk_eq_zero _).mp (by
        change q (p - t) = 0
        rw [map_sub, he, sub_self])
      have hscomp : ∀ t ∈ Submodule.span k (s : Set A), component d t ∈ T := by
        intro t ht
        induction ht using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨i, hi⟩ := hs z hz
          rw [component_of_homogeneous hi]
          split_ifs
          · exact hgen z (Or.inr hz)
          · exact T.zero_mem
        | zero => simpa only [map_zero] using T.zero_mem
        | add x y _ _ hx hy => simpa only [map_add] using T.add_mem hx hy
        | smul r x _ hx => simpa only [map_smul] using T.smul_mem hx r
      have hr := T.add_mem (hrel (p - t) hrel') (hscomp t ht)
      rwa [← map_add, sub_add_cancel, component_of_homogeneous hp, if_pos rfl] at hr
  apply top_unique
  intro p _
  change p ∈ T
  rw [← decomposition_sum p]
  exact T.sum_mem fun d _ => hDegree d _ (component_homogeneous d p)

end

theorem OMA.solution : type_of% @OMA.S_mo_80072.main := by
  classical
  intro k _ n hn H m
  let A := invariants k H
  let Q := A ⧸ relations k H
  let q := (relations k H).mkQ
  constructor
  · rintro ⟨s, hcard, hs⟩
    have hspan := span_quot_of_adjoin s hs
    have hb := finrank_span_finset_le_card (R := k) (s.image q)
    change Module.finrank k (Submodule.span k (↑(s.image q) : Set Q)) ≤ (s.image q).card at hb
    rw [Finset.coe_image, hspan, finrank_top] at hb
    exact hb.trans (Finset.card_image_le.trans hcard)
  · intro hm
    let _ : Algebra.FiniteType k A := invariants_finite_type
    obtain ⟨u, hu⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
    have hu' : Algebra.adjoin k (symmetricElements k H ∪ (u : Set A)) = ⊤ :=
      top_unique (hu ▸ Algebra.adjoin_mono Set.subset_union_right)
    have hfin := FiniteDimensional.span_of_finite k (u.finite_toSet.image q)
    rw [span_quot_of_adjoin u hu'] at hfin
    let _ : FiniteDimensional k Q := Module.Finite.of_surjective
      ((⊤ : Submodule k Q).subtype) (by intro v; exact ⟨⟨v, trivial⟩, rfl⟩)
    let W : Set Q := q '' {p : A | ∃ d, p.val.IsHomogeneous d}
    have hw : Submodule.span k W = ⊤ := by
      apply top_unique
      intro v _
      obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective (relations k H) v
      change q p ∈ _
      rw [← decomposition_sum p, map_sum]
      exact Submodule.sum_mem _ fun d _ =>
        Submodule.subset_span ⟨component d p, ⟨d, component_homogeneous d p⟩, rfl⟩
    let _ : Module.Finite k (Submodule.span k W) := inferInstance
    obtain ⟨v, hv, hvcard, hvspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn k W
    have hpre (z : v) : ∃ p : A, (∃ d, p.val.IsHomogeneous d) ∧ q p = z.val :=
      hv z.property
    choose f hf he using hpre
    let s := v.attach.image f
    have hs : ∀ p ∈ s, ∃ d, p.val.IsHomogeneous d := by
      intro p hp
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp
      exact hf z
    have hspan : Submodule.span k (q '' (s : Set A)) = ⊤ := by
      apply top_unique
      rw [← hw, ← hvspan]
      apply Submodule.span_mono
      intro z hz
      refine ⟨f ⟨z, hz⟩, ?_, he ⟨z, hz⟩⟩
      exact Finset.mem_image_of_mem f (Finset.mem_attach _ _)
    refine ⟨s, ?_, adjoin_of_homogeneous_span s hs hspan⟩
    rw [hw, finrank_top] at hvcard
    calc
      s.card ≤ v.attach.card := Finset.card_image_le
      _ = v.card := Finset.card_attach
      _ ≤ m := hvcard.trans_le hm
