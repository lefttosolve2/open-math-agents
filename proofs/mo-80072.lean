import OMAStatements.S_mo_80072

-- Problem: How many generators for rings of partially symmetric polynomials?
-- Upstream: formal-conjectures statements/mo-80072.lean:0 (declaration OMA.S_mo_80072.main)
-- Credit: @kenja-b (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_80072.Sol

open MvPolynomial OMA.S_mo_80072

variable {k : Type*} [Field k] {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}

lemma sym_mem_rel (p : invariants k H) (hp : p.val.IsSymmetric) : p ∈ relations k H :=
  Submodule.subset_span (Or.inl hp)

lemma alg_mem_rel (c : k) : algebraMap k (invariants k H) c ∈ relations k H :=
  sym_mem_rel _ (IsSymmetric.C c)

lemma prod_mem_rel (a b : invariants k H) (ha : constantCoeff a.val = 0)
    (hb : constantCoeff b.val = 0) : a * b ∈ relations k H :=
  Submodule.subset_span (Or.inr ⟨a, b, ha, hb, rfl⟩)

lemma mk_mul (p q : invariants k H) :
    Submodule.mkQ (relations k H) (p * q) =
      constantCoeff p.val • Submodule.mkQ (relations k H) q +
        constantCoeff q.val • Submodule.mkQ (relations k H) p := by
  set cp := constantCoeff p.val
  set cq := constantCoeff q.val
  have h1 := prod_mem_rel (H := H) (p - algebraMap k _ cp) (q - algebraMap k _ cq)
    (by simp [cp]) (by simp [cq])
  have h2 := alg_mem_rel (H := H) (cp * cq)
  have h3 := Submodule.sub_mem _ h1 h2
  have e : (p - algebraMap k _ cp) * (q - algebraMap k _ cq) - algebraMap k _ (cp * cq)
      = p * q - (cp • q + cq • p) := by
    simp only [Algebra.smul_def, map_mul]; ring
  rw [e] at h3
  have := (Submodule.Quotient.eq (relations k H)).mpr h3
  simpa using this

lemma forward (s : Finset (invariants k H))
    (hs : Algebra.adjoin k (symmetricElements k H ∪ (s : Set (invariants k H))) = ⊤) :
    Module.finrank k (invariants k H ⧸ relations k H) ≤ s.card := by
  classical
  let W := Submodule.span k ((Submodule.mkQ (relations k H)) '' (s : Set _))
  let V : Subalgebra k (invariants k H) :=
    { carrier := {x | Submodule.mkQ (relations k H) x ∈ W}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at *
        rw [mk_mul]
        exact W.add_mem (W.smul_mem _ hb) (W.smul_mem _ ha)
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, map_add] at *
        exact W.add_mem ha hb
      algebraMap_mem' := by
        intro c
        simp only [Set.mem_setOf_eq]
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr (alg_mem_rel c)]
        exact W.zero_mem }
  have hle : Algebra.adjoin k (symmetricElements k H ∪ (s : Set (invariants k H))) ≤ V := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · show _ ∈ W
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr (sym_mem_rel x hx)]
      exact W.zero_mem
    · exact Submodule.subset_span ⟨x, hx, rfl⟩
  have hW : W = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    have : x ∈ V := hle (hs ▸ Algebra.mem_top)
    exact this
  have h1 : Module.finrank k W ≤ s.card := by
    have : W = Submodule.span k
        ((s.image (Submodule.mkQ (relations k H)) : Finset _) : Set _) := by
      simp [W]
    rw [this]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  rw [hW, finrank_top] at h1
  exact h1

lemma hc_mem (d : ℕ) (x : invariants k H) :
    homogeneousComponent d x.val ∈ invariants k H := by
  intro g
  rw [rename_homogeneousComponent, x.2 g]

noncomputable def hcL (d : ℕ) : invariants k H →ₗ[k] invariants k H where
  toFun x := ⟨homogeneousComponent d x.val, hc_mem d x⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)

lemma hcL_val (d : ℕ) (x : invariants k H) :
    (hcL d x).val = homogeneousComponent d x.val := rfl

lemma sum_hcL (x : invariants k H) :
    ∑ i ∈ Finset.range (x.val.totalDegree + 1), hcL i x = x := by
  apply Subtype.ext
  push_cast
  simp only [hcL_val]
  exact sum_homogeneousComponent _

lemma hcL_of_hom {x : invariants k H} {e : ℕ} (hx : x.val.IsHomogeneous e) (d : ℕ) :
    hcL d x = if e = d then x else 0 := by
  apply Subtype.ext
  rw [hcL_val, homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hx)]
  by_cases h : e = d <;> simp [h, eq_comm]

lemma hcL_zero_of {x : invariants k H} (hx : constantCoeff x.val = 0) : hcL 0 x = 0 := by
  apply Subtype.ext
  rw [hcL_val, homogeneousComponent_zero]
  have h := hx
  rw [constantCoeff_eq] at h
  simp [h]

lemma graded (s : Set (invariants k H)) (hhom : ∀ x ∈ s, ∃ e, x.val.IsHomogeneous e)
    (hspan : Submodule.span k (Submodule.mkQ (relations k H) '' s) = ⊤) :
    Algebra.adjoin k (symmetricElements k H ∪ s) = ⊤ := by
  set B := Algebra.adjoin k (symmetricElements k H ∪ s)
  have key : ∀ d, ∀ x : invariants k H, hcL d x ∈ B := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d IH =>
    let T : Submodule k (invariants k H) := (Subalgebra.toSubmodule B).comap (hcL d)
    have hrel : relations k H ≤ T := by
      rw [relations, Submodule.span_le]
      rintro x (hx | ⟨a, b, ha, hb, rfl⟩)
      · apply Algebra.subset_adjoin; left
        show (hcL d x).val.IsSymmetric
        intro e; rw [hcL_val, rename_homogeneousComponent, hx e]
      · show hcL d (a * b) ∈ B
        rw [← sum_hcL a, ← sum_hcL b, Finset.sum_mul_sum, map_sum]
        refine Subalgebra.sum_mem _ (fun i _ => ?_)
        rw [map_sum]
        refine Subalgebra.sum_mem _ (fun j _ => ?_)
        have hh : (hcL i a * hcL j b).val.IsHomogeneous (i + j) :=
          (homogeneousComponent_isHomogeneous i _).mul (homogeneousComponent_isHomogeneous j _)
        rw [hcL_of_hom hh]
        split_ifs with hij
        · rcases Nat.eq_zero_or_pos i with hi | hi
          · subst hi; rw [hcL_zero_of ha, zero_mul]; exact B.zero_mem
          rcases Nat.eq_zero_or_pos j with hj | hj
          · subst hj; rw [hcL_zero_of hb, mul_zero]; exact B.zero_mem
          exact B.mul_mem (IH i (by omega) a) (IH j (by omega) b)
        · exact B.zero_mem
    have hs : Submodule.span k s ≤ T := by
      rw [Submodule.span_le]
      intro x hx
      obtain ⟨e, he⟩ := hhom x hx
      show hcL d x ∈ B
      rw [hcL_of_hom he]
      split_ifs
      · exact Algebra.subset_adjoin (Or.inr hx)
      · exact B.zero_mem
    intro x
    have hx : Submodule.mkQ (relations k H) x ∈
        Submodule.span k (Submodule.mkQ (relations k H) '' s) := hspan ▸ Submodule.mem_top
    rw [Submodule.span_image] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have hxy' : x - y ∈ relations k H := by
      rw [← Submodule.Quotient.eq]
      exact hxy.symm
    have := T.add_mem (hrel hxy') (hs hy)
    rw [sub_add_cancel] at this
    exact this
  rw [eq_top_iff]
  intro x _
  rw [← sum_hcL x]
  exact Subalgebra.sum_mem _ (fun i _ => key i x)

lemma X_integral (i : Fin n) :
    IsIntegral (symmetricSubalgebra (Fin n) k) (X i : MvPolynomial (Fin n) k) := by
  classical
  let P : Polynomial (MvPolynomial (Fin n) k) := ∏ j, (Polynomial.X - Polynomial.C (X j))
  have hmon : P.Monic := Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)
  have hlift : P ∈ Polynomial.lifts
      (algebraMap (symmetricSubalgebra (Fin n) k) (MvPolynomial (Fin n) k)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro m
    have hsym : (P.coeff m).IsSymmetric := by
      intro e
      have hP : Polynomial.map (rename (e : Fin n → Fin n)).toRingHom P = P := by
        simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C]
        exact Fintype.prod_equiv e _ _ (fun j => by simp)
      have := congrArg (fun Q => Polynomial.coeff Q m) hP
      simp only [Polynomial.coeff_map] at this
      exact this
    exact ⟨⟨_, (mem_symmetricSubalgebra _).mpr hsym⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hmon
  refine ⟨q, hqm, ?_⟩
  rw [← Polynomial.eval_map, hq]
  simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

instance symInt : Algebra.IsIntegral (symmetricSubalgebra (Fin n) k) (MvPolynomial (Fin n) k) :=
  ⟨fun p => by
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact isIntegral_algebraMap (R := symmetricSubalgebra (Fin n) k)
        (x := ⟨C a, (mem_symmetricSubalgebra _).mpr (IsSymmetric.C a)⟩)
    | add p q hp hq => exact hp.add hq
    | mul_X p i hp => exact hp.mul (X_integral i)⟩

instance symNoeth : IsNoetherianRing (symmetricSubalgebra (Fin n) k) :=
  isNoetherianRing_of_ringEquiv (MvPolynomial (Fin n) k)
    (esymmAlgEquiv (Fin n) k (Fintype.card_fin n)).toRingEquiv

instance symFT : Algebra.FiniteType (symmetricSubalgebra (Fin n) k) (MvPolynomial (Fin n) k) :=
  Algebra.FiniteType.of_restrictScalars_finiteType k _ _

instance symFin : Module.Finite (symmetricSubalgebra (Fin n) k) (MvPolynomial (Fin n) k) :=
  Algebra.IsIntegral.finite

lemma findim : FiniteDimensional k (invariants k H ⧸ relations k H) := by
  classical
  let Sy := symmetricSubalgebra (Fin n) k
  have hSy : ∀ c : Sy, c.val ∈ invariants k H :=
    fun c g => (mem_symmetricSubalgebra _).mp c.2 g.val
  let N : Submodule Sy (MvPolynomial (Fin n) k) :=
    { carrier := invariants k H
      add_mem' := fun ha hb => (invariants k H).add_mem ha hb
      zero_mem' := (invariants k H).zero_mem
      smul_mem' := fun c x hx => by
        rw [Subalgebra.smul_def]
        exact (invariants k H).mul_mem (hSy c) hx }
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian N
  let T' : Set (invariants k H) := {y | y.val ∈ t}
  have hT' : T'.Finite := t.finite_toSet.preimage Subtype.val_injective.injOn
  let W := Submodule.span k (Submodule.mkQ (relations k H) '' T')
  let N' : Submodule Sy (MvPolynomial (Fin n) k) :=
    { carrier := {p | ∃ hp : p ∈ invariants k H, Submodule.mkQ (relations k H) ⟨p, hp⟩ ∈ W}
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨(invariants k H).add_mem ha hb, ?_⟩
        have := W.add_mem ha' hb'
        rw [← map_add] at this
        exact this
      zero_mem' := ⟨(invariants k H).zero_mem, by
        have : (⟨0, (invariants k H).zero_mem⟩ : invariants k H) = 0 := rfl
        rw [this, map_zero]; exact W.zero_mem⟩
      smul_mem' := by
        rintro c x ⟨hx, hx'⟩
        have hcx : c • x ∈ invariants k H := by
          rw [Subalgebra.smul_def]; exact (invariants k H).mul_mem (hSy c) hx
        refine ⟨hcx, ?_⟩
        have e : (⟨c • x, hcx⟩ : invariants k H) = ⟨c.val, hSy c⟩ * ⟨x, hx⟩ := by
          apply Subtype.ext; simp [Subalgebra.smul_def]
        rw [e, mk_mul, Submodule.mkQ_apply (p := relations k H) ⟨c.val, hSy c⟩,
          (Submodule.Quotient.mk_eq_zero _).mpr
            (sym_mem_rel _ ((mem_symmetricSubalgebra _).mp c.2)), smul_zero, add_zero]
        exact W.smul_mem _ hx' }
  have hNN : N ≤ N' := by
    rw [← ht, Submodule.span_le]
    intro x hx
    have hxN : x ∈ invariants k H := by
      have : x ∈ N := ht ▸ Submodule.subset_span hx
      exact this
    exact ⟨hxN, Submodule.subset_span ⟨⟨x, hxN⟩, hx, rfl⟩⟩
  have hW : W = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨_, h⟩ := hNN (show x.val ∈ N from x.2)
    exact h
  refine ⟨?_⟩
  rw [← hW]
  exact Submodule.fg_span (hT'.image _)

end OMA.S_mo_80072.Sol

open OMA.S_mo_80072 OMA.S_mo_80072.Sol MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_80072.main := by
  intro k _ n _ H m
  constructor
  · rintro ⟨s, hs, hadj⟩
    exact (forward s hadj).trans hs
  · intro hm
    classical
    haveI := findim (k := k) (H := H)
    let G : Set (invariants k H) := {x | ∃ e, x.val.IsHomogeneous e}
    let t := Submodule.mkQ (relations k H) '' G
    have htop : Submodule.span k t = ⊤ := by
      rw [eq_top_iff]
      rintro q -
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      rw [← sum_hcL x, map_sum]
      exact Submodule.sum_mem _ (fun i _ => Submodule.subset_span
        ⟨hcL i x, ⟨i, homogeneousComponent_isHomogeneous _ _⟩, rfl⟩)
    obtain ⟨b, hbt, hbspan, hli⟩ := exists_linearIndependent k t
    have hbfin : b.Finite := LinearIndependent.set_finite_of_isNoetherian hli
    haveI := hbfin.fintype
    have hcard : b.toFinset.card = Module.finrank k (invariants k H ⧸ relations k H) := by
      rw [← finrank_span_set_eq_card hli, hbspan, htop, finrank_top]
    have hlift : ∀ q ∈ b, ∃ x ∈ G, Submodule.mkQ (relations k H) x = q := fun q hq => hbt hq
    choose! f hfG hf using hlift
    refine ⟨b.toFinset.image f, (Finset.card_image_le).trans (hcard ▸ hm), ?_⟩
    apply graded
    · intro x hx
      simp only [Finset.coe_image, Set.coe_toFinset, Set.mem_image] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      exact hfG q hq
    · rw [eq_top_iff, ← htop, ← hbspan]
      apply Submodule.span_mono
      intro q hq
      refine ⟨f q, ?_, hf q hq⟩
      simp only [Finset.coe_image, Set.coe_toFinset, Set.mem_image]
      exact ⟨q, hq, rfl⟩
