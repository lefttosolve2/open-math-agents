import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R2

-- Step Erdos101.erdos_101.R1.H1.R8.H2.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R8.H2.R2
-- Credit: @tarnhold

private lemma exists_nonzero_annihilator_r8 {I : Type} [DecidableEq I] [Fintype I]
    (U : Submodule ℝ (I → ℝ)) (hU : Module.finrank ℝ U < Fintype.card I) :
    ∃ a : I → ℝ, a ≠ 0 ∧ ∀ x ∈ U, ∑ k : I, a k * x k = 0 := by
  have htop : U ≠ ⊤ := by
    intro h
    rw [h, finrank_top, Module.finrank_pi] at hU
    exact lt_irrefl _ hU
  have : Nontrivial ((I → ℝ) ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr htop
  let b := Module.Basis.ofVectorSpace ℝ ((I → ℝ) ⧸ U)
  have hne : Nonempty (Module.Basis.ofVectorSpaceIndex ℝ ((I → ℝ) ⧸ U)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hsub : Subsingleton ((I → ℝ) ⧸ U) := b.repr.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton ((I → ℝ) ⧸ U)
  let i0 := Classical.arbitrary (Module.Basis.ofVectorSpaceIndex ℝ ((I → ℝ) ⧸ U))
  let φ : (I → ℝ) →ₗ[ℝ] ℝ := (b.coord i0).comp U.mkQ
  let a : I → ℝ := fun k => φ (Pi.single k 1)
  have hφ_eq : ∀ x : I → ℝ, φ x = ∑ k : I, a k * x k := by
    intro x
    have hx : x = ∑ k : I, x k • Pi.single k (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have ha_ne : a ≠ 0 := by
    intro ha0
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective U (b i0)
    have h1 : φ y = 1 := by
      change b.coord i0 (Submodule.Quotient.mk y) = 1
      rw [hy, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    have h0 : φ y = 0 := by
      rw [hφ_eq, ha0]
      simp
    linarith
  refine ⟨a, ha_ne, ?_⟩
  intro x hxU
  rw [← hφ_eq]
  change b.coord i0 (U.mkQ x) = 0
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hxU, map_zero]

private lemma linearIndependent_of_prefix_not_mem_r8 {I : Type} {m : ℕ}
    (v : Fin m → (I → ℝ))
    (hstep : ∀ r : Fin m,
      v r ∉ Submodule.span ℝ (Set.range (fun j : Fin r.val => v ⟨j.val, lt_trans j.isLt r.isLt⟩))) :
    LinearIndependent ℝ v := by
  have haux : ∀ (k : ℕ) (hk : k ≤ m),
      LinearIndependent ℝ (fun j : Fin k => v ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact linearIndependent_empty_type
    | succ k ih =>
      intro hk
      have hk' : k ≤ m := Nat.le_of_succ_le hk
      have hprev := ih hk'
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum :
          (∑ j : Fin k, g j.castSucc • v ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩) +
            g (Fin.last k) • v ⟨k, hk⟩ = 0 := by
        simpa [Fin.sum_univ_castSucc] using hg
      have hlast0 : g (Fin.last k) = 0 := by
        by_contra hne
        have hmem : v ⟨k, hk⟩ ∈
            Submodule.span ℝ (Set.range (fun j : Fin k => v ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩)) := by
          have h1 : g (Fin.last k) • v ⟨k, hk⟩ =
              -(∑ j : Fin k, g j.castSucc • v ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩) :=
            eq_neg_of_add_eq_zero_right hsum
          have heq : v ⟨k, hk⟩ =
              -(g (Fin.last k))⁻¹ • (∑ j : Fin k, g j.castSucc • v ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩) := by
            calc
              v ⟨k, hk⟩ = (g (Fin.last k))⁻¹ • (g (Fin.last k) • v ⟨k, hk⟩) := by
                rw [inv_smul_smul₀ hne]
              _ = (g (Fin.last k))⁻¹ • (-(∑ j : Fin k, g j.castSucc • v ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩)) := by
                rw [h1]
              _ = -(g (Fin.last k))⁻¹ • (∑ j : Fin k, g j.castSucc • v ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩) := by
                rw [smul_neg, neg_smul]
          rw [heq]
          apply Submodule.smul_mem
          apply Submodule.sum_mem
          intro j _
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        exact hstep ⟨k, hk⟩ hmem
      have hsum0 : ∑ j : Fin k, g j.castSucc • v ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩ = 0 := by
        simpa [hlast0] using hsum
      have hinit0 := Fintype.linearIndependent_iff.mp hprev (fun j => g j.castSucc) hsum0
      intro i
      refine Fin.lastCases hlast0 hinit0 i
  exact haux m le_rfl

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2.H3 := by
  classical
  intro I _ _ _ U v n β hUn hβ hbad
  let m : ℕ := Fintype.card I
  have hm_pos : 0 < m := Fintype.card_pos
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  by_cases hU0 : U.card = 0
  · have hUempty : U = ∅ := Finset.card_eq_zero.mp hU0
    have hn0 : n = 0 := by
      by_contra hne
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
      have hlhs : 0 < β * (n : ℝ) ^ m := mul_pos hβ (pow_pos hnpos m)
      have hcard0 : (Finset.univ.filter fun q : I → ↥U => Matrix.det (fun i => v (q i).val) = 0).card = 0 := by
        have : IsEmpty ↥U := by
          rw [isEmpty_iff]
          intro x
          have hx : x.val ∈ (∅ : Finset _) := by simpa [hUempty] using x.property
          exact Finset.notMem_empty _ hx
        have : IsEmpty (I → ↥U) := by
          rw [isEmpty_iff]
          intro f
          exact IsEmpty.false (f (Classical.arbitrary I))
        simp
      rw [hcard0] at hbad
      norm_num at hbad
      linarith
    let i0 : I := Classical.arbitrary I
    refine ⟨Pi.single i0 (1 : ℝ), ?_, ?_⟩
    · intro h0
      have := congrFun h0 i0
      simp at this
    · rw [hn0]
      simp only [Nat.cast_zero, mul_zero]
      positivity
  have hUpos : 0 < U.card := Nat.pos_of_ne_zero hU0
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let BadI : Finset (I → ↥U) :=
    Finset.univ.filter (fun q : I → ↥U => Matrix.det (fun i => v (q i).val) = 0)
  let BadF : Finset (Fin m → ↥U) :=
    Finset.univ.filter (fun q : Fin m → ↥U =>
      ¬ LinearIndependent ℝ (fun k : Fin m => v (q k).val))
  have hBad_le : BadI.card ≤ BadF.card := by
    let g : (I → ↥U) → (Fin m → ↥U) := fun q k => q (e k)
    have hginj : Set.InjOn g (BadI : Set (I → ↥U)) := by
      intro q1 _ q2 _ h12
      funext i
      have := congrFun h12 (e.symm i)
      simpa [g] using this
    have hgsub : BadI.image g ⊆ BadF := by
      intro q' hq'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hind
      have hdet0 : Matrix.det (fun i : I => v (q i).val) = 0 :=
        (Finset.mem_filter.mp hq).2
      obtain ⟨u, hu0, hMu⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
      have hindI : LinearIndependent ℝ (fun i : I => v (q i).val) := by
        simpa [g, Function.comp_def] using hind.comp e.symm e.symm.injective
      have hlin : ∑ i : I, u i • v (q i).val = 0 := by
        ext j
        have hj := congrFun hMu j
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
      have hu_all0 := Fintype.linearIndependent_iff.mp hindI u hlin
      exact hu0 (funext hu_all0)
    calc
      BadI.card = (BadI.image g).card := (Finset.card_image_of_injOn hginj).symm
      _ ≤ BadF.card := Finset.card_le_card hgsub
  let BadAt : Fin m → Finset (Fin m → ↥U) := fun r =>
    Finset.univ.filter (fun q : Fin m → ↥U =>
      v (q r).val ∈ Submodule.span ℝ (Set.range (fun j : Fin r.val =>
        v (q ⟨j.val, lt_trans j.isLt r.isLt⟩).val)))
  have hcover : BadF ⊆ Finset.univ.biUnion BadAt := by
    intro q hq
    by_contra hnot
    simp only [BadAt, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, not_exists] at hnot
    have hind := linearIndependent_of_prefix_not_mem_r8 (fun k : Fin m => v (q k).val) hnot
    exact (Finset.mem_filter.mp hq).2 hind
  have hsum_r : β * (n : ℝ) ^ m ≤ ∑ r : Fin m, ((BadAt r).card : ℝ) := by
    have hleN : BadI.card ≤ ∑ r : Fin m, (BadAt r).card :=
      hBad_le.trans ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    have hleR : (BadI.card : ℝ) ≤ ∑ r : Fin m, ((BadAt r).card : ℝ) := by exact_mod_cast hleN
    exact hbad.trans hleR
  obtain ⟨r, _, hr_bd⟩ : ∃ r ∈ (Finset.univ : Finset (Fin m)),
      (β / (m : ℝ)) * (n : ℝ) ^ m ≤ ((BadAt r).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : (∑ r : Fin m, ((BadAt r).card : ℝ)) <
        ∑ _r : Fin m, (β / (m : ℝ)) * (n : ℝ) ^ m :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun r hr => hno r hr)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hring : (m : ℝ) * ((β / (m : ℝ)) * (n : ℝ) ^ m) = β * (n : ℝ) ^ m := by
      field_simp
    linarith
  let Other := {k : Fin m // k ≠ r} → ↥U
  let combine : Other × ↥U → (Fin m → ↥U) := fun ⟨o, b⟩ k =>
    if h : k = r then b else o ⟨k, h⟩
  let split : (Fin m → ↥U) → Other × ↥U := fun q =>
    (fun k => q k.val, q r)
  have hcombine_split : ∀ q, combine (split q) = q := by
    intro q
    funext k
    dsimp [combine, split]
    split_ifs with h
    · subst h; rfl
    · rfl
  have hsplit_combine : ∀ x, split (combine x) = x := by
    rintro ⟨o, b⟩
    apply Prod.ext
    · funext k
      dsimp [combine, split]
      rw [dif_neg k.property]
    · dsimp [combine, split]
      rw [dif_pos rfl]
  let subOf : Other → Submodule ℝ (I → ℝ) := fun o =>
    Submodule.span ℝ (Set.range (fun j : Fin r.val =>
      v (o ⟨⟨j.val, lt_trans j.isLt r.isLt⟩, fun h =>
        (ne_of_lt j.isLt) (congrArg Fin.val h)⟩).val))
  let goodU : Other → Finset (EuclideanSpace ℝ (Fin 2)) := fun o =>
    U.filter (fun p => v p ∈ subOf o)
  have hBadAt_sum : (BadAt r).card = ∑ o : Other, (goodU o).card := by
    have h1 : (BadAt r).card =
        ((Finset.univ : Finset (Other × ↥U)).filter (fun x =>
          v x.2.val ∈ subOf x.1)).card := by
      refine Finset.card_bij (fun q _ => split q) ?_ ?_ ?_
      · intro q hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (Finset.mem_filter.mp hq).2
      · intro q1 _ q2 _ h12
        rw [← hcombine_split q1, ← hcombine_split q2, h12]
      · intro x hx
        refine ⟨combine x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hsplit_combine x⟩
        have hx' := (Finset.mem_filter.mp hx).2
        have hpref : (fun j : Fin r.val => v (combine x ⟨j.val, lt_trans j.isLt r.isLt⟩).val) =
            (fun j : Fin r.val => v (x.1 ⟨⟨j.val, lt_trans j.isLt r.isLt⟩, fun h =>
              (ne_of_lt j.isLt) (congrArg Fin.val h)⟩).val) := by
          funext j
          dsimp [combine]
          have hne : (⟨j.val, lt_trans j.isLt r.isLt⟩ : Fin m) ≠ r := fun h =>
            (ne_of_lt j.isLt) (congrArg Fin.val h)
          rw [dif_neg hne]
        have htr : combine x r = x.2 := by simp [combine]
        simpa [subOf, hpref, htr] using hx'
    rw [h1]
    have h2 : ((Finset.univ : Finset (Other × ↥U)).filter (fun x =>
        v x.2.val ∈ subOf x.1)).card =
        ∑ o : Other, ((Finset.univ : Finset ↥U).filter (fun b =>
          v b.val ∈ subOf o)).card := by
      rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Finset.card_filter]
    rw [h2]
    refine Finset.sum_congr rfl fun o _ => ?_
    refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_filter.mpr ⟨b.property, (Finset.mem_filter.mp hb).2⟩
    · intro b1 _ b2 _ h12
      exact Subtype.ext h12
    · intro p hp
      obtain ⟨hpU, hpv⟩ := Finset.mem_filter.mp hp
      exact ⟨⟨p, hpU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv⟩, rfl⟩
  have hOther_card : Fintype.card Other = U.card ^ (m - 1) := by
    have hc : Fintype.card {k : Fin m // k ≠ r} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [Fintype.card_fun, hc, Fintype.card_coe]
  have hOther_ne : (Finset.univ : Finset Other).Nonempty := by
    have : Nonempty ↥U := ⟨⟨Classical.choose (Finset.card_pos.mp hUpos),
      Classical.choose_spec (Finset.card_pos.mp hUpos)⟩⟩
    exact Finset.univ_nonempty
  obtain ⟨o, _, ho_bd⟩ : ∃ o ∈ (Finset.univ : Finset Other),
      (β / (m : ℝ)) * (n : ℝ) ≤ ((goodU o).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : (∑ o : Other, ((goodU o).card : ℝ)) <
        ∑ _o : Other, (β / (m : ℝ)) * (n : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hOther_ne (fun o ho => hno o ho)
    rw [Finset.sum_const, Finset.card_univ, hOther_card, nsmul_eq_mul] at hlt
    have hUnR : (U.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hUn
    have hpow_le : (U.card : ℝ) ^ (m - 1) ≤ (n : ℝ) ^ (m - 1) :=
      pow_le_pow_left₀ (by positivity) hUnR (m - 1)
    have hpow : ((U.card ^ (m - 1) : ℕ) : ℝ) * ((β / (m : ℝ)) * (n : ℝ)) ≤
        (β / (m : ℝ)) * (n : ℝ) ^ m := by
      push_cast
      have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
      calc
        (U.card : ℝ) ^ (m - 1) * ((β / (m : ℝ)) * (n : ℝ))
            ≤ (n : ℝ) ^ (m - 1) * ((β / (m : ℝ)) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = (β / (m : ℝ)) * ((n : ℝ) ^ (m - 1) * (n : ℝ)) := by ring
        _ = (β / (m : ℝ)) * (n : ℝ) ^ (m - 1 + 1) := by rw [pow_succ]
        _ = (β / (m : ℝ)) * (n : ℝ) ^ m := by rw [hm1]
    have hBadAtR : ((BadAt r).card : ℝ) = ∑ o : Other, ((goodU o).card : ℝ) := by
      exact_mod_cast hBadAt_sum
    linarith
  have hfinrank : Module.finrank ℝ (subOf o) < Fintype.card I := by
    have hle : Module.finrank ℝ (subOf o) ≤ r.val := by
      calc
        Module.finrank ℝ (subOf o) ≤ (Set.range _).toFinset.card := finrank_span_le_card _
        _ = (Finset.univ.image _).card := by rw [Set.toFinset_range]
        _ ≤ (Finset.univ : Finset (Fin r.val)).card := Finset.card_image_le
        _ = r.val := by simp
    exact lt_of_le_of_lt hle r.isLt
  obtain ⟨a, ha_ne, ha_ann⟩ := exists_nonzero_annihilator_r8 (subOf o) hfinrank
  refine ⟨a, ha_ne, ?_⟩
  have hsub : goodU o ⊆ U.filter (fun p => (∑ k, a k * v p k) = 0) := by
    intro p hp
    obtain ⟨hpU, hpv⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpU, ha_ann (v p) hpv⟩
  have hcard_le : ((goodU o).card : ℝ) ≤
      ((U.filter (fun p => (∑ k, a k * v p k) = 0)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hbd2 : (β / (m : ℝ)) * (n : ℝ) ≤
      ((U.filter (fun p => (∑ k, a k * v p k) = 0)).card : ℝ) := ho_bd.trans hcard_le
  have hbd3 : β * (n : ℝ) / (m : ℝ) ≤
      ((U.filter (fun p => (∑ k, a k * v p k) = 0)).card : ℝ) := by
    rwa [div_mul_eq_mul_div] at hbd2
  have hbd4 := (div_le_iff₀' hm_posR).mp hbd3
  simpa [m] using hbd4
