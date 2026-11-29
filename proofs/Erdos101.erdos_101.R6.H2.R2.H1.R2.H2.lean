import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R2

-- Step Erdos101.erdos_101.R6.H2.R2.H1.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R6.H2.R2.H1.R2
-- Credit: @tarnhold

private lemma exists_nonzero_annihilator_fin {ι : Type} [DecidableEq ι] [Fintype ι]
    (U : Submodule ℝ (ι → ℝ)) (hU : Module.finrank ℝ U < Fintype.card ι) :
    ∃ w : ι → ℝ, w ≠ 0 ∧ ∀ x ∈ U, ∑ j : ι, w j * x j = 0 := by
  have htop : U ≠ ⊤ := by
    intro h
    rw [h, finrank_top, Module.finrank_pi] at hU
    exact lt_irrefl _ hU
  have : Nontrivial ((ι → ℝ) ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr htop
  let b := Module.Basis.ofVectorSpace ℝ ((ι → ℝ) ⧸ U)
  have hne : Nonempty (Module.Basis.ofVectorSpaceIndex ℝ ((ι → ℝ) ⧸ U)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hsub : Subsingleton ((ι → ℝ) ⧸ U) := b.repr.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton ((ι → ℝ) ⧸ U)
  let i0 := Classical.arbitrary (Module.Basis.ofVectorSpaceIndex ℝ ((ι → ℝ) ⧸ U))
  let φ : (ι → ℝ) →ₗ[ℝ] ℝ := (b.coord i0).comp U.mkQ
  let w : ι → ℝ := fun j => φ (Pi.single j 1)
  have hφ_eq : ∀ x : ι → ℝ, φ x = ∑ j : ι, w j * x j := by
    intro x
    have hx : x = ∑ j : ι, x j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hw_ne : w ≠ 0 := by
    intro hw0
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective U (b i0)
    have h1 : φ y = 1 := by
      change b.coord i0 (Submodule.Quotient.mk y) = 1
      rw [hy, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    have h0 : φ y = 0 := by
      rw [hφ_eq, hw0]
      simp
    linarith
  refine ⟨w, hw_ne, ?_⟩
  intro x hxU
  rw [← hφ_eq]
  change b.coord i0 (U.mkQ x) = 0
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hxU, map_zero]

private lemma linearIndependent_of_prefix_not_mem {ι : Type} {m : ℕ}
    (v : Fin m → (ι → ℝ))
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

private lemma realize_bideg_poly {s : ℕ} (w : Fin s × Fin s → ℝ) (hw : w ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 2 * s ∧
      ∀ p : EuclideanSpace ℝ (Fin 2),
        MvPolynomial.eval (fun i => p i) F =
          ∑ j : Fin s × Fin s, w j * (p 0 ^ j.1.val * p 1 ^ j.2.val) := by
  classical
  let e : Fin s × Fin s → (Fin 2 →₀ ℕ) := fun j =>
    Finsupp.equivFunOnFinite.symm ![j.1.val, j.2.val]
  have he (j : Fin s × Fin s) : e j 0 = j.1.val ∧ e j 1 = j.2.val := by
    simp [e]
  have hinj : Function.Injective e := by
    intro j l h
    apply Prod.ext <;> apply Fin.ext
    · simp only [← (he j).1, ← (he l).1, h]
    · simp only [← (he j).2, ← (he l).2, h]
  let F : MvPolynomial (Fin 2) ℝ := ∑ j : Fin s × Fin s, MvPolynomial.monomial (e j) (w j)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro hz
    apply hw
    funext j
    have h := congrArg (MvPolynomial.coeff (e j)) hz
    simpa [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hinj.eq_iff] using h
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    apply (MvPolynomial.totalDegree_monomial_le _ _).trans
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Fin.sum_univ_two, id_eq, (he j).1, (he j).2]
    have h0 := j.1.isLt
    have h1 := j.2.isLt
    omega
  · intro p
    simp only [F, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp only [Fin.prod_univ_two, (he j).1, (he j).2]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2.H2 := by
  classical
  dsimp only [OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2.H2]
  intro s hs δ hδ Q f hbad
  let I := Fin s × Fin s
  let m : ℕ := s * s
  have hm_pos : 0 < m := Nat.mul_pos hs hs
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hIcard : Fintype.card I = m := by simp [I, m]
  by_cases hQ0 : Q.card = 0
  · refine ⟨1, one_ne_zero, by simp, ?_⟩
    simp [hQ0]
  have hQpos : 0 < Q.card := Nat.pos_of_ne_zero hQ0
  let v : EuclideanSpace ℝ (Fin 2) → (I → ℝ) := fun q j =>
    (f q 0) ^ j.1.val * (f q 1) ^ j.2.val
  let e : Fin m ≃ I := (Fintype.equivFinOfCardEq hIcard).symm
  let BadI : Finset (I → {q // q ∈ Q}) :=
    Finset.univ.filter (fun t : I → {q // q ∈ Q} =>
      (Matrix.of (fun i j : I => v (t i).val j)).det = 0)
  let BadF : Finset (Fin m → {q // q ∈ Q}) :=
    Finset.univ.filter (fun t : Fin m → {q // q ∈ Q} =>
      ¬ LinearIndependent ℝ (fun k : Fin m => v (t k).val))
  have hBad_le : BadI.card ≤ BadF.card := by
    let g : (I → {q // q ∈ Q}) → (Fin m → {q // q ∈ Q}) := fun t k => t (e k)
    have hginj : Set.InjOn g (BadI : Set (I → {q // q ∈ Q})) := by
      intro t1 _ t2 _ h12
      funext i
      have := congrFun h12 (e.symm i)
      simpa [g] using this
    have hgsub : BadI.image g ⊆ BadF := by
      intro t' ht'
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hind
      have hdet0 : (Matrix.of (fun i j : I => v (t i).val j)).det = 0 :=
        (Finset.mem_filter.mp ht).2
      obtain ⟨u, hu0, hMu⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
      have hindI : LinearIndependent ℝ (fun i : I => v (t i).val) := by
        simpa [g, Function.comp_def] using hind.comp e.symm e.symm.injective
      have hlin : ∑ i : I, u i • v (t i).val = 0 := by
        ext j
        have hj := congrFun hMu j
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
      have hu_all0 := Fintype.linearIndependent_iff.mp hindI u hlin
      exact hu0 (funext hu_all0)
    calc
      BadI.card = (BadI.image g).card := (Finset.card_image_of_injOn hginj).symm
      _ ≤ BadF.card := Finset.card_le_card hgsub
  let BadAt : Fin m → Finset (Fin m → {q // q ∈ Q}) := fun r =>
    Finset.univ.filter (fun t : Fin m → {q // q ∈ Q} =>
      v (t r).val ∈ Submodule.span ℝ (Set.range (fun j : Fin r.val =>
        v (t ⟨j.val, lt_trans j.isLt r.isLt⟩).val)))
  have hcover : BadF ⊆ Finset.univ.biUnion BadAt := by
    intro t ht
    by_contra hnot
    simp only [BadAt, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, not_exists] at hnot
    have hind := linearIndependent_of_prefix_not_mem (fun k : Fin m => v (t k).val) hnot
    exact (Finset.mem_filter.mp ht).2 hind
  have hsum_r : δ * (Q.card : ℝ) ^ m ≤ ∑ r : Fin m, ((BadAt r).card : ℝ) := by
    have hleN : BadI.card ≤ ∑ r : Fin m, (BadAt r).card :=
      hBad_le.trans ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    have hleR : (BadI.card : ℝ) ≤ ∑ r : Fin m, ((BadAt r).card : ℝ) := by exact_mod_cast hleN
    exact hbad.trans hleR
  obtain ⟨r, _, hr_bd⟩ : ∃ r ∈ (Finset.univ : Finset (Fin m)),
      (δ / (m : ℝ)) * (Q.card : ℝ) ^ m ≤ ((BadAt r).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : (∑ r : Fin m, ((BadAt r).card : ℝ)) <
        ∑ _r : Fin m, (δ / (m : ℝ)) * (Q.card : ℝ) ^ m :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun r hr => hno r hr)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hring : (m : ℝ) * ((δ / (m : ℝ)) * (Q.card : ℝ) ^ m) = δ * (Q.card : ℝ) ^ m := by
      field_simp
    linarith
  let Other := {k : Fin m // k ≠ r} → {q // q ∈ Q}
  let combine : Other × {q // q ∈ Q} → (Fin m → {q // q ∈ Q}) := fun ⟨o, b⟩ k =>
    if h : k = r then b else o ⟨k, h⟩
  let split : (Fin m → {q // q ∈ Q}) → Other × {q // q ∈ Q} := fun t =>
    (fun k => t k.val, t r)
  have hcombine_split : ∀ t, combine (split t) = t := by
    intro t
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
  let goodQ : Other → Finset (EuclideanSpace ℝ (Fin 2)) := fun o =>
    Q.filter (fun q => v q ∈ subOf o)
  have hBadAt_sum : (BadAt r).card = ∑ o : Other, (goodQ o).card := by
    have h1 : (BadAt r).card =
        ((Finset.univ : Finset (Other × {q // q ∈ Q})).filter (fun x =>
          v x.2.val ∈ subOf x.1)).card := by
      refine Finset.card_bij (fun t _ => split t) ?_ ?_ ?_
      · intro t ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (Finset.mem_filter.mp ht).2
      · intro t1 _ t2 _ h12
        rw [← hcombine_split t1, ← hcombine_split t2, h12]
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
    have h2 : ((Finset.univ : Finset (Other × {q // q ∈ Q})).filter (fun x =>
        v x.2.val ∈ subOf x.1)).card =
        ∑ o : Other, ((Finset.univ : Finset {q // q ∈ Q}).filter (fun b =>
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
    · intro q hq
      obtain ⟨hqQ, hqv⟩ := Finset.mem_filter.mp hq
      exact ⟨⟨q, hqQ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqv⟩, rfl⟩
  have hOther_card : Fintype.card Other = Q.card ^ (m - 1) := by
    have hc : Fintype.card {k : Fin m // k ≠ r} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [Fintype.card_fun, hc, Fintype.card_coe]
  have hOther_ne : (Finset.univ : Finset Other).Nonempty := by
    have : Nonempty {q // q ∈ Q} := ⟨⟨Classical.choose (Finset.card_pos.mp hQpos),
      Classical.choose_spec (Finset.card_pos.mp hQpos)⟩⟩
    exact Finset.univ_nonempty
  obtain ⟨o, _, ho_bd⟩ : ∃ o ∈ (Finset.univ : Finset Other),
      (δ / (m : ℝ)) * (Q.card : ℝ) ≤ ((goodQ o).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : (∑ o : Other, ((goodQ o).card : ℝ)) <
        ∑ _o : Other, (δ / (m : ℝ)) * (Q.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hOther_ne (fun o ho => hno o ho)
    rw [Finset.sum_const, Finset.card_univ, hOther_card, nsmul_eq_mul] at hlt
    have hpow : ((Q.card ^ (m - 1) : ℕ) : ℝ) * ((δ / (m : ℝ)) * (Q.card : ℝ)) =
        (δ / (m : ℝ)) * (Q.card : ℝ) ^ m := by
      push_cast
      have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
      calc
        (Q.card : ℝ) ^ (m - 1) * ((δ / (m : ℝ)) * (Q.card : ℝ))
            = (δ / (m : ℝ)) * ((Q.card : ℝ) ^ (m - 1) * (Q.card : ℝ)) := by ring
        _ = (δ / (m : ℝ)) * (Q.card : ℝ) ^ (m - 1 + 1) := by rw [pow_succ]
        _ = (δ / (m : ℝ)) * (Q.card : ℝ) ^ m := by rw [hm1]
    have hBadAtR : ((BadAt r).card : ℝ) = ∑ o : Other, ((goodQ o).card : ℝ) := by
      exact_mod_cast hBadAt_sum
    linarith
  have hfinrank : Module.finrank ℝ (subOf o) < Fintype.card I := by
    have hle : Module.finrank ℝ (subOf o) ≤ r.val := by
      calc
        Module.finrank ℝ (subOf o) ≤ (Set.range _).toFinset.card := finrank_span_le_card _
        _ = (Finset.univ.image _).card := by rw [Set.toFinset_range]
        _ ≤ (Finset.univ : Finset (Fin r.val)).card := Finset.card_image_le
        _ = r.val := by simp
    rw [hIcard]
    exact lt_of_le_of_lt hle r.isLt
  obtain ⟨w, hw_ne, hw_ann⟩ := exists_nonzero_annihilator_fin (subOf o) hfinrank
  obtain ⟨F, hF_ne, hF_deg, hF_eval⟩ := realize_bideg_poly w hw_ne
  refine ⟨F, hF_ne, hF_deg, ?_⟩
  have hsub : goodQ o ⊆ Q.filter (fun q => MvPolynomial.eval (fun i => f q i) F = 0) := by
    intro q hq
    obtain ⟨hqQ, hqv⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨hqQ, ?_⟩
    rw [hF_eval (f q)]
    exact hw_ann (v q) hqv
  have hcard_le : ((goodQ o).card : ℝ) ≤
      ((Q.filter (fun q => MvPolynomial.eval (fun i => f q i) F = 0)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact ho_bd.trans hcard_le
