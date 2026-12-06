import OMAStatements.S_mo_279790

theorem OMA.solution : type_of% @OMA.S_mo_279790.main := by
  intro k L _ _ _ _ K
  have halg_ind : ∀ t : K, Transcendental k t ↔ AlgebraicIndependent k (fun _ : Unit => t) := by
    intro t
    exact (algebraicIndependent_unique_type_iff (R := k) (x := fun _ : Unit => t)).symm
  have halg_iff : ∀ t : K,
      Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => t)) K ↔
      Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) K := by
    intro t
    set S := Algebra.adjoin k (Set.range fun _ : Unit => t)
    set F := IntermediateField.adjoin k (Set.range fun _ : Unit => t)
    have hSF : S ≤ F.toSubalgebra := Algebra.adjoin_le (IntermediateField.subset_adjoin k _)
    letI : Algebra S F := RingHom.toAlgebra (Subalgebra.inclusion hSF).toRingHom
    have : IsScalarTower S F K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    constructor
    · intro hSK
      refine ⟨fun x => ?_⟩
      obtain ⟨p, hp0, hpx⟩ := hSK.isAlgebraic x
      have hinc_inj : Function.Injective (algebraMap S F) := Subalgebra.inclusion_injective hSF
      refine ⟨p.map (algebraMap S F), ?_, ?_⟩
      · intro h
        exact hp0 (Polynomial.map_injective _ hinc_inj (by simpa using h))
      · rw [Polynomial.aeval_map_algebraMap]
        exact hpx
    · intro hFK
      have hSF_alg : Algebra.IsAlgebraic S F := by
        let E : IntermediateField k K := {
          carrier := {x : K | IsAlgebraic S x}
          add_mem' := fun hx hy => hx.add hy
          zero_mem' := isAlgebraic_zero
          mul_mem' := fun hx hy => hx.mul hy
          one_mem' := isAlgebraic_one
          algebraMap_mem' := fun a =>
            isAlgebraic_algebraMap (⟨algebraMap k K a, S.algebraMap_mem a⟩ : S)
          inv_mem' := fun x hx => by
            by_cases hx0 : x = 0
            · subst hx0; simpa using (isAlgebraic_zero (R := S) (A := K))
            · obtain ⟨p, hp0, hpx⟩ := hx
              let q : Polynomial S :=
                ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial (p.natDegree - i) (p.coeff i)
              have hq0 : q ≠ 0 := by
                intro hq
                have hc : q.coeff 0 = 0 := by rw [hq, Polynomial.coeff_zero]
                dsimp [q] at hc
                rw [Polynomial.finsetSum_coeff] at hc
                rw [Finset.sum_eq_single p.natDegree] at hc
                · simp only [Nat.sub_self, Polynomial.coeff_monomial, ite_true] at hc
                  exact hp0 (Polynomial.leadingCoeff_eq_zero.mp hc)
                · intro i hi hne
                  rw [Finset.mem_range] at hi
                  rw [Polynomial.coeff_monomial, if_neg (by omega)]
                · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
              refine ⟨q, hq0, ?_⟩
              rw [Polynomial.aeval_def] at hpx ⊢
              apply mul_left_cancel₀ (pow_ne_zero p.natDegree hx0)
              rw [mul_zero]
              dsimp [q]
              rw [Polynomial.eval₂_finset_sum, Finset.mul_sum]
              have hsum : (∑ i ∈ Finset.range (p.natDegree + 1),
                  x ^ p.natDegree * Polynomial.eval₂ (algebraMap S K) x⁻¹
                    (Polynomial.monomial (p.natDegree - i) (p.coeff i))) =
                  ∑ i ∈ Finset.range (p.natDegree + 1), algebraMap S K (p.coeff i) * x ^ i := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [Finset.mem_range] at hi
                rw [Polynomial.eval₂_monomial]
                have hpow : x ^ p.natDegree * (x⁻¹) ^ (p.natDegree - i) = x ^ i := by
                  have hsplit : p.natDegree = i + (p.natDegree - i) := by omega
                  conv_lhs => rw [hsplit, pow_add]
                  rw [add_tsub_cancel_left, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, mul_one]
                rw [← mul_assoc, mul_comm (x ^ p.natDegree), mul_assoc, hpow]
              rw [hsum, ← Polynomial.eval₂_eq_sum_range]
              exact hpx
        }
        have hFE : F ≤ E := by
          apply IntermediateField.adjoin_le_iff.mpr
          intro x hx
          exact isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin hx⟩ : S)
        refine ⟨fun x => ?_⟩
        obtain ⟨p, hp0, hpx⟩ := hFE x.prop
        refine ⟨p, hp0, ?_⟩
        apply Subtype.ext
        have hval : ((Polynomial.aeval x p : F) : K) = Polynomial.aeval (x : K) p :=
          (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom S F K) x p).symm
        rw [hval, hpx, ZeroMemClass.coe_zero]
      exact Algebra.IsAlgebraic.trans S F K
  have hbasis_iff : ∀ t : K,
      IsTranscendenceBasis k (fun _ : Unit => t) ↔
      Transcendental k t ∧
        Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) K := by
    intro t
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic, ← halg_ind t, halg_iff t]
  have hdir : Algebra.trdeg k K = 1 → ∀ t : K, Transcendental k t →
      Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) K := by
    intro htr t ht
    have hind : AlgebraicIndependent k ((↑) : ({t} : Set K) → K) := by
      have h1 := (halg_ind t).mp ht
      let e : ({t} : Set K) ≃ Unit :=
        ⟨fun _ => (), fun _ => ⟨t, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx.symm, fun _ => rfl⟩
      have hcomp := h1.comp e e.injective
      have heq : ((fun _ : Unit => t) ∘ e) = ((↑) : ({t} : Set K) → K) := by
        funext ⟨x, hx⟩; exact hx.symm
      rwa [heq] at hcomp
    obtain ⟨B, htB, hB⟩ := exists_isTranscendenceBasis_superset hind
    have hcard : Cardinal.mk B = 1 := by
      simpa [htr] using hB.cardinalMk_eq_trdeg
    have hBeq : B = {t} := by
      have hcard' : Cardinal.mk B = Cardinal.mk Unit := by simpa using hcard
      obtain ⟨eB⟩ := Cardinal.eq.mp hcard'
      have ht_in : t ∈ B := htB rfl
      ext x
      constructor
      · intro hx
        have : (⟨x, hx⟩ : B) = ⟨t, ht_in⟩ := eB.injective (Subsingleton.elim _ _)
        exact congr_arg Subtype.val this
      · intro hx; exact hx ▸ ht_in
    subst hBeq
    let e : Unit ≃ ({t} : Set K) :=
      ⟨fun _ => ⟨t, rfl⟩, fun _ => (), fun _ => rfl, fun ⟨x, hx⟩ => Subtype.ext hx.symm⟩
    have hbu : IsTranscendenceBasis k (fun _ : Unit => t) := hB.comp_equiv e
    exact ((hbasis_iff t).mp hbu).2
  refine ⟨?_, hdir⟩
  constructor
  · intro htr
    obtain ⟨B, hB⟩ := exists_isTranscendenceBasis k K
    have hcard : Cardinal.mk B = 1 := by
      simpa [htr] using hB.cardinalMk_eq_trdeg
    have hcard' : Cardinal.mk Unit = Cardinal.mk B := by simpa using hcard.symm
    obtain ⟨e⟩ := Cardinal.eq.mp hcard'
    have hbu : IsTranscendenceBasis k (fun _ : Unit => (e ()).val) := hB.comp_equiv e
    exact ⟨(e ()).val, (hbasis_iff (e ()).val).mp hbu⟩
  · rintro ⟨t, ht, halg⟩
    have hbu : IsTranscendenceBasis k (fun _ : Unit => t) := (hbasis_iff t).mpr ⟨ht, halg⟩
    have hcard := hbu.cardinalMk_eq_trdeg
    simpa using hcard.symm
