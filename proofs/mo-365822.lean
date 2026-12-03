import OMAStatements.S_mo_365822

namespace OMA.P_mo_365822

open Polynomial

theorem solution : type_of% @OMA.S_mo_365822.main := by
  classical
  intro k A B K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p m q
  -- Step 1: Kernels `I i = ker (q i)` are pairwise coprime ideals of `B`.
  let I : Fin m → Ideal B := fun i => RingHom.ker (q i).1.toRingHom
  have hcop : Pairwise (fun i j => IsCoprime (I i) (I j)) := by
    intro i j hij
    rw [Ideal.isCoprime_iff_sup_eq]
    have hqne : (q i).1 ≠ (q j).1 := fun h => hij (q.injective (Subtype.ext h))
    have hex : ∃ x : B, (q i).1 x ≠ (q j).1 x := by
      by_contra hall
      push_neg at hall
      exact hqne (AlgHom.ext hall)
    obtain ⟨x, hx⟩ := hex
    let ci : k := (q i).1 x
    let cj : k := (q j).1 x
    have hdiff_ne : ci - cj ≠ 0 := sub_ne_zero.mpr hx
    have hu : x - algebraMap k B ci ∈ I i := by
      simp [I, ci]
    have hv : x - algebraMap k B cj ∈ I j := by
      simp [I, cj]
    have hmem : (x - algebraMap k B cj) - (x - algebraMap k B ci) ∈ I i ⊔ I j :=
      Ideal.sub_mem _ (Ideal.mem_sup_right hv) (Ideal.mem_sup_left hu)
    have hdiff_eq : (x - algebraMap k B cj) - (x - algebraMap k B ci) =
        algebraMap k B (ci - cj) := by
      rw [map_sub]; ring
    rw [hdiff_eq] at hmem
    have hone : (1 : B) ∈ I i ⊔ I j := by
      have hmul := Ideal.mul_mem_left (I i ⊔ I j) (algebraMap k B (ci - cj)⁻¹) hmem
      rwa [← map_mul, inv_mul_cancel₀ hdiff_ne, map_one] at hmul
    exact Ideal.eq_top_of_isUnit_mem _ hone isUnit_one
  -- Step 2: Since `k` is algebraically closed, `k` is infinite; pick `m` distinct elements `c i ∈ k`.
  let c : Fin m ↪ k := (Fin.valEmbedding).trans (Infinite.natEmbedding k)
  -- Step 3: By the Chinese Remainder Theorem, find `b ∈ B` with `(q i).1 b = c i` for all `i`.
  have hb_ex : ∃ b : B, ∀ i : Fin m, (q i).1 b = c i := by
    let e := Ideal.quotientInfRingEquivPiQuotient I hcop
    let target : ∀ i : Fin m, B ⧸ I i := fun i => Ideal.Quotient.mk (I i) (algebraMap k B (c i))
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e.symm target)
    refine ⟨b, fun i => ?_⟩
    have hi := congrFun (congrArg (fun x => x) (e.apply_symm_apply target)) i
    rw [← hb] at hi
    change Ideal.Quotient.mk (I i) b = Ideal.Quotient.mk (I i) (algebraMap k B (c i)) at hi
    rw [Ideal.Quotient.eq] at hi
    have hker : (q i).1 (b - algebraMap k B (c i)) = 0 := hi
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hker
    exact hker
  obtain ⟨b, hb⟩ := hb_ex
  -- Step 4: Use `Q = minpoly A b`; since `A` is integrally closed, `Q.map (algebraMap A K) = minpoly K (algebraMap B L b)`.
  have hb_int : IsIntegral A b := Algebra.IsIntegral.isIntegral b
  let Q : A[X] := minpoly A b
  have hQ_monic : Q.Monic := minpoly.monic hb_int
  have hQ_aeval : Polynomial.aeval b Q = 0 := minpoly.aeval A b
  have hQ_map : Q.map (algebraMap A K) = minpoly K (algebraMap B L b) := by
    simpa [Q] using (minpoly.isIntegrallyClosed_eq_field_fractions K L hb_int).symm
  have hdeg_eq : Q.natDegree = (minpoly K (algebraMap B L b)).natDegree := by
    rw [← hQ_map, hQ_monic.natDegree_map]
  have hbL_int : IsIntegral K (algebraMap B L b) := Algebra.IsIntegral.isIntegral _
  have hdeg_le : (minpoly K (algebraMap B L b)).natDegree ≤ Module.finrank K L := by
    have hfin := IntermediateField.adjoin.finrank hbL_int
    rw [← hfin]
    exact Submodule.finrank_le (IntermediateField.adjoin K ({algebraMap B L b} : Set L)).toSubmodule
  -- Step 5: Map `Q` along `p : A →ₐ[k] k`; all `m` distinct elements `c i` are roots of `Q.map p`.
  let R : k[X] := Q.map p.toRingHom
  have hR_monic : R.Monic := hQ_monic.map p.toRingHom
  have hR_ne : R ≠ 0 := hR_monic.ne_zero
  have hR_deg : R.natDegree = Q.natDegree := hQ_monic.natDegree_map _
  have hroots : ∀ i : Fin m, c i ∈ R.roots.toFinset := by
    intro i
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
    have hev : R.eval (c i) = (q i).1 (Polynomial.aeval b Q) := by
      rw [← hb i]
      dsimp only [R]
      rw [Polynomial.eval_map, Polynomial.aeval_def]
      change Q.eval₂ p.toRingHom ((q i).1 b) = (q i).1.toRingHom (Q.eval₂ (algebraMap A B) b)
      rw [Polynomial.hom_eval₂]
      congr 1
      ext a
      exact ((q i).2 a).symm
    rw [hev, hQ_aeval, map_zero]
  have hsub : (Finset.univ : Finset (Fin m)).image c ⊆ R.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hroots i
  calc m = (Finset.univ : Finset (Fin m)).card := (Fintype.card_fin m).symm
    _ = ((Finset.univ : Finset (Fin m)).image c).card := (Finset.card_image_of_injective _ c.injective).symm
    _ ≤ R.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ R.roots.card := Multiset.toFinset_card_le R.roots
    _ ≤ R.natDegree := Polynomial.card_roots' R
    _ = Q.natDegree := hR_deg
    _ = (minpoly K (algebraMap B L b)).natDegree := hdeg_eq
    _ ≤ Module.finrank K L := hdeg_le

end OMA.P_mo_365822

theorem OMA.solution : type_of% @OMA.S_mo_365822.main :=
  OMA.P_mo_365822.solution
