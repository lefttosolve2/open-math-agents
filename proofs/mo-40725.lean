import OMAStatements.S_mo_40725
import Mathlib

namespace OMA.P_mo_40725

noncomputable section

open MvPolynomial Matrix

section MatrixRank

private lemma exists_submatrix_det_ne_zero {I J K : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field K]
    (A : Matrix I J K) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (s : κ → I) (t : κ → J),
      Fintype.card κ = A.rank ∧ (A.submatrix s t).det ≠ 0 := by
  classical
  obtain ⟨κ₁, s, hs_inj, hs_span, hs_li⟩ := exists_linearIndependent' K A
  have hfin₁ : Finite κ₁ := Finite.of_injective s hs_inj
  let _instF1 : Fintype κ₁ := Fintype.ofFinite κ₁
  let _instD1 : DecidableEq κ₁ := Classical.decEq κ₁
  have hcard₁ : Fintype.card κ₁ = A.rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    change Fintype.card κ₁ = Module.finrank K (Submodule.span K (Set.range A))
    rw [← hs_span, finrank_span_eq_card hs_li]
  let B : Matrix J κ₁ K := (A.submatrix s id)ᵀ
  have hB_rank : B.rank = Fintype.card κ₁ := by
    rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row]
    change Module.finrank K (Submodule.span K (Set.range (A.submatrix s id))) = Fintype.card κ₁
    exact finrank_span_eq_card hs_li
  obtain ⟨κ₂, t, ht_inj, ht_span, ht_li⟩ := exists_linearIndependent' K B
  have hfin₂ : Finite κ₂ := Finite.of_injective t ht_inj
  let _instF2 : Fintype κ₂ := Fintype.ofFinite κ₂
  let _instD2 : DecidableEq κ₂ := Classical.decEq κ₂
  have hcard₂ : Fintype.card κ₂ = B.rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    change Fintype.card κ₂ = Module.finrank K (Submodule.span K (Set.range B))
    rw [← ht_span, finrank_span_eq_card ht_li]
  have hcard_eq : Fintype.card κ₁ = Fintype.card κ₂ := by omega
  let e : κ₁ ≃ κ₂ := Fintype.equivOfCardEq hcard_eq
  let eFin : Fin (Fintype.card κ₁) ≃ κ₁ := (Fintype.equivFin κ₁).symm
  refine ⟨Fin (Fintype.card κ₁), inferInstance, inferInstance,
    s ∘ eFin, t ∘ e ∘ eFin, by simp [hcard₁], ?_⟩
  let C : Matrix κ₁ κ₁ K := (B.submatrix (t ∘ e) id)ᵀ
  have hC_eq : (A.submatrix (s ∘ eFin) (t ∘ e ∘ eFin)) = C.submatrix eFin eFin := by
    ext i j
    simp [C, B]
  rw [hC_eq, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
  have hli_C : LinearIndependent K (B.submatrix (t ∘ e) id) := by
    change LinearIndependent K ((B ∘ t) ∘ e)
    exact ht_li.comp e e.injective
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  apply hv_ne
  ext i
  have hsum : ∑ k : κ₁, v k • (B.submatrix (t ∘ e) id) k = 0 := by
    ext j
    have := congr_fun hv_mul j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  exact (Fintype.linearIndependent_iff.mp hli_C) v hsum i

private lemma rank_map_le {I J R K : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [CommRing R] [Field K]
    (A : Matrix I J R) (φ : R →+* K) (hφ : Function.Injective φ) :
    ∀ {K' : Type*} [Field K'] (ψ : R →+* K'),
      (A.map ψ).rank ≤ (A.map φ).rank := by
  intro K' _ ψ
  obtain ⟨κ, _, _, s, t, hcard, hdet⟩ := exists_submatrix_det_ne_zero (A.map ψ)
  have hdet' : ((A.submatrix s t).map ψ).det ≠ 0 := by
    simpa [Matrix.submatrix_map] using hdet
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet'
  have hdetR : (A.submatrix s t).det ≠ 0 := fun h => hdet' (by simp [h])
  have hdetK : ((A.map φ).submatrix s t).det ≠ 0 := by
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h => hdetR (hφ (by simpa using h))
  calc (A.map ψ).rank = Fintype.card κ := hcard.symm
    _ = ((A.map φ).submatrix s t).rank := (Matrix.rank_of_det_ne_zero hdetK).symm
    _ ≤ (A.map φ).rank := Matrix.rank_submatrix_le (A.map φ) s t

private lemma ker_mulVecLin_eq_bot_of_rank_eq {I J K : Type*}
    [Fintype I] [Fintype J] [Field K]
    (A : Matrix I J K) (hA : A.rank = Fintype.card J) :
    LinearMap.ker A.mulVecLin = ⊥ := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hr : Module.finrank K (LinearMap.range A.mulVecLin) = A.rank := by
    rw [Matrix.range_mulVecLin, Matrix.rank_eq_finrank_span_cols]
  have hj : Module.finrank K (J → K) = Fintype.card J := Module.finrank_pi K
  rw [hr, hA, hj] at h
  have hker : Module.finrank K (LinearMap.ker A.mulVecLin) = 0 := by omega
  exact Submodule.finrank_eq_zero.mp hker

private lemma rank_lt_rank_iff_ker_ssubset {I₁ I₂ J K : Type*}
    [Fintype I₁] [Fintype I₂] [Fintype J] [Field K]
    (A₁ : Matrix I₁ J K) (A₂ : Matrix I₂ J K)
    (hker : LinearMap.ker A₂.mulVecLin ≤ LinearMap.ker A₁.mulVecLin) :
    A₁.rank < A₂.rank ↔ LinearMap.ker A₂.mulVecLin < LinearMap.ker A₁.mulVecLin := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A₁.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker A₂.mulVecLin
  have hr1 : Module.finrank K (LinearMap.range A₁.mulVecLin) = A₁.rank := by
    rw [Matrix.range_mulVecLin, Matrix.rank_eq_finrank_span_cols]
  have hr2 : Module.finrank K (LinearMap.range A₂.mulVecLin) = A₂.rank := by
    rw [Matrix.range_mulVecLin, Matrix.rank_eq_finrank_span_cols]
  have hj : Module.finrank K (J → K) = Fintype.card J := Module.finrank_pi K
  rw [hr1, hj] at h1
  rw [hr2, hj] at h2
  constructor
  · intro hlt
    refine lt_of_le_of_ne hker fun heq => ?_
    have : Module.finrank K (LinearMap.ker A₂.mulVecLin) =
        Module.finrank K (LinearMap.ker A₁.mulVecLin) := by rw [heq]
    omega
  · intro hlt
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    omega

end MatrixRank

section Monomials

private def degMap (n d : ℕ) (f : Fin (n + 1) → Fin (d + 1)) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ))

private def leDeg (n d : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  (Finset.univ : Finset (Fin (n + 1) → Fin (d + 1))).image (degMap n d)
    |>.filter (fun α => α.sum (fun _ e => e) ≤ d)

private def eqDeg (n d : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  (leDeg n d).filter (fun α => α.sum (fun _ e => e) = d)

private lemma mem_leDeg {n d : ℕ} {α : Fin (n + 1) →₀ ℕ} :
    α ∈ leDeg n d ↔ α.sum (fun _ e => e) ≤ d := by
  rw [leDeg, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨⟨fun i => ⟨α i, ?_⟩, Finset.mem_univ _, ?_⟩, h⟩
    · have hi : α i ≤ α.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · ext i
      simp [degMap]

private lemma mem_eqDeg {n d : ℕ} {α : Fin (n + 1) →₀ ℕ} :
    α ∈ eqDeg n d ↔ α.sum (fun _ e => e) = d := by
  rw [eqDeg, Finset.mem_filter, mem_leDeg]
  exact ⟨fun h => h.2, fun h => ⟨le_of_eq h, h⟩⟩

private def polyOfVec {n d : ℕ} {S : Type*} [CommRing S]
    (c : ↥(eqDeg n d) → S) : MvPolynomial (Fin (n + 1)) S :=
  ∑ β : ↥(eqDeg n d), MvPolynomial.monomial β.1 (c β)

private lemma coeff_polyOfVec {n d : ℕ} {S : Type*} [CommRing S]
    (c : ↥(eqDeg n d) → S) (β : ↥(eqDeg n d)) :
    (polyOfVec c).coeff β.1 = c β := by
  classical
  rw [polyOfVec, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single β]
  · simp
  · intro γ _ hne
    rw [MvPolynomial.coeff_monomial, if_neg]
    exact fun h => hne (Subtype.ext h)
  · intro h; exact absurd (Finset.mem_univ β) h

private lemma polyOfVec_isHomogeneous {n d : ℕ} {S : Type*} [CommRing S]
    (c : ↥(eqDeg n d) → S) : (polyOfVec c).IsHomogeneous d := by
  classical
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ d fun β _ => ?_
  exact MvPolynomial.isHomogeneous_monomial (c β)
    (by simpa [Finsupp.degree_apply, Finsupp.sum] using mem_eqDeg.mp β.2)

private lemma eq_polyOfVec_of_isHomogeneous {n d : ℕ} {S : Type*} [CommRing S]
    {f : MvPolynomial (Fin (n + 1)) S} (hf : f.IsHomogeneous d) :
    f = polyOfVec (fun β : ↥(eqDeg n d) => f.coeff β.1) := by
  classical
  ext α
  rw [polyOfVec, MvPolynomial.coeff_sum]
  by_cases hα : α.sum (fun _ e => e) = d
  · let α' : ↥(eqDeg n d) := ⟨α, mem_eqDeg.mpr hα⟩
    rw [Finset.sum_eq_single α']
    · simp [α']
    · intro β _ hne
      rw [MvPolynomial.coeff_monomial, if_neg]
      exact fun h => hne (Subtype.ext h)
    · intro h; exact absurd (Finset.mem_univ α') h
  · have hfα : f.coeff α = 0 := by
      by_contra hne
      have := hf hne
      exact hα (by simpa [Finsupp.weight_apply, Finsupp.sum] using this)
    rw [hfα, Finset.sum_eq_zero]
    intro β _
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    exact hα (h ▸ mem_eqDeg.mp β.2)

private lemma totalDegree_bind₁_shift {n d : ℕ} {S : Type*} [CommRing S]
    (v : Fin (n + 1) → S) {f : MvPolynomial (Fin (n + 1)) S}
    (hf : f.IsHomogeneous d) :
    (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) f).totalDegree ≤ d := by
  classical
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro s hs
  rw [MvPolynomial.mem_support_iff] at hs
  have hf_eq : f = ∑ β ∈ f.support, MvPolynomial.monomial β (f.coeff β) := by
    rw [← MvPolynomial.as_sum]
  rw [hf_eq, map_sum, MvPolynomial.coeff_sum] at hs
  obtain ⟨β, hβ_mem, hβ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hβ_deg : β.sum (fun _ e => e) = d := by
    have := hf (MvPolynomial.mem_support_iff.mp hβ_mem)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  have hmon : MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (v i))
      (MvPolynomial.monomial β (f.coeff β)) =
      MvPolynomial.C (f.coeff β) * ∏ i : Fin (n + 1), (MvPolynomial.X i + MvPolynomial.C (v i)) ^ β i := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, map_finsuppProd]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp
    · intro i _; simp
  rw [hmon] at hβ_ne
  have htd : (MvPolynomial.C (f.coeff β) *
      ∏ i : Fin (n + 1), (MvPolynomial.X i + MvPolynomial.C (v i)) ^ β i).totalDegree ≤ d := by
    calc (MvPolynomial.C (f.coeff β) *
          ∏ i : Fin (n + 1), (MvPolynomial.X i + MvPolynomial.C (v i)) ^ β i).totalDegree
        ≤ (MvPolynomial.C (f.coeff β)).totalDegree +
            (∏ i : Fin (n + 1), (MvPolynomial.X i + MvPolynomial.C (v i)) ^ β i).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + ∑ i : Fin (n + 1), ((MvPolynomial.X i + MvPolynomial.C (v i)) ^ β i).totalDegree := by
          gcongr
          · simp
          · exact MvPolynomial.totalDegree_finset_prod _ _
      _ ≤ ∑ i : Fin (n + 1), β i * (MvPolynomial.X i + MvPolynomial.C (v i)).totalDegree := by
          rw [zero_add]
          exact Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
      _ ≤ ∑ i : Fin (n + 1), β i * 1 := by
          gcongr with i
          calc (MvPolynomial.X i + MvPolynomial.C (v i)).totalDegree
              ≤ max (MvPolynomial.X (R := S) i).totalDegree (MvPolynomial.C (v i)).totalDegree :=
                MvPolynomial.totalDegree_add _ _
            _ ≤ 1 := by
                have hX : (MvPolynomial.X (R := S) i).totalDegree ≤ 1 := by
                  calc (MvPolynomial.X (R := S) i).totalDegree
                      = (MvPolynomial.monomial (Finsupp.single i 1) (1 : S)).totalDegree := rfl
                    _ ≤ (Finsupp.single i 1).sum (fun _ e => e) := by
                        simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : S)
                    _ = 1 := by simp
                simp [hX, MvPolynomial.totalDegree_C]
      _ = d := by
          simp only [mul_one]
          rw [← hβ_deg, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hmem_s : s ∈ (MvPolynomial.C (f.coeff β) *
      ∏ i : Fin (n + 1), (MvPolynomial.X i + MvPolynomial.C (v i)) ^ β i).support :=
    MvPolynomial.mem_support_iff.mpr hβ_ne
  calc s.sum (fun _ e => e) ≤ (MvPolynomial.C (f.coeff β) *
      ∏ i : Fin (n + 1), (MvPolynomial.X i + MvPolynomial.C (v i)) ^ β i).totalDegree :=
        MvPolynomial.le_totalDegree hmem_s
    _ ≤ d := htd

end Monomials

section ShiftDeriv

private def coeffDeriv {σ R : Type*} [CommRing R] (u : σ)
    {τ : Type*} (g : MvPolynomial τ (MvPolynomial σ R)) :
    MvPolynomial τ (MvPolynomial σ R) :=
  ∑ α ∈ g.support, MvPolynomial.monomial α (MvPolynomial.pderiv u (g.coeff α))

private lemma coeff_coeffDeriv {σ R : Type*} [CommRing R] (u : σ)
    {τ : Type*} (g : MvPolynomial τ (MvPolynomial σ R)) (α : τ →₀ ℕ) :
    (coeffDeriv u g).coeff α = MvPolynomial.pderiv u (g.coeff α) := by
  classical
  rw [coeffDeriv, MvPolynomial.coeff_sum]
  by_cases hα : α ∈ g.support
  · rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hne; simp [MvPolynomial.coeff_monomial, hne]
    · intro h; exact absurd hα h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hα, map_zero]
    · intro β hβ; simp [MvPolynomial.coeff_monomial, ne_of_mem_of_not_mem hβ hα]

private lemma coeffDeriv_isHomogeneous {σ R τ : Type*} [CommRing R] (u : σ)
    {d : ℕ} {g : MvPolynomial τ (MvPolynomial σ R)} (hg : g.IsHomogeneous d) :
    (coeffDeriv u g).IsHomogeneous d := by
  classical
  rw [coeffDeriv]
  refine MvPolynomial.IsHomogeneous.sum g.support _ d fun α hα => ?_
  refine MvPolynomial.isHomogeneous_monomial (MvPolynomial.pderiv u (g.coeff α)) ?_
  simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using
    hg (MvPolynomial.mem_support_iff.mp hα)

private lemma coeffDeriv_C {σ R τ : Type*} [CommRing R] [DecidableEq τ] (u : σ) (a : MvPolynomial σ R) :
    coeffDeriv u (MvPolynomial.C a : MvPolynomial τ _) = MvPolynomial.C (MvPolynomial.pderiv u a) := by
  apply MvPolynomial.ext
  intro α
  rw [coeff_coeffDeriv, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

private lemma coeffDeriv_X {σ R τ : Type*} [CommRing R] [DecidableEq τ] (u : σ) (j : τ) :
    coeffDeriv u (MvPolynomial.X j : MvPolynomial τ (MvPolynomial σ R)) = 0 := by
  apply MvPolynomial.ext
  intro α
  rw [coeff_coeffDeriv, MvPolynomial.coeff_X', MvPolynomial.coeff_zero]
  split_ifs <;> simp

private lemma coeffDeriv_add {σ R τ : Type*} [CommRing R] (u : σ)
    (g h : MvPolynomial τ (MvPolynomial σ R)) :
    coeffDeriv u (g + h) = coeffDeriv u g + coeffDeriv u h := by
  apply MvPolynomial.ext
  intro α
  simp [coeff_coeffDeriv]

private lemma coeffDeriv_mul {σ R τ : Type*} [CommRing R] (u : σ)
    (g h : MvPolynomial τ (MvPolynomial σ R)) :
    coeffDeriv u (g * h) = coeffDeriv u g * h + g * coeffDeriv u h := by
  classical
  apply MvPolynomial.ext
  intro α
  simp only [MvPolynomial.coeff_add, coeff_coeffDeriv, MvPolynomial.coeff_mul, map_sum,
    Derivation.leibniz, smul_eq_mul]
  rw [Finset.sum_add_distrib, add_comm]
  simp_rw [mul_comm (h.coeff _)]

private lemma coeffDeriv_shift {n r : ℕ} (j₀ : Fin r) (i : Fin (n + 1))
    (f : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin r × Fin (n + 1)) ℂ)) :
    coeffDeriv (j₀, i)
      (MvPolynomial.bind₁ (fun j => MvPolynomial.X j + MvPolynomial.C (MvPolynomial.X (j₀, j))) f) =
    MvPolynomial.bind₁ (fun j => MvPolynomial.X j + MvPolynomial.C (MvPolynomial.X (j₀, j)))
      (coeffDeriv (j₀, i) f) +
    MvPolynomial.bind₁ (fun j => MvPolynomial.X j + MvPolynomial.C (MvPolynomial.X (j₀, j)))
      (MvPolynomial.pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [coeffDeriv_C]
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, coeffDeriv_add, ih₁, ih₂]
    ring
  | mul_X f₀ j ih =>
    have h1 : coeffDeriv (j₀, i) (MvPolynomial.X j +
        MvPolynomial.C (MvPolynomial.X (j₀, j))) =
        ((if j = i then 1 else 0) :
          MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin r × Fin (n + 1)) ℂ)) := by
      rw [coeffDeriv_add, coeffDeriv_X, zero_add, coeffDeriv_C, MvPolynomial.pderiv_X]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Pi.single_eq_of_ne (by simp [h] : (j₀, j) ≠ (j₀, i))]
    have h3 : MvPolynomial.pderiv i (f₀ * MvPolynomial.X j) =
        MvPolynomial.pderiv i f₀ * MvPolynomial.X j +
          f₀ * ((if j = i then 1 else 0) :
            MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin r × Fin (n + 1)) ℂ)) := by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases h : j = i
      · subst h; simp; ring
      · simp [h, Pi.single_eq_of_ne h]; ring
    simp only [map_mul, MvPolynomial.bind₁_X_right, coeffDeriv_mul, coeffDeriv_X,
      mul_zero, add_zero, ih, h1, h3, map_add]
    split_ifs <;> simp <;> ring

private lemma pderiv_shift {n r : ℕ} (j₀ : Fin r) (i : Fin (n + 1))
    (f : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin r × Fin (n + 1)) ℂ)) :
    MvPolynomial.pderiv i
      (MvPolynomial.bind₁ (fun j => MvPolynomial.X j + MvPolynomial.C (MvPolynomial.X (j₀, j))) f) =
    MvPolynomial.bind₁ (fun j => MvPolynomial.X j + MvPolynomial.C (MvPolynomial.X (j₀, j)))
      (MvPolynomial.pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.pderiv_C]
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]
  | mul_X f₀ j ih =>
    have h1 : MvPolynomial.pderiv i
        (MvPolynomial.X j + MvPolynomial.C (MvPolynomial.X (j₀, j)) :
          MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin r × Fin (n + 1)) ℂ)) =
        (if j = i then 1 else 0) := by
      rw [map_add, MvPolynomial.pderiv_C, add_zero, MvPolynomial.pderiv_X]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Pi.single_eq_of_ne h]
    simp only [map_mul, MvPolynomial.bind₁_X_right, Derivation.leibniz, ih, h1, MvPolynomial.pderiv_X]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Pi.single_eq_of_ne h]

private lemma coeffDeriv_shift_ne {n r : ℕ} (j₀ : Fin r) {j : Fin r} (hj : j ≠ j₀)
    (i : Fin (n + 1))
    (f : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin r × Fin (n + 1)) ℂ)) :
    coeffDeriv (j₀, i)
      (MvPolynomial.bind₁ (fun l => MvPolynomial.X l + MvPolynomial.C (MvPolynomial.X (j, l))) f) =
    MvPolynomial.bind₁ (fun l => MvPolynomial.X l + MvPolynomial.C (MvPolynomial.X (j, l)))
      (coeffDeriv (j₀, i) f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [coeffDeriv_C]
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, coeffDeriv_add, ih₁, ih₂]
  | mul_X f₀ l ih =>
    have h1 : coeffDeriv (j₀, i)
        (MvPolynomial.X l + MvPolynomial.C (MvPolynomial.X (j, l))) =
        (0 : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin r × Fin (n + 1)) ℂ)) := by
      rw [coeffDeriv_add, coeffDeriv_X, zero_add, coeffDeriv_C, MvPolynomial.pderiv_X]
      simp [Pi.single_eq_of_ne (by simp [hj] : (j, l) ≠ (j₀, i))]
    simp only [map_mul, MvPolynomial.bind₁_X_right, coeffDeriv_mul, coeffDeriv_X,
      mul_zero, add_zero, ih, h1]

private lemma coeff_pderiv_eq {τ S : Type*} [CommRing S] (i : τ)
    (g : MvPolynomial τ S) (α : τ →₀ ℕ) :
    (MvPolynomial.pderiv i g).coeff α = g.coeff (α + Finsupp.single i 1) * ((α i + 1 : ℕ) : S) := by
  classical
  have hg : g = ∑ β ∈ g.support, MvPolynomial.monomial β (g.coeff β) := by
    rw [← MvPolynomial.as_sum]
  conv_lhs => rw [hg, map_sum, MvPolynomial.coeff_sum]
  by_cases hmem : α + Finsupp.single i 1 ∈ g.support
  · rw [Finset.sum_eq_single (α + Finsupp.single i 1)]
    · rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial]
      simp
    · intro β hβ hne
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · by_cases hbi : β i = 0
        · simp [hbi]
        · exfalso
          apply hne
          rw [← heq, Finsupp.sub_add_single_one_cancel hbi]
      · rfl
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      simp
    · intro β hβ
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · by_cases hbi : β i = 0
        · simp [hbi]
        · exfalso
          apply hmem
          rw [← heq, Finsupp.sub_add_single_one_cancel hbi]
          exact hβ
      · rfl

private lemma bind₁_shift_injective {τ S : Type*} [CommRing S] (v : τ → S) :
    Function.Injective (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (v i))) := by
  intro f g hfg
  have hinv : ∀ p : MvPolynomial τ S,
      MvPolynomial.bind₁ (fun i => MvPolynomial.X i - MvPolynomial.C (v i))
        (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) p) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X p₀ i ih =>
      simp only [map_mul, MvPolynomial.bind₁_X_right, ih, map_add, MvPolynomial.bind₁_C_right]
      ring
  have := congr_arg (MvPolynomial.bind₁ (fun i => MvPolynomial.X i - MvPolynomial.C (v i))) hfg
  simpa [hinv] using this

end ShiftDeriv

section LinearSystem

private lemma map_bind₁_shift {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (v : Fin (n + 1) → R) (f : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial.map φ (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) f) =
      MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (φ (v i))) (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X f₀ i ih => simp [ih]

private def RowIdx (n d r : ℕ) (m : Fin r → ℤ) : Type :=
  { p : Fin r × ↥(leDeg n d) // ((p.2.1.sum (fun _ e => e) : ℕ) : ℤ) < m p.1 }

private instance (n d r : ℕ) (m : Fin r → ℤ) : Fintype (RowIdx n d r m) :=
  Subtype.fintype _

private instance (n d r : ℕ) (m : Fin r → ℤ) : DecidableEq (RowIdx n d r m) :=
  inferInstanceAs (DecidableEq { p : Fin r × ↥(leDeg n d) // _ })

private def sysMatrix (n d r : ℕ) (m : Fin r → ℤ) :
    Matrix (RowIdx n d r m) ↥(eqDeg n d) (MvPolynomial (Fin r × Fin (n + 1)) ℂ) :=
  fun p β =>
    MvPolynomial.coeff p.1.2.1
      (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (MvPolynomial.X (p.1.1, i)))
        (MvPolynomial.monomial β.1 1))

private def evalMatrix (n d r : ℕ) (m : Fin r → ℤ) (v : Fin r → Fin (n + 1) → ℂ) :
    Matrix (RowIdx n d r m) ↥(eqDeg n d) ℂ :=
  fun p β =>
    MvPolynomial.coeff p.1.2.1
      (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (v p.1.1 i))
        (MvPolynomial.monomial β.1 1))

private lemma evalMatrix_eq_map (n d r : ℕ) (m : Fin r → ℤ) (v : Fin r → Fin (n + 1) → ℂ) :
    evalMatrix n d r m v =
      (sysMatrix n d r m).map (MvPolynomial.eval (fun p : Fin r × Fin (n + 1) => v p.1 p.2)) := by
  ext p β
  simp only [evalMatrix, Matrix.map_apply, sysMatrix]
  rw [← MvPolynomial.coeff_map, map_bind₁_shift]
  simp

private lemma mulVec_sysMatrix_eq {n d r : ℕ} {m : Fin r → ℤ}
    (c : ↥(eqDeg n d) → MvPolynomial (Fin r × Fin (n + 1)) ℂ) (p : RowIdx n d r m) :
    ((sysMatrix n d r m).mulVec c) p =
      MvPolynomial.coeff p.1.2.1
        (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (MvPolynomial.X (p.1.1, i)))
          (polyOfVec c)) := by
  rw [Matrix.mulVec, dotProduct, polyOfVec, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [show MvPolynomial.monomial β.1 (c β) = MvPolynomial.C (c β) * MvPolynomial.monomial β.1 1 by
    simp [MvPolynomial.C_mul_monomial]]
  rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.coeff_C_mul]
  rw [mul_comm, sysMatrix]

private lemma mulVec_evalMatrix_eq {n d r : ℕ} {m : Fin r → ℤ}
    (v : Fin r → Fin (n + 1) → ℂ) (c : ↥(eqDeg n d) → ℂ) (p : RowIdx n d r m) :
    ((evalMatrix n d r m v).mulVec c) p =
      MvPolynomial.coeff p.1.2.1
        (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (v p.1.1 i))
          (polyOfVec c)) := by
  rw [Matrix.mulVec, dotProduct, polyOfVec, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [show MvPolynomial.monomial β.1 (c β) = MvPolynomial.C (c β) * MvPolynomial.monomial β.1 1 by
    simp [MvPolynomial.C_mul_monomial]]
  rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.coeff_C_mul]
  rw [mul_comm, evalMatrix]

private lemma mulVec_map_apply {I J R S : Type*} [Fintype J] [CommRing R] [CommRing S]
    (A : Matrix I J R) (φ : R →+* S) (y : J → R) (i : I) :
    ((A.map φ).mulVec (fun j => φ (y j))) i = φ ((A.mulVec y) i) := by
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

private lemma mem_ker_evalMatrix_iff {n d r : ℕ} {m : Fin r → ℤ}
    (v : Fin r → Fin (n + 1) → ℂ) (c : ↥(eqDeg n d) → ℂ) :
    c ∈ LinearMap.ker (evalMatrix n d r m v).mulVecLin ↔
      OMA.S_mo_40725.InSystem d m v (polyOfVec c) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  constructor
  · intro h
    refine ⟨polyOfVec_isHomogeneous c, fun j α hα => ?_⟩
    by_cases hle : α.sum (fun _ e => e) ≤ d
    · let p : RowIdx n d r m := ⟨(j, ⟨α, mem_leDeg.mpr hle⟩), hα⟩
      have h0 : ((evalMatrix n d r m v).mulVec c) p = 0 := h p
      rw [mulVec_evalMatrix_eq] at h0
      exact h0
    · have hgt : (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (v j i))
          (polyOfVec c)).totalDegree < α.sum (fun _ e => e) := by
        calc (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (v j i))
              (polyOfVec c)).totalDegree
            ≤ d := totalDegree_bind₁_shift (v j) (polyOfVec_isHomogeneous c)
          _ < α.sum (fun _ e => e) := by omega
      exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt hgt
  · rintro ⟨_, hv⟩ p
    change (evalMatrix n d r m v).mulVec c p = 0
    rw [mulVec_evalMatrix_eq]
    exact hv p.1.1 p.1.2.1 p.2

private lemma exists_common_denom {J : Type*} [Fintype J]
    {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (x : J → K) (hx : x ≠ 0) :
    ∃ (c : R) (y : J → R), c ≠ 0 ∧ y ≠ 0 ∧ ∀ j, x j * algebraMap R K c = algebraMap R K (y j) := by
  classical
  choose a b hb_mem hb_eq using fun j => IsFractionRing.div_surjective (A := R) (x j)
  let c : R := ∏ j : J, (b j : R)
  have hc : c ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact nonZeroDivisors.ne_zero (hb_mem j)
  let y : J → R := fun j => a j * ∏ k ∈ Finset.univ.erase j, (b k : R)
  have hy_eq : ∀ j, x j * algebraMap R K c = algebraMap R K (y j) := by
    intro j
    have hbj : algebraMap R K (b j : R) ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero (hb_mem j) (IsFractionRing.injective R K (by simpa using h0))
    have hsplit : c = (b j : R) * ∏ k ∈ Finset.univ.erase j, (b k : R) := by
      simpa [c] using (Finset.mul_prod_erase Finset.univ (fun k => (b k : R)) (Finset.mem_univ j)).symm
    rw [hsplit, map_mul, ← mul_assoc, ← hb_eq j]
    rw [div_mul_cancel₀ _ hbj]
    simp [y, map_mul]
  refine ⟨c, y, hc, ?_, hy_eq⟩
  intro hy0
  apply hx
  ext j
  have h1 := hy_eq j
  rw [hy0] at h1
  simp only [Pi.zero_apply, map_zero, mul_eq_zero] at h1
  rcases h1 with hxj | hc0
  · exact hxj
  · exact absurd (IsFractionRing.injective R K (by simpa using hc0)) hc

end LinearSystem

private lemma shift_induction {n r d : ℕ} (hr : 0 < r) (m : Fin r → ℤ)
    (hm0 : 0 ≤ m ⟨0, hr⟩)
    (hker_eq : ∀ f : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin r × Fin (n + 1)) ℂ),
      f.IsHomogeneous d →
      (∀ j α, ((α.sum (fun _ e => e) : ℕ) : ℤ) < m j →
        MvPolynomial.coeff α
          (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (MvPolynomial.X (j, i))) f) = 0) →
      ∀ α, ((α.sum (fun _ e => e) : ℕ) : ℤ) < m ⟨0, hr⟩ + 1 →
        MvPolynomial.coeff α
          (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (MvPolynomial.X (⟨0, hr⟩, i))) f) = 0) :
    ∀ f : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin r × Fin (n + 1)) ℂ),
      f.IsHomogeneous d →
      (∀ j α, ((α.sum (fun _ e => e) : ℕ) : ℤ) < m j →
        MvPolynomial.coeff α
          (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (MvPolynomial.X (j, i))) f) = 0) →
      f = 0 := by
  let j₀ : Fin r := ⟨0, hr⟩
  let Good (f : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin r × Fin (n + 1)) ℂ)) : Prop :=
    f.IsHomogeneous d ∧
    ∀ j α, ((α.sum (fun _ e => e) : ℕ) : ℤ) < m j →
      MvPolynomial.coeff α
        (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (MvPolynomial.X (j, i))) f) = 0
  have hGood_step : ∀ f, Good f → ∀ i : Fin (n + 1), Good (coeffDeriv (j₀, i) f) := by
    intro f ⟨hf_hom, hf_van⟩ i
    refine ⟨coeffDeriv_isHomogeneous (j₀, i) hf_hom, fun j α hα => ?_⟩
    by_cases hj : j = j₀
    · rw [hj]
      have hα_zero := hf_van j₀ α (hj ▸ hα)
      have hαs_zero : MvPolynomial.coeff (α + Finsupp.single i 1)
          (MvPolynomial.bind₁ (fun l => MvPolynomial.X l + MvPolynomial.C (MvPolynomial.X (j₀, l))) f) = 0 := by
        apply hker_eq f hf_hom hf_van
        have hsum : (α + Finsupp.single i 1).sum (fun _ e => e) = α.sum (fun _ e => e) + 1 := by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
        have hαj0 : ((α.sum (fun _ e => e) : ℕ) : ℤ) < m j₀ := hj ▸ hα
        dsimp only [j₀] at hαj0 ⊢
        rw [hsum, Nat.cast_add, Nat.cast_one]
        omega
      have hid := congr_arg (fun p => MvPolynomial.coeff α p) (coeffDeriv_shift j₀ i f)
      rw [coeff_coeffDeriv, hα_zero, map_zero, MvPolynomial.coeff_add, ← pderiv_shift j₀ i f,
        coeff_pderiv_eq, hαs_zero, zero_mul, add_zero] at hid
      exact hid.symm
    · rw [← coeffDeriv_shift_ne j₀ hj i f, coeff_coeffDeriv, hf_van j α hα, map_zero]
  have hind : ∀ t : ℕ, ∀ f, Good f → ∀ α : Fin (n + 1) →₀ ℕ,
      α.sum (fun _ e => e) ≤ (m j₀).toNat + t →
      MvPolynomial.coeff α
        (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (MvPolynomial.X (j₀, i))) f) = 0 := by
    intro t
    induction t with
    | zero =>
      intro f ⟨hf_hom, hf_van⟩ α hα
      apply hker_eq f hf_hom hf_van
      have hto : ((m j₀).toNat : ℤ) = m j₀ := Int.toNat_of_nonneg hm0
      dsimp only [j₀] at hα hto ⊢
      have hα_int : ((α.sum (fun _ e => e) : ℕ) : ℤ) ≤ ((m ⟨0, hr⟩).toNat : ℤ) :=
        Int.ofNat_le.mpr (by omega)
      omega
    | succ t ih =>
      intro f hf α hα
      by_cases hle : α.sum (fun _ e => e) ≤ (m j₀).toNat + t
      · exact ih f hf α hle
      · have hpos : 0 < α.sum (fun _ e => e) := by omega
        have hne0 : α ≠ 0 := by
          intro h0; simp [h0] at hpos
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne0
        have hi_pos : 0 < α i := Nat.pos_of_ne_zero (by simpa using hi)
        let α' := α - Finsupp.single i 1
        have hα'_add : α' + Finsupp.single i 1 = α := Finsupp.sub_add_single_one_cancel hi_pos.ne'
        have hα'_sum : α'.sum (fun _ e => e) ≤ (m j₀).toNat + t := by
          have h1 : α'.sum (fun _ e => e) + 1 = α.sum (fun _ e => e) := by
            conv_rhs => rw [← hα'_add]
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
          omega
        have hid := congr_arg (fun p => MvPolynomial.coeff α' p) (coeffDeriv_shift j₀ i f)
        rw [coeff_coeffDeriv, ih f hf α' hα'_sum, map_zero, MvPolynomial.coeff_add,
          ih (coeffDeriv (j₀, i) f) (hGood_step f hf i) α' hα'_sum, zero_add,
          ← pderiv_shift j₀ i f, coeff_pderiv_eq, hα'_add] at hid
        have hnz : ((α' i + 1 : ℕ) : MvPolynomial (Fin r × Fin (n + 1)) ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        exact mul_eq_zero.mp hid.symm |>.resolve_right hnz
  intro f hf_hom hf_van
  apply bind₁_shift_injective (fun i => MvPolynomial.X (j₀, i))
  rw [map_zero]
  apply MvPolynomial.ext
  intro α
  simpa only [MvPolynomial.coeff_zero] using
    hind (α.sum (fun _ e => e)) f ⟨hf_hom, hf_van⟩ α (Nat.le_add_left _ _)

end

end OMA.P_mo_40725

theorem OMA.solution : type_of% @OMA.S_mo_40725.main := by
  intro n r d _hn hr m hm0
  let R := MvPolynomial (Fin r × Fin (n + 1)) ℂ
  let K := FractionRing R
  let j₀ : Fin r := ⟨0, hr⟩
  let m' : Fin r → ℤ := Function.update m j₀ (m j₀ + 1)
  let Mk := OMA.P_mo_40725.sysMatrix n d r m
  let Mk1 := OMA.P_mo_40725.sysMatrix n d r m'
  let MkK := Mk.map (algebraMap R K)
  let Mk1K := Mk1.map (algebraMap R K)
  let N := Fintype.card ↥(OMA.P_mo_40725.eqDeg n d)
  by_cases hfull : MkK.rank = N
  · obtain ⟨κ, _, _, s, t, hcard, hdet⟩ := OMA.P_mo_40725.exists_submatrix_det_ne_zero MkK
    let F : R := (Mk.submatrix s t).det
    refine ⟨F, ?_, ?_⟩
    · intro hF0
      apply hdet
      rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      simp [F, hF0]
    · intro v _hv hFv ⟨f, hf_sys, hf_ne⟩
      exfalso
      have hdetv : ((OMA.P_mo_40725.evalMatrix n d r m v).submatrix s t).det ≠ 0 := by
        rw [OMA.P_mo_40725.evalMatrix_eq_map, Matrix.submatrix_map,
          ← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact hFv
      have hrank_v : (OMA.P_mo_40725.evalMatrix n d r m v).rank = N := by
        apply le_antisymm (Matrix.rank_le_card_width _)
        calc N = Fintype.card κ := (hcard.trans hfull).symm
          _ = ((OMA.P_mo_40725.evalMatrix n d r m v).submatrix s t).rank :=
              (Matrix.rank_of_det_ne_zero hdetv).symm
          _ ≤ (OMA.P_mo_40725.evalMatrix n d r m v).rank := Matrix.rank_submatrix_le _ s t
      have hker_bot := OMA.P_mo_40725.ker_mulVecLin_eq_bot_of_rank_eq _ hrank_v
      let c : ↥(OMA.P_mo_40725.eqDeg n d) → ℂ := fun β => f.coeff β.1
      have hc_eq : OMA.P_mo_40725.polyOfVec c = f :=
        (OMA.P_mo_40725.eq_polyOfVec_of_isHomogeneous hf_sys.1).symm
      have hc_ker : c ∈ LinearMap.ker (OMA.P_mo_40725.evalMatrix n d r m v).mulVecLin := by
        rw [OMA.P_mo_40725.mem_ker_evalMatrix_iff, hc_eq]
        exact hf_sys
      rw [hker_bot, Submodule.mem_bot] at hc_ker
      apply hf_ne
      rw [← hc_eq, hc_ker]
      simp [OMA.P_mo_40725.polyOfVec]
  · have hlt_N : MkK.rank < N := lt_of_le_of_ne (Matrix.rank_le_card_width _) hfull
    let incl : OMA.P_mo_40725.RowIdx n d r m → OMA.P_mo_40725.RowIdx n d r m' :=
      fun p => ⟨p.1, by
        by_cases hj : p.1.1 = j₀
        · have hp := p.2
          rw [hj] at hp
          simpa [m', hj] using lt_trans hp (lt_add_one (m j₀))
        · simpa [m', hj] using p.2⟩
    have hsub_K : MkK = Mk1K.submatrix incl id := by
      ext p β
      rfl
    have hker_le_K : LinearMap.ker Mk1K.mulVecLin ≤ LinearMap.ker MkK.mulVecLin := by
      intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
      ext p
      have := congr_fun hx (incl p)
      simpa [hsub_K, Matrix.mulVec, dotProduct] using this
    have hrank_lt : MkK.rank < Mk1K.rank := by
      rw [OMA.P_mo_40725.rank_lt_rank_iff_ker_ssubset _ _ hker_le_K]
      refine lt_of_le_of_ne hker_le_K ?_
      intro heq
      have hker_ne : LinearMap.ker MkK.mulVecLin ≠ ⊥ := by
        have h := LinearMap.finrank_range_add_finrank_ker MkK.mulVecLin
        have hr : Module.finrank K (LinearMap.range MkK.mulVecLin) = MkK.rank := by
          rw [Matrix.range_mulVecLin, Matrix.rank_eq_finrank_span_cols]
        have hj : Module.finrank K (↥(OMA.P_mo_40725.eqDeg n d) → K) = N := Module.finrank_pi K
        rw [hr, hj] at h
        intro hbot
        rw [hbot, finrank_bot, add_zero] at h
        omega
      obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      obtain ⟨c, y, _hc, hy_ne, hxy⟩ := OMA.P_mo_40725.exists_common_denom (R := R) x hx_ne
      have hy_ker : ∀ p, (Mk.mulVec y) p = 0 := by
        intro p
        apply IsFractionRing.injective R K
        rw [map_zero, ← OMA.P_mo_40725.mulVec_map_apply]
        have hx0 : (MkK.mulVec x) p = 0 := congr_fun (LinearMap.mem_ker.mp hx_mem) p
        have hmul : MkK.mulVec (fun β => algebraMap R K (y β)) =
            algebraMap R K c • MkK.mulVec x := by
          ext q
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [← hxy β]
          ring
        change (MkK.mulVec (fun β => algebraMap R K (y β))) p = 0
        rw [hmul, Pi.smul_apply, smul_eq_mul, hx0, mul_zero]
      let f := OMA.P_mo_40725.polyOfVec y
      have hf0 : f = 0 := by
        apply OMA.P_mo_40725.shift_induction hr m hm0
        · intro g hg_hom hg_van α hα
          let c' : ↥(OMA.P_mo_40725.eqDeg n d) → R := fun β => g.coeff β.1
          have hg_eq : OMA.P_mo_40725.polyOfVec c' = g :=
            (OMA.P_mo_40725.eq_polyOfVec_of_isHomogeneous hg_hom).symm
          by_cases hle : α.sum (fun _ e => e) ≤ d
          · have hc'_ker : c' ∈ LinearMap.ker Mk.mulVecLin := by
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
              funext p
              rw [Pi.zero_apply]
              dsimp only [Mk]
              rw [OMA.P_mo_40725.mulVec_sysMatrix_eq, hg_eq]
              exact hg_van p.1.1 p.1.2.1 p.2
            have hc'_kerK : (fun β => algebraMap R K (c' β)) ∈ LinearMap.ker MkK.mulVecLin := by
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
              funext p
              rw [Pi.zero_apply]
              change (Mk.map (algebraMap R K)).mulVec (fun β => algebraMap R K (c' β)) p = 0
              rw [OMA.P_mo_40725.mulVec_map_apply, show Mk.mulVec c' = 0 from LinearMap.mem_ker.mp hc'_ker]
              simp
            have hc'_ker1K : (fun β => algebraMap R K (c' β)) ∈ LinearMap.ker Mk1K.mulVecLin :=
              heq ▸ hc'_kerK
            have hp := congr_fun (LinearMap.mem_ker.mp hc'_ker1K)
              ⟨(j₀, ⟨α, OMA.P_mo_40725.mem_leDeg.mpr hle⟩), by simpa [m'] using hα⟩
            have hpR : ((OMA.P_mo_40725.sysMatrix n d r m').mulVec c')
                ⟨(j₀, ⟨α, OMA.P_mo_40725.mem_leDeg.mpr hle⟩), by simpa [m'] using hα⟩ = 0 := by
              apply IsFractionRing.injective R K
              erw [map_zero, ← OMA.P_mo_40725.mulVec_map_apply _ (algebraMap R K) c']
              exact hp
            erw [OMA.P_mo_40725.mulVec_sysMatrix_eq, hg_eq] at hpR
            exact hpR
          · have hgt : (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (MvPolynomial.X (j₀, i)))
                g).totalDegree < α.sum (fun _ e => e) := by
              calc (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (MvPolynomial.X (j₀, i)))
                    g).totalDegree
                  ≤ d := OMA.P_mo_40725.totalDegree_bind₁_shift _ hg_hom
                _ < α.sum (fun _ e => e) := by omega
            exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt hgt
        · exact OMA.P_mo_40725.polyOfVec_isHomogeneous y
        · intro j α hα
          by_cases hle : α.sum (fun _ e => e) ≤ d
          · have h0 := hy_ker ⟨(j, ⟨α, OMA.P_mo_40725.mem_leDeg.mpr hle⟩), hα⟩
            erw [OMA.P_mo_40725.mulVec_sysMatrix_eq] at h0
            exact h0
          · have hgt : (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (MvPolynomial.X (j, i)))
                f).totalDegree < α.sum (fun _ e => e) := by
              calc (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (MvPolynomial.X (j, i)))
                    f).totalDegree
                  ≤ d := OMA.P_mo_40725.totalDegree_bind₁_shift _ (OMA.P_mo_40725.polyOfVec_isHomogeneous y)
                _ < α.sum (fun _ e => e) := by omega
            exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt hgt
      apply hy_ne
      ext β
      rw [← OMA.P_mo_40725.coeff_polyOfVec y β]
      simp [f, hf0]
    obtain ⟨κ, _, _, s, t, hcard, hdet⟩ := OMA.P_mo_40725.exists_submatrix_det_ne_zero Mk1K
    let F : R := (Mk1.submatrix s t).det
    refine ⟨F, ?_, ?_⟩
    · intro hF0
      apply hdet
      rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      simp [F, hF0]
    · intro v _hv hFv _hex
      have hdetv : ((OMA.P_mo_40725.evalMatrix n d r m' v).submatrix s t).det ≠ 0 := by
        rw [OMA.P_mo_40725.evalMatrix_eq_map, Matrix.submatrix_map,
          ← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact hFv
      have hrank1_v : Mk1K.rank ≤ (OMA.P_mo_40725.evalMatrix n d r m' v).rank := by
        calc Mk1K.rank = Fintype.card κ := hcard.symm
          _ = ((OMA.P_mo_40725.evalMatrix n d r m' v).submatrix s t).rank :=
              (Matrix.rank_of_det_ne_zero hdetv).symm
          _ ≤ (OMA.P_mo_40725.evalMatrix n d r m' v).rank := Matrix.rank_submatrix_le _ s t
      have hrank_v : (OMA.P_mo_40725.evalMatrix n d r m v).rank ≤ MkK.rank := by
        rw [OMA.P_mo_40725.evalMatrix_eq_map]
        exact OMA.P_mo_40725.rank_map_le Mk (algebraMap R K) (IsFractionRing.injective R K) _
      have hrank_lt_v : (OMA.P_mo_40725.evalMatrix n d r m v).rank <
          (OMA.P_mo_40725.evalMatrix n d r m' v).rank := by omega
      have hker_le_v : LinearMap.ker (OMA.P_mo_40725.evalMatrix n d r m' v).mulVecLin ≤
          LinearMap.ker (OMA.P_mo_40725.evalMatrix n d r m v).mulVecLin := by
        intro c hc
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc ⊢
        ext p
        have := congr_fun hc (incl p)
        simpa [OMA.P_mo_40725.evalMatrix, incl, Matrix.mulVec, dotProduct] using this
      rw [OMA.P_mo_40725.rank_lt_rank_iff_ker_ssubset _ _ hker_le_v] at hrank_lt_v
      have hne : LinearMap.ker (OMA.P_mo_40725.evalMatrix n d r m' v).mulVecLin ≠
          LinearMap.ker (OMA.P_mo_40725.evalMatrix n d r m v).mulVecLin := hrank_lt_v.ne
      obtain ⟨c, hc_in, hc_notin⟩ : ∃ c ∈ LinearMap.ker (OMA.P_mo_40725.evalMatrix n d r m v).mulVecLin,
          c ∉ LinearMap.ker (OMA.P_mo_40725.evalMatrix n d r m' v).mulVecLin := by
        by_contra hnone
        push_neg at hnone
        exact hne (le_antisymm hker_le_v fun c hc => hnone c hc)
      refine ⟨OMA.P_mo_40725.polyOfVec c, ?_, ?_⟩
      · exact (OMA.P_mo_40725.mem_ker_evalMatrix_iff v c).mp hc_in
      · intro hvan1
        apply hc_notin
        rw [OMA.P_mo_40725.mem_ker_evalMatrix_iff]
        refine ⟨OMA.P_mo_40725.polyOfVec_isHomogeneous c, fun j => ?_⟩
        by_cases hj : j = j₀
        · simpa [m', hj] using hvan1
        · have := ((OMA.P_mo_40725.mem_ker_evalMatrix_iff v c).mp hc_in).2 j
          simpa [m', hj] using this
