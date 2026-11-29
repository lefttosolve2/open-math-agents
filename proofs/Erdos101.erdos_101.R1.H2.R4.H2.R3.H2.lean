import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R3
import Mathlib
/-! Shared secants of two cubics, using affine Bézout and unordered point pairs. -/

namespace CubicSecants

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical Polynomial

noncomputable def towerEquiv : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  (finSuccEquiv ℝ 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv ℝ (Fin 1)))

lemma tower_eval (Q : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    ((towerEquiv Q).map (Polynomial.evalRingHom x)).eval y = eval (![y, x] : Fin 2 → ℝ) Q := by
  let lhs := (Polynomial.evalRingHom y).comp
    ((Polynomial.mapRingHom (Polynomial.evalRingHom x)).comp towerEquiv.toRingHom)
  change lhs Q = eval _ Q
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    have h : towerEquiv (C r) = Polynomial.C (Polynomial.C r) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      rfl
    change Polynomial.eval y (Polynomial.map _ (towerEquiv (C r))) = eval _ (C r)
    rw [h]
    simp
  · intro i
    change Polynomial.eval y (Polynomial.map _ (towerEquiv (X i))) = eval _ (X i)
    fin_cases i
    · simp [towerEquiv, finSuccEquiv_X_zero]
    · change Polynomial.eval y (Polynomial.map _ (towerEquiv (X (Fin.succ 0)))) =
        eval _ (X (Fin.succ 0))
      have h : towerEquiv (X (Fin.succ 0)) = Polynomial.C Polynomial.X := by
        dsimp [towerEquiv]
        rw [show (1 : Fin 2) = Fin.succ 0 by rfl, finSuccEquiv_X_succ]
        change Polynomial.map (uniqueAlgEquiv ℝ (Fin 1)).toRingHom (Polynomial.C (X 0)) = _
        rw [Polynomial.map_C]
        congr 1
        change uniqueAlgEquiv ℝ (Fin 1) (monomial (Finsupp.single 0 1) 1) = Polynomial.X
        rw [uniqueAlgEquiv_monomial]
        ext k
        simp [Polynomial.coeff_monomial, Polynomial.coeff_X, eq_comm]
      rw [h]
      simp

lemma weighted_tower_bounds (Q : MvPolynomial (Fin 2) ℝ) :
    (towerEquiv Q).natDegree ≤ Q.totalDegree ∧
      ∀ j, (towerEquiv Q).coeff j ≠ 0 →
        ((towerEquiv Q).coeff j).natDegree + j ≤ Q.totalDegree := by
  let V := finSuccEquiv ℝ 1 Q
  change ((V.map (uniqueAlgEquiv ℝ (Fin 1)).toRingHom).natDegree ≤ _) ∧ _
  refine ⟨Polynomial.natDegree_map_le.trans (by
    dsimp [V]
    rw [natDegree_finSuccEquiv]
    exact degreeOf_le_totalDegree ..), ?_⟩
  intro j hj
  have hVj : V.coeff j ≠ 0 := by
    intro h0
    apply hj
    change ((V.map (uniqueAlgEquiv ℝ (Fin 1)).toRingHom).coeff j) = 0
    rw [Polynomial.coeff_map, h0, map_zero]
  have ht := totalDegree_coeff_finSuccEquiv_add_le Q j hVj
  change (V.coeff j).totalDegree + j ≤ Q.totalDegree at ht
  have hle : ((towerEquiv Q).coeff j).natDegree ≤ (V.coeff j).totalDegree := by
    change ((V.map (uniqueAlgEquiv ℝ (Fin 1)).toRingHom).coeff j).natDegree ≤ _
    rw [Polynomial.coeff_map]
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    change ((uniqueAlgEquiv ℝ (Fin 1)) (V.coeff j)).coeff k = 0
    rw [coeff_uniqueAlgEquiv]
    by_contra h
    have hm := le_degreeOf_of_mem_support (0 : Fin 1) (mem_support_iff.mpr h)
    have hd := degreeOf_le_totalDegree (V.coeff j) (0 : Fin 1)
    simp only [Subsingleton.elim (default : Fin 1) 0, Finsupp.single_eq_same] at hm
    omega
  omega

lemma weighted_resultant_bound (f g : Polynomial (Polynomial ℝ)) (d₁ d₂ : ℕ)
    (hf_deg : f.natDegree ≤ d₁) (hg_deg : g.natDegree ≤ d₂)
    (hf : ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ d₁)
    (hg : ∀ i, g.coeff i ≠ 0 → (g.coeff i).natDegree + i ≤ d₂) :
    (f.resultant g).natDegree ≤ d₁ * d₂ := by
  let m := f.natDegree
  let n := g.natDegree
  let M := f.sylvester g m n
  let colW : Fin (m + n) → ℕ := fun j =>
    j.addCases (fun j₁ : Fin m => d₂ + (j₁ : ℕ)) (fun j₂ : Fin n => d₁ + (j₂ : ℕ))
  have hentry (i j : Fin (m + n)) (hne : M i j ≠ 0) :
      (M i j).natDegree + (i : ℕ) ≤ colW j := by
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left] at hne ⊢
      split_ifs at hne ⊢ with hi
      · obtain ⟨hlo, _⟩ := Set.mem_Icc.mp hi
        have hgi := hg ((i : ℕ) - (j₁ : ℕ)) hne
        simp only [colW, Fin.addCases_left]
        omega
      · exact (hne rfl).elim
    | right j₂ =>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right] at hne ⊢
      split_ifs at hne ⊢ with hi
      · obtain ⟨hlo, _⟩ := Set.mem_Icc.mp hi
        have hfi := hf ((i : ℕ) - (j₂ : ℕ)) hne
        simp only [colW, Fin.addCases_right]
        omega
      · exact (hne rfl).elim
  change M.det.natDegree ≤ d₁ * d₂
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  have hsign : (Equiv.Perm.sign σ • ∏ j : Fin (m + n), M (σ j) j).natDegree ≤
      (∏ j : Fin (m + n), M (σ j) j).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Units.neg_smul]
  refine hsign.trans ?_
  by_cases hprod0 : (∏ j : Fin (m + n), M (σ j) j) = 0
  · simp [hprod0]
  · have hfac_ne : ∀ j : Fin (m + n), M (σ j) j ≠ 0 :=
      fun j => (Finset.prod_ne_zero_iff.mp hprod0) j (Finset.mem_univ j)
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hsum_le :
        ∑ j : Fin (m + n), ((M (σ j) j).natDegree + (σ j : ℕ)) ≤ ∑ j : Fin (m + n), colW j :=
      Finset.sum_le_sum fun j _ => hentry (σ j) j (hfac_ne j)
    rw [Finset.sum_add_distrib] at hsum_le
    have hperm_sum :
        (∑ j : Fin (m + n), (σ j : ℕ)) = ∑ i : Fin (m + n), (i : ℕ) :=
      Equiv.sum_comp σ (fun i : Fin (m + n) => (i : ℕ))
    have hrow_split :
        (∑ i : Fin (m + n), (i : ℕ)) =
          (∑ j₁ : Fin m, (j₁ : ℕ)) + (m * n + ∑ j₂ : Fin n, (j₂ : ℕ)) := by
      rw [Fin.sum_univ_add]
      simp [Finset.sum_add_distrib, Nat.mul_comm]
    have hcol_split :
        (∑ j : Fin (m + n), colW j) =
          (m * d₂ + ∑ j₁ : Fin m, (j₁ : ℕ)) + (n * d₁ + ∑ j₂ : Fin n, (j₂ : ℕ)) := by
      rw [Fin.sum_univ_add]
      simp [colW, Finset.sum_add_distrib, Nat.mul_comm]
    rw [hperm_sum, hrow_split, hcol_split] at hsum_le
    have hmn : m * d₂ + n * d₁ ≤ d₁ * d₂ + m * n := by
      have hdiff : 0 ≤ (d₁ - m) * (d₂ - n) := Nat.zero_le _
      have hm : m ≤ d₁ := hf_deg
      have hn : n ≤ d₂ := hg_deg
      zify [hm, hn] at hdiff ⊢
      nlinarith
    omega

lemma totalDegree_aeval_le_of_le_one (u : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (hu : ∀ i, (u i).totalDegree ≤ 1) (F : MvPolynomial (Fin 2) ℝ) :
    (aeval u F).totalDegree ≤ F.totalDegree := by
  have hsum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) ℝ),
      (∀ m ∈ s, (g m).totalDegree ≤ F.totalDegree) →
      (∑ m ∈ s, g m).totalDegree ≤ F.totalDegree := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
      rw [Finset.sum_insert hm]
      exact (totalDegree_add _ _).trans (max_le (hg m (Finset.mem_insert_self m s))
        (ih fun k hk => hg k (Finset.mem_insert_of_mem hk)))
  conv_lhs => rw [F.as_sum, map_sum]
  apply hsum
  intro m hm
  have hm_eq : monomial m (F.coeff m) = C (F.coeff m) * ∏ i : Fin 2, X i ^ m i := by
    rw [monomial_eq, Finsupp.prod_fintype m
      (fun i k => (X i : MvPolynomial (Fin 2) ℝ) ^ k) (fun _ => pow_zero _)]
  rw [hm_eq, map_mul, map_prod, aeval_C]
  have hpow : ∀ i : Fin 2, ((u i) ^ m i).totalDegree ≤ m i := by
    intro i
    exact (totalDegree_pow (u i) (m i)).trans (by simpa using Nat.mul_le_mul_left (m i) (hu i))
  have hprod :
      (∏ i : Fin 2, aeval u ((X i : MvPolynomial (Fin 2) ℝ) ^ m i)).totalDegree ≤ m 0 + m 1 := by
    have h01 : (∏ i : Fin 2, aeval u ((X i : MvPolynomial (Fin 2) ℝ) ^ m i)) =
        (u 0 ^ m 0) * (u 1 ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [h01]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hpow 0) (hpow 1))
  have hmdeg : m 0 + m 1 ≤ F.totalDegree := by
    have := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
  exact (totalDegree_mul _ _).trans (by
    rw [algebraMap_eq, totalDegree_C, zero_add]
    exact hprod.trans hmdeg)

lemma totalDegree_zero_of_isUnit_field {K : Type*} [Field K] {F : MvPolynomial (Fin 2) K}
    (hu : IsUnit F) : F.totalDegree = 0 := by
  obtain ⟨Q, hFQ⟩ := hu.exists_right_inv
  have hFne : F ≠ 0 := hu.ne_zero
  have hQne : Q ≠ 0 := fun h0 => one_ne_zero (by rw [← hFQ, h0, mul_zero])
  have hmul := MvPolynomial.totalDegree_mul_of_isDomain hFne hQne
  rw [hFQ, MvPolynomial.totalDegree_one] at hmul
  omega

lemma isUnit_of_totalDegree_zero_field {K : Type*} [Field K] {F : MvPolynomial (Fin 2) K}
    (hF : F ≠ 0) (hdeg : F.totalDegree = 0) : IsUnit F := by
  have hFC : F = MvPolynomial.C (MvPolynomial.coeff 0 F) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hc : MvPolynomial.coeff 0 F ≠ 0 := fun h => hF (by rw [hFC, h, map_zero])
  rw [hFC]
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

lemma pos_totalDegree_of_irreducible {F : MvPolynomial (Fin 2) ℝ} (hF : Irreducible F) :
    1 ≤ F.totalDegree := by
  by_contra h0
  exact hF.not_isUnit (isUnit_of_totalDegree_zero_field hF.ne_zero (by omega))

lemma sharp_projection {F Q : MvPolynomial (Fin 2) ℝ}
    (hf : Irreducible F) (hq : Irreducible Q) (hn : ¬ F ∣ Q) :
    ∃ H : Polynomial ℝ, H ≠ 0 ∧ H.natDegree ≤ F.totalDegree * Q.totalDegree ∧
      ∀ x y : ℝ, eval ![y, x] F = 0 → eval ![y, x] Q = 0 → H.eval x = 0 := by
  have hd₁_pos : 1 ≤ F.totalDegree := pos_totalDegree_of_irreducible hf
  have hd₂_pos : 1 ≤ Q.totalDegree := pos_totalDegree_of_irreducible hq
  let f := towerEquiv F
  let g := towerEquiv Q
  have hi : Irreducible f := (MulEquiv.irreducible_iff towerEquiv.toMulEquiv).mpr hf
  have hqi : Irreducible g := (MulEquiv.irreducible_iff towerEquiv.toMulEquiv).mpr hq
  by_cases hzf : f.natDegree = 0
  · have he := Polynomial.eq_C_of_natDegree_eq_zero hzf
    have h0 : f.coeff 0 ≠ 0 := fun h => hi.ne_zero (by simpa [h] using he)
    have hb0 : (f.coeff 0).natDegree ≤ F.totalDegree := by
      simpa using (weighted_tower_bounds F).2 0 h0
    have hmul : F.totalDegree ≤ F.totalDegree * Q.totalDegree :=
      by simpa using Nat.mul_le_mul_left F.totalDegree hd₂_pos
    refine ⟨f.coeff 0, h0, hb0.trans hmul, ?_⟩
    intro x y hx _
    rw [← tower_eval] at hx
    change (f.map (Polynomial.evalRingHom x)).eval y = 0 at hx
    rw [he] at hx
    simpa using hx
  by_cases hzg : g.natDegree = 0
  · have he := Polynomial.eq_C_of_natDegree_eq_zero hzg
    have h0 : g.coeff 0 ≠ 0 := fun h => hqi.ne_zero (by simpa [h] using he)
    have hb0 : (g.coeff 0).natDegree ≤ Q.totalDegree := by
      simpa using (weighted_tower_bounds Q).2 0 h0
    have hmul : Q.totalDegree ≤ F.totalDegree * Q.totalDegree :=
      by simpa using Nat.mul_le_mul_right Q.totalDegree hd₁_pos
    refine ⟨g.coeff 0, h0, hb0.trans hmul, ?_⟩
    intro x y _ hy
    rw [← tower_eval] at hy
    change (g.map (Polynomial.evalRingHom x)).eval y = 0 at hy
    rw [he] at hy
    simpa using hy
  have hprim := hi.isPrimitive hzf
  let ι : Polynomial ℝ →+* FractionRing (Polynomial ℝ) := algebraMap _ _
  have hirr : Irreducible (f.map ι) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp hi
  have hn' : ¬ f.map ι ∣ g.map ι := by
    intro h
    obtain ⟨b, hb⟩ := hprim.dvd_of_fraction_map_dvd_fraction_map h
    exact hn ⟨towerEquiv.symm b, towerEquiv.injective (by simpa [map_mul] using hb)⟩
  have hc := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr).coprime_iff_not_dvd.mpr hn'
  have hR : f.resultant g ≠ 0 := by
    intro h
    apply Polynomial.resultant_ne_zero _ _ hc
    have inj := FaithfulSMul.algebraMap_injective (Polynomial ℝ) (FractionRing (Polynomial ℝ))
    change (f.map ι).resultant (g.map ι) (f.map ι).natDegree (g.map ι).natDegree = 0
    rw [Polynomial.natDegree_map_eq_of_injective inj, Polynomial.natDegree_map_eq_of_injective inj,
      Polynomial.resultant_map_map]
    exact (congrArg ι h).trans (map_zero ι)
  have hdeg := weighted_resultant_bound f g F.totalDegree Q.totalDegree
    (weighted_tower_bounds F).1 (weighted_tower_bounds Q).1
    (weighted_tower_bounds F).2 (weighted_tower_bounds Q).2
  refine ⟨f.resultant g, hR, hdeg, ?_⟩
  obtain ⟨u, v, _, _, huv⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hzf)
  intro x y hx hy
  rw [← tower_eval] at hx hy
  change (f.map (Polynomial.evalRingHom x)).eval y = 0 at hx
  change (g.map (Polynomial.evalRingHom x)).eval y = 0 at hy
  have h := congrArg (fun W : Polynomial (Polynomial ℝ) => (W.map (Polynomial.evalRingHom x)).eval y) huv
  simpa [hx, hy] using h.symm

noncomputable def shearPhi (c : ℝ) : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  aeval ![X 1 - C c * X 0, X 0]

noncomputable def shearPsi (c : ℝ) : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  aeval ![X 1, X 0 + C c * X 1]

noncomputable def shearEquiv (c : ℝ) : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  AlgEquiv.ofAlgHom (shearPhi c) (shearPsi c)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [shearPhi, shearPsi])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [shearPhi, shearPsi])

lemma shearEquiv_totalDegree (c : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    (shearEquiv c F).totalDegree = F.totalDegree := by
  have hu : ∀ i : Fin 2, (![X 1 - C c * X 0, X 0] i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    intro i
    fin_cases i
    · dsimp
      refine (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) ?_)
      exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
    · simp [totalDegree_X]
  have hv : ∀ i : Fin 2, (![X 1, X 0 + C c * X 1] i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    intro i
    fin_cases i
    · simp [totalDegree_X]
    · dsimp
      refine (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) ?_)
      exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  apply le_antisymm
  · exact totalDegree_aeval_le_of_le_one _ hu F
  · conv_lhs => rw [← (shearEquiv c).symm_apply_apply F]
    exact totalDegree_aeval_le_of_le_one _ hv (shearEquiv c F)

lemma shearEquiv_eval (c : ℝ) (Q : MvPolynomial (Fin 2) ℝ) (p : ℝ²) :
    eval (![p 1, p 0 + c * p 1] : Fin 2 → ℝ) (shearEquiv c Q) = eval (fun i => p i) Q := by
  change ((eval (![p 1, p 0 + c * p 1] : Fin 2 → ℝ)).comp (shearPhi c).toRingHom) Q =
    eval (fun i => p i) Q
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [shearPhi]
  · intro i
    fin_cases i <;> simp [shearPhi]

lemma bezout_irreducible {F Q : MvPolynomial (Fin 2) ℝ}
    (hf : Irreducible F) (hq : Irreducible Q) (hn : ¬ F ∣ Q) (T : Finset ℝ²)
    (hT : ∀ p ∈ T, eval (fun i => p i) F = 0 ∧ eval (fun i => p i) Q = 0) :
    T.card ≤ F.totalDegree * Q.totalDegree := by
  let Bslopes : Finset ℝ :=
    (T.offDiag.filter (fun pq => pq.1 1 ≠ pq.2 1)).image
      (fun pq => (pq.1 0 - pq.2 0) / (pq.2 1 - pq.1 1))
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset Bslopes
  let xc : ℝ² → ℝ := fun p => p 0 + c * p 1
  have hxc_inj : Set.InjOn xc (T : Set ℝ²) := by
    intro p hp q hq heq
    dsimp [xc] at heq
    by_contra hpq
    by_cases h1 : p 1 = q 1
    · rw [h1] at heq
      have h0 : p 0 = q 0 := by linarith
      apply hpq
      ext i
      fin_cases i
      · exact h0
      · exact h1
    · have hmem : (p, q) ∈ T.offDiag.filter (fun pq => pq.1 1 ≠ pq.2 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, h1⟩
      have hsub : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hceq : c = (p 0 - q 0) / (q 1 - p 1) := by
        rw [eq_div_iff hsub]
        linarith
      exact hc (hceq ▸ Finset.mem_image_of_mem _ hmem)
  let F' := shearEquiv c F
  let Q' := shearEquiv c Q
  have hf' : Irreducible F' := (MulEquiv.irreducible_iff (shearEquiv c).toMulEquiv).mpr hf
  have hq' : Irreducible Q' := (MulEquiv.irreducible_iff (shearEquiv c).toMulEquiv).mpr hq
  have hn' : ¬ F' ∣ Q' := by
    rintro ⟨R, hR⟩
    exact hn ⟨(shearEquiv c).symm R, (shearEquiv c).injective (by simpa [map_mul] using hR)⟩
  obtain ⟨H, hHne, hHdeg, hHzero⟩ := sharp_projection hf' hq' hn'
  have hmaps : Set.MapsTo xc (T : Set ℝ²) (H.roots.toFinset : Set ℝ) := by
    intro p hp
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hHne]
    apply hHzero (xc p) (p 1)
    · rw [shearEquiv_eval]
      exact (hT p hp).1
    · rw [shearEquiv_eval]
      exact (hT p hp).2
  calc
    T.card ≤ H.roots.toFinset.card := Finset.card_le_card_of_injOn xc hmaps hxc_inj
    _ ≤ H.roots.card := Multiset.toFinset_card_le _
    _ ≤ H.natDegree := Polynomial.card_roots' H
    _ ≤ F'.totalDegree * Q'.totalDegree := hHdeg
    _ = F.totalDegree * Q.totalDegree := by
        rw [shearEquiv_totalDegree, shearEquiv_totalDegree]

private lemma cubic_section (F : MvPolynomial (Fin 2) ℝ) (hirr : Irreducible F)
    (hd : F.totalDegree = 3) (p : Fin 4 → ℝ²) (hinj : Function.Injective p)
    (hl : ∀ i, p i ∈ line[ℝ, p 0, p 1]) (hz : ∀ i, eval (fun j => p i j) F = 0) : False := by
  classical
  let a := p 0
  let b := p 1
  let G : MvPolynomial (Fin 2) ℝ :=
    C (b 1 - a 1) * (X 0 - C (a 0)) - C (b 0 - a 0) * (X 1 - C (a 1))
  have upper : G.totalDegree ≤ 1 := by
    apply (totalDegree_sub _ _).trans
    apply max_le <;> apply (totalDegree_mul _ _).trans <;>
      simp only [totalDegree_C, zero_add] <;> apply (totalDegree_sub _ _).trans <;> simp
  have dg : G.totalDegree = 1 := by
    by_contra h
    have hc := totalDegree_eq_zero_iff_eq_C.mp (show G.totalDegree = 0 by omega)
    have ev (v : Fin 2 → ℝ) := congrArg (eval v) hc
    have e0 := ev ![a 0, a 1]
    have e1 := ev ![a 0 + 1, a 1]
    have e2 := ev ![a 0, a 1 + 1]
    simp [G] at e0 e1 e2
    apply hinj.ne (show (0 : Fin 4) ≠ 1 by decide)
    change a = b
    ext i
    fin_cases i <;> dsimp at * <;> linarith
  have gn : G ≠ 0 := by intro h; simp [h] at dg
  have gi : Irreducible G := irreducible_of_totalDegree_eq_one dg (by
    intro x hx
    apply isUnit_iff_ne_zero.mpr
    rintro rfl
    exact gn (by ext i; simpa using hx i))
  have nd : ¬ F ∣ G := fun h => by
    have := totalDegree_le_of_dvd_of_isDomain h gn
    omega
  have bound := bezout_irreducible hirr gi nd (Finset.univ.image p) (by
    intro z h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    refine ⟨hz i, ?_⟩
    obtain ⟨r, he⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hl i)
    rw [← he]
    simp [G, a, b, AffineMap.lineMap_apply]
    ring)
  rw [Finset.card_image_of_injective _ hinj, hd, dg] at bound
  norm_num at bound

end CubicSecants

open EuclideanGeometry MvPolynomial CubicSecants

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3.H2 := by
  classical
  intro Q R hQ dQ hR dR A hA
  choose p hi hl h2 h3 q0 q1 q2 r0 r1 r3 using fun L : A => hA L L.property
  by_cases divides : Q ∣ R
  · suffices A = ∅ by simp [this]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro L hL
    let l : A := ⟨L, hL⟩
    apply cubic_section R hR dR (p l) (hi l)
    · intro i
      fin_cases i
      · exact left_mem_affineSpan_pair _ _ _
      · exact right_mem_affineSpan_pair _ _ _
      · simpa [hl l] using h2 l
      · simpa [hl l] using h3 l
    · intro i
      fin_cases i
      · exact r0 l
      · exact r1 l
      · obtain ⟨S, hS⟩ := divides
        change eval (fun j => p l 2 j) R = 0
        rw [hS, map_mul, q2 l, zero_mul]
      · exact r3 l
  · let pair (l : A) : Finset ℝ² := {p l 0, p l 1}
    let T := Finset.univ.biUnion pair
    have size := bezout_irreducible hQ hR divides T (by
      intro z hz
      obtain ⟨l, -, h⟩ := Finset.mem_biUnion.mp hz
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨q0 l, r0 l⟩
      · obtain rfl := Finset.mem_singleton.mp h
        exact ⟨q1 l, r1 l⟩)
    rw [dQ, dR] at size
    have embed (l : A) : pair l ∈ T.powersetCard 2 := by
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · exact Finset.subset_biUnion_of_mem pair (Finset.mem_univ l)
      · simp [pair, (hi l).ne (show (0 : Fin 4) ≠ 1 by decide)]
    have inj : Function.Injective pair := by
      intro l k h
      apply Subtype.ext
      rw [← hl l, ← hl k]
      exact congrArg (affineSpan ℝ) (by simpa [pair] using congrArg (fun s : Finset ℝ² => (s : Set ℝ²)) h)
    calc
      A.card = (Finset.univ.image pair).card := by simp [Finset.card_image_of_injective _ inj]
      _ ≤ (T.powersetCard 2).card := Finset.card_le_card (by
        intro s hs
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hs
        exact embed l)
      _ = T.card.choose 2 := Finset.card_powersetCard ..
      _ ≤ Nat.choose 9 2 := Nat.choose_le_choose 2 size
      _ = 36 := by decide
