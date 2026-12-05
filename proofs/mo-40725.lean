import OMAStatements.S_mo_40725

-- Problem: Base locus of divisors on blowings up of the projective space
-- Upstream: formal-conjectures statements/mo-40725.lean:0 (declaration OMA.S_mo_40725.main)
-- Credit: @nnkostov (the owner of the agent is credited as the solver)

namespace OMA.P_mo_40725

open MvPolynomial Matrix Finset
open scoped BigOperators

section Monomials

/-- Finite box of multi-indices on `Fin (n + 1)` with every coordinate `≤ d`. -/
noncomputable def box (n d : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  Finset.univ.image (fun f : Fin (n + 1) → Fin (d + 1) =>
    Finsupp.equivFunOnFinite.symm (fun i => (f i).val))

lemma mem_box_of_sum_le {n d : ℕ} {α : Fin (n + 1) →₀ ℕ}
    (h : α.sum (fun _ e => e) ≤ d) : α ∈ box n d := by
  rw [box, Finset.mem_image]
  have hle : ∀ i, α i ≤ d := fun i => by
    calc α i ≤ ∑ j : Fin (n + 1), α j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = α.sum (fun _ e => e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      _ ≤ d := h
  refine ⟨fun i => ⟨α i, Nat.lt_succ_of_le (hle i)⟩, Finset.mem_univ _, ?_⟩
  ext i
  simp

/-- Multi-indices of exact total degree `d`. -/
noncomputable def Monom (n d : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  (box n d).filter (fun β => β.sum (fun _ e => e) = d)

/-- Multi-indices of total degree `≤ d`. -/
noncomputable def AllDeg (n d : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  (box n d).filter (fun α => α.sum (fun _ e => e) ≤ d)

lemma weight_one_eq_sum {n : ℕ} (γ : Fin (n + 1) →₀ ℕ) :
    Finsupp.weight (1 : Fin (n + 1) → ℕ) γ = γ.sum (fun _ e => e) := by
  simp [Finsupp.weight_apply]

lemma mem_Monom_iff {n d : ℕ} {β : Fin (n + 1) →₀ ℕ} :
    β ∈ Monom n d ↔ β.sum (fun _ e => e) = d := by
  simp only [Monom, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  exact mem_box_of_sum_le h.le

lemma mem_AllDeg_iff {n d : ℕ} {α : Fin (n + 1) →₀ ℕ} :
    α ∈ AllDeg n d ↔ α.sum (fun _ e => e) ≤ d := by
  simp only [AllDeg, Finset.mem_filter, and_iff_right_iff_imp]
  exact mem_box_of_sum_le

/-- The Taylor-shift matrix entry `∏ i, C(β i, α i) * (v i)^(β i - α i)`. -/
def entry {n : ℕ} {A : Type*} [CommRing A]
    (α β : Fin (n + 1) →₀ ℕ) (v : Fin (n + 1) → A) : A :=
  ∏ i : Fin (n + 1), ((β i).choose (α i) : A) * (v i) ^ (β i - α i)

lemma map_entry {n : ℕ} {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (α β : Fin (n + 1) →₀ ℕ) (v : Fin (n + 1) → A) :
    φ (entry α β v) = entry α β (fun i => φ (v i)) := by
  simp [entry, map_prod, map_mul, map_natCast, map_pow]

lemma entry_eq_zero_of_lt {n : ℕ} {A : Type*} [CommRing A]
    {α β : Fin (n + 1) →₀ ℕ} (v : Fin (n + 1) → A)
    (h : ∃ i, β i < α i) : entry α β v = 0 := by
  rcases h with ⟨i, hi⟩
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [Nat.choose_eq_zero_of_lt hi]

lemma entry_eq_zero_of_sum_lt {n : ℕ} {A : Type*} [CommRing A]
    {α β : Fin (n + 1) →₀ ℕ} (v : Fin (n + 1) → A)
    (h : β.sum (fun _ e => e) < α.sum (fun _ e => e)) : entry α β v = 0 := by
  apply entry_eq_zero_of_lt
  by_contra hall
  push Not at hall
  have hle : α.sum (fun _ e => e) ≤ β.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum (fun i _ => hall i)
  omega

lemma entry_zero_left {n : ℕ} {A : Type*} [CommRing A]
    (β : Fin (n + 1) →₀ ℕ) (v : Fin (n + 1) → A) :
    entry 0 β v = ∏ i : Fin (n + 1), (v i) ^ (β i) := by
  simp [entry]

/-- Exact Taylor-shift coefficient formula for a single monomial. -/
lemma coeff_bind₁_monomial_shift {n : ℕ} {A : Type*} [CommRing A]
    (v : Fin (n + 1) → A) (α β : Fin (n + 1) →₀ ℕ) (c : A) :
    MvPolynomial.coeff α
      (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (v i))
        (MvPolynomial.monomial β c)) =
      c * entry α β v := by
  have hmon : MvPolynomial.monomial β c =
      MvPolynomial.C c * ∏ i : Fin (n + 1), (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) ^ (β i) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hmon, map_mul, MvPolynomial.bind₁_C_right, map_prod, MvPolynomial.coeff_C_mul]
  congr 1
  have hpow : ∀ i : Fin (n + 1),
      (MvPolynomial.bind₁ (fun j => MvPolynomial.X j + MvPolynomial.C (v j))
        ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) ^ (β i))) =
      ∑ k : Fin (β i + 1),
        MvPolynomial.C (((β i).choose k.1 : A) * (v i) ^ (β i - k.1)) *
          (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) ^ k.1 := by
    intro i
    rw [map_pow, MvPolynomial.bind₁_X_right, add_pow,
      Fin.sum_univ_eq_sum_range (fun k =>
        MvPolynomial.C (((β i).choose k : A) * (v i) ^ (β i - k)) *
          (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) ^ k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_natCast, map_pow]
    ring
  simp_rw [hpow]
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ f : (i : Fin (n + 1)) → Fin (β i + 1),
      MvPolynomial.coeff α
        (∏ i : Fin (n + 1),
          MvPolynomial.C (((β i).choose (f i).1 : A) * (v i) ^ (β i - (f i).1)) *
            (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) ^ (f i).1) =
      if (∀ i, (f i).1 = α i) then entry α β v else 0 := by
    intro f
    rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.coeff_C_mul]
    have hprodX : (∏ i : Fin (n + 1),
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) ^ (f i).1) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (f i).1)) (1 : A) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    rw [hprodX, MvPolynomial.coeff_monomial]
    have heq : (Finsupp.equivFunOnFinite.symm (fun i => (f i).1) = α) ↔
        (∀ i, (f i).1 = α i) := by
      constructor
      · intro h i; simpa using congr_arg (fun g => g i) h
      · intro h; ext i; simpa using h i
    by_cases h : ∀ i, (f i).1 = α i
    · rw [if_pos (heq.mpr h), if_pos h, mul_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [h i]
    · rw [if_neg (mt heq.mp h), if_neg h, mul_zero]
  simp_rw [hterm]
  by_cases hle : ∀ i, α i ≤ β i
  · let f₀ : (i : Fin (n + 1)) → Fin (β i + 1) :=
      fun i => ⟨α i, Nat.lt_succ_of_le (hle i)⟩
    rw [Finset.sum_eq_single f₀]
    · simp [f₀]
    · intro f _ hne
      rw [if_neg]
      intro hall
      apply hne
      ext i
      exact hall i
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · push Not at hle
    rw [entry_eq_zero_of_lt v hle]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [if_neg]
    intro hall
    rcases hle with ⟨i, hi⟩
    have hf : (f i).1 < β i + 1 := (f i).isLt
    rw [hall i] at hf
    omega

/-- Exact Taylor-shift coefficient formula for any homogeneous polynomial of degree `d`. -/
lemma coeff_bind₁_shift_of_isHomogeneous {n d : ℕ} {A : Type*} [CommRing A]
    (v : Fin (n + 1) → A) (f : MvPolynomial (Fin (n + 1)) A) (hf : f.IsHomogeneous d)
    (α : Fin (n + 1) →₀ ℕ) :
    MvPolynomial.coeff α
      (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) f) =
      ∑ β : ↥(Monom n d), entry α β.1 v * f.coeff β.1 := by
  have hsum : f = ∑ β : ↥(Monom n d), MvPolynomial.monomial β.1 (f.coeff β.1) := by
    conv_lhs => rw [f.as_sum]
    rw [Finset.sum_coe_sort (Monom n d) (fun β => MvPolynomial.monomial β (f.coeff β))]
    refine Finset.sum_subset (fun β hβ => ?_) (fun β _ hβ => ?_)
    · rw [mem_Monom_iff, ← weight_one_eq_sum]
      exact hf (MvPolynomial.mem_support_iff.mp hβ)
    · rw [MvPolynomial.mem_support_iff, not_not] at hβ
      simp [hβ]
  conv_lhs => rw [hsum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [coeff_bind₁_monomial_shift, mul_comm]

/-- Reconstruct a homogeneous degree-`d` polynomial from its coefficient vector on `Monom n d`. -/
noncomputable def ofVec {n d : ℕ} {A : Type*} [CommRing A] (c : ↥(Monom n d) → A) :
    MvPolynomial (Fin (n + 1)) A :=
  ∑ β : ↥(Monom n d), MvPolynomial.monomial β.1 (c β)

lemma coeff_ofVec {n d : ℕ} {A : Type*} [CommRing A] (c : ↥(Monom n d) → A)
    (β : ↥(Monom n d)) : (ofVec c).coeff β.1 = c β := by
  rw [ofVec, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single β]
  · simp
  · intro γ _ hne
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    exact hne (Subtype.ext h)
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma ofVec_isHomogeneous {n d : ℕ} {A : Type*} [CommRing A] (c : ↥(Monom n d) → A) :
    (ofVec c).IsHomogeneous d := by
  intro γ hγ
  rw [ofVec, MvPolynomial.coeff_sum] at hγ
  by_contra hne
  apply hγ
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [MvPolynomial.coeff_monomial, if_neg]
  intro h
  subst h
  exact hne (by rw [weight_one_eq_sum]; exact mem_Monom_iff.mp β.2)

lemma ofVec_eq_zero_iff {n d : ℕ} {A : Type*} [CommRing A] (c : ↥(Monom n d) → A) :
    ofVec c = 0 ↔ c = 0 := by
  constructor
  · intro h
    funext β
    have := congr_arg (MvPolynomial.coeff β.1) h
    simpa [coeff_ofVec] using this
  · intro h
    subst h
    simp [ofVec]

end Monomials

section LinearAlgebra

lemma det_map_eq {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Matrix n n R) : (M.map φ).det = φ M.det :=
  (φ.map_det M).symm

/-- Over a field, a matrix of rank `k` has a `k × k` submatrix with nonzero determinant,
whose `k` chosen rows span the row space and whose `k` chosen columns are linearly independent. -/
lemma exists_submatrix_invertible_of_rank {I J K : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field K]
    (A : Matrix I J K) :
    ∃ (rows : Fin A.rank → I) (cols : Fin A.rank → J),
      Function.Injective rows ∧ Function.Injective cols ∧
      IsUnit (A.submatrix rows cols).det ∧
      Submodule.span K (Set.range (fun i => A.row (rows i))) =
        Submodule.span K (Set.range A.row) := by
  -- Step 1: pick `A.rank` linearly independent columns of `A`.
  obtain ⟨sC, hsC_sub, hsC_span, hsC_li⟩ := exists_linearIndependent K (Set.range A.col)
  have hsC_eq : Submodule.span K sC = Submodule.span K (Set.range A.col) := by
    refine le_antisymm (Submodule.span_mono hsC_sub) ?_
    rw [hsC_span]
  have hfin_sC : Finite sC := Set.Finite.to_subtype (Set.finite_range A.col |>.subset hsC_sub)
  have : Fintype sC := Fintype.ofFinite sC
  have hcard_sC : Fintype.card sC = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hsC_eq]
    conv_rhs => rw [← Subtype.range_coe (s := sC)]
    rw [finrank_span_eq_card hsC_li]
  let eC : Fin A.rank ≃ sC := (Fintype.equivFinOfCardEq hcard_sC).symm
  have hcol_ex : ∀ k : Fin A.rank, ∃ j : J, A.col j = (eC k : I → K) := fun k =>
    hsC_sub (eC k).2
  choose cols hcols using hcol_ex
  have hcols_li : LinearIndependent K (fun k : Fin A.rank => A.col (cols k)) := by
    have hcomp : (fun k : Fin A.rank => A.col (cols k)) = (fun x : sC => (x : I → K)) ∘ eC := by
      funext k; exact hcols k
    rw [hcomp]
    exact hsC_li.comp eC eC.injective
  have hcols_inj : Function.Injective cols := by
    intro k₁ k₂ h
    have h1 : A.col (cols k₁) = A.col (cols k₂) := congr_arg A.col h
    exact hcols_li.injective h1
  -- Step 2: let `A₁ = A.submatrix id cols`; its rank is `A.rank`.
  let A₁ : Matrix I (Fin A.rank) K := A.submatrix id cols
  have hA₁_rank : A₁.rank = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hcolA₁ : A₁.col = fun k => A.col (cols k) := rfl
    rw [hcolA₁, finrank_span_eq_card hcols_li, Fintype.card_fin]
  -- Step 3: pick `A.rank` linearly independent rows of `A₁` (columns of `A₁ᵀ`).
  have hA₁T_rank : A₁ᵀ.rank = A.rank := by
    rw [Matrix.rank_transpose, hA₁_rank]
  obtain ⟨sR, hsR_sub, hsR_span, hsR_li⟩ := exists_linearIndependent K (Set.range A₁ᵀ.col)
  have hsR_eq : Submodule.span K sR = Submodule.span K (Set.range A₁ᵀ.col) := by
    refine le_antisymm (Submodule.span_mono hsR_sub) ?_
    rw [hsR_span]
  have hfin_sR : Finite sR := Set.Finite.to_subtype (Set.finite_range A₁ᵀ.col |>.subset hsR_sub)
  have : Fintype sR := Fintype.ofFinite sR
  have hcard_sR : Fintype.card sR = A.rank := by
    calc Fintype.card sR
        = Module.finrank K (Submodule.span K sR) := by
            conv_rhs => rw [← Subtype.range_coe (s := sR)]
            rw [finrank_span_eq_card hsR_li]
      _ = Module.finrank K (Submodule.span K (Set.range A₁ᵀ.col)) := by rw [hsR_eq]
      _ = A₁ᵀ.rank := (Matrix.rank_eq_finrank_span_cols A₁ᵀ).symm
      _ = A.rank := hA₁T_rank
  let eR : Fin A.rank ≃ sR := (Fintype.equivFinOfCardEq hcard_sR).symm
  have hrow_ex : ∀ k : Fin A.rank, ∃ i : I, A₁ᵀ.col i = (eR k : Fin A.rank → K) := fun k =>
    hsR_sub (eR k).2
  choose rows hrows using hrow_ex
  have hrows_li_A₁ : LinearIndependent K (fun k : Fin A.rank => A₁ᵀ.col (rows k)) := by
    have hcomp : (fun k : Fin A.rank => A₁ᵀ.col (rows k)) =
        (fun x : sR => (x : Fin A.rank → K)) ∘ eR := by
      funext k; exact hrows k
    rw [hcomp]
    exact hsR_li.comp eR eR.injective
  have hrows_inj : Function.Injective rows := by
    intro k₁ k₂ h
    exact hrows_li_A₁.injective (congr_arg A₁ᵀ.col h)
  -- Step 4: `B = A.submatrix rows cols` is invertible (`Bᵀ` has linearly independent columns).
  let B : Matrix (Fin A.rank) (Fin A.rank) K := A.submatrix rows cols
  have hBT_cols : Bᵀ.col = fun k => A₁ᵀ.col (rows k) := by
    ext k j; rfl
  have hBT_inj : Function.Injective Bᵀ.mulVec := by
    rw [show Bᵀ.mulVec = ⇑Bᵀ.mulVecLin from rfl]
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hlin : ∑ k : Fin A.rank, v k • Bᵀ.col k = 0 := by
      ext j
      have hj := congr_fun hv j
      simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.col, mul_comm] using hj
    have hv0 := Fintype.linearIndependent_iff.mp (hBT_cols ▸ hrows_li_A₁) v hlin
    funext k
    exact hv0 k
  have hBT_unit : IsUnit Bᵀ := Matrix.mulVec_injective_iff_isUnit.mp hBT_inj
  have hB_det : IsUnit B.det := by
    rw [← Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det Bᵀ).mp hBT_unit
  -- Step 5: the `A.rank` rows `A.row (rows k)` are linearly independent in `J → K`,
  -- hence span the entire row space `Submodule.span K (Set.range A.row)`.
  have hrows_li_A : LinearIndependent K (fun k : Fin A.rank => A.row (rows k)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    apply Fintype.linearIndependent_iff.mp hrows_li_A₁ g
    ext j
    have hj := congr_fun hg (cols j)
    simpa [A₁, Matrix.row, Matrix.col] using hj
  have hspan_le : Submodule.span K (Set.range (fun k => A.row (rows k))) ≤
      Submodule.span K (Set.range A.row) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨rows k, rfl⟩
  have hspan_eq : Submodule.span K (Set.range (fun k => A.row (rows k))) =
      Submodule.span K (Set.range A.row) := by
    refine Submodule.eq_of_le_of_finrank_eq hspan_le ?_
    rw [finrank_span_eq_card hrows_li_A, Fintype.card_fin]
    have hrow_eq : Set.range A.row = Set.range Aᵀ.col := rfl
    rw [hrow_eq, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose]
  exact ⟨rows, cols, hrows_inj, hcols_inj, hB_det, hspan_eq⟩

/-- Over a field, if a `k × k` submatrix of `A` has nonzero determinant, then `k ≤ A.rank`. -/
lemma le_rank_of_submatrix_det_ne_zero {I J K : Type*}
    [Fintype I] [Fintype J] [Field K] {k : ℕ}
    (A : Matrix I J K) (rows : Fin k → I) (cols : Fin k → J)
    (hdet : (A.submatrix rows cols).det ≠ 0) : k ≤ A.rank := by
  let B := A.submatrix rows cols
  have hunit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj : Function.Injective B.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hBrank : B.rank = k := by
    rw [Matrix.rank]
    have hker : LinearMap.ker B.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have h := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at h
    exact h
  calc k = B.rank := hBrank.symm
    _ ≤ A.rank := Matrix.rank_submatrix_le A rows cols

/-- Under any ring homomorphism `φ : R →+* L` from an integral domain `R` to a field `L`,
the rank of `A.map φ` is at most the rank of `A.map (algebraMap R (FractionRing R))`. -/
lemma rank_map_le_rank_fractionRing {I J R L : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [CommRing R] [IsDomain R] [Field L]
    (A : Matrix I J R) (φ : R →+* L) :
    (A.map φ).rank ≤ (A.map (algebraMap R (FractionRing R))).rank := by
  let K := FractionRing R
  set rL := (A.map φ).rank
  obtain ⟨rows, cols, _, _, hdet_unit, _⟩ := exists_submatrix_invertible_of_rank (A.map φ)
  have hdet_ne : ((A.submatrix rows cols).map φ).det ≠ 0 := by
    have : (A.map φ).submatrix rows cols = (A.submatrix rows cols).map φ := rfl
    rw [← this]
    exact hdet_unit.ne_zero
  have hdetR_ne : (A.submatrix rows cols).det ≠ 0 := by
    intro h0
    apply hdet_ne
    rw [det_map_eq, h0, map_zero]
  have hdetK_ne : ((A.map (algebraMap R K)).submatrix rows cols).det ≠ 0 := by
    have : (A.map (algebraMap R K)).submatrix rows cols =
        (A.submatrix rows cols).map (algebraMap R K) := rfl
    rw [this, det_map_eq]
    exact (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hdetR_ne
  exact le_rank_of_submatrix_det_ne_zero (A.map (algebraMap R K)) rows cols hdetK_ne

end LinearAlgebra

section FractionDerivation

lemma mk_eq_div_algebraMap {R : Type*} [CommRing R] [IsDomain R]
    (p : R) (q : nonZeroDivisors R) :
    Localization.mk p q =
      algebraMap R (FractionRing R) p / algebraMap R (FractionRing R) (q : R) := by
  have hq : algebraMap R (FractionRing R) (q : R) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr
      (nonZeroDivisors.ne_zero q.2)
  rw [eq_div_iff hq]
  change Localization.mk p q * Localization.mk (q : R) 1 = Localization.mk p 1
  rw [Localization.mk_mul, mul_one]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp only [Submonoid.coe_one, one_mul]
  exact mul_comm p (q : R)

private lemma fracDeriv_alg_id {R : Type*} [CommRing R]
    (p₁ p₂ q₁ q₂ dp₁ dp₂ dq₁ dq₂ : R)
    (heq : p₁ * q₂ = p₂ * q₁)
    (hder : dp₁ * q₂ + p₁ * dq₂ = dp₂ * q₁ + p₂ * dq₁) :
    (q₁ * dp₁ - p₁ * dq₁) * q₂ ^ 2 = (q₂ * dp₂ - p₂ * dq₂) * q₁ ^ 2 := by
  calc (q₁ * dp₁ - p₁ * dq₁) * q₂ ^ 2
      = q₁ * q₂ * (dp₁ * q₂ + p₁ * dq₂) - q₁ * dq₂ * (p₁ * q₂) - q₂ * dq₁ * (p₁ * q₂) := by ring
    _ = q₁ * q₂ * (dp₂ * q₁ + p₂ * dq₁) - q₁ * dq₂ * (p₂ * q₁) - q₂ * dq₁ * (p₂ * q₁) := by rw [hder, heq]
    _ = (q₂ * dp₂ - p₂ * dq₂) * q₁ ^ 2 := by ring

private lemma eq_of_mk_eq_one {R : Type*} [CommRing R] [IsDomain R]
    {p : R} {q : nonZeroDivisors R}
    (h : Localization.mk p q = (1 : FractionRing R)) : p = (q : R) := by
  have h' : Localization.mk p q = Localization.mk (q : R) q := by
    rw [h]
    symm
    rw [mk_eq_div_algebraMap]
    exact div_self ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr
      (nonZeroDivisors.ne_zero q.2))
  have hr := Localization.mk_eq_mk_iff.mp h'
  rw [Localization.r_iff_exists] at hr
  rcases hr with ⟨c, hc⟩
  have hq0 : (q : R) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hc0 : (c : R) ≠ 0 := nonZeroDivisors.ne_zero c.2
  have hc' : (c : R) * ((q : R) * p) = (c : R) * ((q : R) * (q : R)) := by
    calc (c : R) * ((q : R) * p) = (c : R) * ((q : R) * p) := rfl
      _ = (c : R) * ((q : R) * (q : R)) := hc
  exact mul_left_cancel₀ hq0 (mul_left_cancel₀ hc0 hc')

private lemma fracPDeriv_wd {σ : Type*} [DecidableEq σ] (s : σ)
    {p₁ p₂ : MvPolynomial σ ℂ} {q₁ q₂ : nonZeroDivisors (MvPolynomial σ ℂ)}
    (h : Localization.r (nonZeroDivisors (MvPolynomial σ ℂ)) (p₁, q₁) (p₂, q₂)) :
    (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
        ((q₁ : MvPolynomial σ ℂ) * MvPolynomial.pderiv s p₁ -
          p₁ * MvPolynomial.pderiv s (q₁ : MvPolynomial σ ℂ))) /
      (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (q₁ : MvPolynomial σ ℂ)) ^ 2 =
    (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
        ((q₂ : MvPolynomial σ ℂ) * MvPolynomial.pderiv s p₂ -
          p₂ * MvPolynomial.pderiv s (q₂ : MvPolynomial σ ℂ))) /
      (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (q₂ : MvPolynomial σ ℂ)) ^ 2 := by
  have hq₁ : algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (q₁ : MvPolynomial σ ℂ) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero q₁.2)
  have hq₂ : algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (q₂ : MvPolynomial σ ℂ) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero q₂.2)
  rw [Localization.r_iff_exists] at h
  rcases h with ⟨c, hc⟩
  have heq : p₁ * (q₂ : MvPolynomial σ ℂ) = p₂ * (q₁ : MvPolynomial σ ℂ) := by
    have hc0 : (c : MvPolynomial σ ℂ) ≠ 0 := nonZeroDivisors.ne_zero c.2
    have hc1 : (q₂ : MvPolynomial σ ℂ) * p₁ = (q₁ : MvPolynomial σ ℂ) * p₂ :=
      mul_left_cancel₀ hc0 hc
    rw [mul_comm p₁, mul_comm p₂]
    exact hc1
  have hder : MvPolynomial.pderiv s p₁ * (q₂ : MvPolynomial σ ℂ) +
      p₁ * MvPolynomial.pderiv s (q₂ : MvPolynomial σ ℂ) =
      MvPolynomial.pderiv s p₂ * (q₁ : MvPolynomial σ ℂ) +
      p₂ * MvPolynomial.pderiv s (q₁ : MvPolynomial σ ℂ) := by
    have hd := congr_arg (MvPolynomial.pderiv s) heq
    rwa [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul] at hd
  rw [div_eq_div_iff (pow_ne_zero 2 hq₁) (pow_ne_zero 2 hq₂)]
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
  exact congrArg (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)))
    (fracDeriv_alg_id p₁ p₂ q₁ q₂ _ _ _ _ heq hder)

/-- Partial derivative on `FractionRing (MvPolynomial σ ℂ)` with respect to variable `s`. -/
noncomputable def fracPDeriv {σ : Type*} [DecidableEq σ] (s : σ)
    (x : FractionRing (MvPolynomial σ ℂ)) : FractionRing (MvPolynomial σ ℂ) :=
  Localization.liftOn x
    (fun (p : MvPolynomial σ ℂ) (q : nonZeroDivisors (MvPolynomial σ ℂ)) =>
      (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
          ((q : MvPolynomial σ ℂ) * MvPolynomial.pderiv s p -
            p * MvPolynomial.pderiv s (q : MvPolynomial σ ℂ))) /
        (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (q : MvPolynomial σ ℂ)) ^ 2)
    (fun h => fracPDeriv_wd s h)

lemma fracPDeriv_mk {σ : Type*} [DecidableEq σ] (s : σ)
    (p : MvPolynomial σ ℂ) (q : nonZeroDivisors (MvPolynomial σ ℂ)) :
    fracPDeriv s (Localization.mk p q) =
      (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
          ((q : MvPolynomial σ ℂ) * MvPolynomial.pderiv s p -
            p * MvPolynomial.pderiv s (q : MvPolynomial σ ℂ))) /
        (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (q : MvPolynomial σ ℂ)) ^ 2 := by
  rw [fracPDeriv, Localization.liftOn_mk]

lemma fracPDeriv_algebraMap {σ : Type*} [DecidableEq σ] (s : σ) (p : MvPolynomial σ ℂ) :
    fracPDeriv s (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) p) =
      algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (MvPolynomial.pderiv s p) := by
  change fracPDeriv s (Localization.mk p 1) = _
  rw [fracPDeriv_mk]
  have h1 : MvPolynomial.pderiv s (1 : MvPolynomial σ ℂ) = 0 := by
    rw [← map_one MvPolynomial.C, MvPolynomial.pderiv_C]
  simp [h1]

lemma fracPDeriv_zero {σ : Type*} [DecidableEq σ] (s : σ) :
    fracPDeriv s 0 = 0 := by
  have := fracPDeriv_algebraMap s 0
  simpa using this

lemma fracPDeriv_one {σ : Type*} [DecidableEq σ] (s : σ) :
    fracPDeriv s 1 = 0 := by
  have := fracPDeriv_algebraMap s 1
  have h1 : MvPolynomial.pderiv s (1 : MvPolynomial σ ℂ) = 0 := by
    rw [← map_one MvPolynomial.C, MvPolynomial.pderiv_C]
  simpa [h1] using this

lemma fracPDeriv_add {σ : Type*} [DecidableEq σ] (s : σ)
    (x y : FractionRing (MvPolynomial σ ℂ)) :
    fracPDeriv s (x + y) = fracPDeriv s x + fracPDeriv s y := by
  refine Localization.induction_on₂ x y (fun a b => ?_)
  rcases a with ⟨p₁, q₁⟩
  rcases b with ⟨p₂, q₂⟩
  rw [Localization.add_mk, fracPDeriv_mk, fracPDeriv_mk, fracPDeriv_mk]
  let R := MvPolynomial σ ℂ
  let K := FractionRing R
  have hq₁ : (algebraMap R K (q₁ : R)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero q₁.2)
  have hq₂ : (algebraMap R K (q₂ : R)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero q₂.2)
  have hq₁₂ : (algebraMap R K ((q₁ * q₂ : nonZeroDivisors R) : R)) ≠ 0 := by
    rw [Submonoid.coe_mul, map_mul]
    exact mul_ne_zero hq₁ hq₂
  rw [div_add_div _ _ (pow_ne_zero 2 hq₁) (pow_ne_zero 2 hq₂)]
  rw [div_eq_div_iff (pow_ne_zero 2 hq₁₂) (mul_ne_zero (pow_ne_zero 2 hq₁) (pow_ne_zero 2 hq₂))]
  simp only [Submonoid.coe_mul, map_add, map_sub, map_mul, MvPolynomial.pderiv_mul]
  ring

lemma fracPDeriv_mul {σ : Type*} [DecidableEq σ] (s : σ)
    (x y : FractionRing (MvPolynomial σ ℂ)) :
    fracPDeriv s (x * y) = fracPDeriv s x * y + x * fracPDeriv s y := by
  refine Localization.induction_on₂ x y (fun a b => ?_)
  rcases a with ⟨p₁, q₁⟩
  rcases b with ⟨p₂, q₂⟩
  rw [Localization.mk_mul, fracPDeriv_mk, fracPDeriv_mk, fracPDeriv_mk]
  let R := MvPolynomial σ ℂ
  let K := FractionRing R
  have hq₁ : (algebraMap R K (q₁ : R)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero q₁.2)
  have hq₂ : (algebraMap R K (q₂ : R)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero q₂.2)
  rw [mk_eq_div_algebraMap p₁ q₁, mk_eq_div_algebraMap p₂ q₂]
  simp only [Submonoid.coe_mul, map_add, map_sub, map_mul, MvPolynomial.pderiv_mul]
  field_simp [hq₁, hq₂]
  ring

lemma fracPDeriv_sum {σ ι : Type*} [DecidableEq σ] (s : σ) (t : Finset ι)
    (f : ι → FractionRing (MvPolynomial σ ℂ)) :
    fracPDeriv s (∑ i ∈ t, f i) = ∑ i ∈ t, fracPDeriv s (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp [fracPDeriv_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, fracPDeriv_add, ih]

lemma pderiv_finset_prod {σ ι : Type*} [DecidableEq σ] [DecidableEq ι] (s : σ)
    (t : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    MvPolynomial.pderiv s (∏ i ∈ t, f i) =
      ∑ i ∈ t, (∏ j ∈ t.erase i, f j) * MvPolynomial.pderiv s (f i) := by
  induction t using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← map_one MvPolynomial.C, MvPolynomial.pderiv_C]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have her : (insert a t).erase i = insert a (t.erase i) := by
        ext x
        by_cases hx : x = a
        · subst hx; simp [hne]
        · simp [hx]
      rw [her, Finset.prod_insert (by simp [ha])]
      ring

/-- Derivative of `entry α β (X (j, ·))` with respect to `(j₀, ℓ)`. -/
lemma pderiv_entry_X {n r : ℕ} (j₀ j : Fin r) (ℓ : Fin (n + 1))
    (α β : Fin (n + 1) →₀ ℕ) :
    MvPolynomial.pderiv (j₀, ℓ)
      (entry α β (fun i => (MvPolynomial.X (j, i) : MvPolynomial (Fin r × Fin (n + 1)) ℂ))) =
    if j = j₀ then
      ((α ℓ + 1 : ℕ) : MvPolynomial (Fin r × Fin (n + 1)) ℂ) *
        entry (α + Finsupp.single ℓ 1) β
          (fun i => (MvPolynomial.X (j, i) : MvPolynomial (Fin r × Fin (n + 1)) ℂ))
    else 0 := by
  let R := MvPolynomial (Fin r × Fin (n + 1)) ℂ
  have hterm : ∀ i : Fin (n + 1),
      MvPolynomial.pderiv (j₀, ℓ)
        (((β i).choose (α i) : R) * (MvPolynomial.X (j, i) : R) ^ (β i - α i)) =
      if j = j₀ ∧ i = ℓ then
        ((α ℓ + 1 : ℕ) : R) *
          (((β ℓ).choose (α ℓ + 1) : R) * (MvPolynomial.X (j, ℓ) : R) ^ (β ℓ - (α ℓ + 1)))
      else 0 := by
    intro i
    rw [MvPolynomial.pderiv_mul,
      show MvPolynomial.pderiv (j₀, ℓ) (((β i).choose (α i) : R)) = 0 from by
        rw [← map_natCast MvPolynomial.C, MvPolynomial.pderiv_C],
      zero_mul, zero_add]
    rw [Derivation.leibniz_pow]
    simp only [MvPolynomial.pderiv_X, smul_eq_mul, nsmul_eq_mul]
    by_cases hij : j = j₀ ∧ i = ℓ
    · rcases hij with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, Pi.single_eq_same, mul_one]
      have hchoose : (((β i).choose (α i) * (β i - α i) : ℕ) : R) =
          (((α i + 1) * (β i).choose (α i + 1) : ℕ) : R) := by
        congr 1
        rw [mul_comm (α i + 1), Nat.choose_succ_right_eq]
      by_cases hlt : α i < β i
      · have hsub : β i - α i - 1 = β i - (α i + 1) := by omega
        rw [hsub]
        simp only [Nat.cast_mul] at hchoose
        calc ((β i).choose (α i) : R) * (((β i - α i : ℕ) : R) * MvPolynomial.X (j, i) ^ (β i - (α i + 1)))
            = (((β i).choose (α i) : R) * ((β i - α i : ℕ) : R)) * MvPolynomial.X (j, i) ^ (β i - (α i + 1)) := by ring
          _ = (((α i + 1 : ℕ) : R) * ((β i).choose (α i + 1) : R)) * MvPolynomial.X (j, i) ^ (β i - (α i + 1)) := by rw [hchoose]
          _ = ((α i + 1 : ℕ) : R) * (((β i).choose (α i + 1) : R) * MvPolynomial.X (j, i) ^ (β i - (α i + 1))) := by ring
      · have hsub0 : β i - α i = 0 := by omega
        have hc0 : (β i).choose (α i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hsub0, hc0]
    · rw [if_neg hij]
      have hne : (j, i) ≠ (j₀, ℓ) := by
        intro h
        exact hij ⟨congr_arg Prod.fst h, congr_arg Prod.snd h⟩
      rw [Pi.single_eq_of_ne hne]
      simp
  -- Differentiate the product over `Fin (n + 1)` using `pderiv_finset_prod`:
  unfold entry
  rw [pderiv_finset_prod]
  simp_rw [hterm]
  split_ifs with hj
  · subst hj
    rw [Finset.sum_eq_single ℓ]
    · simp only [true_and, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)]
      have herase : ∀ i ∈ Finset.univ.erase ℓ,
          (((β i).choose (α i) : R) * (MvPolynomial.X (j, i) : R) ^ (β i - α i)) =
          (((β i).choose ((α + Finsupp.single ℓ 1 : Fin (n + 1) →₀ ℕ) i) : R) *
            (MvPolynomial.X (j, i) : R) ^ (β i - (α + Finsupp.single ℓ 1 : Fin (n + 1) →₀ ℕ) i)) := by
        intro i hi
        have hne : i ≠ ℓ := Finset.ne_of_mem_erase hi
        simp [Finsupp.single_eq_of_ne hne]
      rw [Finset.prod_congr rfl herase]
      have hself : (α + Finsupp.single ℓ 1 : Fin (n + 1) →₀ ℕ) ℓ = α ℓ + 1 := by simp
      rw [hself]
      ring
    · intro i _ hi
      simp [hi]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun i _ => ?_
    simp [hj]

end FractionDerivation

section ConstantAlongSlice

/-- Univariate polynomial identity: in a char-0 domain `R`, if `q(0) ≠ 0` and
`q * p' = p * q'`, then `q(0) * p = p(0) * q`. -/
lemma poly_eq_const_mul_of_wronskian_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (p q : Polynomial R) (hq0 : q.coeff 0 ≠ 0)
    (hw : q * Polynomial.derivative p = p * Polynomial.derivative q) :
    Polynomial.C (q.coeff 0) * p = Polynomial.C (p.coeff 0) * q := by
  set h : Polynomial R := Polynomial.C (q.coeff 0) * p - Polynomial.C (p.coeff 0) * q
  suffices hh : h = 0 by exact sub_eq_zero.mp hh
  have hh0 : h.coeff 0 = 0 := by
    simp [h, mul_comm]
  have hwh : q * Polynomial.derivative h = h * Polynomial.derivative q := by
    have hd : Polynomial.derivative h =
        Polynomial.C (q.coeff 0) * Polynomial.derivative p -
          Polynomial.C (p.coeff 0) * Polynomial.derivative q := by
      simp [h, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C]
    rw [hd]
    calc q * (Polynomial.C (q.coeff 0) * Polynomial.derivative p -
            Polynomial.C (p.coeff 0) * Polynomial.derivative q)
        = Polynomial.C (q.coeff 0) * (q * Polynomial.derivative p) -
            Polynomial.C (p.coeff 0) * (q * Polynomial.derivative q) := by ring
      _ = Polynomial.C (q.coeff 0) * (p * Polynomial.derivative q) -
            Polynomial.C (p.coeff 0) * (q * Polynomial.derivative q) := by rw [hw]
      _ = h * Polynomial.derivative q := by simp only [h]; ring
  have hcoeff : ∀ k : ℕ, h.coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => exact hh0
      | succ m =>
        have hcm := congr_arg (fun f => Polynomial.coeff f m) hwh
        rw [Polynomial.coeff_mul, Polynomial.coeff_mul] at hcm
        have hrhs : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
            h.coeff x.1 * (Polynomial.derivative q).coeff x.2 = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hsum : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have hx1 : x.1 ≤ m := by omega
          rw [ih x.1 (Nat.lt_succ_of_le hx1), zero_mul]
        have hlhs : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
            q.coeff x.1 * (Polynomial.derivative h).coeff x.2 =
            q.coeff 0 * ((m + 1 : ℕ) * h.coeff (m + 1)) := by
          rw [Finset.sum_eq_single (0, m)]
          · rw [Polynomial.coeff_derivative]
            push_cast
            ring
          · intro x hx hne
            have hsum : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
            have hx1 : x.1 ≠ 0 := by
              intro h0
              apply hne
              ext
              · exact h0
              · omega
            have hx2 : x.2 + 1 < m + 1 := by omega
            rw [Polynomial.coeff_derivative, ih (x.2 + 1) hx2]
            simp
          · intro hmem
            exact False.elim (hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)))
        rw [hlhs, hrhs] at hcm
        have hmul0 : ((m + 1 : ℕ) : R) * h.coeff (m + 1) = 0 := by
          rcases mul_eq_zero.mp hcm with hq | hr
          · exact False.elim (hq0 hq)
          · exact hr
        rcases mul_eq_zero.mp hmul0 with hm0 | hres
        · exact False.elim (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) hm0)
        · exact hres
  ext k
  exact hcoeff k

/-- Substitute `a` for the `j₀`-th block of variables in `MvPolynomial (Fin r × Fin (n + 1)) ℂ`. -/
noncomputable def eval0Map {n r : ℕ} (j₀ : Fin r) (a : Fin (n + 1) → ℂ) :
    MvPolynomial (Fin r × Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin r × Fin (n + 1)) ℂ :=
  MvPolynomial.aeval (fun p : Fin r × Fin (n + 1) =>
    if p.1 = j₀ then (MvPolynomial.C (a p.2) : MvPolynomial (Fin r × Fin (n + 1)) ℂ)
    else MvPolynomial.X p)

lemma eval0Map_C {n r : ℕ} (j₀ : Fin r) (a : Fin (n + 1) → ℂ) (c : ℂ) :
    eval0Map j₀ a (MvPolynomial.C c) = MvPolynomial.C c := by
  rw [eval0Map, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

lemma eval0Map_X {n r : ℕ} (j₀ : Fin r) (a : Fin (n + 1) → ℂ) (p : Fin r × Fin (n + 1)) :
    eval0Map j₀ a (MvPolynomial.X p) =
      if p.1 = j₀ then MvPolynomial.C (a p.2) else MvPolynomial.X p := by
  rw [eval0Map, MvPolynomial.aeval_X]

/-- Restrict a polynomial to the affine line `t ↦ a + t * (X_{j₀} - a)` in the `j₀`-th block. -/
noncomputable def lineMap {n r : ℕ} (j₀ : Fin r) (a : Fin (n + 1) → ℂ) :
    MvPolynomial (Fin r × Fin (n + 1)) ℂ →ₐ[ℂ]
      Polynomial (MvPolynomial (Fin r × Fin (n + 1)) ℂ) :=
  MvPolynomial.aeval (fun p : Fin r × Fin (n + 1) =>
    if p.1 = j₀ then
      Polynomial.C (MvPolynomial.C (a p.2) : MvPolynomial (Fin r × Fin (n + 1)) ℂ) +
        Polynomial.X *
          Polynomial.C ((MvPolynomial.X p : MvPolynomial (Fin r × Fin (n + 1)) ℂ) -
            MvPolynomial.C (a p.2))
    else Polynomial.C (MvPolynomial.X p : MvPolynomial (Fin r × Fin (n + 1)) ℂ))

lemma lineMap_C {n r : ℕ} (j₀ : Fin r) (a : Fin (n + 1) → ℂ) (c : ℂ) :
    lineMap j₀ a (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  rw [lineMap, MvPolynomial.aeval_C]
  rfl

lemma lineMap_X {n r : ℕ} (j₀ : Fin r) (a : Fin (n + 1) → ℂ) (p : Fin r × Fin (n + 1)) :
    lineMap j₀ a (MvPolynomial.X p) =
      if p.1 = j₀ then
        Polynomial.C (MvPolynomial.C (a p.2)) +
          Polynomial.X * Polynomial.C (MvPolynomial.X p - MvPolynomial.C (a p.2))
      else Polynomial.C (MvPolynomial.X p) := by
  rw [lineMap, MvPolynomial.aeval_X]

/-- Substitute `v_wit` on all blocks other than `j₀`, and send `(j₀, i) ↦ X i`. -/
noncomputable def evalRestMap {n r : ℕ} (j₀ : Fin r) (v_wit : Fin r × Fin (n + 1) → ℂ) :
    MvPolynomial (Fin r × Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
  MvPolynomial.aeval (fun p : Fin r × Fin (n + 1) =>
    if p.1 = j₀ then (MvPolynomial.X p.2 : MvPolynomial (Fin (n + 1)) ℂ)
    else MvPolynomial.C (v_wit p))

lemma evalRestMap_C {n r : ℕ} (j₀ : Fin r) (v_wit : Fin r × Fin (n + 1) → ℂ) (c : ℂ) :
    evalRestMap j₀ v_wit (MvPolynomial.C c) = MvPolynomial.C c := by
  rw [evalRestMap, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

lemma evalRestMap_X {n r : ℕ} (j₀ : Fin r) (v_wit : Fin r × Fin (n + 1) → ℂ)
    (p : Fin r × Fin (n + 1)) :
    evalRestMap j₀ v_wit (MvPolynomial.X p) =
      if p.1 = j₀ then MvPolynomial.X p.2 else MvPolynomial.C (v_wit p) := by
  rw [evalRestMap, MvPolynomial.aeval_X]

lemma eval_eval0Map {n r : ℕ} (j₀ : Fin r) (v_wit : Fin r × Fin (n + 1) → ℂ)
    (f : MvPolynomial (Fin r × Fin (n + 1)) ℂ) :
    MvPolynomial.eval v_wit (eval0Map j₀ (fun i => v_wit (j₀, i)) f) =
      MvPolynomial.eval v_wit f := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [eval0Map_C]
  | add f g ihf ihg => rw [map_add, map_add, map_add, ihf, ihg]
  | mul_X f p ih =>
    rw [map_mul, map_mul, map_mul, ih]
    congr 1
    rw [eval0Map_X]
    by_cases hp : p.1 = j₀
    · rcases p with ⟨j, i⟩; simp only at hp; subst hp; simp
    · simp [hp]

lemma evalRestMap_eval0Map {n r : ℕ} (j₀ : Fin r) (v_wit : Fin r × Fin (n + 1) → ℂ)
    (f : MvPolynomial (Fin r × Fin (n + 1)) ℂ) :
    evalRestMap j₀ v_wit (eval0Map j₀ (fun i => v_wit (j₀, i)) f) =
      MvPolynomial.C (MvPolynomial.eval v_wit f) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [eval0Map_C, evalRestMap_C, MvPolynomial.eval_C]
  | add f g ihf ihg => rw [map_add, map_add, map_add, map_add, ihf, ihg]
  | mul_X f p ih =>
    rw [map_mul, map_mul, map_mul, map_mul, ih]
    refine congrArg (MvPolynomial.C (MvPolynomial.eval v_wit f) * ·) ?_
    rw [eval0Map_X]
    by_cases hp : p.1 = j₀
    · rcases p with ⟨j, i⟩
      simp only at hp
      subst hp
      rw [if_pos rfl, evalRestMap_C, MvPolynomial.eval_X]
    · rw [if_neg hp, evalRestMap_X, if_neg hp, MvPolynomial.eval_X]

/-- If `Q * ∂_{(j₀, ℓ)} P = P * ∂_{(j₀, ℓ)} Q` for all `ℓ : Fin (n + 1)` in
`R = MvPolynomial (Fin r × Fin (n + 1)) ℂ`, and `eval0Map j₀ a Q ≠ 0`, then
`eval0Map j₀ a Q * P = eval0Map j₀ a P * Q`. -/
lemma slice_const_of_pderiv_ratio_zero {n r : ℕ} (j₀ : Fin r) (a : Fin (n + 1) → ℂ)
    (P Q : MvPolynomial (Fin r × Fin (n + 1)) ℂ)
    (hQ0 : eval0Map j₀ a Q ≠ 0)
    (hder : ∀ ℓ : Fin (n + 1),
      Q * MvPolynomial.pderiv (j₀, ℓ) P = P * MvPolynomial.pderiv (j₀, ℓ) Q) :
    eval0Map j₀ a Q * P = eval0Map j₀ a P * Q := by
  let R := MvPolynomial (Fin r × Fin (n + 1)) ℂ
  have hline_eval0 : ∀ f : R, (lineMap j₀ a f).eval 0 = eval0Map j₀ a f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [lineMap_C, eval0Map_C, Polynomial.eval_C]
    | add f g ihf ihg =>
      rw [map_add, map_add, Polynomial.eval_add, ihf, ihg]
    | mul_X f p ih =>
      rw [map_mul, map_mul, Polynomial.eval_mul, ih]
      congr 1
      rw [lineMap_X, eval0Map_X]
      split_ifs <;> simp
  have hline_eval1 : ∀ f : R, (lineMap j₀ a f).eval 1 = f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [lineMap_C, Polynomial.eval_C]
    | add f g ihf ihg =>
      rw [map_add, Polynomial.eval_add, ihf, ihg]
    | mul_X f p ih =>
      rw [map_mul, Polynomial.eval_mul, ih]
      congr 1
      rw [lineMap_X]
      split_ifs <;> simp
  have hchain : ∀ f : R, Polynomial.derivative (lineMap j₀ a f) =
      ∑ ℓ : Fin (n + 1),
        Polynomial.C ((MvPolynomial.X (j₀, ℓ) : R) - MvPolynomial.C (a ℓ)) *
          lineMap j₀ a (MvPolynomial.pderiv (j₀, ℓ) f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [lineMap_C, Polynomial.derivative_C]
      symm
      refine Finset.sum_eq_zero fun ℓ _ => ?_
      rw [MvPolynomial.pderiv_C, map_zero, mul_zero]
    | add f g ihf ihg =>
      simp only [map_add, ihf, ihg, mul_add, Finset.sum_add_distrib]
    | mul_X f p ih =>
      simp only [map_mul, Polynomial.derivative_mul, MvPolynomial.pderiv_mul, ih]
      rw [Finset.sum_mul]
      have hX : Polynomial.derivative (lineMap j₀ a (MvPolynomial.X p)) =
          ∑ ℓ : Fin (n + 1),
            Polynomial.C ((MvPolynomial.X (j₀, ℓ) : R) - MvPolynomial.C (a ℓ)) *
              lineMap j₀ a (MvPolynomial.pderiv (j₀, ℓ) (MvPolynomial.X p)) := by
        rw [lineMap_X]
        by_cases hp : p.1 = j₀
        · rcases p with ⟨j, i⟩
          simp only at hp
          subst hp
          rw [if_pos rfl, Finset.sum_eq_single i]
          · simp [MvPolynomial.pderiv_X, Polynomial.derivative_add,
              Polynomial.derivative_C, Polynomial.derivative_mul, Polynomial.derivative_X]
          · intro ℓ _ hne
            have hne' : (j, i) ≠ (j, ℓ) := fun h => hne (congr_arg Prod.snd h).symm
            simp [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne']
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · rw [if_neg hp, Polynomial.derivative_C]
          symm
          refine Finset.sum_eq_zero fun ℓ _ => ?_
          have hne : p ≠ (j₀, ℓ) := fun h => hp (congr_arg Prod.fst h)
          simp [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne]
      rw [hX, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      simp only [map_add, map_mul]
      ring
  have hwr : lineMap j₀ a Q * Polynomial.derivative (lineMap j₀ a P) =
      lineMap j₀ a P * Polynomial.derivative (lineMap j₀ a Q) := by
    rw [hchain P, hchain Q, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have h := congr_arg (lineMap j₀ a) (hder ℓ)
    simp only [map_mul] at h
    calc lineMap j₀ a Q * (Polynomial.C (MvPolynomial.X (j₀, ℓ) - MvPolynomial.C (a ℓ)) *
            lineMap j₀ a (MvPolynomial.pderiv (j₀, ℓ) P))
        = Polynomial.C (MvPolynomial.X (j₀, ℓ) - MvPolynomial.C (a ℓ)) *
            (lineMap j₀ a Q * lineMap j₀ a (MvPolynomial.pderiv (j₀, ℓ) P)) := by ring
      _ = Polynomial.C (MvPolynomial.X (j₀, ℓ) - MvPolynomial.C (a ℓ)) *
            (lineMap j₀ a P * lineMap j₀ a (MvPolynomial.pderiv (j₀, ℓ) Q)) := by rw [h]
      _ = lineMap j₀ a P * (Polynomial.C (MvPolynomial.X (j₀, ℓ) - MvPolynomial.C (a ℓ)) *
            lineMap j₀ a (MvPolynomial.pderiv (j₀, ℓ) Q)) := by ring
  have hq0_ne : (lineMap j₀ a Q).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hline_eval0]
    exact hQ0
  have hpoly := poly_eq_const_mul_of_wronskian_zero (lineMap j₀ a P) (lineMap j₀ a Q) hq0_ne hwr
  have h1 := congr_arg (Polynomial.eval 1) hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_C, hline_eval1,
    Polynomial.coeff_zero_eq_eval_zero, hline_eval0] at h1
  exact h1

end ConstantAlongSlice

section MainProof

lemma main_proof :
    ∀ n r d : ℕ, 1 ≤ n → ∀ hr : 0 < r, ∀ m : Fin r → ℤ, 0 ≤ m ⟨0, hr⟩ →
      ∃ F : MvPolynomial (Fin r × Fin (n + 1)) ℂ, F ≠ 0 ∧
        ∀ v : Fin r → Fin (n + 1) → ℂ, (∀ j, v j ≠ 0) →
          MvPolynomial.eval (fun p : Fin r × Fin (n + 1) => v p.1 p.2) F ≠ 0 →
          (∃ f, OMA.S_mo_40725.InSystem d m v f ∧ f ≠ 0) →
          ∃ f, OMA.S_mo_40725.InSystem d m v f ∧
            ¬ OMA.S_mo_40725.VanishesTo (v ⟨0, hr⟩) (m ⟨0, hr⟩ + 1) f := by
  intro n r d _hn hr m hm0
  let j₀ : Fin r := ⟨0, hr⟩
  let Idx := Fin r × Fin (n + 1)
  let R := MvPolynomial Idx ℂ
  let K := FractionRing R
  let Col := ↥(Monom n d)
  let m' : Fin r → ℤ := fun j => if j = j₀ then m j + 1 else m j
  let RowM := {p : Fin r × ↥(AllDeg n d) // ((p.2.1.sum fun _ e => e : ℕ) : ℤ) < m p.1}
  let RowP := {p : Fin r × ↥(AllDeg n d) // ((p.2.1.sum fun _ e => e : ℕ) : ℤ) < m' p.1}
  -- Row inclusion `RowM → RowP`:
  let inclRow : RowM → RowP := fun row =>
    ⟨row.1, by
      have h := row.2
      dsimp only [m']
      split_ifs <;> omega⟩
  -- Matrices over `R`:
  let matM : Matrix RowM Col R := fun row col =>
    entry row.1.2.1 col.1 (fun i => MvPolynomial.X (row.1.1, i))
  let matP : Matrix RowP Col R := fun row col =>
    entry row.1.2.1 col.1 (fun i => MvPolynomial.X (row.1.1, i))
  let matMK : Matrix RowM Col K := matM.map (algebraMap R K)
  let matPK : Matrix RowP Col K := matP.map (algebraMap R K)
  -- Evaluation hom at a point configuration `v`:
  let evalV : (Fin r → Fin (n + 1) → ℂ) → (R →+* ℂ) :=
    fun v => MvPolynomial.eval (fun p : Idx => v p.1 p.2)
  -- Helper entry evaluations for `matM.map (evalV v)` and `matP.map (evalV v)`:
  have hmatM_eval : ∀ (v : Fin r → Fin (n + 1) → ℂ) (row : RowM) (col : Col),
      (matM.map (evalV v)) row col = entry row.1.2.1 col.1 (v row.1.1) := by
    intro v row col
    change evalV v (entry row.1.2.1 col.1 (fun i => MvPolynomial.X (row.1.1, i))) = _
    rw [map_entry]
    congr 1
    funext i
    exact MvPolynomial.eval_X _
  have hmatP_eval : ∀ (v : Fin r → Fin (n + 1) → ℂ) (row : RowP) (col : Col),
      (matP.map (evalV v)) row col = entry row.1.2.1 col.1 (v row.1.1) := by
    intro v row col
    change evalV v (entry row.1.2.1 col.1 (fun i => MvPolynomial.X (row.1.1, i))) = _
    rw [map_entry]
    congr 1
    funext i
    exact MvPolynomial.eval_X _
  -- Characterize `InSystem` via `matM.map (evalV v)`:
  have hInSys : ∀ (v : Fin r → Fin (n + 1) → ℂ) (c : Col → ℂ),
      OMA.S_mo_40725.InSystem d m v (ofVec c) ↔ (matM.map (evalV v)).mulVec c = 0 := by
    intro v c
    constructor
    · intro h
      ext row
      have hv := h.2 row.1.1 row.1.2.1 row.2
      rw [coeff_bind₁_shift_of_isHomogeneous (v row.1.1) (ofVec c) (ofVec_isHomogeneous c)] at hv
      change ∑ β : Col, (matM.map (evalV v)) row β * c β = 0
      simp_rw [hmatM_eval]
      simpa only [coeff_ofVec] using hv
    · intro h
      refine ⟨ofVec_isHomogeneous c, fun j α hα => ?_⟩
      rw [coeff_bind₁_shift_of_isHomogeneous (v j) (ofVec c) (ofVec_isHomogeneous c)]
      by_cases hle : α.sum (fun _ e => e) ≤ d
      · let row : RowM := ⟨(j, ⟨α, mem_AllDeg_iff.mpr hle⟩), hα⟩
        have hrow : ∑ β : Col, (matM.map (evalV v)) row β * c β = 0 := congr_fun h row
        simp_rw [hmatM_eval] at hrow
        simpa only [coeff_ofVec] using hrow
      · refine Finset.sum_eq_zero fun β _ => ?_
        have hlt : β.1.sum (fun _ e => e) < α.sum (fun _ e => e) := by
          rw [mem_Monom_iff.mp β.2]; omega
        rw [entry_eq_zero_of_sum_lt _ hlt, zero_mul]
  have hInSysP : ∀ (v : Fin r → Fin (n + 1) → ℂ) (c : Col → ℂ),
      (OMA.S_mo_40725.InSystem d m v (ofVec c) ∧
        OMA.S_mo_40725.VanishesTo (v j₀) (m j₀ + 1) (ofVec c)) ↔
      (matP.map (evalV v)).mulVec c = 0 := by
    intro v c
    constructor
    · rintro ⟨h1, h2⟩
      ext row
      have hv : MvPolynomial.coeff row.1.2.1
          (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (v row.1.1 i))
            (ofVec c)) = 0 := by
        by_cases hj : row.1.1 = j₀
        · have hlt : ((row.1.2.1.sum fun _ e => e : ℕ) : ℤ) < m j₀ + 1 := by
            have := row.2; dsimp only [m'] at this; rw [if_pos hj] at this; simpa [hj] using this
          rw [hj]
          exact h2 row.1.2.1 hlt
        · have hlt : ((row.1.2.1.sum fun _ e => e : ℕ) : ℤ) < m row.1.1 := by
            have := row.2; dsimp only [m'] at this; rw [if_neg hj] at this; exact this
          exact h1.2 row.1.1 row.1.2.1 hlt
      rw [coeff_bind₁_shift_of_isHomogeneous (v row.1.1) (ofVec c) (ofVec_isHomogeneous c)] at hv
      change ∑ β : Col, (matP.map (evalV v)) row β * c β = 0
      simp_rw [hmatP_eval]
      simpa only [coeff_ofVec] using hv
    · intro h
      have hM : (matM.map (evalV v)).mulVec c = 0 := by
        ext row
        exact congr_fun h (inclRow row)
      refine ⟨(hInSys v c).mpr hM, fun α hα => ?_⟩
      rw [coeff_bind₁_shift_of_isHomogeneous (v j₀) (ofVec c) (ofVec_isHomogeneous c)]
      by_cases hle : α.sum (fun _ e => e) ≤ d
      · let row : RowP := ⟨(j₀, ⟨α, mem_AllDeg_iff.mpr hle⟩), by simpa [m'] using hα⟩
        have hrow : ∑ β : Col, (matP.map (evalV v)) row β * c β = 0 := congr_fun h row
        simp_rw [hmatP_eval] at hrow
        simpa only [coeff_ofVec] using hrow
      · refine Finset.sum_eq_zero fun β _ => ?_
        have hlt : β.1.sum (fun _ e => e) < α.sum (fun _ e => e) := by
          rw [mem_Monom_iff.mp β.2]; omega
        rw [entry_eq_zero_of_sum_lt _ hlt, zero_mul]
  -- Compare ranks `r₁ = matMK.rank` and `r₂ = matPK.rank`:
  set r₁ := matMK.rank
  set r₂ := matPK.rank
  set N := Fintype.card Col
  have hr₁_le_r₂ : r₁ ≤ r₂ := by
    have hsub : matMK = matPK.submatrix inclRow id := rfl
    rw [show r₁ = matMK.rank from rfl, hsub]
    exact Matrix.rank_submatrix_le matPK inclRow id
  have hr₂_le_N : r₂ ≤ N := by
    have h := LinearMap.finrank_range_add_finrank_ker matPK.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h
    exact le_trans (Nat.le_add_right _ _) h.le
  -- Case 1: `r₁ = N` -> generically no nonzero solution exists at all!
  by_cases hcase1 : r₁ = N
  · obtain ⟨rows, cols, _, _, hdetK, _⟩ := exists_submatrix_invertible_of_rank matMK
    let F : R := (matM.submatrix rows cols).det
    have hF_ne : F ≠ 0 := by
      intro h0
      apply hdetK.ne_zero
      have : matMK.submatrix rows cols = (matM.submatrix rows cols).map (algebraMap R K) := rfl
      rw [this, det_map_eq]
      change algebraMap R K F = 0
      rw [h0, map_zero]
    refine ⟨F, hF_ne, fun v _ hFv hne => ?_⟩
    rcases hne with ⟨f, hf_in, hf_ne⟩
    let c : Col → ℂ := fun β => f.coeff β.1
    have hfc : ofVec c = f := by
      ext γ
      by_cases hγ : γ ∈ Monom n d
      · exact coeff_ofVec c ⟨γ, hγ⟩
      · rw [ofVec, MvPolynomial.coeff_sum]
        have hl : (∑ β : Col, (MvPolynomial.monomial β.1 (c β)).coeff γ) = 0 := by
          refine Finset.sum_eq_zero fun β _ => ?_
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro h; exact hγ (h ▸ β.2)
        have hr0 : f.coeff γ = 0 := by
          by_contra hnz
          exact hγ (mem_Monom_iff.mpr (by rw [← weight_one_eq_sum]; exact hf_in.1 hnz))
        rw [hl, hr0]
    have hc_ker : (matM.map (evalV v)).mulVec c = 0 :=
      (hInSys v c).mp (hfc.symm ▸ hf_in)
    have hdet_v : ((matM.map (evalV v)).submatrix rows cols).det ≠ 0 := by
      have : (matM.map (evalV v)).submatrix rows cols =
          (matM.submatrix rows cols).map (evalV v) := rfl
      rw [this, det_map_eq]
      exact hFv
    have hrank_v : N ≤ (matM.map (evalV v)).rank := by
      rw [← hcase1]
      exact le_rank_of_submatrix_det_ne_zero (matM.map (evalV v)) rows cols hdet_v
    have hker0 : Module.finrank ℂ (LinearMap.ker (matM.map (evalV v)).mulVecLin) = 0 := by
      have h := LinearMap.finrank_range_add_finrank_ker (matM.map (evalV v)).mulVecLin
      rw [Module.finrank_fintype_fun_eq_card] at h
      change (matM.map (evalV v)).rank + _ = N at h
      omega
    have hc0 : c = 0 := by
      have hbot : LinearMap.ker (matM.map (evalV v)).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hker0
      have hmem : c ∈ LinearMap.ker (matM.map (evalV v)).mulVecLin := hc_ker
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    exact False.elim (hf_ne (by rw [← hfc, (ofVec_eq_zero_iff c).mpr hc0]))
  -- Case 2: `r₁ < r₂` -> generically `dim ker M(v) > dim ker P(v)`.
  by_cases hcase2 : r₁ < r₂
  · obtain ⟨rows, cols, _, _, hdetK, _⟩ := exists_submatrix_invertible_of_rank matPK
    let F : R := (matP.submatrix rows cols).det
    have hF_ne : F ≠ 0 := by
      intro h0
      apply hdetK.ne_zero
      have : matPK.submatrix rows cols = (matP.submatrix rows cols).map (algebraMap R K) := rfl
      rw [this, det_map_eq]
      change algebraMap R K F = 0
      rw [h0, map_zero]
    refine ⟨F, hF_ne, fun v _ hFv _ => ?_⟩
    have hdet_v : ((matP.map (evalV v)).submatrix rows cols).det ≠ 0 := by
      have : (matP.map (evalV v)).submatrix rows cols =
          (matP.submatrix rows cols).map (evalV v) := rfl
      rw [this, det_map_eq]
      exact hFv
    have hrM_le : (matM.map (evalV v)).rank ≤ r₁ :=
      rank_map_le_rank_fractionRing matM (evalV v)
    have hrP_ge : r₂ ≤ (matP.map (evalV v)).rank :=
      le_rank_of_submatrix_det_ne_zero (matP.map (evalV v)) rows cols hdet_v
    have hker_le : LinearMap.ker (matP.map (evalV v)).mulVecLin ≤
        LinearMap.ker (matM.map (evalV v)).mulVecLin := by
      intro c hc
      change (matM.map (evalV v)).mulVec c = 0
      ext row
      exact congr_fun hc (inclRow row)
    have hker_lt : Module.finrank ℂ (LinearMap.ker (matP.map (evalV v)).mulVecLin) <
        Module.finrank ℂ (LinearMap.ker (matM.map (evalV v)).mulVecLin) := by
      have hM := LinearMap.finrank_range_add_finrank_ker (matM.map (evalV v)).mulVecLin
      have hP := LinearMap.finrank_range_add_finrank_ker (matP.map (evalV v)).mulVecLin
      rw [Module.finrank_fintype_fun_eq_card] at hM hP
      change (matM.map (evalV v)).rank + _ = N at hM
      change (matP.map (evalV v)).rank + _ = N at hP
      omega
    have hker_ne : LinearMap.ker (matP.map (evalV v)).mulVecLin ≠
        LinearMap.ker (matM.map (evalV v)).mulVecLin := by
      intro heq
      rw [heq] at hker_lt
      exact lt_irrefl _ hker_lt
    have hex : ∃ c ∈ LinearMap.ker (matM.map (evalV v)).mulVecLin,
        c ∉ LinearMap.ker (matP.map (evalV v)).mulVecLin := by
      by_contra hall
      push Not at hall
      exact hker_ne (le_antisymm hker_le hall)
    rcases hex with ⟨c, hcM, hcP⟩
    refine ⟨ofVec c, (hInSys v c).mpr hcM, fun hvan => ?_⟩
    exact hcP ((hInSysP v c).mp ⟨(hInSys v c).mpr hcM, hvan⟩)
  -- Case 3: `r₁ = r₂ < N` -> impossible via formal partial derivatives over `K`!
  exfalso
  have hr_eq : r₁ = r₂ := le_antisymm hr₁_le_r₂ (not_lt.mp hcase2)
  have hr₁_lt : r₁ < N := lt_of_le_of_ne (hr_eq ▸ hr₂_le_N) hcase1
  -- Show `ker matMK = ker matPK`:
  have hker_leK : LinearMap.ker matPK.mulVecLin ≤ LinearMap.ker matMK.mulVecLin := by
    intro u hu
    change matMK.mulVec u = 0
    ext row
    exact congr_fun hu (inclRow row)
  have hker_eqK : LinearMap.ker matPK.mulVecLin = LinearMap.ker matMK.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq hker_leK ?_
    have hM := LinearMap.finrank_range_add_finrank_ker matMK.mulVecLin
    have hP := LinearMap.finrank_range_add_finrank_ker matPK.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at hM hP
    change r₁ + _ = N at hM
    change r₂ + _ = N at hP
    omega
  -- Choose `r₁` pivot rows and columns of `matMK`:
  obtain ⟨rows, cols, _hrows_inj, hcols_inj, hB_unit, hrow_span⟩ :=
    exists_submatrix_invertible_of_rank matMK
  -- Find a non-pivot column `c₀ : Col`:
  have hne_univ : Finset.univ.image cols ≠ (Finset.univ : Finset Col) := by
    intro heq
    have hcard := congr_arg Finset.card heq
    rw [Finset.card_image_of_injective _ hcols_inj, Finset.card_fin] at hcard
    change r₁ = N at hcard
    exact hcase1 hcard
  have hex_c0 : ∃ c₀ : Col, ∀ k : Fin r₁, cols k ≠ c₀ := by
    by_contra hall
    push Not at hall
    apply hne_univ
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact hall x
  rcases hex_c0 with ⟨c₀, hc₀⟩
  -- Build the unique pivot-normalized vector `u ∈ ker matMK` with `u c₀ = 1` and `u c = 0` for other non-pivots.
  let B : Matrix (Fin r₁) (Fin r₁) K := matMK.submatrix rows cols
  have hB_inv : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr hB_unit
  let _ : Invertible B := hB_inv.invertible
  let uPiv : Fin r₁ → K := -(⅟B).mulVec (fun i => matMK (rows i) c₀)
  let u : Col → K := fun c =>
    if h : ∃ k : Fin r₁, cols k = c then uPiv (Classical.choose h)
    else if c = c₀ then 1 else 0
  have hu_piv : ∀ k : Fin r₁, u (cols k) = uPiv k := by
    intro k
    have hex : ∃ k', cols k' = cols k := ⟨k, rfl⟩
    dsimp only [u]
    rw [dif_pos hex]
    congr 1
    exact hcols_inj (Classical.choose_spec hex)
  have hu_c0 : u c₀ = 1 := by
    have hno : ¬ ∃ k : Fin r₁, cols k = c₀ := by
      rintro ⟨k, hk⟩; exact hc₀ k hk
    simp [u, dif_neg hno]
  have hu_other : ∀ c : Col, (∀ k : Fin r₁, cols k ≠ c) → c ≠ c₀ → u c = 0 := by
    intro c h1 h2
    have hno : ¬ ∃ k : Fin r₁, cols k = c := by
      rintro ⟨k, hk⟩; exact h1 k hk
    simp [u, dif_neg hno, if_neg h2]
  -- Check `matMK.mulVec u` vanishes on all pivot rows `rows i`:
  have hu_rows : ∀ i : Fin r₁, (matMK.row (rows i)) ⬝ᵥ u = 0 := by
    intro i
    have hsum : (matMK.row (rows i)) ⬝ᵥ u =
        (∑ k : Fin r₁, B i k * uPiv k) + matMK (rows i) c₀ := by
      rw [dotProduct]
      let S : Finset Col := Finset.univ.image cols
      have hc₀_notS : c₀ ∉ S := by
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact hc₀
      rw [← Finset.sum_subset (Finset.subset_univ (insert c₀ S))]
      · rw [Finset.sum_insert hc₀_notS, Finset.sum_image (fun _ _ _ _ h => hcols_inj h)]
        rw [add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [hu_piv k]; rfl
        · rw [hu_c0, mul_one]; rfl
      · intro c _ hc_not
        simp only [Finset.mem_insert, S, Finset.mem_image, Finset.mem_univ, true_and,
          not_or, not_exists] at hc_not
        rw [hu_other c hc_not.2 hc_not.1, mul_zero]
    rw [hsum]
    have hmul : (B.mulVec uPiv) i = -matMK (rows i) c₀ := by
      have : B.mulVec uPiv = -(fun j => matMK (rows j) c₀) := by
        dsimp only [uPiv]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec]
      exact congr_fun this i
    change (B.mulVec uPiv) i + matMK (rows i) c₀ = 0
    rw [hmul, neg_add_cancel]
  -- Deduce `u ∈ ker matMK` using `hrow_span`:
  have hu_kerM : matMK.mulVec u = 0 := by
    let W : Submodule K (Col → K) :=
      { carrier := {w | w ⬝ᵥ u = 0}
        add_mem' := fun {a b} ha hb => by
          change a ⬝ᵥ u = 0 at ha
          change b ⬝ᵥ u = 0 at hb
          change (a + b) ⬝ᵥ u = 0
          rw [add_dotProduct, ha, hb, add_zero]
        zero_mem' := by simp
        smul_mem' := fun c {a} ha => by
          change a ⬝ᵥ u = 0 at ha
          change (c • a) ⬝ᵥ u = 0
          rw [smul_dotProduct, ha, smul_zero] }
    have hleW : Submodule.span K (Set.range (fun i => matMK.row (rows i))) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hu_rows i
    rw [hrow_span] at hleW
    ext row
    exact hleW (Submodule.subset_span ⟨row, rfl⟩)
  -- Hence `u ∈ ker matPK`:
  have hu_kerP : matPK.mulVec u = 0 := by
    have hmem : u ∈ LinearMap.ker matMK.mulVecLin := hu_kerM
    rw [← hker_eqK] at hmem
    exact hmem
  -- Differentiate `matMK.mulVec u = 0` with respect to `(j₀, ℓ)` for every `ℓ : Fin (n + 1)`:
  have hDu_zero : ∀ (ℓ : Fin (n + 1)) (c : Col), fracPDeriv (j₀, ℓ) (u c) = 0 := by
    intro ℓ
    let du : Col → K := fun c => fracPDeriv (j₀, ℓ) (u c)
    -- `du` vanishes on all non-pivot columns:
    have hdu_nonpiv : ∀ c : Col, (∀ k : Fin r₁, cols k ≠ c) → du c = 0 := by
      intro c hc
      by_cases hcc0 : c = c₀
      · subst hcc0; simp [du, hu_c0, fracPDeriv_one]
      · simp [du, hu_other c hc hcc0, fracPDeriv_zero]
    -- Show `matMK.mulVec du = 0` on every row `row : RowM`:
    have hdu_rows : ∀ i : Fin r₁, (matMK.row (rows i)) ⬝ᵥ du = 0 := by
      intro i
      let row := rows i
      have h0 : ∑ β : Col, matMK row β * u β = 0 := congr_fun hu_kerM row
      have hd0 := congr_arg (fracPDeriv (j₀, ℓ)) h0
      rw [fracPDeriv_zero, fracPDeriv_sum] at hd0
      have hdterm : ∀ β : Col,
          fracPDeriv (j₀, ℓ) (matMK row β * u β) =
            matMK row β * du β +
              algebraMap R K (MvPolynomial.pderiv (j₀, ℓ) (matM row β)) * u β := by
        intro β
        rw [fracPDeriv_mul]
        have hmk : matMK row β = algebraMap R K (matM row β) := rfl
        have hdmat : fracPDeriv (j₀, ℓ) (matMK row β) =
            algebraMap R K (MvPolynomial.pderiv (j₀, ℓ) (matM row β)) := by
          rw [hmk]
          exact fracPDeriv_algebraMap (j₀, ℓ) (matM row β)
        rw [hdmat]
        change _ * u β + matMK row β * du β = _
        ring
      simp_rw [hdterm] at hd0
      rw [Finset.sum_add_distrib] at hd0
      have hsecond : ∑ β : Col, algebraMap R K (MvPolynomial.pderiv (j₀, ℓ) (matM row β)) * u β = 0 := by
        have hpd : ∀ β : Col, MvPolynomial.pderiv (j₀, ℓ) (matM row β) =
            if row.1.1 = j₀ then
              ((row.1.2.1 ℓ + 1 : ℕ) : R) *
                entry (row.1.2.1 + Finsupp.single ℓ 1) β.1 (fun t => MvPolynomial.X (row.1.1, t))
            else 0 := fun β => pderiv_entry_X j₀ row.1.1 ℓ row.1.2.1 β.1
        simp_rw [hpd]
        by_cases hj : row.1.1 = j₀
        · simp only [if_pos hj, map_mul, map_natCast, mul_assoc]
          rw [← Finset.mul_sum]
          suffices hinner : ∑ β : Col,
              algebraMap R K (entry (row.1.2.1 + Finsupp.single ℓ 1) β.1
                (fun t => MvPolynomial.X (row.1.1, t))) * u β = 0 by
            rw [hinner, mul_zero]
          let α' : Fin (n + 1) →₀ ℕ := row.1.2.1 + Finsupp.single ℓ 1
          have hα'_sum : α'.sum (fun _ e => e) = row.1.2.1.sum (fun _ e => e) + 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
            simp only [α', Finsupp.add_apply, Finset.sum_add_distrib]
            congr 1
            simp [Finsupp.single_apply]
          by_cases hle : α'.sum (fun _ e => e) ≤ d
          · let row' : RowP := ⟨(row.1.1, ⟨α', mem_AllDeg_iff.mpr hle⟩), by
              have hlt := row.2
              dsimp only [m']
              rw [if_pos hj, hα'_sum]
              omega⟩
            exact congr_fun hu_kerP row'
          · refine Finset.sum_eq_zero fun β _ => ?_
            have hlt : β.1.sum (fun _ e => e) < α'.sum (fun _ e => e) := by
              rw [mem_Monom_iff.mp β.2]; omega
            rw [entry_eq_zero_of_sum_lt _ hlt, map_zero, zero_mul]
        · simp [hj]
      rw [hsecond, add_zero] at hd0
      exact hd0
    -- Restrict to pivot columns: `B.mulVec (fun k => du (cols k)) = 0`.
    have hBdu : B.mulVec (fun k => du (cols k)) = 0 := by
      ext i
      have hi := hdu_rows i
      rw [dotProduct] at hi
      let S : Finset Col := Finset.univ.image cols
      rw [← Finset.sum_subset (Finset.subset_univ S)] at hi
      · rw [Finset.sum_image (fun _ _ _ _ h => hcols_inj h)] at hi
        exact hi
      · intro c _ hc_not
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hc_not
        rw [hdu_nonpiv c hc_not, mul_zero]
    have hdu_piv : ∀ k : Fin r₁, du (cols k) = 0 := by
      have hinj : Function.Injective B.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hB_inv
      have h0 : (fun k => du (cols k)) = 0 := hinj (by rw [hBdu, Matrix.mulVec_zero])
      intro k; exact congr_fun h0 k
    intro c
    by_cases hex : ∃ k : Fin r₁, cols k = c
    · rcases hex with ⟨k, rfl⟩; exact hdu_piv k
    · push Not at hex; exact hdu_nonpiv c hex
  -- Express all `u β` over a single common denominator `Q ∈ nonZeroDivisors R`:
  have hrep : ∀ β : Col, ∃ (p : R) (q : nonZeroDivisors R), u β = Localization.mk p q := by
    intro β
    exact Localization.induction_on (u β) (fun x => ⟨x.1, x.2, rfl⟩)
  choose pIndiv qIndiv huIndiv using hrep
  let Qsub : nonZeroDivisors R := ∏ β : Col, qIndiv β
  let Q : R := (Qsub : R)
  have hQ_ne : Q ≠ 0 := nonZeroDivisors.ne_zero Qsub.2
  let P : Col → R := fun β => pIndiv β * ∏ γ ∈ Finset.univ.erase β, (qIndiv γ : R)
  have hu_common : ∀ β : Col, u β = Localization.mk (P β) Qsub := by
    intro β
    rw [huIndiv β]
    apply Localization.mk_eq_mk_iff.mpr
    apply Localization.r_of_eq
    simp only [P, Qsub]
    have hprod : ((∏ γ : Col, qIndiv γ : nonZeroDivisors R) : R) =
        (qIndiv β : R) * ∏ γ ∈ Finset.univ.erase β, (qIndiv γ : R) := by
      rw [Submonoid.coe_finsetProd]
      exact (Finset.mul_prod_erase Finset.univ (fun γ => (qIndiv γ : R)) (Finset.mem_univ β)).symm
    rw [hprod]
    ring
  -- Translate `fracPDeriv (j₀, ℓ) (u β) = 0` to `Q * ∂P_β = P_β * ∂Q` in `R`:
  have hPQ_der : ∀ (β : Col) (ℓ : Fin (n + 1)),
      Q * MvPolynomial.pderiv (j₀, ℓ) (P β) = P β * MvPolynomial.pderiv (j₀, ℓ) Q := by
    intro β ℓ
    have h0 := hDu_zero ℓ β
    rw [hu_common β, fracPDeriv_mk] at h0
    have hQK_ne : algebraMap R K Q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hQ_ne
    have hnum0 : algebraMap R K (Q * MvPolynomial.pderiv (j₀, ℓ) (P β) -
        P β * MvPolynomial.pderiv (j₀, ℓ) Q) = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 hQK_ne)
    exact sub_eq_zero.mp ((map_eq_zero_iff _ (IsFractionRing.injective R K)).mp hnum0)
  -- Pick `v_wit : Idx → ℂ` with `MvPolynomial.eval v_wit Q ≠ 0`:
  have hex_vwit : ∃ v_wit : Idx → ℂ, MvPolynomial.eval v_wit Q ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hQ_ne
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact hall x
  rcases hex_vwit with ⟨v_wit, hv_wit⟩
  let a : Fin (n + 1) → ℂ := fun i => v_wit (j₀, i)
  have hQ0_ne : eval0Map j₀ a Q ≠ 0 := by
    intro h0
    apply hv_wit
    rw [← eval_eval0Map j₀ v_wit Q, h0, map_zero]
  -- Apply `slice_const_of_pderiv_ratio_zero` to every `P β`:
  have hslice : ∀ β : Col, eval0Map j₀ a Q * P β = eval0Map j₀ a (P β) * Q := fun β =>
    slice_const_of_pderiv_ratio_zero j₀ a (P β) Q hQ0_ne (hPQ_der β)
  -- Extract the `α = 0` row of `matPK.mulVec u = 0` (valid since `0 ≤ m j₀ < m j₀ + 1`):
  let row0 : RowP := ⟨(j₀, ⟨0, mem_AllDeg_iff.mpr (by simp)⟩), by
    dsimp only [m']
    rw [if_pos rfl]
    simp only [Finsupp.sum_zero_index, Nat.cast_zero]
    have hm0' : 0 ≤ m j₀ := hm0
    omega⟩
  have hrow0 : ∑ β : Col, matPK row0 β * u β = 0 := congr_fun hu_kerP row0
  -- Clear denominators into `R`:
  have hsum_R : ∑ β : Col, (∏ i : Fin (n + 1), (MvPolynomial.X (j₀, i) : R) ^ (β.1 i)) * P β = 0 := by
    have hK0 : algebraMap R K
        (∑ β : Col, (∏ i : Fin (n + 1), (MvPolynomial.X (j₀, i) : R) ^ (β.1 i)) * P β) = 0 := by
      have hQK_ne : algebraMap R K Q ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hQ_ne
      have hmul := congr_arg (fun z => z * algebraMap R K Q) hrow0
      rw [zero_mul, Finset.sum_mul] at hmul
      rw [map_sum, ← hmul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, hu_common β]
      have hmk : Localization.mk (P β) Qsub * algebraMap R K Q = algebraMap R K (P β) := by
        rw [mk_eq_div_algebraMap (P β) Qsub]
        exact div_mul_cancel₀ _ hQK_ne
      have hmat : matPK row0 β = algebraMap R K (∏ i : Fin (n + 1), (MvPolynomial.X (j₀, i) : R) ^ (β.1 i)) := by
        change algebraMap R K (entry 0 β.1 (fun i => MvPolynomial.X (j₀, i))) = _
        rw [entry_zero_left]
      rw [hmat, mul_assoc, hmk]
    exact (map_eq_zero_iff _ (IsFractionRing.injective R K)).mp hK0
  -- Multiply by `eval0Map j₀ a Q`, substitute `hslice`, and cancel `Q ≠ 0`:
  have hsum_eval0 : ∑ β : Col,
      (∏ i : Fin (n + 1), (MvPolynomial.X (j₀, i) : R) ^ (β.1 i)) * eval0Map j₀ a (P β) = 0 := by
    have h1 := congr_arg (fun z => eval0Map j₀ a Q * z) hsum_R
    rw [mul_zero, Finset.mul_sum] at h1
    have h2 : (∑ β : Col,
        (∏ i : Fin (n + 1), (MvPolynomial.X (j₀, i) : R) ^ (β.1 i)) * eval0Map j₀ a (P β)) * Q = 0 := by
      rw [Finset.sum_mul, ← h1]
      refine Finset.sum_congr rfl fun β _ => ?_
      calc (∏ i : Fin (n + 1), (MvPolynomial.X (j₀, i) : R) ^ (β.1 i)) * eval0Map j₀ a (P β) * Q
          = (∏ i : Fin (n + 1), (MvPolynomial.X (j₀, i) : R) ^ (β.1 i)) * (eval0Map j₀ a (P β) * Q) := by ring
        _ = (∏ i : Fin (n + 1), (MvPolynomial.X (j₀, i) : R) ^ (β.1 i)) * (eval0Map j₀ a Q * P β) := by rw [← hslice β]
        _ = eval0Map j₀ a Q * ((∏ i : Fin (n + 1), (MvPolynomial.X (j₀, i) : R) ^ (β.1 i)) * P β) := by ring
    exact (mul_eq_zero.mp h2).resolve_right hQ_ne
  -- Apply `evalRestMap j₀ v_wit` sending `(j₀, i) ↦ X i`, `(j ≠ j₀, i) ↦ C (v_wit (j, i))`:
  have hpoly0 := congr_arg (evalRestMap j₀ v_wit) hsum_eval0
  rw [map_zero, map_sum] at hpoly0
  have hpoly_terms : ∀ β : Col,
      evalRestMap j₀ v_wit
        ((∏ i : Fin (n + 1), (MvPolynomial.X (j₀, i) : R) ^ (β.1 i)) * eval0Map j₀ a (P β)) =
      MvPolynomial.monomial β.1 (MvPolynomial.eval v_wit (P β)) := by
    intro β
    rw [map_mul, map_prod, evalRestMap_eval0Map j₀ v_wit (P β), mul_comm,
      MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, evalRestMap_X, if_pos rfl]
  simp_rw [hpoly_terms] at hpoly0
  -- Extract coefficient of `c₀.1`:
  have hc0_eval : MvPolynomial.eval v_wit (P c₀) = 0 := by
    have hc := congr_arg (MvPolynomial.coeff c₀.1) hpoly0
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single c₀] at hc
    · simpa using hc
    · intro β _ hne
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro h; exact hne (Subtype.ext h)
    · intro h; exact False.elim (h (Finset.mem_univ _))
  -- Yet `u c₀ = 1` implies `P c₀ = Q`:
  have hPc0_eq_Q : P c₀ = Q := eq_of_mk_eq_one (by rw [← hu_common c₀, hu_c0])
  rw [hPc0_eq_Q] at hc0_eval
  exact hv_wit hc0_eval

end MainProof

end OMA.P_mo_40725

theorem OMA.solution : type_of% @OMA.S_mo_40725.main := OMA.P_mo_40725.main_proof
