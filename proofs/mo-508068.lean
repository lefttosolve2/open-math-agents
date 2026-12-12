import OMAStatements.S_mo_508068

open OMA.S_mo_508068

lemma mo508068_tensorPow_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (r : ℕ)
    (g : Matrix (Fin n) (Fin n) R) :
    tensorPow r (g.map f) = (tensorPow r g).map f := by
  ext I J
  simp [tensorPow, map_prod]

lemma mo508068_comm {K : Type*} [CommRing K] {n : ℕ} (r : ℕ) (g : Matrix (Fin n) (Fin n) K)
    (σ : Equiv.Perm (Fin r)) :
    tensorPow r g * permOp K n r σ = permOp K n r σ * tensorPow r g := by
  ext I J
  have h : ∀ L : Fin r → Fin n, (I = L ∘ ⇑σ⁻¹) ↔ (L = I ∘ ⇑σ) := by
    intro L
    constructor
    · rintro rfl
      ext t
      simp
    · rintro rfl
      ext t
      simp
  simp only [Matrix.mul_apply, tensorPow, permOp, Matrix.of_apply, h]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  exact (Equiv.prod_comp σ (fun t => g (I t) (J (σ⁻¹ t)))).symm.trans
    (Finset.prod_congr rfl (fun t _ => by simp))

lemma mo508068_inj {K : Type*} [Field K] {n r : ℕ} (hr : r ≤ n) (c : Equiv.Perm (Fin r) → K)
    (h : ∑ σ, c σ • permOp K n r σ = 0) (τ : Equiv.Perm (Fin r)) : c τ = 0 := by
  have h1 := congrFun (congrFun h (Fin.castLE hr ∘ ⇑τ⁻¹)) (Fin.castLE hr)
  simp only [Matrix.sum_apply, Matrix.smul_apply, permOp, Matrix.of_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Matrix.zero_apply] at h1
  have h2 : ∀ σ : Equiv.Perm (Fin r), (Fin.castLE hr ∘ ⇑τ⁻¹ = Fin.castLE hr ∘ ⇑σ⁻¹) ↔ σ = τ := by
    intro σ
    constructor
    · intro h3
      have h4 : (⇑τ⁻¹ : Fin r → Fin r) = ⇑σ⁻¹ :=
        (Fin.castLE_injective hr).comp_left h3
      have : τ⁻¹ = σ⁻¹ := DFunLike.coe_injective h4
      exact (inv_injective this).symm
    · rintro rfl
      rfl
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  exact h1

lemma mo508068_sum_single_apply {r : ℕ} (s : Fin r → Fin r) (v : Fin r) :
    (∑ t, Finsupp.single (s t) 1 : Fin r →₀ ℕ) v = (Finset.univ.filter (fun t => s t = v)).card := by
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.card_filter]

lemma mo508068_bij_iff {r : ℕ} (s : Fin r → Fin r) :
    Function.Bijective s ↔ ∀ v, (Finset.univ.filter (fun t => s t = v)).card = 1 := by
  constructor
  · intro hs v
    rw [Finset.card_eq_one]
    obtain ⟨a, ha⟩ := hs.2 v
    refine ⟨a, ?_⟩
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ht
      exact hs.1 (ht.trans ha.symm)
    · rintro rfl
      exact ha
  · intro h
    constructor
    · intro a b hab
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (h (s a))
      have ha : a ∈ Finset.univ.filter (fun t => s t = s a) := by simp
      have hb : b ∈ Finset.univ.filter (fun t => s t = s a) := by simp [hab]
      rw [hx] at ha hb
      rw [Finset.mem_singleton] at ha hb
      rw [ha, hb]
    · intro v
      have := h v
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp this
      have hxm : x ∈ Finset.univ.filter (fun t => s t = v) := by rw [hx]; simp
      exact ⟨x, by simpa using hxm⟩

lemma mo508068_sum_perm {r : ℕ} {M : Type*} [AddCommMonoid M] (F : (Fin r → Fin r) → M) :
    ∑ s : Fin r → Fin r, (if Function.Bijective s then F s else 0) = ∑ σ : Equiv.Perm (Fin r), F ⇑σ := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun σ _ => (σ : Fin r → Fin r)) ?_ ?_ ?_ ?_
  · intro σ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
  · intro a _ b _ hab
    exact DFunLike.coe_injective hab
  · intro s hs
    have hb : Function.Bijective s := by simpa using hs
    exact ⟨Equiv.ofBijective s hb, Finset.mem_univ _, rfl⟩
  · intro σ _
    rfl

open MvPolynomial in
lemma mo508068_coeff_prod {K : Type*} [CommRing K] {r : ℕ} (s : Fin r → Fin r) :
    coeff (∑ u, Finsupp.single u 1 : Fin r →₀ ℕ) (∏ t, (X (s t) : MvPolynomial (Fin r) K)) =
      if Function.Bijective s then 1 else 0 := by
  have h1 : (∏ t, (X (s t) : MvPolynomial (Fin r) K)) =
      monomial (∑ t, Finsupp.single (s t) 1) 1 := by
    rw [monomial_sum_one]
    rfl
  rw [h1, coeff_monomial]
  have h2 : ((∑ t, Finsupp.single (s t) 1 : Fin r →₀ ℕ) = ∑ u, Finsupp.single u 1) ↔
      Function.Bijective s := by
    rw [mo508068_bij_iff]
    constructor
    · intro h v
      have := DFunLike.congr_fun h v
      rw [← mo508068_sum_single_apply s v, this, Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    · intro h
      ext v
      rw [mo508068_sum_single_apply, h v, Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
  simp only [h2]

open MvPolynomial in
lemma mo508068_stepA {K : Type*} [Field K] [Infinite K] {n r : ℕ}
    (φ : Matrix (Fin r → Fin n) (Fin r → Fin n) K)
    (H : ∀ g : (Matrix (Fin n) (Fin n) K)ˣ,
      tensorPow r (g : Matrix (Fin n) (Fin n) K) * φ =
        φ * tensorPow r (g : Matrix (Fin n) (Fin n) K)) :
    tensorPow r (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) K)) * φ.map C =
      φ.map C * tensorPow r (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) K)) := by
  set Xm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
    Matrix.of fun i j => X (i, j) with hXm
  have hev : ∀ x : Fin n × Fin n → K,
      (eval x).mapMatrix Xm = Matrix.of fun i j => x (i, j) := by
    intro x
    ext i j
    simp [Xm]
  have hφ : ∀ x : Fin n × Fin n → K, (eval x).mapMatrix (φ.map C) = φ := by
    intro x
    ext I J
    simp
  have hne : Xm.det ≠ 0 := by
    intro h0
    have h1 := congrArg (eval (fun p : Fin n × Fin n => if p.1 = p.2 then (1 : K) else 0)) h0
    rw [RingHom.map_det, hev] at h1
    have h2 : (Matrix.of fun i j : Fin n =>
        (fun p : Fin n × Fin n => if p.1 = p.2 then (1 : K) else 0) (i, j)) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    rw [h2] at h1
    simp at h1
  have hE : ∀ x : Fin n × Fin n → K, (eval x).mapMatrix
      (tensorPow r Xm * φ.map C - φ.map C * tensorPow r Xm) =
      tensorPow r (Matrix.of fun i j => x (i, j)) * φ - φ * tensorPow r (Matrix.of fun i j => x (i, j)) := by
    intro x
    have h3 : (eval x).mapMatrix (tensorPow r Xm) = tensorPow r (Matrix.of fun i j => x (i, j)) := by
      rw [← hev x, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, mo508068_tensorPow_map]
    rw [map_sub, map_mul, map_mul, hφ, h3]
  set Mx : Matrix (Fin r → Fin n) (Fin r → Fin n) (MvPolynomial (Fin n × Fin n) K) :=
    tensorPow r Xm * φ.map C - φ.map C * tensorPow r Xm with hMx
  have hdet : ∀ I J, Xm.det * Mx I J = 0 := by
    intro I J
    apply MvPolynomial.funext
    intro x
    rw [map_zero, map_mul, RingHom.map_det, hev]
    have e2 : eval x (Mx I J) =
        (tensorPow r (Matrix.of fun i j => x (i, j)) * φ -
          φ * tensorPow r (Matrix.of fun i j => x (i, j))) I J := by
      have := congrFun (congrFun (hE x) I) J
      simpa using this
    rw [e2]
    by_cases hd : (Matrix.of fun i j => x (i, j)).det = 0
    · rw [hd, zero_mul]
    · have hu : IsUnit (Matrix.of fun i j => x (i, j) : Matrix (Fin n) (Fin n) K) :=
        (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
      obtain ⟨u, hu'⟩ := hu
      have := H u
      rw [hu'] at this
      rw [this, sub_self, Matrix.zero_apply, mul_zero]
  refine Matrix.ext fun I J => ?_
  have h5 := (mul_eq_zero.mp (hdet I J)).resolve_left hne
  rw [hMx, Matrix.sub_apply] at h5
  exact sub_eq_zero.mp h5

open MvPolynomial in
lemma mo508068_stepB {K : Type*} [Field K] {n r : ℕ} (hr : r ≤ n)
    (φ : Matrix (Fin r → Fin n) (Fin r → Fin n) K)
    (hA : tensorPow r (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) K)) * φ.map C =
      φ.map C * tensorPow r (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) K)))
    (b Kk : Fin r → Fin n) :
    φ b Kk = ∑ σ : Equiv.Perm (Fin r),
      if Kk = b ∘ ⇑σ then φ (Fin.castLE hr) (Fin.castLE hr ∘ ⇑σ) else 0 := by
  classical
  have hιi : Function.Injective (Fin.castLE hr : Fin r → Fin n) := Fin.castLE_injective hr
  set Z : Fin n × Fin n → MvPolynomial (Fin r) K := fun p =>
    ∑ s : Fin r, if p = (Fin.castLE hr s, b s) then X s else 0 with hZ
  have h1 := congrFun (congrFun hA (Fin.castLE hr)) Kk
  simp only [Matrix.mul_apply, tensorPow, Matrix.of_apply, Matrix.map_apply] at h1
  have h2 := congrArg (bind₁ Z) h1
  simp only [map_sum, map_mul, map_prod, bind₁_X_right, bind₁_C_right] at h2
  have hZ1 : ∀ (t : Fin r) (J : Fin r → Fin n),
      Z (Fin.castLE hr t, J t) = if J t = b t then X t else 0 := by
    intro t J
    simp only [hZ, Prod.mk.injEq, hιi.eq_iff]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs
      simp [Ne.symm hs]
    · simp
  have hL : (∑ J, (∏ t, Z (Fin.castLE hr t, J t)) * C (φ J Kk)) =
      (∏ t, (X t : MvPolynomial (Fin r) K)) * C (φ b Kk) := by
    have : ∀ J : Fin r → Fin n, (∏ t, Z (Fin.castLE hr t, J t)) =
        if J = b then ∏ t, (X t : MvPolynomial (Fin r) K) else 0 := by
      intro J
      simp only [hZ1]
      rw [Fintype.prod_ite_zero]
      simp [funext_iff]
    simp only [this, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hR : ∀ J : Fin r → Fin n, (∏ t, Z (J t, Kk t)) =
      ∑ s : Fin r → Fin r, if (J = Fin.castLE hr ∘ s ∧ Kk = b ∘ s)
        then ∏ t, (X (s t) : MvPolynomial (Fin r) K) else 0 := by
    intro J
    simp only [hZ]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Fintype.prod_ite_zero]
    simp [funext_iff, forall_and]
  have h3 := congrArg (coeff (∑ u, Finsupp.single u 1 : Fin r →₀ ℕ)) h2
  rw [hL, mul_comm, coeff_C_mul] at h3
  have h4 : coeff (∑ u, Finsupp.single u 1 : Fin r →₀ ℕ) (∏ t, (X t : MvPolynomial (Fin r) K)) = 1 := by
    simpa using mo508068_coeff_prod (K := K) (id : Fin r → Fin r)
  have hite : ∀ (P : Prop) [Decidable P] (Q : MvPolynomial (Fin r) K),
      coeff (∑ u, Finsupp.single u 1 : Fin r →₀ ℕ) (if P then Q else 0) =
        if P then coeff (∑ u, Finsupp.single u 1 : Fin r →₀ ℕ) Q else 0 := by
    intro P _ Q
    split_ifs <;> simp
  simp only [hR, Finset.mul_sum, coeff_sum, coeff_C_mul, h4, mul_one, hite,
    mo508068_coeff_prod] at h3
  rw [h3, Finset.sum_comm]
  have h5 : ∀ s : Fin r → Fin r,
      (∑ J : Fin r → Fin n, φ (Fin.castLE hr) J *
        (if (J = Fin.castLE hr ∘ s ∧ Kk = b ∘ s) then (if Function.Bijective s then (1 : K) else 0)
          else 0)) =
      if Function.Bijective s then
        (if Kk = b ∘ s then φ (Fin.castLE hr) (Fin.castLE hr ∘ s) else 0) else 0 := by
    intro s
    by_cases hb : Function.Bijective s
    · simp only [hb, if_true]
      by_cases hk : Kk = b ∘ s
      · simp [hk, mul_ite, Finset.sum_ite_eq']
      · simp [hk]
    · simp only [hb, if_false]
      simp
  simp only [h5]
  exact mo508068_sum_perm (fun s => if Kk = b ∘ s then φ (Fin.castLE hr) (Fin.castLE hr ∘ s) else 0)

theorem OMA.solution : type_of% @OMA.S_mo_508068.main := by
  intro K _ _ n r hr
  refine ⟨fun φ => ⟨fun H => ?_, ?_⟩, fun c h σ => mo508068_inj hr c h σ⟩
  · refine ⟨fun σ => φ (Fin.castLE hr) (Fin.castLE hr ∘ ⇑σ), ?_⟩
    have hA := mo508068_stepA φ H
    ext b Kk
    rw [mo508068_stepB hr φ hA b Kk]
    simp only [Matrix.sum_apply, Matrix.smul_apply, permOp, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have : (Kk = b ∘ ⇑σ) ↔ (b = Kk ∘ ⇑σ⁻¹) := by
      constructor
      · rintro rfl
        ext t
        simp
      · rintro rfl
        ext t
        simp
    simp only [this]
  · rintro ⟨c, rfl⟩ g
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      mo508068_comm]
