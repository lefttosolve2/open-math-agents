import OMAStatements.S_mo_356010

open Module Polynomial
open scoped Matrix

namespace OMA.CasselsDescent

open OMA.S_mo_356010

noncomputable section

variable {k : Type*} [Field k]

private theorem quotient_identity (f : k[X]) (x : k) :
    (X - C x) * quotientAt f x + C (f.eval x) = f := by
  rw [quotientAt, ← modByMonic_X_sub_C_eq_C_eval, add_comm, modByMonic_add_div]

private theorem quotient_derivative (f : k[X]) (x : k) :
    (quotientAt f x).eval x = f.derivative.eval x := by
  have h := congrArg (fun p : k[X] => p.derivative.eval x) (quotient_identity f x)
  simpa [derivative_add, derivative_mul, derivative_sub] using h

private theorem quotient_specializes (f : k[X]) (x : k) :
    (universalQuotient f).map (evalRingHom x) = quotientAt f x := by
  rw [universalQuotient, map_divByMonic _ (monic_X_sub_C _)]
  have he : (evalRingHom x).comp C = RingHom.id k := by ext r; simp
  simp [quotientAt, map_map, he]

private theorem table00 (f : k[X]) (m : ℕ) (x y : k) :
    specialize x y (table f m 0 0) = -AdjoinRoot.mk f (quotientAt f x) := by
  classical
  simp only [table, Fin.cases_zero, specialize, eval_C, eval_neg]
  rw [← coe_evalRingHom, hom_eval₂]
  simp only [coe_evalRingHom, eval_C]
  have he : (evalRingHom (AdjoinRoot.of f x)).comp (mapRingHom (AdjoinRoot.of f)) =
      (AdjoinRoot.of f).comp (evalRingHom x) := by ext <;> simp
  rw [he, ← eval₂_map, quotient_specializes]
  simp [← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]

@[simp] private theorem table0s (f : k[X]) (m : ℕ) (x y : k) (j : Fin m) :
    specialize x y (table f m 0 j.succ) =
      AdjoinRoot.of f y * (AdjoinRoot.root f - AdjoinRoot.of f x) ^ (j : ℕ) := by
  simp [table, specialize]

@[simp] private theorem tables0 (f : k[X]) (m : ℕ) (x y : k) (i : Fin m) :
    specialize x y (table f m i.succ 0) =
      AdjoinRoot.of f y * (AdjoinRoot.root f - AdjoinRoot.of f x) ^ (i : ℕ) := by
  simp [table, specialize]

@[simp] private theorem tabless (f : k[X]) (m : ℕ) (x y : k) (i j : Fin m) :
    specialize x y (table f m i.succ j.succ) =
      (AdjoinRoot.root f - AdjoinRoot.of f x) ^ ((i : ℕ) + (j : ℕ) + 1) := by
  simp [table, specialize]

private def shift (f : k[X]) (x : k) : k[X] := f.comp (X + C x)

private theorem shift_monic {f : k[X]} (hf : f.Monic) (x : k) :
    (shift f x).Monic := hf.comp (monic_X_add_C x) (by simp)

private theorem shift_degree (f : k[X]) (x : k) :
    (shift f x).natDegree = f.natDegree := by
  simp [shift, natDegree_comp]

private def shiftEquiv (f : k[X]) (x : k) : AdjoinRoot (shift f x) ≃ₐ[k] AdjoinRoot f :=
  let go := AdjoinRoot.liftAlgHom _ (Algebra.ofId k _) (AdjoinRoot.root f - AdjoinRoot.of f x)
    (by
      change aeval _ (shift f x) = 0
      rw [shift, aeval_comp]
      simp [AdjoinRoot.algebraMap_eq])
  let back := AdjoinRoot.liftAlgHom f (Algebra.ofId k _)
    (AdjoinRoot.root (shift f x) + AdjoinRoot.of (shift f x) x)
    (by
      change aeval _ f = 0
      rw [← show aeval (AdjoinRoot.root (shift f x)) (X + C x) =
        AdjoinRoot.root (shift f x) + AdjoinRoot.of (shift f x) x by
          simp, ← aeval_comp]
      change aeval (AdjoinRoot.root (shift f x)) (shift f x) = 0
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  AlgEquiv.ofAlgHom go back
    (by ext; simp [go, back, AdjoinRoot.algebraMap_eq])
    (by ext; simp [go, back, AdjoinRoot.algebraMap_eq])

@[simp] private theorem shiftEquiv_root (f : k[X]) (x : k) :
    shiftEquiv f x (AdjoinRoot.root (shift f x)) =
      AdjoinRoot.root f - AdjoinRoot.of f x := by
  simp [shiftEquiv]

private theorem norm_shift {f : k[X]} (hf : f.Monic) (x : k) :
    Algebra.norm k (AdjoinRoot.root f - AdjoinRoot.of f x) =
      (-1) ^ f.natDegree * f.eval x := by
  rw [← shiftEquiv_root f x, Algebra.norm_eq_of_algEquiv]
  let pb := AdjoinRoot.powerBasis (shift_monic hf x).ne_zero
  change Algebra.norm k pb.gen = _
  rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    AdjoinRoot.minpoly_powerBasis_gen_of_monic (shift_monic hf x)]
  have hdim : pb.dim = f.natDegree := shift_degree f x
  rw [hdim]
  simp [shift, coeff_zero_eq_eval_zero, eval_comp]


private theorem quotient_monic {f : k[X]} (hf : f.Monic) (m : ℕ)
    (hd : f.natDegree = m + 1) (x : k) : (quotientAt f x).Monic := by
  have h : f.degree ≠ 0 := by
    rw [degree_eq_natDegree hf.ne_zero, hd]
    exact_mod_cast Nat.succ_ne_zero m
  simpa [quotientAt, Monic, hf.leadingCoeff] using leadingCoeff_divByMonic_X_sub_C f h x

private theorem quotient_degree {f : k[X]} (m : ℕ)
    (hd : f.natDegree = m + 1) (x : k) : (quotientAt f x).natDegree = m := by
  simp [quotientAt, natDegree_divByMonic f (monic_X_sub_C x), hd]

private def rootEvaluation (f : k[X]) (x : k) (hx : f.eval x = 0) :
    AdjoinRoot f →ₐ[k] k :=
  AdjoinRoot.liftAlgHom f (AlgHom.id k k) x (by exact hx)

@[simp] private theorem rootEvaluation_mk (f : k[X]) (x : k) (hx : f.eval x = 0)
    (p : k[X]) : rootEvaluation f x hx (AdjoinRoot.mk f p) = p.eval x := by
  rfl

private theorem branch_factor (f : k[X]) (x : k) (hx : f.eval x = 0) :
    f = (X - C x) * quotientAt f x := by
  simpa [hx] using (quotient_identity f x).symm

private theorem branch_coprime (g : k[X]) (x : k) (hd : g.eval x ≠ 0) :
    IsCoprime (X - C x) g := by
  refine ⟨-(C (g.eval x)⁻¹ * quotientAt g x), C (g.eval x)⁻¹, ?_⟩
  have he : C ((g.eval x)⁻¹) * C (g.eval x) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hd, map_one]
  calc
    _ = C (g.eval x)⁻¹ * (g - (X - C x) * quotientAt g x) := by ring
    _ = 1 := by
      have hg : g - (X - C x) * quotientAt g x = C (g.eval x) := by
        rw [sub_eq_iff_eq_add, add_comm, quotient_identity]
      rw [hg, he]

private theorem quotient_map_mk (f g : k[X]) (hg : g ∣ f) (p : k[X]) :
    AdjoinRoot.algHomOfDvd k f g hg (AdjoinRoot.mk f p) = AdjoinRoot.mk g p := by
  let F := AdjoinRoot.algHomOfDvd k f g hg
  change F (AdjoinRoot.mk f p) = _
  rw [← AdjoinRoot.aeval_eq p, ← show aeval (F (AdjoinRoot.root f)) p =
    F (aeval (AdjoinRoot.root f) p) by rw [aeval_algHom]; rfl]
  rw [show F (AdjoinRoot.root f) = _ from AdjoinRoot.algHomOfDvd_root f g hg,
    AdjoinRoot.aeval_eq]

private def branchEquiv (f : k[X]) (x : k) (hx : f.eval x = 0)
    (hg : (quotientAt f x).eval x ≠ 0) :
    AdjoinRoot f ≃ₐ[k] k × AdjoinRoot (quotientAt f x) := by
  let g := quotientAt f x
  have fact : f = (X - C x) * g := branch_factor f x hx
  have hgf : g ∣ f := ⟨X - C x, by simpa [mul_comm] using fact⟩
  let φ := (rootEvaluation f x hx).prod (AdjoinRoot.algHomOfDvd k f g hgf)
  have hφ (p : k[X]) : φ (AdjoinRoot.mk f p) = (p.eval x, AdjoinRoot.mk g p) := by
    ext
    · exact rootEvaluation_mk f x hx p
    · exact quotient_map_mk f g hgf p
  refine AlgEquiv.ofBijective φ ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero φ).2
    intro t ht
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective t
    rw [hφ, Prod.mk_eq_zero] at ht
    have hlin : X - C x ∣ p := dvd_iff_isRoot.mpr ht.1
    have hdiv : g ∣ p := AdjoinRoot.mk_eq_zero.mp ht.2
    exact AdjoinRoot.mk_eq_zero.mpr
      (by rw [fact]; exact (branch_coprime g x hg).mul_dvd hlin hdiv)
  · rintro ⟨u, v⟩
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective v
    let d := (u - p.eval x) / g.eval x
    refine ⟨AdjoinRoot.mk f (p + C d * g), ?_⟩
    rw [hφ]
    have hg' : g.eval x ≠ 0 := hg
    congr 1
    · simp only [eval_add, eval_mul, eval_C, d, div_mul_cancel₀ _ hg']
      ring
    · change AdjoinRoot.mk g (p + C d * g) = AdjoinRoot.mk g p
      simp [AdjoinRoot.mk_self]

private theorem branchEquiv_mk (f : k[X]) (x : k) (hx : f.eval x = 0)
    (hg : (quotientAt f x).eval x ≠ 0) (p : k[X]) :
    branchEquiv f x hx hg (AdjoinRoot.mk f p) =
      (p.eval x, AdjoinRoot.mk (quotientAt f x) p) := by
  ext
  · exact rootEvaluation_mk f x hx p
  · exact quotient_map_mk f (quotientAt f x) _ p

private theorem norm_prod {A : Type*} [CommRing A] [Algebra k A]
    [Module.Free k A] [Module.Finite k A] (u : k) (v : A) :
    Algebra.norm k (u, v) = u * Algebra.norm k v := by
  have he : Algebra.lmul k (k × A) (u, v) =
      LinearMap.prodMap (Algebra.lmul k k u) (Algebra.lmul k A v) := by
    ext <;> rfl
  rw [Algebra.norm_apply, he, LinearMap.det_prodMap, ← Algebra.norm_apply,
    ← Algebra.norm_apply]
  simp

private def standardBasis (f : k[X]) (hf : f.Monic) (m : ℕ)
    (hd : f.natDegree = m + 1) : Basis (Fin (m + 1)) k (AdjoinRoot f) :=
  (AdjoinRoot.powerBasis' hf).basis.reindex (finCongr hd)

private theorem standardBasis_apply (f : k[X]) (hf : f.Monic) (m : ℕ)
    (hd : f.natDegree = m + 1) (i : Fin (m + 1)) :
    standardBasis f hf m hd i = AdjoinRoot.root f ^ (i : ℕ) := by
  simp [standardBasis]
  rfl

private def shiftedBasis (f : k[X]) (hf : f.Monic) (m : ℕ)
    (hd : f.natDegree = m + 1) (x : k) : Basis (Fin (m + 1)) k (AdjoinRoot f) :=
  (standardBasis (shift f x) (shift_monic hf x) m ((shift_degree f x).trans hd)).map
    (shiftEquiv f x).toLinearEquiv

private theorem shiftedBasis_apply (f : k[X]) (hf : f.Monic) (m : ℕ)
    (hd : f.natDegree = m + 1) (x : k) (i : Fin (m + 1)) :
    shiftedBasis f hf m hd x i = (AdjoinRoot.root f - AdjoinRoot.of f x) ^ (i : ℕ) := by
  simp [shiftedBasis, standardBasis_apply]

private theorem shiftedBasis_det (f : k[X]) (hf : f.Monic) (m : ℕ)
    (hd : f.natDegree = m + 1) (x : k) :
    (standardBasis f hf m hd).det (shiftedBasis f hf m hd x) = 1 := by
  classical
  let b := standardBasis f hf m hd
  let c := shiftedBasis f hf m hd x
  have h (i j : Fin (m + 1)) :
      b.toMatrix c i j = ((X - C x) ^ (j : ℕ)).coeff (i : ℕ) := by
    rw [Basis.toMatrix_apply, shiftedBasis_apply, ← AdjoinRoot.mk_X,
      ← AdjoinRoot.mk_C, ← map_sub, ← map_pow]
    rw [show b = (AdjoinRoot.powerBasisAux' hf).reindex (finCongr hd) from rfl,
      Basis.repr_reindex_apply, AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
      AdjoinRoot.modByMonicHom_mk]
    rw [(modByMonic_eq_self_iff hf).2]
    · rfl
    · rw [degree_eq_natDegree hf.ne_zero, degree_pow]
      simp only [degree_X_sub_C, nsmul_one, hd]
      exact_mod_cast j.isLt
  change b.det c = 1
  rw [Basis.det_apply, Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro i _
    rw [h]
    have hm := (monic_X_sub_C x).pow (i : ℕ)
    simpa [Monic, leadingCoeff, natDegree_pow] using hm
  · intro i j hji
    rw [h]
    apply coeff_eq_zero_of_natDegree_lt
    simpa [natDegree_pow] using hji

private theorem cons_det {A : Type*} [AddCommGroup A] [Module k A]
    {m : ℕ} (b : Basis (Fin (m + 1)) k A) (a₀ : A) :
    b.det (Fin.cons a₀ (fun i : Fin m => b i.succ)) = b.repr a₀ 0 := by
  classical
  let M := b.toMatrix (Fin.cons a₀ (fun i : Fin m => b i.succ))
  have hz (j : Fin m) : M 0 j.succ = 0 := by
    simp [M, Basis.toMatrix_apply, Basis.repr_self, Fin.succ_ne_zero]
  have htail : M.submatrix Fin.succ (0 : Fin (m+1)).succAbove = (1 : Matrix (Fin m) (Fin m) k) := by
    ext i j
    simp [M, Basis.toMatrix_apply, Basis.repr_self, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  change M.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, htail]
  simp [hz, M, Basis.toMatrix_apply]

private theorem quotient_mul (f : k[X]) (x : k) :
    (AdjoinRoot.root f - AdjoinRoot.of f x) * (-AdjoinRoot.mk f (quotientAt f x)) =
      AdjoinRoot.of f (f.eval x) := by
  have h := congrArg (AdjoinRoot.mk f) (quotient_identity f x)
  simp only [map_add, map_mul, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.mk_self] at h
  linear_combination -h

private theorem root_sub_isUnit (f : k[X]) (x : k) (hx : f.eval x ≠ 0) :
    IsUnit (AdjoinRoot.root f - AdjoinRoot.of f x) := by
  have h : IsUnit (AdjoinRoot.of f (f.eval x)) :=
    (isUnit_iff_ne_zero.mpr hx).map (AdjoinRoot.of f)
  rw [← quotient_mul] at h
  exact isUnit_of_mul_isUnit_left h

private theorem norm_neg {A : Type*} [CommRing A] [Algebra k A] {m : ℕ}
    (b : Basis (Fin (m + 1)) k A) (a : A) :
    Algebra.norm k (-a) = (-1) ^ (m + 1) * Algebra.norm k a := by
  have he : (algebraMap k A) (-1) = -1 := by simp
  rw [← neg_one_mul a, map_mul, ← he, Algebra.norm_algebraMap_of_basis b]
  simp

private theorem eval_is_coord (f : k[X]) (hf : f.Monic) (m : ℕ)
    (hd : f.natDegree = m + 1) (x : k) (hx : f.eval x = 0) :
    (shiftedBasis f hf m hd x).coord 0 = (rootEvaluation f x hx).toLinearMap := by
  apply (shiftedBasis f hf m hd x).ext
  intro i
  rw [Basis.coord_apply, Basis.repr_self, shiftedBasis_apply]
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    have hr : rootEvaluation f x hx (AdjoinRoot.root f) = x := by
      simpa only [AdjoinRoot.mk_X, eval_X] using rootEvaluation_mk f x hx X
    have ho : rootEvaluation f x hx (AdjoinRoot.of f x) = x := by
      simpa only [AdjoinRoot.mk_C, eval_C] using rootEvaluation_mk f x hx (C x)
    change (Finsupp.single i.succ 1) 0 =
      rootEvaluation f x hx ((AdjoinRoot.root f - AdjoinRoot.of f x) ^ (i.succ : ℕ))
    simp [map_sub, map_pow, hr, ho, Fin.succ_ne_zero]

private theorem eval_projected {f : k[X]} (ℓ : AdjoinRoot f →ₗ[k] k)
    (p : (AdjoinRoot f)[X]) (x : k) :
    (p.sum fun j v => monomial j (ℓ v)).eval x = ℓ (p.eval (AdjoinRoot.of f x)) := by
  rw [show p.eval (AdjoinRoot.of f x) = _ from eval_eq_sum]
  simp only [Polynomial.sum_def, map_sum, eval_finsetSum, eval_monomial, ← map_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (p.coeff j), ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul]
  exact mul_comm _ _

private theorem evaluate_scalarPolynomial {f : k[X]} (ℓ : AdjoinRoot f →ₗ[k] k)
    (p : ((AdjoinRoot f)[X])[X]) (x y : k) :
    ((scalarPolynomial ℓ p).eval (C y)).eval x = ℓ (specialize x y p) := by
  rw [scalarPolynomial, specialize, show p.eval (C (AdjoinRoot.of f y)) = _ from eval_eq_sum]
  simp only [Polynomial.sum_def, map_sum, eval_finsetSum, eval_monomial, eval_mul,
    eval_C, ← map_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm ((p.coeff j).eval (AdjoinRoot.of f x)),
    ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul,
    AdjoinRoot.algebraMap_eq, ← eval_projected]
  simp only [Polynomial.sum_def, eval_finsetSum, eval_monomial, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The specialized table is the Gram table of a basis divided by the descent unit. -/
private theorem table_identity (f : k[X]) (hf : f.Monic) (hs : f.Separable)
    (m : ℕ) (hd : f.natDegree = m + 1) (x y : k) (hxy : y ^ 2 = f.eval x) :
    let a := AdjoinRoot.root f - AdjoinRoot.of f x
    let α := descentUnit f x y
    let b := powerCoordinates f hf m hd
    let t := fun i j => specialize x y (table f m i j)
    IsUnit α ∧
      (y ≠ 0 → α = a) ∧
      (y = 0 → ∃ e : AdjoinRoot f ≃ₐ[k] k × AdjoinRoot (quotientAt f x),
        e (AdjoinRoot.root f) = (x, AdjoinRoot.root (quotientAt f x)) ∧
        e α = (-(f.derivative.eval x),
          AdjoinRoot.root (quotientAt f x) - AdjoinRoot.of (quotientAt f x) x)) ∧
      ∃ v : Basis (Fin (m + 1)) k (AdjoinRoot f),
        (b.det v) ^ 2 = Algebra.norm k (-α) ∧
        (∀ i j, α * t i j = v i * v j) ∧
        (Even (m + 1) → (b.det v) ^ 2 = Algebra.norm k α) := by
  classical
  dsimp only
  let a := AdjoinRoot.root f - AdjoinRoot.of f x
  let q := AdjoinRoot.mk f (quotientAt f x)
  let α := descentUnit f x y
  let b := standardBasis f hf m hd
  let c := shiftedBasis f hf m hd x
  let Y := AdjoinRoot.of f y
  let s : AdjoinRoot f := if y = 0 then -q else Y
  let v : Fin (m + 1) → AdjoinRoot f := Fin.cons s (fun i : Fin m => c i.succ)
  have hc (i : Fin (m+1)) : c i = a ^ (i : ℕ) := shiftedBasis_apply f hf m hd x i
  have hmul : a * (-q) = Y ^ 2 := by
    dsimp [a, q, Y]
    rw [quotient_mul, ← hxy, map_pow]
  have hb (p : AdjoinRoot f) :
      b.det (Fin.cons p (fun i : Fin m => c i.succ)) = c.repr p 0 := by
    have he : b.det = c.det := by
      rw [AlternatingMap.eq_smul_basis_det c b.det]
      simp [b, c, shiftedBasis_det]
    rw [he, cons_det]
  have hdata :
      IsUnit α ∧ (y ≠ 0 → α = a) ∧
      (∀ hy : y = 0, ∃ e : AdjoinRoot f ≃ₐ[k] k × AdjoinRoot (quotientAt f x),
        e (AdjoinRoot.root f) = (x, AdjoinRoot.root (quotientAt f x)) ∧
        e α = (-f.derivative.eval x,
          AdjoinRoot.root (quotientAt f x) - AdjoinRoot.of (quotientAt f x) x)) ∧
      b.det v ≠ 0 ∧
      Algebra.norm k α = (-1) ^ (m + 1) * (b.det v)^2 ∧
      α * (-q) = s^2 ∧ α * Y = s * a ∧ α * a = a^2 := by
    by_cases hy : y = 0
    · let g := quotientAt f x
      have hx : f.eval x = 0 := by simpa [hy] using hxy.symm
      have hd' : f.derivative.eval x ≠ 0 :=
        hs.eval₂_derivative_ne_zero (RingHom.id k) (by exact hx)
      have hg : g.eval x ≠ 0 := by simpa only [g, quotient_derivative] using hd'
      let e := branchEquiv f x hx hg
      have hr : e (AdjoinRoot.root f) = (x, AdjoinRoot.root g) := by
        simpa only [AdjoinRoot.mk_X, eval_X] using branchEquiv_mk f x hx hg X
      have hx' : e (AdjoinRoot.of f x) = (x, AdjoinRoot.of g x) := by
        simpa only [AdjoinRoot.mk_C, eval_C] using branchEquiv_mk f x hx hg (C x)
      have hq : e q = (g.eval x, 0) := by
        simpa only [e, q, g, AdjoinRoot.mk_self] using branchEquiv_mk f x hx hg g
      have hα : α = a - q := by simp [α, descentUnit, hy, a, q]
      have hαe : e α = (-g.eval x, AdjoinRoot.root g - AdjoinRoot.of g x) := by
        rw [hα, map_sub, show e a = (0, AdjoinRoot.root g - AdjoinRoot.of g x) by
          simp [a, hr, hx'], hq]
        simp
      have hu : IsUnit α := by
        have h : IsUnit (e α) := by
          rw [hαe, Prod.isUnit_iff]
          exact ⟨(isUnit_iff_ne_zero.mpr hg).neg, root_sub_isUnit g x hg⟩
        simpa using h.map e.symm
      have hs' : s = -q := by simp [s, hy]
      have hdet : b.det v = -g.eval x := by
        rw [show b.det v = c.repr s 0 from hb s, hs']
        change c.coord 0 (-q) = _
        rw [show c.coord 0 = _ from eval_is_coord f hf m hd x hx]
        simp [q, rootEvaluation_mk, g]
      have hgmonic : g.Monic := quotient_monic hf m hd x
      let : Module.Free k (AdjoinRoot g) := hgmonic.free_adjoinRoot
      let : Module.Finite k (AdjoinRoot g) := hgmonic.finite_adjoinRoot
      have hnorm : Algebra.norm k α = (-1) ^ (m+1) * (b.det v)^2 := by
        rw [← Algebra.norm_eq_of_algEquiv e α, hαe, CasselsDescent.norm_prod, norm_shift hgmonic,
          quotient_degree m hd x, hdet, pow_succ]
        ring
      have hY : Y = 0 := by simp [Y, hy]
      have haq : a * (-q) = 0 := by simpa [hY] using hmul
      refine ⟨hu, fun h => (h hy).elim, fun _ => ⟨e, hr, ?_⟩,
        hdet ▸ neg_ne_zero.mpr hg, hnorm, ?_, ?_, ?_⟩
      · rwa [quotient_derivative] at hαe
      · rw [hα, hs', sub_mul, haq]; ring
      · rw [hY, hs', mul_zero, mul_comm, haq]
      · rw [hα, sub_mul, mul_comm q a]
        linear_combination haq
    · have hα : α = a := by simp [α, descentUnit, hy, a]
      have hs' : s = Y := by simp [s, hy]
      have hx : f.eval x ≠ 0 := hxy ▸ pow_ne_zero _ hy
      have hdet : b.det v = y := by
        rw [show b.det v = c.repr s 0 from hb s, hs']
        have hc0 : c 0 = 1 := by simp [hc]
        rw [show Y = y • c 0 by simp [Y, hc0, Algebra.smul_def, AdjoinRoot.algebraMap_eq]]
        simp
      refine ⟨hα ▸ root_sub_isUnit f x hx, fun _ => hα, fun h => (hy h).elim,
        hdet ▸ hy, ?_, ?_, ?_, ?_⟩
      · rw [hα, show a = _ from rfl, norm_shift hf, hd, hdet, hxy]
      · rw [hα, hs', hmul]
      · rw [hα, hs', mul_comm]
      · rw [hα, pow_two]
  obtain ⟨hu, ha, hbranch, hdet0, hnorm, h00, h0s, hss⟩ := hdata
  obtain ⟨hli, hspan⟩ := (b.is_basis_iff_det).2 (isUnit_iff_ne_zero.mpr hdet0)
  let B := Basis.mk hli hspan.ge
  have hB : (B : Fin (m+1) → AdjoinRoot f) = v := Basis.coe_mk hli hspan.ge
  refine ⟨hu, ha, hbranch, B, ?_, ?_, ?_⟩
  · change (b.det B)^2 = Algebra.norm k (-α)
    rw [hB, norm_neg b, hnorm, ← mul_assoc, ← mul_pow]
    simp
  · intro i j
    change α * _ = B i * B j
    rw [hB]
    cases i using Fin.cases <;> cases j using Fin.cases
    · rw [table00]; simpa [q, v, pow_two] using h00
    · rename_i j
      simp only [table0s, v, Fin.cons_zero, Fin.cons_succ, hc, Fin.val_succ]
      rw [← mul_assoc, h0s, pow_succ']
      ring
    · rename_i i
      simp only [tables0, v, Fin.cons_zero, Fin.cons_succ, hc, Fin.val_succ]
      rw [← mul_assoc, h0s, pow_succ']
      ring
    · rename_i i j
      simp only [tabless, v, Fin.cons_succ, hc, Fin.val_succ]
      rw [pow_succ', ← mul_assoc, hss, ← pow_add, ← pow_add]
      congr 1
      omega
  · intro he
    change (b.det B)^2 = _
    rw [hB, hnorm, he.neg_one_pow, one_mul]

private def coefficientPairing {f : k[X]} (hf : f.Monic) (m : ℕ) (r : AdjoinRoot f) :
    AdjoinRoot f →ₗ[k] AdjoinRoot f →ₗ[k] k :=
  (LinearMap.mul k (AdjoinRoot f)).compr₂
    ((coeffFunctional hf m).comp (Algebra.lmul k (AdjoinRoot f) r))

private theorem coefficientPairing_apply {f : k[X]} (hf : f.Monic) (m : ℕ)
    (r a b : AdjoinRoot f) :
    coefficientPairing hf m r a b = coeffFunctional hf m (r * a * b) := by
  change coeffFunctional hf m (r * (a * b)) = _
  rw [mul_assoc]

private theorem gram_eq_toMatrix {f : k[X]} (hf : f.Monic) {m : ℕ} (r : AdjoinRoot f)
    (v : Basis (Fin (m + 1)) k (AdjoinRoot f)) :
    gram hf r v = LinearMap.toMatrix₂ v v (coefficientPairing hf m r) := by
  ext i j
  rw [LinearMap.toMatrix₂_apply, coefficientPairing_apply]
  rfl

private theorem coefficient_reduce {f : k[X]} (hf : f.Monic) (m : ℕ)
    (hd : f.natDegree = m + 1) (p : k[X]) (hp : p.natDegree ≤ m) (j : ℕ) :
    coeffFunctional hf j (AdjoinRoot.mk f p) = p.coeff j := by
  change (AdjoinRoot.modByMonicHom hf (AdjoinRoot.mk f p)).coeff j = _
  rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hf).2]
  rw [degree_eq_natDegree hf.ne_zero]
  have hdeg : p.natDegree < f.natDegree := by omega
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg)

private theorem remainder_repr {f : k[X]} (hf : f.Monic) (a : AdjoinRoot f) :
    AdjoinRoot.mk f (AdjoinRoot.modByMonicHom hf a) = a := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  simp [AdjoinRoot.modByMonicHom_mk, modByMonic_eq_sub_mul_div, AdjoinRoot.mk_self]

private theorem remainder_degree {f : k[X]} (hf : f.Monic) (m : ℕ)
    (hd : f.natDegree = m + 1) (a : AdjoinRoot f) :
    (AdjoinRoot.modByMonicHom hf a).natDegree ≤ m := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  have hf1 : f ≠ 1 := by
    intro e
    rw [e, natDegree_one] at hd
    omega
  have h := natDegree_modByMonic_lt p hf hf1
  rw [hd] at h
  rw [AdjoinRoot.modByMonicHom_mk]
  exact Nat.lt_succ_iff.mp h

private theorem coefficient_theta {f : k[X]} (hf : f.Monic) (m : ℕ)
    (hd : f.natDegree = m + 1) (hm : 3 ≤ m) (a : AdjoinRoot f) :
    coeffFunctional hf m (AdjoinRoot.root f * a) =
      coeffFunctional hf (m - 1) a - f.coeff m * coeffFunctional hf m a := by
  let p := AdjoinRoot.modByMonicHom hf a
  have hp : p.natDegree ≤ m := remainder_degree hf m hd a
  let q := X * p - C (p.coeff m) * f
  have hq : q.natDegree ≤ m := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp only [q, coeff_sub, coeff_X_mul, coeff_C_mul]
    by_cases h : j = m
    · subst j
      rw [show f.coeff (m + 1) = 1 by simpa [leadingCoeff, hd] using hf.leadingCoeff]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j by omega),
        coeff_eq_zero_of_natDegree_lt (show f.natDegree < j + 1 by omega)]
      simp
  have hmk : AdjoinRoot.mk f q = AdjoinRoot.root f * a := by
    simp [q, p, remainder_repr hf, AdjoinRoot.mk_self]
  rw [← hmk, coefficient_reduce hf m hd q hq]
  change q.coeff m = p.coeff (m - 1) - f.coeff m * p.coeff m
  have hshift : (X * p).coeff m = p.coeff (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [coeff_X_mul]
  simp only [q, coeff_sub, coeff_C_mul, hshift]
  ring

private theorem coefficient_faithful {f : k[X]} (hf : f.Monic) (m : ℕ)
    (hd : f.natDegree = m + 1) (a : AdjoinRoot f)
    (h : ∀ b, coeffFunctional hf m (a * b) = 0) : a = 0 := by
  let p := AdjoinRoot.modByMonicHom hf a
  have hp : p.natDegree ≤ m := remainder_degree hf m hd a
  by_contra ha
  have hp0 : p ≠ 0 := by
    intro e
    apply ha
    rw [← remainder_repr hf a, show AdjoinRoot.modByMonicHom hf a = 0 from e, map_zero]
  let e := m - p.natDegree
  have he : p.natDegree + e = m := by dsimp [e]; omega
  have hdeg : (p * X ^ e).natDegree ≤ m := by
    apply natDegree_mul_le.trans
    simpa only [natDegree_pow, natDegree_X, mul_one] using he.le
  specialize h (AdjoinRoot.mk f (X ^ e))
  rw [← remainder_repr hf a, ← map_mul, coefficient_reduce hf m hd _ hdeg] at h
  change (p * X ^ e).coeff m = 0 at h
  rw [coeff_mul_X_pow', if_pos (show e ≤ m by omega),
    show m - e = p.natDegree by omega] at h
  exact (leadingCoeff_ne_zero.mpr hp0) h

private theorem gram_reference_det {f : k[X]} (hf : f.Monic) (m : ℕ)
    (hd : f.natDegree = m + 1) : (gram hf 1 (powerCoordinates f hf m hd)).det ≠ 0 := by
  let G := gram hf 1 (powerCoordinates f hf m hd)
  let R := G.submatrix id (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
  have entry (i j : Fin (m + 1)) (h : (i : ℕ) + (j : ℕ) ≤ m) :
      G i j = (X ^ ((i : ℕ) + (j : ℕ)) : k[X]).coeff m := by
    change coeffFunctional hf m (1 * standardBasis f hf m hd i * standardBasis f hf m hd j) = _
    rw [one_mul, standardBasis_apply, standardBasis_apply, ← pow_add, ← AdjoinRoot.mk_X,
      ← map_pow, coefficient_reduce hf m hd]
    simpa [natDegree_pow] using h
  have reverse (j : Fin (m + 1)) : (↑(Fin.revPerm j) : ℕ) = m - (j : ℕ) := by
    rw [show Fin.revPerm j = j.rev from rfl, Fin.val_rev]
    omega
  have diag (i : Fin (m + 1)) : R i i = 1 := by
    have hi : (i : ℕ) ≤ m := by omega
    change G i (Fin.revPerm i) = 1
    rw [entry _ _ (by rw [reverse]; omega), reverse, show (i : ℕ) + (m - (i : ℕ)) = m by omega]
    simp
  have tri : R.IsLowerTriangular := by
    intro i j hij
    change G i (Fin.revPerm j) = 0
    have hlt : (i : ℕ) < (j : ℕ) := hij
    have hj : (j : ℕ) ≤ m := by omega
    rw [entry _ _ (by rw [reverse]; omega)]
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_pow, natDegree_X, mul_one, reverse]
    omega
  have hR : R.det = 1 := by rw [Matrix.det_of_isLowerTriangular R tri]; simp [diag]
  intro h
  rw [show R.det = _ from Matrix.det_permute' Fin.revPerm G, show G.det = 0 from h, mul_zero] at hR
  exact zero_ne_one hR

private theorem gram_det {f : k[X]} (hf : f.Monic) (m : ℕ)
    (b v : Basis (Fin (m + 1)) k (AdjoinRoot f)) (r : AdjoinRoot f) :
    (gram hf r v).det = (gram hf 1 b).det * (b.det v ^ 2 * Algebra.norm k r) := by
  let F := Algebra.lmul k (AdjoinRoot f) r
  have hcomp : (coefficientPairing hf m 1).compl₂ F = coefficientPairing hf m r := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change coefficientPairing hf m 1 x (r * y) = coefficientPairing hf m r x y
    simp only [coefficientPairing_apply, one_mul]
    congr 1
    ring
  have hmul : gram hf r v = gram hf 1 v * LinearMap.toMatrix v v F := by
    calc
      gram hf r v = LinearMap.toMatrix₂ v v (coefficientPairing hf m r) :=
        gram_eq_toMatrix hf r v
      _ = gram hf 1 v * LinearMap.toMatrix v v F := by
        rw [gram_eq_toMatrix, LinearMap.toMatrix₂_mul v v v, Matrix.toLin_toMatrix, hcomp]
  have hb : gram hf 1 v = (b.toMatrix v).transpose * gram hf 1 b * b.toMatrix v := by
    simpa only [gram_eq_toMatrix] using
      (LinearMap.toMatrix₂_mul_basis_toMatrix b b v v (coefficientPairing hf m 1)).symm
  rw [hmul, hb, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix, Basis.det_apply, Algebra.norm_apply]
  ring

private theorem evaluate_pencilDeterminant {m : ℕ} (P : Pencil k m) (z : k) :
    (pencilDeterminant P).eval z = (z • P.1 - P.2).det := by
  change (evalRingHom z) ((X : k[X]) • P.1.map C - P.2.map C).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change ((X * C (P.1 i j) - C (P.2 i j) : k[X]).eval z) =
    z * P.1 i j - P.2 i j
  simp only [eval_sub, eval_mul, eval_X, eval_C]

private theorem model_invariant [CharZero k] {f : k[X]} (hf : f.Monic) {m : ℕ}
    (hd : f.natDegree = m + 1) {P : Pencil k m} {u : (AdjoinRoot f)ˣ}
    (h : Represents hf hd P u) : InvariantFiber hf hd P := by
  obtain ⟨v, hv, rfl⟩ := h
  refine ⟨?_, ?_, gram_reference_det hf m hd, ?_⟩
  · ext i j
    change coeffFunctional hf m ((↑u⁻¹ : AdjoinRoot f) * v j * v i) =
      coeffFunctional hf m ((↑u⁻¹ : AdjoinRoot f) * v i * v j)
    congr 1
    ring
  · ext i j
    change coeffFunctional hf m ((AdjoinRoot.root f * ↑u⁻¹) * v j * v i) =
      coeffFunctional hf m ((AdjoinRoot.root f * ↑u⁻¹) * v i * v j)
    congr 1
    ring
  · apply Polynomial.funext
    intro z
    rw [evaluate_pencilDeterminant, eval_mul, eval_C]
    let w := (AdjoinRoot.of f z - AdjoinRoot.root f) * (↑u⁻¹ : AdjoinRoot f)
    have he : z • (modelPencil hf u v).1 - (modelPencil hf u v).2 = gram hf w v := by
      ext i j
      change z * coeffFunctional hf m (↑u⁻¹ * v i * v j) -
        coeffFunctional hf m ((AdjoinRoot.root f * ↑u⁻¹) * v i * v j) =
        coeffFunctional hf m (w * v i * v j)
      rw [← smul_eq_mul, ← map_smul, ← map_sub, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
      congr 1
      dsimp [w]
      ring
    have hn : Algebra.norm k (AdjoinRoot.of f z - AdjoinRoot.root f) = f.eval z := by
      rw [← neg_sub, norm_neg (standardBasis f hf m hd), norm_shift hf, hd, ← mul_assoc, ← mul_pow]
      simp
    have hcancel : Algebra.norm k (u : AdjoinRoot f) * Algebra.norm k (↑u⁻¹ : AdjoinRoot f) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [he, gram_det hf m, hv, show w = _ from rfl, map_mul, hn]
    conv_lhs => rw [show Algebra.norm k (u : AdjoinRoot f) * (f.eval z * Algebra.norm k (↑u⁻¹ : AdjoinRoot f)) =
      (Algebra.norm k (u : AdjoinRoot f) * Algebra.norm k (↑u⁻¹ : AdjoinRoot f)) * f.eval z by ring]
    rw [hcancel, one_mul]

private theorem projective_iff {f : k[X]} (u v : (AdjoinRoot f)ˣ) :
    projectiveClass u = projectiveClass v ↔
      ∃ a : kˣ, ∃ t : (AdjoinRoot f)ˣ, v = scalarUnit f a * t ^ 2 * u := by
  rw [projectiveClass, projectiveClass, QuotientGroup.eq]
  change (∃ p : kˣ × (AdjoinRoot f)ˣ, scalarUnit f p.1 * p.2 ^ 2 = u⁻¹ * v) ↔ _
  constructor
  · rintro ⟨⟨a, t⟩, ht⟩
    exact ⟨a, t, by rw [ht, mul_comm u⁻¹, mul_assoc, inv_mul_cancel, mul_one]⟩
  · rintro ⟨a, t, rfl⟩
    exact ⟨(a, t), by simp [mul_left_comm, mul_comm]⟩

private theorem even_scalar_norm {f : k[X]} (hf : f.Monic) (m : ℕ)
    (hd : f.natDegree = m + 1) (he : Even (m + 1)) (a : kˣ) (u : (AdjoinRoot f)ˣ) :
    (∃ z : k, Algebra.norm k (u : AdjoinRoot f) = z ^ 2) ↔
      ∃ z : k, Algebra.norm k ((scalarUnit f a * u : (AdjoinRoot f)ˣ) : AdjoinRoot f) =
        z ^ 2 := by
  obtain ⟨d, hd'⟩ := he
  let c : k := (a : k) ^ d
  have hc : c ≠ 0 := pow_ne_zero _ a.ne_zero
  have h :
      Algebra.norm k ((scalarUnit f a * u : (AdjoinRoot f)ˣ) : AdjoinRoot f) =
        c ^ 2 * Algebra.norm k (u : AdjoinRoot f) := by
    rw [Units.val_mul, map_mul]
    change Algebra.norm k (AdjoinRoot.of f (a : k)) * _ = _
    rw [← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap_of_basis (standardBasis f hf m hd)]
    simp only [Fintype.card_fin]
    rw [hd', pow_add, pow_two]
  rw [h]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨c * z, by rw [hz, mul_pow]⟩
  · rintro ⟨z, hz⟩
    refine ⟨z / c, ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero _ hc)]
    rwa [mul_comm]

private theorem gram_transport {f : k[X]} (hf : f.Monic) {m : ℕ}
    (v w : Basis (Fin (m + 1)) k (AdjoinRoot f)) (r s : AdjoinRoot f)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) k)
    (h : gram hf s w = S.transpose * gram hf r v * S) :
    ∀ x y, coefficientPairing hf m s x y =
      coefficientPairing hf m r (Matrix.toLin w v S x) (Matrix.toLin w v S y) := by
  have H : coefficientPairing hf m s =
      (coefficientPairing hf m r).compl₁₂ (Matrix.toLin w v S) (Matrix.toLin w v S) := by
    apply (LinearMap.toMatrix₂ w w).injective
    rw [LinearMap.toMatrix₂_compl₁₂ v v w w, LinearMap.toMatrix_toLin w v]
    simpa only [gram_eq_toMatrix] using h
  intro x y
  exact congrArg (fun F : AdjoinRoot f →ₗ[k] AdjoinRoot f →ₗ[k] k => F x y) H

/-- Congruence intertwines multiplication by the root, so the intertwiner itself
is multiplication by an algebra unit. Comparing the forms yields its square. -/
private theorem square_of_congruent_models {f : k[X]} (hf : f.Monic) {m : ℕ}
    (hd : f.natDegree = m + 1) (u v : (AdjoinRoot f)ˣ)
    (V W : Basis (Fin (m + 1)) k (AdjoinRoot f))
    (h : PencilCongruent (modelPencil hf u V) (modelPencil hf v W)) :
    squareClass v = squareClass u := by
  obtain ⟨S, hS, hA, hB⟩ := h
  let E := Matrix.toLin W V S
  let θ := AdjoinRoot.root f
  let a : AdjoinRoot f := ↑u⁻¹
  let b : AdjoinRoot f := ↑v⁻¹
  have surj : Function.Surjective E := by
    have hs : IsUnit S.det := isUnit_iff_ne_zero.mpr fun ez => by simp [ez] at hS
    intro z
    refine ⟨Matrix.toLin V W S⁻¹ z, ?_⟩
    change ((Matrix.toLin W V S) ∘ₗ (Matrix.toLin V W S⁻¹)) z = z
    rw [← Matrix.toLin_mul, Matrix.mul_nonsing_inv S hs, Matrix.toLin_one]
    rfl
  have hA' := gram_transport hf V W a b S hA
  have hB' := gram_transport hf V W (θ * a) (θ * b) S hB
  have htwist (r x y : AdjoinRoot f) : coefficientPairing hf m r (θ * x) y =
      coefficientPairing hf m (θ * r) x y := by
    simp only [coefficientPairing_apply]
    congr 1
    ring
  have comm (x : AdjoinRoot f) : E (θ * x) = θ * E x := by
    have hp (y : AdjoinRoot f) : coefficientPairing hf m a (E (θ * x)) y =
        coefficientPairing hf m a (θ * E x) y := by
      obtain ⟨z, rfl⟩ := surj y
      calc
        _ = coefficientPairing hf m b (θ * x) z := (hA' _ _).symm
        _ = coefficientPairing hf m (θ * b) x z := htwist _ _ _
        _ = coefficientPairing hf m (θ * a) (E x) (E z) := hB' _ _
        _ = _ := (htwist _ _ _).symm
    have hz : a * (E (θ * x) - θ * E x) = 0 := by
      apply coefficient_faithful hf m hd
      intro y
      simpa only [mul_sub, sub_mul, map_sub, coefficientPairing_apply] using sub_eq_zero.mpr (hp y)
    have hc := congrArg (fun z : AdjoinRoot f => (u : AdjoinRoot f) * z) hz
    simp only [mul_zero, ← mul_assoc, a, Units.mul_inv, one_mul] at hc
    exact sub_eq_zero.mp hc
  have hpow (i : ℕ) : E (θ ^ i) = θ ^ i * E 1 := by
    induction i with
    | zero => simp
    | succ i hi => rw [pow_succ', comm, hi, mul_assoc]
  have hlin : E = Algebra.lmul k (AdjoinRoot f) (E 1) := by
    apply (standardBasis f hf m hd).ext
    intro i
    rw [standardBasis_apply, hpow]
    change θ ^ (i : ℕ) * E 1 = E 1 * θ ^ (i : ℕ)
    exact mul_comm _ _
  have hE (x : AdjoinRoot f) : E x = E 1 * x := by
    calc
      E x = (Algebra.lmul k (AdjoinRoot f) (E 1)) x :=
        congrArg (fun F : AdjoinRoot f →ₗ[k] AdjoinRoot f => F x) hlin
      _ = E 1 * x := rfl
  obtain ⟨z, hz⟩ := surj 1
  rw [hE] at hz
  let t : (AdjoinRoot f)ˣ := ⟨E 1, z, hz, (mul_comm z (E 1)).trans hz⟩
  have ht : E 1 = (t : AdjoinRoot f) := rfl
  have hinv : b = a * (t : AdjoinRoot f)^2 := by
    apply sub_eq_zero.mp
    apply coefficient_faithful hf m hd
    intro x
    have h' := hA' 1 x
    change coefficientPairing hf m b 1 x = coefficientPairing hf m a (E 1) (E x) at h'
    rw [hE x, ht] at h'
    simp only [coefficientPairing_apply, mul_one] at h'
    rw [sub_mul, map_sub, sub_eq_zero]
    convert h' using 2; ring
  have hinv' : v⁻¹ = u⁻¹ * t ^ 2 := Units.ext (by rw [Units.val_mul, Units.val_pow_eq_pow_val]; exact hinv)
  have hu : u = t ^ 2 * v := by
    calc
      u = u * (v⁻¹ * v) := by simp
      _ = u * (u⁻¹ * t ^ 2) * v := by rw [hinv']; ac_rfl
      _ = t ^ 2 * v := by simp [← mul_assoc]
  rw [squareClass, squareClass, QuotientGroup.eq]
  change ∃ w : (AdjoinRoot f)ˣ, w ^ 2 = v⁻¹ * u
  exact ⟨t, by rw [hu, mul_comm (t ^ 2), ← mul_assoc, inv_mul_cancel, one_mul]⟩

private theorem orbit_unique {f : k[X]} (hf : f.Monic) {m : ℕ}
    (hd : f.natDegree = m + 1) {P : Pencil k m} {u : (AdjoinRoot f)ˣ}
    (h : Represents hf hd P u) (c : (AdjoinRoot f)ˣ ⧸ squareUnits f) :
    OrbitRecovers hf hd P c ↔ c = squareClass u := by
  constructor
  · rintro ⟨Q, hQ, v, hv, rfl⟩
    obtain ⟨V, _, rfl⟩ := h
    obtain ⟨W, _, rfl⟩ := hv
    exact square_of_congruent_models hf hd u v V W hQ
  · rintro rfl
    exact ⟨P, ⟨1, by simp, by simp, by simp⟩, u, h, rfl⟩

private theorem represents_specialization {f : k[X]} (hf : f.Monic) {m : ℕ}
    (hd : f.natDegree = m + 1) (hm : 3 ≤ m) (x y : k)
    (negate : Bool) (u : (AdjoinRoot f)ˣ) (V : Basis (Fin (m + 1)) k (AdjoinRoot f))
    (hdet : (powerCoordinates f hf m hd).det V ^ 2 = Algebra.norm k (u : AdjoinRoot f))
    (hmul : ∀ i j, (u : AdjoinRoot f) *
      (if negate then -specialize x y (table f m i j) else specialize x y (table f m i j)) =
        V i * V j) :
    let P := evalPencil (polynomialPencil hf m) x y
    Represents hf hd (if negate then negPencil P else P) u := by
  let s i j := if negate then -specialize x y (table f m i j) else specialize x y (table f m i j)
  have hentry (i j : Fin (m + 1)) : (↑u⁻¹ : AdjoinRoot f) * V i * V j = s i j := by
    rw [mul_assoc, ← hmul, ← mul_assoc, Units.inv_mul, one_mul]
  have hA (i j : Fin (m + 1)) :
      (evalPencil (polynomialPencil hf m) x y).1 i j =
        coeffFunctional hf m (specialize x y (table f m i j)) := by
    simp [evalPencil, polynomialPencil, evaluate_scalarPolynomial]
  have hB (i j : Fin (m + 1)) :
      (evalPencil (polynomialPencil hf m) x y).2 i j =
        coeffFunctional hf m (AdjoinRoot.root f * specialize x y (table f m i j)) := by
    rw [coefficient_theta hf m hd hm]
    simp [evalPencil, polynomialPencil, evaluate_scalarPolynomial]
  refine ⟨V, hdet, ?_⟩
  apply Prod.ext
  · ext i j
    change (if negate then negPencil _ else _).1 i j = coeffFunctional hf m (↑u⁻¹ * V i * V j)
    rw [hentry]
    cases negate <;> simp [s, negPencil, hA]
  · ext i j
    change (if negate then negPencil _ else _).2 i j =
      coeffFunctional hf m ((AdjoinRoot.root f * ↑u⁻¹) * V i * V j)
    rw [mul_assoc (AdjoinRoot.root f), mul_assoc (AdjoinRoot.root f), hentry]
    cases negate <;> simp [s, negPencil, hB, mul_neg]

end

end OMA.CasselsDescent

open OMA.S_mo_356010 OMA.CasselsDescent

theorem OMA.solution : type_of% @OMA.S_mo_356010.main := by
  classical
  intro k _ _ f hf hs m hd hm
  refine ⟨fun P u h => ⟨model_invariant hf hd h, orbit_unique hf hd h⟩,
    projective_iff, even_scalar_norm hf m hd, ?_⟩
  intro x y hxy
  obtain ⟨hα, hreg, hbranch, V, hneg, hmul, heven⟩ :=
    table_identity f hf hs m hd x y hxy
  dsimp only at hα hreg hbranch hneg hmul heven
  let v : (AdjoinRoot f)ˣ := hα.unit
  let u : (AdjoinRoot f)ˣ := -v
  have hv : (v : AdjoinRoot f) = descentUnit f x y := hα.unit_spec
  have hu : (u : AdjoinRoot f) = -descentUnit f x y := by rw [show u = -v from rfl, Units.val_neg, hv]
  let P := evalPencil (polynomialPencil hf m) x y
  have nr : Represents hf hd (negPencil P) u := by
    apply represents_specialization hf hd hm x y true u V
    · rwa [hu]
    · intro i j
      simpa only [hu, Bool.true_eq, if_pos, neg_mul_neg] using hmul i j
  refine ⟨u, model_invariant hf hd nr, (orbit_unique hf hd nr _).2 rfl,
    fun c => (orbit_unique hf hd nr c).1, ?_, ?_, ?_⟩
  · intro hy
    rw [hu, hreg hy, neg_sub]
  · intro hy
    obtain ⟨e, hr, he⟩ := hbranch hy
    refine ⟨e, hr, ?_⟩
    rw [hu, map_neg, he]
    simp [neg_sub]
  · intro hEven
    have pr : Represents hf hd P v := by
      apply represents_specialization hf hd hm x y false v V
      · rw [hv]
        exact heven hEven
      · intro i j
        simpa only [hv, Bool.false_eq_true, if_false] using hmul i j
    refine ⟨model_invariant hf hd pr, v, (orbit_unique hf hd pr _).2 rfl,
      fun c => (orbit_unique hf hd pr c).1, ?_⟩
    apply (projective_iff v u).2
    refine ⟨-1, 1, ?_⟩
    apply Units.ext
    simp [u, scalarUnit]
