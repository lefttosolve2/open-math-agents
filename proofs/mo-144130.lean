import OMAStatements.S_mo_144130

open scoped PowerSeries TensorProduct

namespace MO144130Proof

open Algebra Coalgebra Bialgebra HopfAlgebra TensorProduct WithConv

section GroupStructure

variable {k A R S : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]
variable [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

lemma convMul_apply_repr (f g : WithConv (A →ₐ[k] R)) (a : A) {ι : Type*}
    (𝓡 : Coalgebra.Repr k a ι) :
    (f * g).ofConv a = ∑ i ∈ 𝓡.index, f.ofConv (𝓡.left i) * g.ofConv (𝓡.right i) := by
  change (toConv (f * g).ofConv.toLinearMap) a = _
  rw [AlgHom.toLinearMap_convMul]
  exact 𝓡.convMul_apply (toConv f.ofConv.toLinearMap) (toConv g.ofConv.toLinearMap)

/-- Inverse in `G(R) = WithConv (A →ₐ[k] R)` via the Hopf antipode. -/
noncomputable def invPt (f : WithConv (A →ₐ[k] R)) : WithConv (A →ₐ[k] R) :=
  toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom k A))

lemma invPt_mul_cancel (f : WithConv (A →ₐ[k] R)) : invPt f * f = 1 := by
  apply WithConv.ofConv_injective
  ext a
  let 𝓡 := Coalgebra.Repr.arbitrary k a
  rw [convMul_apply_repr (invPt f) f a 𝓡]
  have h1 : ∑ i ∈ 𝓡.index, (invPt f).ofConv (𝓡.left i) * f.ofConv (𝓡.right i) =
      f.ofConv (∑ i ∈ 𝓡.index, antipode k (𝓡.left i) * 𝓡.right i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change f.ofConv (antipode k (𝓡.left i)) * f.ofConv (𝓡.right i) = _
    rw [← map_mul]
  rw [h1, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit 𝓡, AlgHom.commutes]
  rfl

lemma mul_invPt_cancel (f : WithConv (A →ₐ[k] R)) : f * invPt f = 1 := by
  apply WithConv.ofConv_injective
  ext a
  let 𝓡 := Coalgebra.Repr.arbitrary k a
  rw [convMul_apply_repr f (invPt f) a 𝓡]
  have h1 : ∑ i ∈ 𝓡.index, f.ofConv (𝓡.left i) * (invPt f).ofConv (𝓡.right i) =
      f.ofConv (∑ i ∈ 𝓡.index, 𝓡.left i * antipode k (𝓡.right i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change f.ofConv (𝓡.left i) * f.ofConv (antipode k (𝓡.right i)) = _
    rw [← map_mul]
  rw [h1, HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit 𝓡, AlgHom.commutes]
  rfl

lemma invPt_one : invPt (1 : WithConv (A →ₐ[k] R)) = 1 := by
  calc invPt (1 : WithConv (A →ₐ[k] R))
      = invPt (1 : WithConv (A →ₐ[k] R)) * 1 := (mul_one _).symm
    _ = 1 := invPt_mul_cancel 1

lemma invPt_mul (f g : WithConv (A →ₐ[k] R)) :
    invPt (f * g) = invPt g * invPt f := by
  have h2 : (f * g) * (invPt g * invPt f) = 1 := by
    calc (f * g) * (invPt g * invPt f)
        = f * (g * invPt g) * invPt f := by simp [mul_assoc]
      _ = f * 1 * invPt f := by rw [mul_invPt_cancel]
      _ = f * invPt f := by rw [mul_one]
      _ = 1 := mul_invPt_cancel f
  calc invPt (f * g)
      = invPt (f * g) * 1 := (mul_one _).symm
    _ = invPt (f * g) * ((f * g) * (invPt g * invPt f)) := by rw [h2]
    _ = (invPt (f * g) * (f * g)) * (invPt g * invPt f) := (mul_assoc _ _ _).symm
    _ = 1 * (invPt g * invPt f) := by rw [invPt_mul_cancel]
    _ = invPt g * invPt f := one_mul _

lemma mul_left_cancel_pt {a b c : WithConv (A →ₐ[k] R)} (h : a * b = a * c) : b = c := by
  calc b = 1 * b := (one_mul b).symm
    _ = (invPt a * a) * b := by rw [invPt_mul_cancel]
    _ = invPt a * (a * b) := mul_assoc _ _ _
    _ = invPt a * (a * c) := by rw [h]
    _ = (invPt a * a) * c := (mul_assoc _ _ _).symm
    _ = 1 * c := by rw [invPt_mul_cancel]
    _ = c := one_mul c

lemma mul_right_cancel_pt {a b c : WithConv (A →ₐ[k] R)} (h : b * a = c * a) : b = c := by
  calc b = b * 1 := (mul_one b).symm
    _ = b * (a * invPt a) := by rw [mul_invPt_cancel]
    _ = (b * a) * invPt a := (mul_assoc _ _ _).symm
    _ = (c * a) * invPt a := by rw [h]
    _ = c * (a * invPt a) := mul_assoc _ _ _
    _ = c * 1 := by rw [mul_invPt_cancel]
    _ = c := mul_one c

lemma commute_invPt_of_commute {a b : WithConv (A →ₐ[k] R)} (h : a * b = b * a) :
    invPt a * b = b * invPt a := by
  apply mul_left_cancel_pt (a := a)
  calc a * (invPt a * b) = (a * invPt a) * b := (mul_assoc _ _ _).symm
    _ = 1 * b := by rw [mul_invPt_cancel]
    _ = b := one_mul b
    _ = b * 1 := (mul_one b).symm
    _ = b * (a * invPt a) := by rw [mul_invPt_cancel]
    _ = (b * a) * invPt a := (mul_assoc _ _ _).symm
    _ = (a * b) * invPt a := by rw [h]
    _ = a * (b * invPt a) := mul_assoc _ _ _

/-- Functoriality `G(φ) : G(R) →* G(S)` for a `k`-algebra homomorphism `φ : R →ₐ[k] S`. -/
def mapPt (φ : R →ₐ[k] S) : WithConv (A →ₐ[k] R) →* WithConv (A →ₐ[k] S) where
  toFun f := toConv (φ.comp f.ofConv)
  map_one' := by
    apply WithConv.ofConv_injective
    ext a
    simp [AlgHom.convOne_def]
  map_mul' f g := by
    apply WithConv.ofConv_injective
    exact AlgHom.comp_convMul_distrib φ f g

lemma mapPt_apply (φ : R →ₐ[k] S) (f : WithConv (A →ₐ[k] R)) :
    mapPt φ f = toConv (φ.comp f.ofConv) := rfl

lemma mapPt_invPt (φ : R →ₐ[k] S) (f : WithConv (A →ₐ[k] R)) :
    mapPt φ (invPt f) = invPt (mapPt φ f) := by
  apply WithConv.ofConv_injective
  ext a
  rfl

lemma mapPt_comp {T : Type*} [CommRing T] [Algebra k T]
    (ψ : S →ₐ[k] T) (φ : R →ₐ[k] S) (f : WithConv (A →ₐ[k] R)) :
    mapPt (ψ.comp φ) f = mapPt ψ (mapPt φ f) := by
  apply WithConv.ofConv_injective
  ext a
  rfl

lemma mapPt_id (f : WithConv (A →ₐ[k] R)) :
    mapPt (AlgHom.id k R) f = f := by
  apply WithConv.ofConv_injective
  ext a
  rfl

lemma mapPt_injective (φ : R →ₐ[k] S) (hφ : Function.Injective φ) :
    Function.Injective (mapPt (A := A) φ) := by
  intro f g hfg
  apply WithConv.ofConv_injective
  ext a
  apply hφ
  exact AlgHom.congr_fun (congrArg WithConv.ofConv hfg) a

lemma sum_smul_counit_right {a : A} {ι : Type*} (𝓡 : Coalgebra.Repr k a ι) :
    ∑ i ∈ 𝓡.index, counit (R := k) (𝓡.right i) • 𝓡.left i = a := by
  have h := Coalgebra.sum_tmul_counit_eq (R := k) 𝓡
  have h2 := congrArg (TensorProduct.lift ((LinearMap.lsmul k A).flip)) h
  simpa only [map_sum, TensorProduct.lift.tmul, LinearMap.flip_apply,
    LinearMap.lsmul_apply, one_smul] using h2

end GroupStructure

section PowerSeriesQuot

variable {k : Type*} [Field k]

/-- The ideal `(X ^ m)` in `k⟦X⟧`. -/
noncomputable def XpowIdeal (k : Type*) [Field k] (m : ℕ) : Ideal k⟦X⟧ :=
  Ideal.span {(PowerSeries.X : k⟦X⟧) ^ m}

/-- The truncated power series ring `R_m = k⟦X⟧ / (X ^ m)`. -/
def TruncRing (k : Type*) [Field k] (m : ℕ) : Type _ := k⟦X⟧ ⧸ XpowIdeal k m

noncomputable instance (k : Type*) [Field k] (m : ℕ) : CommRing (TruncRing k m) :=
  inferInstanceAs (CommRing (k⟦X⟧ ⧸ XpowIdeal k m))

noncomputable instance (k : Type*) [Field k] (m : ℕ) : Algebra k (TruncRing k m) :=
  inferInstanceAs (Algebra k (k⟦X⟧ ⧸ XpowIdeal k m))

lemma mem_XpowIdeal_iff (m : ℕ) (f : k⟦X⟧) :
    f ∈ XpowIdeal k m ↔ ∀ i < m, PowerSeries.coeff i f = 0 := by
  rw [XpowIdeal, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g, rfl⟩ i hi
    rw [PowerSeries.coeff_X_pow_mul']
    simp [Nat.not_le.mpr hi]
  · intro h
    refine ⟨PowerSeries.mk (fun j => PowerSeries.coeff (m + j) f), ?_⟩
    ext i
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with him
    · simp [Nat.add_sub_cancel' him]
    · exact h i (Nat.lt_of_not_ge him)

/-- Canonical quotient map `k⟦X⟧ →ₐ[k] R_m`. -/
noncomputable def mkQ (k : Type*) [Field k] (m : ℕ) : k⟦X⟧ →ₐ[k] TruncRing k m :=
  Ideal.Quotient.mkₐ k (XpowIdeal k m)

lemma mkQ_surjective (m : ℕ) : Function.Surjective (mkQ k m) :=
  Ideal.Quotient.mk_surjective

lemma XpowIdeal_le_succ (m : ℕ) : XpowIdeal k (m + 1) ≤ XpowIdeal k m := by
  intro f hf
  rw [mem_XpowIdeal_iff] at hf ⊢
  intro i hi
  exact hf i (Nat.lt_succ_of_lt hi)

/-- Projection `R_{m+1} →ₐ[k] R_m`. -/
noncomputable def projQ (k : Type*) [Field k] (m : ℕ) :
    TruncRing k (m + 1) →ₐ[k] TruncRing k m :=
  Ideal.Quotient.liftₐ (XpowIdeal k (m + 1)) (mkQ k m) (fun f hf => by
    change Ideal.Quotient.mk (XpowIdeal k m) f = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact XpowIdeal_le_succ m hf)

@[local simp]
lemma projQ_mkQ (m : ℕ) (f : k⟦X⟧) : projQ k m (mkQ k (m + 1) f) = mkQ k m f := rfl

lemma projQ_comp_mkQ (m : ℕ) : (projQ k m).comp (mkQ k (m + 1)) = mkQ k m := by
  ext f
  exact projQ_mkQ m f

/-- Extract the `i`-th coefficient from `R_m` for `i < m`. -/
noncomputable def coeffQ (k : Type*) [Field k] (m i : ℕ) (hi : i < m) :
    TruncRing k m →ₗ[k] k :=
  Submodule.liftQ ((XpowIdeal k m).restrictScalars k) (PowerSeries.coeff i) (fun f hf => by
    rw [LinearMap.mem_ker]
    exact (mem_XpowIdeal_iff m f).mp hf i hi)

@[local simp]
lemma coeffQ_mkQ (m i : ℕ) (hi : i < m) (f : k⟦X⟧) :
    coeffQ k m i hi (mkQ k m f) = PowerSeries.coeff i f :=
  Submodule.liftQ_apply _ _ f

@[local simp]
lemma coeffQ_projQ (m i : ℕ) (hi : i < m) (x : TruncRing k (m + 1)) :
    coeffQ k m i hi (projQ k m x) = coeffQ k (m + 1) i (Nat.lt_succ_of_lt hi) x := by
  obtain ⟨f, rfl⟩ := mkQ_surjective (k := k) (m + 1) x
  rw [projQ_mkQ, coeffQ_mkQ, coeffQ_mkQ]

lemma eq_of_coeffQ_eq {m : ℕ} {x y : TruncRing k m}
    (h : ∀ i (hi : i < m), coeffQ k m i hi x = coeffQ k m i hi y) : x = y := by
  obtain ⟨f, rfl⟩ := mkQ_surjective (k := k) m x
  obtain ⟨g, rfl⟩ := mkQ_surjective (k := k) m y
  change Ideal.Quotient.mk (XpowIdeal k m) f = Ideal.Quotient.mk (XpowIdeal k m) g
  rw [Ideal.Quotient.eq, mem_XpowIdeal_iff]
  intro i hi
  have hi' := h i hi
  rw [coeffQ_mkQ, coeffQ_mkQ] at hi'
  rw [map_sub, sub_eq_zero]
  exact hi'

lemma coeffQ_algebraMap (m i : ℕ) (hi : i < m) (c : k) :
    coeffQ k m i hi (algebraMap k (TruncRing k m) c) = if i = 0 then c else 0 := by
  change coeffQ k m i hi (mkQ k m (PowerSeries.C c)) = _
  rw [coeffQ_mkQ, PowerSeries.coeff_C]

/-- The element `c * X^m` inside `R_{m+1}`. -/
noncomputable def elemAt (k : Type*) [Field k] (m : ℕ) (c : k) : TruncRing k (m + 1) :=
  mkQ k (m + 1) (PowerSeries.C c * PowerSeries.X ^ m)

lemma coeffQ_elemAt (m i : ℕ) (hi : i < m + 1) (c : k) :
    coeffQ k (m + 1) i hi (elemAt k m c) = if i = m then c else 0 := by
  rw [elemAt, coeffQ_mkQ, mul_comm, PowerSeries.coeff_X_pow_mul']
  split_ifs with h1 h2
  · subst h2; simp
  · have : i - m ≠ 0 := by omega
    rw [PowerSeries.coeff_C, if_neg this]
  · omega
  · rfl

@[local simp]
lemma coeffQ_elemAt_self (m : ℕ) (c : k) :
    coeffQ k (m + 1) m (Nat.lt_succ_self m) (elemAt k m c) = c := by
  rw [coeffQ_elemAt, if_pos rfl]

lemma elemAt_add (m : ℕ) (c d : k) :
    elemAt k m (c + d) = elemAt k m c + elemAt k m d := by
  apply eq_of_coeffQ_eq
  intro i hi
  rw [map_add, coeffQ_elemAt, coeffQ_elemAt, coeffQ_elemAt]
  split_ifs <;> simp

lemma elemAt_zero (m : ℕ) : elemAt k m (0 : k) = 0 := by
  apply eq_of_coeffQ_eq
  intro i hi
  rw [map_zero, coeffQ_elemAt]
  split_ifs <;> rfl

lemma elemAt_sum {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → k) :
    elemAt k m (∑ i ∈ s, f i) = ∑ i ∈ s, elemAt k m (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [elemAt_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, elemAt_add, ih]

lemma elemAt_mul_elemAt {m : ℕ} (hm : 1 ≤ m) (c d : k) :
    elemAt k m c * elemAt k m d = 0 := by
  apply eq_of_coeffQ_eq
  intro i hi
  rw [map_zero]
  change coeffQ k (m + 1) i hi
    (mkQ k (m + 1) ((PowerSeries.C c * PowerSeries.X ^ m) *
      (PowerSeries.C d * PowerSeries.X ^ m))) = 0
  rw [coeffQ_mkQ]
  have hmem : (PowerSeries.C c * PowerSeries.X ^ m) * (PowerSeries.C d * PowerSeries.X ^ m) ∈
      XpowIdeal k (m + 1) := by
    rw [XpowIdeal, Ideal.mem_span_singleton]
    refine ⟨PowerSeries.C (c * d) * PowerSeries.X ^ (m - 1), ?_⟩
    have hpow : (PowerSeries.X : k⟦X⟧) ^ (m + 1) * PowerSeries.X ^ (m - 1) =
        PowerSeries.X ^ m * PowerSeries.X ^ m := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    calc (PowerSeries.C c * PowerSeries.X ^ m) * (PowerSeries.C d * PowerSeries.X ^ m)
        = (PowerSeries.C c * PowerSeries.C d) * (PowerSeries.X ^ m * PowerSeries.X ^ m) := by ring
      _ = PowerSeries.C (c * d) * (PowerSeries.X ^ (m + 1) * PowerSeries.X ^ (m - 1)) := by
          rw [map_mul, hpow]
      _ = PowerSeries.X ^ (m + 1) * (PowerSeries.C (c * d) * PowerSeries.X ^ (m - 1)) := by ring
  exact (mem_XpowIdeal_iff (m + 1) _).mp hmem i hi

lemma mul_elemAt_eq (m : ℕ) (x : TruncRing k (m + 1)) (c : k) :
    x * elemAt k m c =
      elemAt k m (coeffQ k (m + 1) 0 (Nat.zero_lt_succ m) x * c) := by
  obtain ⟨f, rfl⟩ := mkQ_surjective (k := k) (m + 1) x
  apply eq_of_coeffQ_eq
  intro i hi
  change coeffQ k (m + 1) i hi (mkQ k (m + 1) (f * (PowerSeries.C c * PowerSeries.X ^ m))) = _
  rw [coeffQ_mkQ, coeffQ_elemAt]
  have h1 : f * (PowerSeries.C c * PowerSeries.X ^ m) =
      PowerSeries.X ^ m * (f * PowerSeries.C c) := by ring
  rw [h1, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle heq
  · subst heq
    rw [Nat.sub_self, coeffQ_mkQ, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      PowerSeries.constantCoeff_C]
  · omega
  · omega
  · rfl

lemma elemAt_mul_eq (m : ℕ) (c : k) (x : TruncRing k (m + 1)) :
    elemAt k m c * x =
      elemAt k m (c * coeffQ k (m + 1) 0 (Nat.zero_lt_succ m) x) := by
  rw [mul_comm, mul_elemAt_eq, mul_comm]

lemma eq_add_elemAt_of_projQ_eq {m : ℕ} {x y : TruncRing k (m + 1)}
    (h : projQ k m x = projQ k m y) :
    x = y + elemAt k m (coeffQ k (m + 1) m (Nat.lt_succ_self m) (x - y)) := by
  apply eq_of_coeffQ_eq
  intro i hi
  rw [map_add, coeffQ_elemAt]
  split_ifs with him
  · subst him
    simp
  · have hlt : i < m := by omega
    have := congrArg (coeffQ k m i hlt) h
    simp only [coeffQ_projQ] at this
    rw [this, add_zero]

lemma eq_elemAt_of_projQ_zero {m : ℕ} {x : TruncRing k (m + 1)}
    (h : projQ k m x = 0) :
    x = elemAt k m (coeffQ k (m + 1) m (Nat.lt_succ_self m) x) := by
  have h' : projQ k m x = projQ k m 0 := by rw [h, map_zero]
  simpa using eq_add_elemAt_of_projQ_eq h'

/-- Smooth lifting along `projQ k m : R_{m+1} →ₐ[k] R_m` for `m ≥ 1`. -/
lemma exists_lift_projQ {A : Type*} [CommRing A] [Algebra k A] [Algebra.FormallySmooth k A]
    (m : ℕ) (hm : 1 ≤ m) (y : A →ₐ[k] TruncRing k m) :
    ∃ y' : A →ₐ[k] TruncRing k (m + 1), (projQ k m).comp y' = y := by
  let I : Ideal (TruncRing k (m + 1)) := RingHom.ker (projQ k m).toRingHom
  have hI2 : I ^ 2 = ⊥ := by
    rw [eq_bot_iff, sq, Ideal.mul_le]
    intro x hx y' hy'
    have hx0 : projQ k m x = 0 := hx
    have hy0 : projQ k m y' = 0 := hy'
    rw [eq_elemAt_of_projQ_zero hx0, eq_elemAt_of_projQ_zero hy0, elemAt_mul_elemAt hm]
    exact Submodule.zero_mem _
  have hsurj : Function.Surjective (projQ k m) := by
    intro z
    obtain ⟨f, rfl⟩ := mkQ_surjective (k := k) m z
    exact ⟨mkQ k (m + 1) f, rfl⟩
  let e : (TruncRing k (m + 1) ⧸ I) ≃ₐ[k] TruncRing k m :=
    Ideal.quotientKerAlgEquivOfSurjective hsurj
  obtain ⟨y', hy'⟩ := Algebra.FormallySmooth.comp_surjective k A I hI2 (e.symm.toAlgHom.comp y)
  refine ⟨y', ?_⟩
  have hcomp : e.toAlgHom.comp (Ideal.Quotient.mkₐ k I) = projQ k m := by
    ext x
    rfl
  calc (projQ k m).comp y'
      = (e.toAlgHom.comp (Ideal.Quotient.mkₐ k I)).comp y' := by rw [hcomp]
    _ = e.toAlgHom.comp ((Ideal.Quotient.mkₐ k I).comp y') := AlgHom.comp_assoc _ _ _
    _ = e.toAlgHom.comp (e.symm.toAlgHom.comp y) := by rw [hy']
    _ = (e.toAlgHom.comp e.symm.toAlgHom).comp y := (AlgHom.comp_assoc _ _ _).symm
    _ = y := by ext a; simp

end PowerSeriesQuot

section CongruenceRoot

variable {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Constant-coefficient `k`-algebra homomorphism `k⟦X⟧ →ₐ[k] k`. -/
noncomputable def constAlgHom (k : Type*) [Field k] : k⟦X⟧ →ₐ[k] k where
  toRingHom := PowerSeries.constantCoeff
  commutes' c := PowerSeries.constantCoeff_C c

@[local simp]
lemma constAlgHom_apply (f : k⟦X⟧) : constAlgHom k f = PowerSeries.constantCoeff f := rfl

/-- `x` lies in the congruence subgroup `G₁(R_m)`. -/
def InG1Q (m : ℕ) (hm : 0 < m) (x : WithConv (A →ₐ[k] TruncRing k m)) : Prop :=
  ∀ a : A, coeffQ k m 0 hm (x.ofConv a) = counit (R := k) a

/-- `u` lies in the kernel `D_m = ker(G(R_{m+1}) → G(R_m))`. -/
def InDm (m : ℕ) (u : WithConv (A →ₐ[k] TruncRing k (m + 1))) : Prop :=
  mapPt (projQ k m) u = 1

/-- The `m`-th coefficient map `δ_u : A → k` associated to `u ∈ D_m`. -/
noncomputable def deltaDm (m : ℕ) (u : WithConv (A →ₐ[k] TruncRing k (m + 1))) (a : A) : k :=
  coeffQ k (m + 1) m (Nat.lt_succ_self m) (u.ofConv a)

lemma inDm_inG1Q {m : ℕ} (hm : 1 ≤ m) {u : WithConv (A →ₐ[k] TruncRing k (m + 1))}
    (hu : InDm m u) : InG1Q (m + 1) (Nat.zero_lt_succ m) u := by
  intro a
  have h := AlgHom.congr_fun (congrArg WithConv.ofConv hu) a
  have hc := congrArg (coeffQ k m 0 (by omega)) h
  simp only [mapPt_apply, AlgHom.coe_comp, Function.comp_apply, coeffQ_projQ] at hc
  rw [hc]
  change coeffQ k m 0 (by omega) (algebraMap k (TruncRing k m) (counit a)) = counit a
  rw [coeffQ_algebraMap, if_pos rfl]

lemma inDm_eq_add_elemAt {m : ℕ} (hm : 1 ≤ m) {u : WithConv (A →ₐ[k] TruncRing k (m + 1))}
    (hu : InDm m u) (a : A) :
    u.ofConv a = algebraMap k (TruncRing k (m + 1)) (counit a) + elemAt k m (deltaDm m u a) := by
  have hproj : projQ k m (u.ofConv a) =
      projQ k m (algebraMap k (TruncRing k (m + 1)) (counit a)) := by
    have h := AlgHom.congr_fun (congrArg WithConv.ofConv hu) a
    simpa [mapPt_apply, AlgHom.convOne_def] using h
  have h1 := eq_add_elemAt_of_projQ_eq hproj
  rw [map_sub, coeffQ_algebraMap, if_neg (by omega), sub_zero] at h1
  exact h1

lemma deltaDm_add {m : ℕ} {u : WithConv (A →ₐ[k] TruncRing k (m + 1))} (a b : A) :
    deltaDm m u (a + b) = deltaDm m u a + deltaDm m u b := by
  simp [deltaDm]

lemma deltaDm_smul {m : ℕ} {u : WithConv (A →ₐ[k] TruncRing k (m + 1))} (r : k) (a : A) :
    deltaDm m u (r • a) = r * deltaDm m u a := by
  simp [deltaDm]

lemma deltaDm_sum {m : ℕ} {u : WithConv (A →ₐ[k] TruncRing k (m + 1))}
    {ι : Type*} (s : Finset ι) (f : ι → A) :
    deltaDm m u (∑ i ∈ s, f i) = ∑ i ∈ s, deltaDm m u (f i) := by
  simp [deltaDm]

lemma deltaDm_algebraMap {m : ℕ} (hm : 1 ≤ m) {u : WithConv (A →ₐ[k] TruncRing k (m + 1))}
    (c : k) : deltaDm m u (algebraMap k A c) = 0 := by
  rw [deltaDm, AlgHom.commutes, coeffQ_algebraMap, if_neg (by omega)]

lemma deltaDm_mul {m : ℕ} (hm : 1 ≤ m) {u : WithConv (A →ₐ[k] TruncRing k (m + 1))}
    (hu : InDm m u) (a b : A) :
    deltaDm m u (a * b) =
      counit (R := k) a * deltaDm m u b + counit (R := k) b * deltaDm m u a := by
  have ha := inDm_eq_add_elemAt hm hu a
  have hb := inDm_eq_add_elemAt hm hu b
  have hmul : u.ofConv (a * b) =
      algebraMap k (TruncRing k (m + 1)) (counit a * counit b) +
        elemAt k m (counit a * deltaDm m u b + counit b * deltaDm m u a) := by
    rw [map_mul, ha, hb]
    have hzero : elemAt k m (deltaDm m u a) * elemAt k m (deltaDm m u b) = 0 :=
      elemAt_mul_elemAt hm _ _
    have hL : algebraMap k (TruncRing k (m + 1)) (counit a) * elemAt k m (deltaDm m u b) =
        elemAt k m (counit a * deltaDm m u b) := by
      rw [mul_elemAt_eq, coeffQ_algebraMap, if_pos rfl]
    have hR : elemAt k m (deltaDm m u a) * algebraMap k (TruncRing k (m + 1)) (counit b) =
        elemAt k m (deltaDm m u a * counit b) := by
      rw [elemAt_mul_eq, coeffQ_algebraMap, if_pos rfl]
    calc (algebraMap k (TruncRing k (m + 1)) (counit a) + elemAt k m (deltaDm m u a)) *
          (algebraMap k (TruncRing k (m + 1)) (counit b) + elemAt k m (deltaDm m u b))
        = algebraMap k (TruncRing k (m + 1)) (counit a) *
            algebraMap k (TruncRing k (m + 1)) (counit b) +
          (algebraMap k (TruncRing k (m + 1)) (counit a) * elemAt k m (deltaDm m u b) +
            elemAt k m (deltaDm m u a) * algebraMap k (TruncRing k (m + 1)) (counit b)) +
          elemAt k m (deltaDm m u a) * elemAt k m (deltaDm m u b) := by ring
      _ = algebraMap k (TruncRing k (m + 1)) (counit a * counit b) +
            (elemAt k m (counit a * deltaDm m u b) + elemAt k m (deltaDm m u a * counit b)) +
            0 := by rw [← map_mul, hL, hR, hzero]
      _ = algebraMap k (TruncRing k (m + 1)) (counit a * counit b) +
            elemAt k m (counit a * deltaDm m u b + counit b * deltaDm m u a) := by
          rw [add_zero, ← elemAt_add, mul_comm (deltaDm m u a)]
  rw [deltaDm, hmul, map_add, coeffQ_algebraMap, if_neg (by omega), zero_add, coeffQ_elemAt_self]

/-- Scale a derivation in `D_m` by `s : k`. -/
noncomputable def scaleDm {m : ℕ} (hm : 1 ≤ m)
    (u : WithConv (A →ₐ[k] TruncRing k (m + 1))) (hu : InDm m u) (s : k) :
    WithConv (A →ₐ[k] TruncRing k (m + 1)) :=
  toConv
    { toFun := fun a =>
        algebraMap k (TruncRing k (m + 1)) (counit a) + elemAt k m (s * deltaDm m u a)
      map_one' := by
        have h1 : deltaDm m u 1 = 0 := by
          simpa using deltaDm_algebraMap (u := u) hm 1
        simp [h1, elemAt_zero]
      map_mul' := fun a b => by
        have hzero : elemAt k m (s * deltaDm m u a) * elemAt k m (s * deltaDm m u b) = 0 :=
          elemAt_mul_elemAt hm _ _
        have hL : algebraMap k (TruncRing k (m + 1)) (counit a) *
            elemAt k m (s * deltaDm m u b) = elemAt k m (counit a * (s * deltaDm m u b)) := by
          rw [mul_elemAt_eq, coeffQ_algebraMap, if_pos rfl]
        have hR : elemAt k m (s * deltaDm m u a) *
            algebraMap k (TruncRing k (m + 1)) (counit b) =
            elemAt k m ((s * deltaDm m u a) * counit b) := by
          rw [elemAt_mul_eq, coeffQ_algebraMap, if_pos rfl]
        rw [Bialgebra.counit_mul, deltaDm_mul hm hu a b]
        calc algebraMap k (TruncRing k (m + 1)) (counit a * counit b) +
              elemAt k m (s * (counit a * deltaDm m u b + counit b * deltaDm m u a))
            = algebraMap k (TruncRing k (m + 1)) (counit a) *
                algebraMap k (TruncRing k (m + 1)) (counit b) +
              (elemAt k m (counit a * (s * deltaDm m u b)) +
                elemAt k m ((s * deltaDm m u a) * counit b)) + 0 := by
                rw [map_mul, add_zero, ← elemAt_add]
                congr 2
                ring
          _ = (algebraMap k (TruncRing k (m + 1)) (counit a) +
                elemAt k m (s * deltaDm m u a)) *
              (algebraMap k (TruncRing k (m + 1)) (counit b) +
                elemAt k m (s * deltaDm m u b)) := by
                rw [← hL, ← hR, ← hzero]
                ring
      map_zero' := by
        have h0 : deltaDm m u 0 = 0 := by
          simpa using deltaDm_algebraMap (u := u) hm 0
        simp [h0, elemAt_zero]
      map_add' := fun a b => by
        rw [map_add, map_add, deltaDm_add, mul_add, elemAt_add]
        ring
      commutes' := fun r => by
        rw [Bialgebra.counit_algebraMap, deltaDm_algebraMap hm r, mul_zero, elemAt_zero, add_zero] }

lemma scaleDm_inDm {m : ℕ} (hm : 1 ≤ m) {u : WithConv (A →ₐ[k] TruncRing k (m + 1))}
    (hu : InDm m u) (s : k) : InDm m (scaleDm hm u hu s) := by
  apply WithConv.ofConv_injective
  ext a
  apply eq_of_coeffQ_eq
  intro i hi
  change coeffQ k m i hi (projQ k m (algebraMap k (TruncRing k (m + 1)) (counit a) +
    elemAt k m (s * deltaDm m u a))) = _
  rw [coeffQ_projQ, map_add, coeffQ_elemAt, if_neg (by omega), add_zero]
  change coeffQ k (m + 1) i _ (algebraMap k (TruncRing k (m + 1)) (counit a)) =
    coeffQ k m i hi (algebraMap k (TruncRing k m) (counit a))
  rw [coeffQ_algebraMap, coeffQ_algebraMap]

lemma deltaDm_scaleDm {m : ℕ} (hm : 1 ≤ m) {u : WithConv (A →ₐ[k] TruncRing k (m + 1))}
    (hu : InDm m u) (s : k) (a : A) :
    deltaDm m (scaleDm hm u hu s) a = s * deltaDm m u a := by
  change coeffQ k (m + 1) m (Nat.lt_succ_self m)
    (algebraMap k (TruncRing k (m + 1)) (counit a) + elemAt k m (s * deltaDm m u a)) = _
  rw [map_add, coeffQ_algebraMap, if_neg (by omega), zero_add, coeffQ_elemAt_self]

lemma mul_inDm_apply {m : ℕ} (hm : 1 ≤ m)
    {x u : WithConv (A →ₐ[k] TruncRing k (m + 1))}
    (hx : InG1Q (m + 1) (Nat.zero_lt_succ m) x) (hu : InDm m u) (a : A) :
    (x * u).ofConv a = x.ofConv a + elemAt k m (deltaDm m u a) := by
  let 𝓡 := Coalgebra.Repr.arbitrary k a
  rw [convMul_apply_repr x u a 𝓡]
  have hsplit : ∑ i ∈ 𝓡.index, x.ofConv (𝓡.left i) * u.ofConv (𝓡.right i) =
      (∑ i ∈ 𝓡.index, x.ofConv (𝓡.left i) *
        (1 : WithConv (A →ₐ[k] TruncRing k (m + 1))).ofConv (𝓡.right i)) +
      ∑ i ∈ 𝓡.index, x.ofConv (𝓡.left i) * elemAt k m (deltaDm m u (𝓡.right i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inDm_eq_add_elemAt hm hu (𝓡.right i), mul_add]
    rfl
  rw [hsplit]
  have hfirst : ∑ i ∈ 𝓡.index, x.ofConv (𝓡.left i) *
      (1 : WithConv (A →ₐ[k] TruncRing k (m + 1))).ofConv (𝓡.right i) = x.ofConv a := by
    rw [← convMul_apply_repr x 1 a 𝓡, mul_one]
  have hsecond : ∑ i ∈ 𝓡.index, x.ofConv (𝓡.left i) * elemAt k m (deltaDm m u (𝓡.right i)) =
      elemAt k m (deltaDm m u a) := by
    calc ∑ i ∈ 𝓡.index, x.ofConv (𝓡.left i) * elemAt k m (deltaDm m u (𝓡.right i))
        = ∑ i ∈ 𝓡.index, elemAt k m (counit (R := k) (𝓡.left i) * deltaDm m u (𝓡.right i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_elemAt_eq, hx (𝓡.left i)]
      _ = elemAt k m (∑ i ∈ 𝓡.index, counit (R := k) (𝓡.left i) * deltaDm m u (𝓡.right i)) :=
            (elemAt_sum 𝓡.index m _).symm
      _ = elemAt k m (deltaDm m u (∑ i ∈ 𝓡.index, counit (R := k) (𝓡.left i) • 𝓡.right i)) := by
            congr 1
            rw [deltaDm_sum]
            refine Finset.sum_congr rfl fun i _ => (deltaDm_smul _ _).symm
      _ = elemAt k m (deltaDm m u a) := by rw [Coalgebra.sum_counit_smul 𝓡]
  rw [hfirst, hsecond]

lemma inDm_mul_apply {m : ℕ} (hm : 1 ≤ m)
    {x u : WithConv (A →ₐ[k] TruncRing k (m + 1))}
    (hx : InG1Q (m + 1) (Nat.zero_lt_succ m) x) (hu : InDm m u) (a : A) :
    (u * x).ofConv a = x.ofConv a + elemAt k m (deltaDm m u a) := by
  let 𝓡 := Coalgebra.Repr.arbitrary k a
  rw [convMul_apply_repr u x a 𝓡]
  have hsplit : ∑ i ∈ 𝓡.index, u.ofConv (𝓡.left i) * x.ofConv (𝓡.right i) =
      (∑ i ∈ 𝓡.index,
        (1 : WithConv (A →ₐ[k] TruncRing k (m + 1))).ofConv (𝓡.left i) * x.ofConv (𝓡.right i)) +
      ∑ i ∈ 𝓡.index, elemAt k m (deltaDm m u (𝓡.left i)) * x.ofConv (𝓡.right i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inDm_eq_add_elemAt hm hu (𝓡.left i), add_mul]
    rfl
  rw [hsplit]
  have hfirst : ∑ i ∈ 𝓡.index,
      (1 : WithConv (A →ₐ[k] TruncRing k (m + 1))).ofConv (𝓡.left i) * x.ofConv (𝓡.right i) =
      x.ofConv a := by
    rw [← convMul_apply_repr 1 x a 𝓡, one_mul]
  have hsecond : ∑ i ∈ 𝓡.index, elemAt k m (deltaDm m u (𝓡.left i)) * x.ofConv (𝓡.right i) =
      elemAt k m (deltaDm m u a) := by
    calc ∑ i ∈ 𝓡.index, elemAt k m (deltaDm m u (𝓡.left i)) * x.ofConv (𝓡.right i)
        = ∑ i ∈ 𝓡.index, elemAt k m (counit (R := k) (𝓡.right i) * deltaDm m u (𝓡.left i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [elemAt_mul_eq, hx (𝓡.right i), mul_comm]
      _ = elemAt k m (∑ i ∈ 𝓡.index, counit (R := k) (𝓡.right i) * deltaDm m u (𝓡.left i)) :=
            (elemAt_sum 𝓡.index m _).symm
      _ = elemAt k m (deltaDm m u (∑ i ∈ 𝓡.index, counit (R := k) (𝓡.right i) • 𝓡.left i)) := by
            congr 1
            rw [deltaDm_sum]
            refine Finset.sum_congr rfl fun i _ => (deltaDm_smul _ _).symm
      _ = elemAt k m (deltaDm m u a) := by rw [sum_smul_counit_right 𝓡]
  rw [hfirst, hsecond]

lemma commute_inDm {m : ℕ} (hm : 1 ≤ m)
    {x u : WithConv (A →ₐ[k] TruncRing k (m + 1))}
    (hx : InG1Q (m + 1) (Nat.zero_lt_succ m) x) (hu : InDm m u) :
    x * u = u * x := by
  apply WithConv.ofConv_injective
  ext a
  rw [mul_inDm_apply hm hx hu a, inDm_mul_apply hm hx hu a]

lemma inDm_pow_apply {m : ℕ} (hm : 1 ≤ m)
    {u : WithConv (A →ₐ[k] TruncRing k (m + 1))} (hu : InDm m u) :
    ∀ (r : ℕ) (a : A),
      (u ^ r).ofConv a =
        algebraMap k (TruncRing k (m + 1)) (counit a) + elemAt k m ((r : k) * deltaDm m u a)
  | 0, a => by
      simp only [pow_zero, Nat.cast_zero, zero_mul, elemAt_zero, add_zero]
      rfl
  | r + 1, a => by
    have hpow_inDm : InDm m (u ^ r) := by
      rw [InDm, map_pow, hu, one_pow]
    rw [pow_succ, mul_inDm_apply hm (inDm_inG1Q hm hpow_inDm) hu a,
      inDm_pow_apply hm hu r a, add_assoc, ← elemAt_add]
    congr 2
    push_cast
    ring

lemma pow_mul_of_commute {M : Type*} [Monoid M] {x y : M} (h : x * y = y * x) (r : ℕ) :
    (x * y) ^ r = x ^ r * y ^ r :=
  Commute.mul_pow h r

lemma exists_unique_lift_pow [Algebra.FormallySmooth k A] {n : ℕ} (hn_char : (n : k) ≠ 0)
    {m : ℕ} (hm : 1 ≤ m)
    (z : WithConv (A →ₐ[k] TruncRing k (m + 1)))
    (y : WithConv (A →ₐ[k] TruncRing k m))
    (hy_g1 : InG1Q m (by omega) y)
    (hy_pow : y ^ n = mapPt (projQ k m) z) :
    ∃! y' : WithConv (A →ₐ[k] TruncRing k (m + 1)),
      mapPt (projQ k m) y' = y ∧ y' ^ n = z := by
  obtain ⟨y0_hom, hy0_hom⟩ := exists_lift_projQ (k := k) m hm y.ofConv
  let y0 : WithConv (A →ₐ[k] TruncRing k (m + 1)) := toConv y0_hom
  have hy0_proj : mapPt (projQ k m) y0 = y := by
    apply WithConv.ofConv_injective
    exact hy0_hom
  have hy0_g1 : InG1Q (m + 1) (Nat.zero_lt_succ m) y0 := by
    intro a
    have h := AlgHom.congr_fun (congrArg WithConv.ofConv hy0_proj) a
    have hc := congrArg (coeffQ k m 0 (by omega)) h
    simpa [mapPt_apply, coeffQ_projQ, hy_g1 a] using hc
  let w : WithConv (A →ₐ[k] TruncRing k (m + 1)) := invPt (y0 ^ n) * z
  have hw_inDm : InDm m w := by
    rw [InDm, map_mul, mapPt_invPt, map_pow, hy0_proj, hy_pow, invPt_mul_cancel]
  let u : WithConv (A →ₐ[k] TruncRing k (m + 1)) := scaleDm hm w hw_inDm (n : k)⁻¹
  have hu_inDm : InDm m u := scaleDm_inDm hm hw_inDm (n : k)⁻¹
  have hu_pow : u ^ n = w := by
    apply WithConv.ofConv_injective
    ext a
    rw [inDm_pow_apply hm hu_inDm n a, deltaDm_scaleDm hm hw_inDm (n : k)⁻¹ a,
      ← mul_assoc, mul_inv_cancel₀ hn_char, one_mul, ← inDm_eq_add_elemAt hm hw_inDm a]
  refine ⟨y0 * u, ⟨?_, ?_⟩, ?_⟩
  · rw [map_mul, hy0_proj, hu_inDm, mul_one]
  · rw [pow_mul_of_commute (commute_inDm hm hy0_g1 hu_inDm), hu_pow]
    change y0 ^ n * (invPt (y0 ^ n) * z) = z
    rw [← mul_assoc, mul_invPt_cancel, one_mul]
  · rintro y' ⟨hy'_proj, hy'_pow⟩
    let v : WithConv (A →ₐ[k] TruncRing k (m + 1)) := invPt (y0 * u) * y'
    have hv_inDm : InDm m v := by
      rw [InDm, map_mul, mapPt_invPt, map_mul, hy0_proj, hu_inDm, mul_one, hy'_proj,
        invPt_mul_cancel]
    have hy0u_g1 : InG1Q (m + 1) (Nat.zero_lt_succ m) (y0 * u) := by
      intro a
      rw [mul_inDm_apply hm hy0_g1 hu_inDm a, map_add, coeffQ_elemAt,
        if_neg (by omega), add_zero, hy0_g1 a]
    have hy'_eq : y' = (y0 * u) * v := by
      change y' = (y0 * u) * (invPt (y0 * u) * y')
      rw [← mul_assoc, mul_invPt_cancel, one_mul]
    have hv_pow : v ^ n = 1 := by
      apply mul_left_cancel_pt (a := (y0 * u) ^ n)
      rw [← pow_mul_of_commute (commute_inDm hm hy0u_g1 hv_inDm), ← hy'_eq, hy'_pow, mul_one]
      rw [pow_mul_of_commute (commute_inDm hm hy0_g1 hu_inDm), hu_pow]
      change z = y0 ^ n * (invPt (y0 ^ n) * z)
      rw [← mul_assoc, mul_invPt_cancel, one_mul]
    have hv_one : v = 1 := by
      apply WithConv.ofConv_injective
      ext a
      have hdelta : deltaDm m v a = 0 := by
        have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hv_pow) a
        rw [inDm_pow_apply hm hv_inDm n a] at h1
        have hc := congrArg (coeffQ k (m + 1) m (Nat.lt_succ_self m)) h1
        rw [map_add, coeffQ_algebraMap, if_neg (by omega), zero_add, coeffQ_elemAt_self] at hc
        change (n : k) * deltaDm m v a =
          coeffQ k (m + 1) m (Nat.lt_succ_self m) (algebraMap k _ (counit a)) at hc
        rw [coeffQ_algebraMap, if_neg (by omega)] at hc
        exact (mul_eq_zero.mp hc).resolve_left hn_char
      rw [inDm_eq_add_elemAt hm hv_inDm a, hdelta, elemAt_zero, add_zero]
      rfl
    rw [hy'_eq, hv_one, mul_one]

/-- Compatibility step for constructing the inverse-limit `n`-th root in `G₁(k⟦X⟧)`. -/
private def RootStep (z : WithConv (A →ₐ[k] k⟦X⟧)) (n m : ℕ) :=
  { y : WithConv (A →ₐ[k] TruncRing k (m + 1)) //
    InG1Q (m + 1) (Nat.zero_lt_succ m) y ∧ y ^ n = mapPt (mkQ k (m + 1)) z }

private lemma exists_nextRootStep [Algebra.FormallySmooth k A] {n : ℕ} (hn_char : (n : k) ≠ 0)
    (z : WithConv (A →ₐ[k] k⟦X⟧)) (m : ℕ) (s : RootStep z n m) :
    ∃ y' : WithConv (A →ₐ[k] TruncRing k (m + 2)),
      mapPt (projQ k (m + 1)) y' = s.1 ∧ y' ^ n = mapPt (mkQ k (m + 2)) z :=
  (exists_unique_lift_pow (k := k) (A := A) hn_char (m := m + 1) (by omega)
    (mapPt (mkQ k (m + 2)) z) s.1 s.2.1
    (by rw [s.2.2, ← mapPt_comp, projQ_comp_mkQ])).exists

private noncomputable def nextRootStep [Algebra.FormallySmooth k A] {n : ℕ} (hn_char : (n : k) ≠ 0)
    (z : WithConv (A →ₐ[k] k⟦X⟧)) (m : ℕ) (s : RootStep z n m) : RootStep z n (m + 1) :=
  ⟨(exists_nextRootStep hn_char z m s).choose,
   by
     intro a
     have h := AlgHom.congr_fun
       (congrArg WithConv.ofConv (exists_nextRootStep hn_char z m s).choose_spec.1) a
     have hc := congrArg (coeffQ k (m + 1) 0 (Nat.zero_lt_succ m)) h
     rw [mapPt_apply] at hc
     change coeffQ k (m + 1) 0 (Nat.zero_lt_succ m)
       (projQ k (m + 1) ((exists_nextRootStep hn_char z m s).choose.ofConv a)) =
       coeffQ k (m + 1) 0 (Nat.zero_lt_succ m) (s.1.ofConv a) at hc
     rw [coeffQ_projQ, s.2.1 a] at hc
     exact hc,
   (exists_nextRootStep hn_char z m s).choose_spec.2⟩

private lemma nextRootStep_proj [Algebra.FormallySmooth k A] {n : ℕ} (hn_char : (n : k) ≠ 0)
    (z : WithConv (A →ₐ[k] k⟦X⟧)) (m : ℕ) (s : RootStep z n m) :
    mapPt (projQ k (m + 1)) (nextRootStep hn_char z m s).1 = s.1 :=
  (exists_nextRootStep hn_char z m s).choose_spec.1

/-- Every element of `G₁(k⟦X⟧)` has a unique `n`-th root in `G₁(k⟦X⟧)` when `(n : k) ≠ 0`. -/
lemma exists_unique_nthRoot_G1 [Algebra.FormallySmooth k A] {n : ℕ} (hn_char : (n : k) ≠ 0)
    (z : WithConv (A →ₐ[k] k⟦X⟧)) (hz : mapPt (constAlgHom k) z = 1) :
    ∃! y : WithConv (A →ₐ[k] k⟦X⟧), mapPt (constAlgHom k) y = 1 ∧ y ^ n = z := by
  have hz_coeff0 : ∀ a : A, PowerSeries.coeff 0 (z.ofConv a) = counit (R := k) a := by
    intro a
    have h := AlgHom.congr_fun (congrArg WithConv.ofConv hz) a
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simpa [mapPt_apply, constAlgHom_apply, AlgHom.convOne_def] using h
  have hz1 : mapPt (mkQ k 1) z = 1 := by
    apply WithConv.ofConv_injective
    ext a
    apply eq_of_coeffQ_eq
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    change coeffQ k 1 0 hi (mkQ k 1 (z.ofConv a)) =
      coeffQ k 1 0 hi (algebraMap k (TruncRing k 1) (counit a))
    rw [coeffQ_mkQ, coeffQ_algebraMap, if_pos rfl, hz_coeff0 a]
  -- Build compatible sequence `yRec m : G(R_{m+1})` by recursion on `m`
  let yBase : RootStep z n 0 :=
    ⟨1, fun a => by
      change coeffQ k 1 0 (Nat.zero_lt_succ 0) (algebraMap k (TruncRing k 1) (counit a)) = _
      rw [coeffQ_algebraMap, if_pos rfl],
     by rw [one_pow, hz1]⟩
  let yRec : ∀ m : ℕ, RootStep z n m :=
    fun m => Nat.rec yBase (nextRootStep hn_char z) m
  have hyRec_proj : ∀ m : ℕ, mapPt (projQ k (m + 1)) (yRec (m + 1)).1 = (yRec m).1 :=
    fun m => nextRootStep_proj hn_char z m (yRec m)
  have hyRec_coeff : ∀ {i m : ℕ} (hi : i < m + 1) (a : A),
      coeffQ k (m + 1) i hi ((yRec m).1.ofConv a) =
        coeffQ k (i + 1) i (Nat.lt_succ_self i) ((yRec i).1.ofConv a) := by
    intro i m hi a
    induction m with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      rfl
    | succ m ih =>
      by_cases hlt : i < m + 1
      · have hproj := AlgHom.congr_fun (congrArg WithConv.ofConv (hyRec_proj m)) a
        have hc := congrArg (coeffQ k (m + 1) i hlt) hproj
        simp only [mapPt_apply, AlgHom.coe_comp, Function.comp_apply, coeffQ_projQ] at hc
        rw [hc, ih hlt]
      · have heq : i = m + 1 := by omega
        subst heq
        rfl
  let yFun : A → k⟦X⟧ := fun a =>
    PowerSeries.mk fun i => coeffQ k (i + 1) i (Nat.lt_succ_self i) ((yRec i).1.ofConv a)
  have hyFun_mkQ : ∀ (m : ℕ) (a : A), mkQ k (m + 1) (yFun a) = (yRec m).1.ofConv a := by
    intro m a
    apply eq_of_coeffQ_eq
    intro i hi
    rw [coeffQ_mkQ, PowerSeries.coeff_mk, hyRec_coeff hi a]
  let yHom : A →ₐ[k] k⟦X⟧ :=
    { toFun := yFun
      map_one' := by
        ext i
        have h := congrArg (coeffQ k (i + 1) i (Nat.lt_succ_self i)) (hyFun_mkQ i 1)
        rw [coeffQ_mkQ, map_one] at h
        rw [h]
        change coeffQ k (i + 1) i _ (mkQ k (i + 1) 1) = PowerSeries.coeff i 1
        rw [coeffQ_mkQ]
      map_mul' := fun a b => by
        ext i
        have h := congrArg (coeffQ k (i + 1) i (Nat.lt_succ_self i)) (hyFun_mkQ i (a * b))
        rw [coeffQ_mkQ, map_mul, ← hyFun_mkQ i a, ← hyFun_mkQ i b, ← map_mul, coeffQ_mkQ] at h
        exact h
      map_zero' := by
        ext i
        have h := congrArg (coeffQ k (i + 1) i (Nat.lt_succ_self i)) (hyFun_mkQ i 0)
        rw [coeffQ_mkQ, map_zero, map_zero] at h
        exact h
      map_add' := fun a b => by
        ext i
        have h := congrArg (coeffQ k (i + 1) i (Nat.lt_succ_self i)) (hyFun_mkQ i (a + b))
        rw [coeffQ_mkQ, map_add, ← hyFun_mkQ i a, ← hyFun_mkQ i b, ← map_add, coeffQ_mkQ] at h
        exact h
      commutes' := fun r => by
        ext i
        have h := congrArg (coeffQ k (i + 1) i (Nat.lt_succ_self i))
          (hyFun_mkQ i (algebraMap k A r))
        rw [coeffQ_mkQ, AlgHom.commutes] at h
        rw [h]
        change coeffQ k (i + 1) i _ (mkQ k (i + 1) (PowerSeries.C r)) =
          PowerSeries.coeff i (PowerSeries.C r)
        rw [coeffQ_mkQ] }
  let y : WithConv (A →ₐ[k] k⟦X⟧) := toConv yHom
  have hy_mkQ : ∀ m : ℕ, mapPt (mkQ k (m + 1)) y = (yRec m).1 := by
    intro m
    apply WithConv.ofConv_injective
    ext a
    exact hyFun_mkQ m a
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · apply WithConv.ofConv_injective
    ext a
    change PowerSeries.constantCoeff (yFun a) = counit a
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
    exact (yRec 0).2.1 a
  · apply WithConv.ofConv_injective
    ext a i
    have hpow : mapPt (mkQ k (i + 1)) (y ^ n) = mapPt (mkQ k (i + 1)) z := by
      rw [map_pow, hy_mkQ i, (yRec i).2.2]
    have hc := congrArg (coeffQ k (i + 1) i (Nat.lt_succ_self i))
      (AlgHom.congr_fun (congrArg WithConv.ofConv hpow) a)
    simpa [mapPt_apply, coeffQ_mkQ] using hc
  · rintro y' ⟨hy'_g1, hy'_pow⟩
    have hy'_eq_rec : ∀ m : ℕ, mapPt (mkQ k (m + 1)) y' = (yRec m).1 := by
      intro m
      induction m with
      | zero =>
        apply WithConv.ofConv_injective
        ext a
        apply eq_of_coeffQ_eq
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        have h := AlgHom.congr_fun (congrArg WithConv.ofConv hy'_g1) a
        change coeffQ k 1 0 hi (mkQ k 1 (y'.ofConv a)) =
          coeffQ k 1 0 hi (algebraMap k (TruncRing k 1) (counit a))
        rw [coeffQ_mkQ, coeffQ_algebraMap, if_pos rfl, PowerSeries.coeff_zero_eq_constantCoeff]
        simpa [mapPt_apply, constAlgHom_apply, AlgHom.convOne_def] using h
      | succ m ih =>
        have hex := exists_unique_lift_pow (k := k) (A := A) hn_char (m := m + 1) (by omega)
          (mapPt (mkQ k (m + 2)) z) (yRec m).1 (yRec m).2.1
          (by rw [(yRec m).2.2, ← mapPt_comp, projQ_comp_mkQ])
        have h1 : mapPt (projQ k (m + 1)) (mapPt (mkQ k (m + 2)) y') = (yRec m).1 := by
          rw [← mapPt_comp, projQ_comp_mkQ, ih]
        have h2 : (mapPt (mkQ k (m + 2)) y') ^ n = mapPt (mkQ k (m + 2)) z := by
          rw [← map_pow, hy'_pow]
        have hu1 := hex.unique ⟨h1, h2⟩ ⟨hyRec_proj m, (yRec (m + 1)).2.2⟩
        exact hu1
    apply WithConv.ofConv_injective
    ext a i
    have h := AlgHom.congr_fun (congrArg WithConv.ofConv (hy'_eq_rec i)) a
    rw [← hyFun_mkQ i a] at h
    have hc := congrArg (coeffQ k (i + 1) i (Nat.lt_succ_self i)) h
    rw [mapPt_apply, AlgHom.coe_comp, Function.comp_apply, coeffQ_mkQ, coeffQ_mkQ] at hc
    exact hc

end CongruenceRoot

section GaloisDescent

variable {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A]

/-- `PowerSeries.rescale a` promoted to a `k`-algebra homomorphism. -/
noncomputable def rescaleAlgHom (a : k) : k⟦X⟧ →ₐ[k] k⟦X⟧ where
  toRingHom := PowerSeries.rescale a
  commutes' c := by
    ext i
    simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with hi
    · subst hi; simp
    · simp

lemma rescaleAlgHom_mul (a b : k) :
    (rescaleAlgHom a).comp (rescaleAlgHom b) = rescaleAlgHom (a * b) := by
  ext f i
  simp [rescaleAlgHom, PowerSeries.coeff_rescale, mul_pow, mul_assoc]

lemma rescaleAlgHom_one : rescaleAlgHom (1 : k) = AlgHom.id k k⟦X⟧ := by
  ext f i
  simp [rescaleAlgHom]

lemma constAlgHom_comp_rescale (a : k) :
    (constAlgHom k).comp (rescaleAlgHom a) = constAlgHom k := by
  ext f
  change PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul]

lemma rescale_comp_expand {n : ℕ} (hn : n ≠ 0) {ζ : k} (hζ : ζ ^ n = 1) :
    (rescaleAlgHom ζ).comp (PowerSeries.expand n hn) = PowerSeries.expand n hn := by
  ext f i
  change PowerSeries.coeff i (PowerSeries.rescale ζ (PowerSeries.expand n hn f)) =
    PowerSeries.coeff i (PowerSeries.expand n hn f)
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_expand]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    rw [pow_mul, hζ, one_pow, one_mul]
  · rw [mul_zero]

lemma expand_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (PowerSeries.expand (R := k) n hn) := by
  intro f g hfg
  ext i
  have h := congrArg (PowerSeries.coeff (n * i)) hfg
  simpa [PowerSeries.coeff_expand_mul] using h

lemma exists_descend_of_rescale_eq {n : ℕ} (hn : n ≠ 0) {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (h : WithConv (A →ₐ[k] k⟦X⟧)) (hh : mapPt (rescaleAlgHom ζ) h = h) :
    ∃ h0 : WithConv (A →ₐ[k] k⟦X⟧), mapPt (PowerSeries.expand n hn) h0 = h := by
  let h0Fun : A → k⟦X⟧ := fun a => PowerSeries.mk fun r => PowerSeries.coeff (n * r) (h.ofConv a)
  have hexpand : ∀ a : A, PowerSeries.expand n hn (h0Fun a) = h.ofConv a := by
    intro a
    ext i
    rw [PowerSeries.coeff_expand]
    split_ifs with hdvd
    · obtain ⟨q, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn), PowerSeries.coeff_mk]
    · have hinv := congrArg (PowerSeries.coeff i)
        (AlgHom.congr_fun (congrArg WithConv.ofConv hh) a)
      change PowerSeries.coeff i (PowerSeries.rescale ζ (h.ofConv a)) =
        PowerSeries.coeff i (h.ofConv a) at hinv
      rw [PowerSeries.coeff_rescale] at hinv
      have hsub : (ζ ^ i - 1) * PowerSeries.coeff i (h.ofConv a) = 0 := by
        rw [sub_mul, one_mul, hinv, sub_self]
      have hne : ζ ^ i - 1 ≠ 0 := by
        intro hz
        exact hdvd (hζ.pow_eq_one_iff_dvd i |>.mp (sub_eq_zero.mp hz))
      exact ((mul_eq_zero.mp hsub).resolve_left hne).symm
  have hinj := expand_injective (k := k) hn
  let h0Hom : A →ₐ[k] k⟦X⟧ :=
    { toFun := h0Fun
      map_one' := hinj (by rw [hexpand, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hexpand, map_mul, map_mul, hexpand, hexpand])
      map_zero' := hinj (by rw [hexpand, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hexpand, map_add, map_add, hexpand, hexpand])
      commutes' := fun r => hinj (by rw [hexpand, AlgHom.commutes, AlgHom.commutes]) }
  refine ⟨toConv h0Hom, ?_⟩
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  exact hexpand a

/-- Product of `f 0 * f 1 * ... * f (m - 1)` in any monoid. -/
def prodUpTo {M : Type*} [Monoid M] : ℕ → (ℕ → M) → M
  | 0, _ => 1
  | m + 1, f => prodUpTo m f * f m

lemma map_prodUpTo {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N) (m : ℕ) (f : ℕ → M) :
    φ (prodUpTo m f) = prodUpTo m (fun j => φ (f j)) := by
  induction m with
  | zero => exact map_one φ
  | succ m ih => rw [prodUpTo, map_mul, ih, prodUpTo]

lemma prodUpTo_eq_one {M : Type*} [Monoid M] {f : ℕ → M} (hf : ∀ j, f j = 1) (m : ℕ) :
    prodUpTo m f = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [prodUpTo, ih, hf m, one_mul]

lemma prodUpTo_commute {M : Type*} [Monoid M] {x : M} {f : ℕ → M}
    (hf : ∀ j, f j * x = x * f j) (m : ℕ) :
    prodUpTo m f * x = x * prodUpTo m f := by
  induction m with
  | zero => simp [prodUpTo]
  | succ m ih =>
    calc prodUpTo (m + 1) f * x = prodUpTo m f * (f m * x) := by rw [prodUpTo, mul_assoc]
      _ = prodUpTo m f * (x * f m) := by rw [hf m]
      _ = (prodUpTo m f * x) * f m := (mul_assoc _ _ _).symm
      _ = (x * prodUpTo m f) * f m := by rw [ih]
      _ = x * prodUpTo (m + 1) f := by rw [mul_assoc]; rfl

end GaloisDescent

end MO144130Proof

open Algebra Coalgebra Bialgebra HopfAlgebra TensorProduct WithConv MO144130Proof in
theorem OMA.solution : type_of% @OMA.S_mo_144130.main := by
  intro k _ _ A _ _ _ n hn hn_char γ γ' ι ιK γ_t γ'_t γ'_K hcent ⟨g, hg⟩
  have : NeZero (n : k) := ⟨hn_char⟩
  have : HasEnoughRootsOfUnity k n := IsSepClosed.hasEnoughRootsOfUnity k n
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  let σ : WithConv (A →ₐ[k] k⟦X⟧) →* WithConv (A →ₐ[k] k⟦X⟧) := mapPt (rescaleAlgHom ζ)
  let σPow : ℕ → WithConv (A →ₐ[k] k⟦X⟧) →* WithConv (A →ₐ[k] k⟦X⟧) :=
    fun j => mapPt (rescaleAlgHom (ζ ^ j))
  have hσ_comp : ∀ j x, σ (σPow j x) = σPow (j + 1) x := by
    intro j x
    dsimp only [σ, σPow]
    rw [← mapPt_comp, rescaleAlgHom_mul, ← pow_succ']
  have hσPow_inv : ∀ j x, σPow j (invPt x) = invPt (σPow j x) :=
    fun j x => mapPt_invPt _ x
  have hσPow_zero : ∀ x, σPow 0 x = x := by
    intro x
    simp [σPow, pow_zero, rescaleAlgHom_one, mapPt_id]
  have hσPow_n : ∀ x, σPow n x = x := by
    intro x
    simp [σPow, hζ.pow_eq_one, rescaleAlgHom_one, mapPt_id]
  have hσ_γ_t : σ γ_t = γ_t := by
    change mapPt (rescaleAlgHom ζ) (mapPt (PowerSeries.expand n hn) γ) = _
    rw [← mapPt_comp, rescale_comp_expand hn hζ.pow_eq_one]
    rfl
  have hσ_γ'_t : σ γ'_t = γ'_t := by
    change mapPt (rescaleAlgHom ζ) (mapPt (PowerSeries.expand n hn) γ') = _
    rw [← mapPt_comp, rescale_comp_expand hn hζ.pow_eq_one]
    rfl
  have hσPow_γ_t : ∀ j, σPow j γ_t = γ_t := by
    intro j
    induction j with
    | zero => exact hσPow_zero γ_t
    | succ j ih => rw [← hσ_comp j γ_t, ih, hσ_γ_t]
  have hσPow_γ'_t : ∀ j, σPow j γ'_t = γ'_t := by
    intro j
    induction j with
    | zero => exact hσPow_zero γ'_t
    | succ j ih => rw [← hσ_comp j γ'_t, ih, hσ_γ'_t]
  -- Normalize `g` to `g₁ ∈ G₁(k⟦X⟧)` by left-multiplying by `g₀⁻¹`
  let C_alg : k →ₐ[k] k⟦X⟧ := Algebra.ofId k k⟦X⟧
  let g0 : WithConv (A →ₐ[k] k⟦X⟧) := mapPt (C_alg.comp (constAlgHom k)) g
  let g1 : WithConv (A →ₐ[k] k⟦X⟧) := invPt g0 * g
  have hconst_C : (constAlgHom k).comp C_alg = AlgHom.id k k :=
    Subsingleton.elim _ _
  have hg1_G1 : mapPt (constAlgHom k) g1 = 1 := by
    rw [map_mul, mapPt_invPt, ← mapPt_comp, ← AlgHom.comp_assoc, hconst_C,
      AlgHom.id_comp, invPt_mul_cancel]
  have hσ_g0 : σ g0 = g0 := by
    dsimp only [σ, g0]
    rw [← mapPt_comp, ← AlgHom.comp_assoc]
    have hC : (rescaleAlgHom ζ).comp C_alg = C_alg := Subsingleton.elim _ _
    rw [hC]
  have hσPow_g0 : ∀ j, σPow j g0 = g0 := by
    intro j
    induction j with
    | zero => exact hσPow_zero g0
    | succ j ih => rw [← hσ_comp j g0, ih, hσ_g0]
  -- Centralizer commutativity lifted from `FractionRing k⟦X⟧` down to `k⟦X⟧`
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧)
  have hcent_t : ∀ x y : WithConv (A →ₐ[k] k⟦X⟧),
      x * γ'_t = γ'_t * x → y * γ'_t = γ'_t * y → x * y = y * x := by
    intro x y hx hy
    apply mapPt_injective ιK hιK_inj
    rw [map_mul, map_mul]
    apply hcent
    · change mapPt ιK x * mapPt ιK γ'_t = mapPt ιK γ'_t * mapPt ιK x
      rw [← map_mul, ← map_mul, hx]
    · change mapPt ιK y * mapPt ιK γ'_t = mapPt ιK γ'_t * mapPt ιK y
      rw [← map_mul, ← map_mul, hy]
  -- Define 1-cocycle `c j = (σ^j g₁)⁻¹ * g₁`
  let c : ℕ → WithConv (A →ₐ[k] k⟦X⟧) := fun j => invPt (σPow j g1) * g1
  have hc_G1 : ∀ j, mapPt (constAlgHom k) (c j) = 1 := by
    intro j
    dsimp only [c, σPow]
    rw [map_mul, mapPt_invPt, ← mapPt_comp, constAlgHom_comp_rescale, hg1_G1, invPt_one, one_mul]
  have hc_comm : ∀ j, c j * γ'_t = γ'_t * c j := by
    intro j
    have hg1_conj : (invPt g0 * γ_t * g0) * g1 = g1 * γ'_t := by
      calc (invPt g0 * γ_t * g0) * (invPt g0 * g)
          = invPt g0 * γ_t * (g0 * invPt g0) * g := by simp [mul_assoc]
        _ = invPt g0 * (γ_t * g) := by rw [mul_invPt_cancel, mul_one, mul_assoc]
        _ = invPt g0 * (g * γ'_t) := by rw [hg]
        _ = (invPt g0 * g) * γ'_t := (mul_assoc _ _ _).symm
    have hσj_conj : (invPt g0 * γ_t * g0) * σPow j g1 = σPow j g1 * γ'_t := by
      have h := congrArg (σPow j) hg1_conj
      simp only [map_mul, hσPow_inv, hσPow_g0, hσPow_γ_t, hσPow_γ'_t] at h
      exact h
    have hinv_conj : γ'_t * invPt (σPow j g1) = invPt (σPow j g1) * (invPt g0 * γ_t * g0) := by
      apply mul_left_cancel_pt (a := σPow j g1)
      apply mul_right_cancel_pt (a := σPow j g1)
      calc σPow j g1 * (γ'_t * invPt (σPow j g1)) * σPow j g1
          = (σPow j g1 * γ'_t) * (invPt (σPow j g1) * σPow j g1) := by simp [mul_assoc]
        _ = σPow j g1 * γ'_t := by rw [invPt_mul_cancel, mul_one]
        _ = (invPt g0 * γ_t * g0) * σPow j g1 := hσj_conj.symm
        _ = (σPow j g1 * invPt (σPow j g1)) * ((invPt g0 * γ_t * g0) * σPow j g1) := by
            rw [mul_invPt_cancel, one_mul]
        _ = σPow j g1 * (invPt (σPow j g1) * (invPt g0 * γ_t * g0)) * σPow j g1 := by
            simp [mul_assoc]
    calc c j * γ'_t = invPt (σPow j g1) * (g1 * γ'_t) := mul_assoc _ _ _
      _ = invPt (σPow j g1) * ((invPt g0 * γ_t * g0) * g1) := by rw [hg1_conj]
      _ = (invPt (σPow j g1) * (invPt g0 * γ_t * g0)) * g1 := (mul_assoc _ _ _).symm
      _ = (γ'_t * invPt (σPow j g1)) * g1 := by rw [hinv_conj]
      _ = γ'_t * c j := mul_assoc _ _ _
  have hc_step : ∀ j, σ (c j) * c 1 = c (j + 1) := by
    intro j
    dsimp only [c]
    rw [map_mul, mapPt_invPt, hσ_comp j g1]
    have h1 : σ g1 = σPow 1 g1 := by
      simpa [hσPow_zero] using hσ_comp 0 g1
    rw [h1]
    calc invPt (σPow (j + 1) g1) * σPow 1 g1 * (invPt (σPow 1 g1) * g1)
        = invPt (σPow (j + 1) g1) * (σPow 1 g1 * invPt (σPow 1 g1)) * g1 := by simp [mul_assoc]
      _ = invPt (σPow (j + 1) g1) * g1 := by rw [mul_invPt_cancel, mul_one]
  have hc_0 : c 0 = 1 := by
    dsimp only [c]; rw [hσPow_zero, invPt_mul_cancel]
  have hc_n : c n = 1 := by
    dsimp only [c]; rw [hσPow_n, invPt_mul_cancel]
  let P : WithConv (A →ₐ[k] k⟦X⟧) := prodUpTo n c
  have hP_G1 : mapPt (constAlgHom k) P = 1 := by
    rw [map_prodUpTo]
    exact prodUpTo_eq_one hc_G1 n
  have hP_comm : P * γ'_t = γ'_t * P := prodUpTo_commute hc_comm n
  have hσc_comm : ∀ j, σ (c j) * γ'_t = γ'_t * σ (c j) := by
    intro j
    have h := congrArg σ (hc_comm j)
    simpa [map_mul, hσ_γ'_t] using h
  have hσP_eq : σ P * (c 1) ^ n = P := by
    have hshift : prodUpTo n (fun j => σ (c j)) * (c 1) ^ n = prodUpTo n (fun j => c (j + 1)) := by
      have hcomm1 : ∀ j, σ (c j) * c 1 = c 1 * σ (c j) := fun j =>
        hcent_t _ _ (hσc_comm j) (hc_comm 1)
      have aux : ∀ m : ℕ,
          prodUpTo m (fun j => σ (c j)) * (c 1) ^ m = prodUpTo m (fun j => c (j + 1)) := by
        intro m
        induction m with
        | zero => simp [prodUpTo]
        | succ m ih =>
          have hfm_pow : σ (c m) * (c 1) ^ m = (c 1) ^ m * σ (c m) :=
            Commute.pow_right (hcomm1 m) m
          calc prodUpTo (m + 1) (fun j => σ (c j)) * (c 1) ^ (m + 1)
              = prodUpTo m (fun j => σ (c j)) * (σ (c m) * (c 1) ^ m) * c 1 := by
                  rw [prodUpTo, pow_succ]; simp [mul_assoc]
            _ = prodUpTo m (fun j => σ (c j)) * ((c 1) ^ m * σ (c m)) * c 1 := by rw [hfm_pow]
            _ = (prodUpTo m (fun j => σ (c j)) * (c 1) ^ m) * (σ (c m) * c 1) := by
                  simp [mul_assoc]
            _ = prodUpTo m (fun j => c (j + 1)) * c (m + 1) := by rw [ih, hc_step m]
            _ = prodUpTo (m + 1) (fun j => c (j + 1)) := rfl
      exact aux n
    rw [map_prodUpTo, hshift]
    -- Show `prodUpTo n (fun j => c (j + 1)) = prodUpTo n c` since `c 0 = 1` and `c n = 1`
    have htel : ∀ m : ℕ, c 0 * prodUpTo m (fun j => c (j + 1)) = prodUpTo m c * c m := by
      intro m
      induction m with
      | zero => simp [prodUpTo]
      | succ m ih =>
        calc c 0 * prodUpTo (m + 1) (fun j => c (j + 1))
            = (c 0 * prodUpTo m (fun j => c (j + 1))) * c (m + 1) := by
                rw [prodUpTo, ← mul_assoc]
          _ = (prodUpTo m c * c m) * c (m + 1) := by rw [ih]
          _ = prodUpTo (m + 1) c * c (m + 1) := rfl
    have h := htel n
    rw [hc_0, one_mul, hc_n, mul_one] at h
    exact h
  -- Extract unique `n`-th root `w ∈ G₁(k⟦X⟧)` of `P`
  have hroot := exists_unique_nthRoot_G1 (k := k) (A := A) hn_char P hP_G1
  obtain ⟨w, ⟨hw_G1, hw_pow⟩⟩ := hroot.exists
  -- `w` commutes with `γ'_t` by uniqueness of the `n`-th root of `γ'_t * P * γ'_t⁻¹ = P`
  have hw_comm : w * γ'_t = γ'_t * w := by
    let w' : WithConv (A →ₐ[k] k⟦X⟧) := γ'_t * w * invPt γ'_t
    have hw'_G1 : mapPt (constAlgHom k) w' = 1 := by
      dsimp only [w']
      rw [map_mul, map_mul, mapPt_invPt, hw_G1, mul_one, mul_invPt_cancel]
    have hw'_pow : w' ^ n = P := by
      have hconj_pow : ∀ r : ℕ, (γ'_t * w * invPt γ'_t) ^ r = γ'_t * w ^ r * invPt γ'_t := by
        intro r
        induction r with
        | zero => simp [mul_invPt_cancel]
        | succ r ih =>
          rw [pow_succ, ih, pow_succ]
          calc γ'_t * w ^ r * invPt γ'_t * (γ'_t * w * invPt γ'_t)
              = γ'_t * w ^ r * (invPt γ'_t * γ'_t) * w * invPt γ'_t := by simp [mul_assoc]
            _ = γ'_t * (w ^ r * w) * invPt γ'_t := by
                rw [invPt_mul_cancel, mul_one]; simp [mul_assoc]
      rw [hconj_pow n, hw_pow, ← hP_comm, mul_assoc, mul_invPt_cancel, mul_one]
    have hw'_eq : w' = w := hroot.unique ⟨hw'_G1, hw'_pow⟩ ⟨hw_G1, hw_pow⟩
    calc w * γ'_t = w' * γ'_t := by rw [hw'_eq]
      _ = γ'_t * w * (invPt γ'_t * γ'_t) := by dsimp only [w']; simp [mul_assoc]
      _ = γ'_t * w := by rw [invPt_mul_cancel, mul_one]
  -- `σ w * c 1 = w` by uniqueness of the `n`-th root of `P`
  have hσw_c1 : σ w * c 1 = w := by
    have hσw_comm : σ w * γ'_t = γ'_t * σ w := by
      have h := congrArg σ hw_comm
      simpa [map_mul, hσ_γ'_t] using h
    have hcomm_σw_c1 : σ w * c 1 = c 1 * σ w := hcent_t _ _ hσw_comm (hc_comm 1)
    have hG1 : mapPt (constAlgHom k) (σ w * c 1) = 1 := by
      rw [map_mul, hc_G1 1, mul_one]
      dsimp only [σ]
      rw [← mapPt_comp, constAlgHom_comp_rescale, hw_G1]
    have hpow : (σ w * c 1) ^ n = P := by
      rw [pow_mul_of_commute hcomm_σw_c1 n, ← map_pow, hw_pow, hσP_eq]
    exact hroot.unique ⟨hG1, hpow⟩ ⟨hw_G1, hw_pow⟩
  -- Define `h = g * w⁻¹`, show `σ h = h` and `γ_t * h = h * γ'_t`, then descend!
  let h : WithConv (A →ₐ[k] k⟦X⟧) := g * invPt w
  have hh_conj : γ_t * h = h * γ'_t := by
    dsimp only [h]
    calc γ_t * (g * invPt w) = (γ_t * g) * invPt w := (mul_assoc _ _ _).symm
      _ = (g * γ'_t) * invPt w := by rw [hg]
      _ = g * (γ'_t * invPt w) := mul_assoc _ _ _
      _ = g * (invPt w * γ'_t) := by rw [(commute_invPt_of_commute hw_comm).symm]
      _ = (g * invPt w) * γ'_t := (mul_assoc _ _ _).symm
  have hh_inv : σ h = h := by
    have hg_eq : g = g0 * g1 := by
      dsimp only [g1]; rw [← mul_assoc, mul_invPt_cancel, one_mul]
    have hσg1 : σ g1 * c 1 = g1 := by
      have h1 : σ g1 = σPow 1 g1 := by simpa [hσPow_zero] using hσ_comp 0 g1
      dsimp only [c]
      rw [h1, ← mul_assoc, mul_invPt_cancel, one_mul]
    have hσw_inv : invPt (σ w) = c 1 * invPt w := by
      apply mul_left_cancel_pt (a := σ w)
      rw [mul_invPt_cancel, ← mul_assoc, hσw_c1, mul_invPt_cancel]
    calc σ h = σ (g0 * g1 * invPt w) := by dsimp only [h]; rw [hg_eq]
      _ = σ g0 * σ g1 * invPt (σ w) := by rw [map_mul, map_mul, mapPt_invPt]
      _ = g0 * σ g1 * (c 1 * invPt w) := by rw [hσ_g0, hσw_inv]
      _ = g0 * (σ g1 * c 1) * invPt w := by simp [mul_assoc]
      _ = (g0 * g1) * invPt w := by rw [hσg1]
      _ = h := by dsimp only [h]; rw [← hg_eq]
  obtain ⟨h0, hh0⟩ := exists_descend_of_rescale_eq hn hζ h hh_inv
  refine ⟨h0, ?_⟩
  apply mapPt_injective (PowerSeries.expand n hn) (expand_injective hn)
  rw [map_mul, map_mul, hh0]
  exact hh_conj
