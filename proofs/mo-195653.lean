import OMAStatements.S_mo_195653

namespace OMA.Mo195653

open Polynomial

variable (k : Type) [Field k]

/-- `Y² - t Y - t` over `k[t]`. -/
noncomputable def g0 : (Polynomial k)[X] :=
  X ^ 2 - C (Polynomial.X : Polynomial k) * X - C (Polynomial.X : Polynomial k)

lemma g0_coeff0 : (g0 k).coeff 0 = -Polynomial.X := by simp [g0]
lemma g0_coeff1 : (g0 k).coeff 1 = -Polynomial.X := by simp [g0, coeff_C]

lemma g0_natDegree : (g0 k).natDegree = 2 := by
  unfold g0
  compute_degree!

lemma g0_monic : (g0 k).Monic := by
  unfold g0
  monicity!

lemma g0_eisenstein : (g0 k).IsEisensteinAt (Ideal.span {(Polynomial.X : Polynomial k)}) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(g0_monic k).leadingCoeff, Ideal.mem_span_singleton]
    exact fun h => Polynomial.not_isUnit_X (isUnit_of_dvd_one h)
  · intro n hn
    rw [g0_natDegree] at hn
    interval_cases n
    · rw [g0_coeff0, Ideal.mem_span_singleton]; exact (dvd_neg).mpr dvd_rfl
    · rw [g0_coeff1, Ideal.mem_span_singleton]; exact (dvd_neg).mpr dvd_rfl
  · rw [g0_coeff0, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg]
    intro h
    have := Polynomial.natDegree_le_of_dvd h Polynomial.X_ne_zero
    simp at this

lemma g0_irreducible : Irreducible (g0 k) := by
  refine (g0_eisenstein k).irreducible ?_ (g0_monic k).isPrimitive ?_
  · exact (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  · rw [g0_natDegree]; norm_num

/-- The same polynomial over `k(t)`. -/
noncomputable def g : (RatFunc k)[X] := (g0 k).map (algebraMap (Polynomial k) (RatFunc k))

lemma g_monic : (g k).Monic := (g0_monic k).map _

lemma g_irreducible : Irreducible (g k) :=
  (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (g0_monic k)).mp
    (g0_irreducible k)

instance : Fact (Irreducible (g k)) := ⟨g_irreducible k⟩

end OMA.Mo195653

namespace OMA.Mo195653

open Polynomial

variable (k : Type) [Field k]

/-- The quadratic extension `k(t)[z]/(z² - t z - t)`. -/
abbrev KK := AdjoinRoot (g k)

/-- The root `z`. -/
noncomputable def z : KK k := AdjoinRoot.root (g k)

/-- The image of `t` in `K`. -/
noncomputable def tt : KK k := algebraMap (Polynomial k) (KK k) Polynomial.X

lemma tt_eq : tt k = algebraMap (RatFunc k) (KK k) RatFunc.X := by
  rw [tt, IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (KK k), RatFunc.algebraMap_X]

lemma aeval_g0 : Polynomial.aeval (z k) (g0 k) = 0 := by
  have h := AdjoinRoot.aeval_eq (f := g k) (g k)
  rw [AdjoinRoot.mk_self] at h
  have h2 : Polynomial.aeval (z k) (g k) = Polynomial.aeval (z k) (g0 k) := by
    show Polynomial.aeval (z k) ((g0 k).map (algebraMap (Polynomial k) (RatFunc k))) = _
    rw [Polynomial.aeval_map_algebraMap]
  rw [← h2]
  exact h

lemma z_rel : z k ^ 2 - tt k * z k - tt k = 0 := by
  have h := aeval_g0 k
  simpa [g0, tt] using h

lemma tt_ne_zero : tt k ≠ 0 := by
  rw [tt_eq]
  exact (map_ne_zero_iff _ (algebraMap (RatFunc k) (KK k)).injective).mpr RatFunc.X_ne_zero

lemma z_ne_zero : z k ≠ 0 := by
  intro h
  have := z_rel k
  rw [h] at this
  simp at this
  exact tt_ne_zero k this

lemma z_isIntegral : IsIntegral (Polynomial k) (z k) := ⟨g0 k, g0_monic k, aeval_g0 k⟩

/-- `y = z⁻¹`. -/
noncomputable def y : KK k := (z k)⁻¹

lemma y_rel : y k ^ 2 + y k = algebraMap (RatFunc k) (KK k) (RatFunc.X)⁻¹ := by
  have hz := z_ne_zero k
  have ht := tt_ne_zero k
  have hrel := z_rel k
  rw [map_inv₀, ← tt_eq, y]
  field_simp
  linear_combination (-1 : KK k) * hrel

lemma z_eq_y : z k = tt k * (y k + 1) := by
  have hz := z_ne_zero k
  have hrel := z_rel k
  rw [y]
  field_simp
  linear_combination hrel

lemma finrank_KK : Module.finrank (RatFunc k) (KK k) = 2 := by
  rw [(AdjoinRoot.powerBasis (g_irreducible k).ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  show ((g0 k).map (algebraMap (Polynomial k) (RatFunc k))).natDegree = 2
  rw [(g0_monic k).natDegree_map, g0_natDegree]

lemma adjoin_y : Algebra.adjoin (RatFunc k) ({y k} : Set (KK k)) = ⊤ := by
  rw [eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
  change z k ∈ _
  rw [z_eq_y, tt_eq]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.add_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.one_mem _))

end OMA.Mo195653

namespace OMA.Mo195653

open Polynomial

variable (k : Type) [Field k] [CharP k 2]

lemma two_eq_zero_KK : (2 : KK k) = 0 := by
  have h : (2 : k) = 0 := CharTwo.two_eq_zero
  calc (2 : KK k) = algebraMap k (KK k) 2 := (map_ofNat _ 2).symm
    _ = 0 := by rw [h, map_zero]

/-- The power basis `1, z` of `K` over `k(t)`. -/
noncomputable def pb : PowerBasis (RatFunc k) (KK k) :=
  AdjoinRoot.powerBasis (g_irreducible k).ne_zero

lemma pb_gen : (pb k).gen = z k := AdjoinRoot.powerBasis_gen _

lemma minpoly_F : minpoly (RatFunc k) (z k) = g k := by
  have h := AdjoinRoot.minpoly_root (g_irreducible k).ne_zero
  rw [(g_monic k).leadingCoeff, inv_one, C_1, mul_one] at h
  exact h

lemma minpoly_R : minpoly (Polynomial k) (z k) = g0 k := by
  have h := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc k) (z_isIntegral k)
  rw [minpoly_F] at h
  exact (Polynomial.map_injective _ (IsFractionRing.injective (Polynomial k) (RatFunc k))) h.symm

lemma isSeparable_z : IsSeparable (RatFunc k) (z k) := by
  rw [IsSeparable, minpoly_F, Polynomial.separable_iff_derivative_ne_zero (g_irreducible k)]
  intro h
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h
  simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h0
  have hc : (g k).coeff 1 = -(algebraMap (Polynomial k) (RatFunc k) Polynomial.X) := by
    show ((g0 k).map (algebraMap (Polynomial k) (RatFunc k))).coeff 1 = _
    rw [Polynomial.coeff_map, g0_coeff1, map_neg]
  rw [hc] at h0
  simp only [zero_add, Nat.cast_zero, mul_one, neg_eq_zero] at h0
  exact Polynomial.X_ne_zero ((map_eq_zero_iff _ (IsFractionRing.injective (Polynomial k)
    (RatFunc k))).mp h0)

instance : Algebra.IsSeparable (RatFunc k) (KK k) := by
  have hint : IsIntegral (RatFunc k) (z k) := (isSeparable_z k).isIntegral
  have htop : IntermediateField.adjoin (RatFunc k) {z k} = ⊤ := by
    rw [IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hint.isAlgebraic]
    exact AdjoinRoot.adjoinRoot_eq_top
  have hsep : Algebra.IsSeparable (RatFunc k) (IntermediateField.adjoin (RatFunc k) {z k}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable _ _).mpr (isSeparable_z k)
  let f : KK k →ₐ[RatFunc k] IntermediateField.adjoin (RatFunc k) {z k} :=
    ((IntermediateField.equivOfEq htop).symm.toAlgHom).comp
      (IntermediateField.topEquiv (F := RatFunc k) (E := KK k)).symm.toAlgHom
  exact Algebra.IsSeparable.of_algHom _ _ f

end OMA.Mo195653

namespace OMA.Mo195653

open Polynomial

variable (k : Type) [Field k] [CharP k 2]

instance : FiniteDimensional (RatFunc k) (KK k) := (pb k).finite

lemma g_natDegree : (g k).natDegree = 2 := by
  show ((g0 k).map (algebraMap (Polynomial k) (RatFunc k))).natDegree = 2
  rw [(g0_monic k).natDegree_map, g0_natDegree]

lemma pb_dim : (pb k).dim = 2 := by
  rw [pb, AdjoinRoot.powerBasis_dim, g_natDegree]

lemma two_eq_zero_F : (2 : RatFunc k) = 0 := by
  have h : (2 : k) = 0 := CharTwo.two_eq_zero
  calc (2 : RatFunc k) = algebraMap k (RatFunc k) 2 := (map_ofNat _ 2).symm
    _ = 0 := by rw [h, map_zero]

lemma aeval_derivative :
    aeval (z k) (derivative (minpoly (RatFunc k) (z k))) = -tt k := by
  rw [minpoly_F]
  show aeval (z k) (derivative ((g0 k).map (algebraMap (Polynomial k) (RatFunc k)))) = _
  rw [Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  simp only [g0, derivative_X_pow, derivative_mul, derivative_C, derivative_X,
    zero_mul, mul_one, zero_add, sub_zero, map_sub, map_mul, aeval_C, map_natCast]
  rw [← tt]
  have h2 := two_eq_zero_KK k
  simp only [Nat.cast_ofNat, h2, zero_mul, zero_sub]

lemma discr_eq : Algebra.discr (RatFunc k) (pb k).basis =
    algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ 2) := by
  rw [Algebra.discr_powerBasis_eq_norm, pb_gen, aeval_derivative, finrank_KK, tt_eq, ← map_neg,
    Algebra.norm_algebraMap, finrank_KK, map_pow, RatFunc.algebraMap_X]
  have h2 := two_eq_zero_F k
  have : (-1 : RatFunc k) = 1 := by
    rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two, h2]
  norm_num [this]
  rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]

lemma mem_adjoin_of_integral (w : KK k) (hw : IsIntegral (Polynomial k) w) :
    w ∈ Algebra.adjoin (Polynomial k) ({z k} : Set (KK k)) := by
  have hzi : IsIntegral (Polynomial k) (pb k).gen := by rw [pb_gen]; exact z_isIntegral k
  have h1 := Algebra.discr_mul_isIntegral_mem_adjoin (RatFunc k) hzi hw
  rw [discr_eq, algebraMap_smul] at h1
  have hei : (minpoly (Polynomial k) (pb k).gen).IsEisensteinAt
      (Submodule.span (Polynomial k) {(Polynomial.X : Polynomial k)}) := by
    rw [pb_gen, minpoly_R]; exact g0_eisenstein k
  have h2 := mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt Polynomial.prime_X hzi hw
    h1 hei
  rwa [pb_gen] at h2

lemma algebraMap_injective : Function.Injective (algebraMap (Polynomial k) (KK k)) := by
  rw [IsScalarTower.algebraMap_eq (Polynomial k) (RatFunc k) (KK k)]
  exact (algebraMap (RatFunc k) (KK k)).injective.comp
    (IsFractionRing.injective (Polynomial k) (RatFunc k))

lemma z_not_in_F (c : RatFunc k) : z k ≠ algebraMap (RatFunc k) (KK k) c := by
  intro h
  have h1 := minpoly_F k
  rw [h, minpoly.eq_X_sub_C] at h1
  have h2 := congrArg Polynomial.natDegree h1
  rw [natDegree_X_sub_C, g_natDegree] at h2
  omega

lemma coeff_unique {a b c d : Polynomial k}
    (h : algebraMap _ (KK k) a + algebraMap _ (KK k) b * z k =
      algebraMap _ (KK k) c + algebraMap _ (KK k) d * z k) : a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hne
    have hne' : algebraMap (Polynomial k) (RatFunc k) (b - d) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).mpr
        (sub_ne_zero.mpr hne)
    apply z_not_in_F k (algebraMap (Polynomial k) (RatFunc k) (c - a) /
      algebraMap (Polynomial k) (RatFunc k) (b - d))
    have hne'' : algebraMap (RatFunc k) (KK k) (algebraMap (Polynomial k) (RatFunc k) (b - d)) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (RatFunc k) (KK k)).injective).mpr hne'
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    rw [← IsScalarTower.algebraMap_apply] at hne''
    rw [eq_div_iff hne'', map_sub, map_sub]
    linear_combination h
  subst hbd
  refine ⟨algebraMap_injective k ?_, rfl⟩
  linear_combination h

/-- Every element of `k[t][z]` is `a + b z`. -/
lemma adjoin_repr (w : KK k) (hw : w ∈ Algebra.adjoin (Polynomial k) ({z k} : Set (KK k))) :
    ∃ a b : Polynomial k, w = algebraMap _ (KK k) a + algebraMap _ (KK k) b * z k := by
  have hrel := z_rel k
  rw [tt] at hrel
  let S : Subalgebra (Polynomial k) (KK k) :=
    { carrier := {w | ∃ a b : Polynomial k, w = algebraMap _ (KK k) a + algebraMap _ (KK k) b * z k}
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        refine ⟨a * c + b * d * Polynomial.X, a * d + b * c + b * d * Polynomial.X, ?_⟩
        simp only [map_add, map_mul]
        linear_combination (algebraMap (Polynomial k) (KK k) b *
          algebraMap (Polynomial k) (KK k) d) * hrel
      add_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
      algebraMap_mem' := fun r => ⟨r, 0, by simp⟩ }
  have hz : z k ∈ S := ⟨0, 1, by simp⟩
  have hle : Algebra.adjoin (Polynomial k) ({z k} : Set (KK k)) ≤ S :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hz)
  exact hle hw

end OMA.Mo195653

namespace OMA.Mo195653

open Polynomial

variable (k : Type) [Field k] [CharP k 2]


lemma mem_O_iff (w : KK k) : w ∈ integralClosure (Polynomial k) (KK k) ↔
    w ∈ Algebra.adjoin (Polynomial k) ({z k} : Set (KK k)) :=
  ⟨fun h => mem_adjoin_of_integral k w h,
    fun h => adjoin_le_integralClosure (z_isIntegral k) h⟩

lemma O_repr (w : integralClosure (Polynomial k) (KK k)) :
    ∃ a b : (Polynomial k), (w : KK k) = (algebraMap (Polynomial k) (KK k)) a + (algebraMap (Polynomial k) (KK k)) b * z k :=
  adjoin_repr k w ((mem_O_iff k w).mp w.2)

lemma lin_mem_O (a b : (Polynomial k)) : (algebraMap (Polynomial k) (KK k)) a + (algebraMap (Polynomial k) (KK k)) b * z k ∈ integralClosure (Polynomial k) (KK k) :=
  (integralClosure (Polynomial k) (KK k)).add_mem ((integralClosure (Polynomial k) (KK k)).algebraMap_mem a)
    ((integralClosure (Polynomial k) (KK k)).mul_mem ((integralClosure (Polynomial k) (KK k)).algebraMap_mem b)
      (z_isIntegral k))

/-- `z` as an element of the ring of integers. -/
noncomputable def zO : integralClosure (Polynomial k) (KK k) := ⟨z k, z_isIntegral k⟩

/-- The ramified prime `(z)`. -/
noncomputable def P : Ideal (integralClosure (Polynomial k) (KK k)) := Ideal.span {zO k}

lemma hrel' : z k ^ 2 = (algebraMap (Polynomial k) (KK k)) Polynomial.X * z k + (algebraMap (Polynomial k) (KK k)) Polynomial.X := by
  have h := z_rel k
  rw [tt] at h
  linear_combination h

lemma z_mul_repr (e f : (Polynomial k)) : z k * ((algebraMap (Polynomial k) (KK k)) e + (algebraMap (Polynomial k) (KK k)) f * z k) =
    (algebraMap (Polynomial k) (KK k)) (f * Polynomial.X) + (algebraMap (Polynomial k) (KK k)) (e + f * Polynomial.X) * z k := by
  have h := hrel' k
  simp only [map_add, map_mul]
  linear_combination ((algebraMap (Polynomial k) (KK k)) f) * h

lemma mem_P_iff (w : integralClosure (Polynomial k) (KK k)) (a b : (Polynomial k)) (hw : (w : KK k) = (algebraMap (Polynomial k) (KK k)) a + (algebraMap (Polynomial k) (KK k)) b * z k) :
    w ∈ P k ↔ Polynomial.X ∣ a := by
  constructor
  · intro hP
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hP
    obtain ⟨e, f, he⟩ := O_repr k c
    have h1 : (w : KK k) = z k * ((algebraMap (Polynomial k) (KK k)) e + (algebraMap (Polynomial k) (KK k)) f * z k) := by
      rw [← hc, Subalgebra.coe_mul, he]; simp only [zO]; ring
    rw [z_mul_repr, hw] at h1
    have := (coeff_unique k h1).1
    exact ⟨f, by rw [this, mul_comm]⟩
  · rintro ⟨a', rfl⟩
    have hc := lin_mem_O k (b - Polynomial.X * a') a'
    refine Ideal.mem_span_singleton'.mpr ⟨⟨_, hc⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, hw]
    simp only [zO]
    have h := hrel' k
    simp only [map_sub, map_mul]
    linear_combination ((algebraMap (Polynomial k) (KK k)) a') * h

lemma P_isPrime : (P k).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h1
    have := (mem_P_iff k 1 1 0 (by simp)).mp h1
    exact Polynomial.not_isUnit_X (isUnit_of_dvd_one this)
  · intro u w huw
    obtain ⟨a, b, hu⟩ := O_repr k u
    obtain ⟨c, d, hw⟩ := O_repr k w
    have hprod : ((u * w : integralClosure (Polynomial k) (KK k)) : KK k) =
        (algebraMap (Polynomial k) (KK k)) (a * c + b * d * Polynomial.X) + (algebraMap (Polynomial k) (KK k)) (a * d + b * c + b * d * Polynomial.X) * z k := by
      rw [Subalgebra.coe_mul, hu, hw]
      have h := hrel' k
      simp only [map_add, map_mul]
      linear_combination ((algebraMap (Polynomial k) (KK k)) b * (algebraMap (Polynomial k) (KK k)) d) * h
    have hX := (mem_P_iff k _ _ _ hprod).mp huw
    have hac : Polynomial.X ∣ a * c := by
      have : Polynomial.X ∣ b * d * Polynomial.X := dvd_mul_left _ _
      exact (dvd_add_left this).mp hX
    rcases Polynomial.prime_X.dvd_or_dvd hac with h | h
    · exact Or.inl ((mem_P_iff k u a b hu).mpr h)
    · exact Or.inr ((mem_P_iff k w c d hw).mpr h)

lemma P_under : (P k).under (Polynomial k) = Ideal.span {(Polynomial.X : (Polynomial k))} := by
  ext r
  rw [Ideal.under, Ideal.mem_comap, Ideal.mem_span_singleton]
  exact mem_P_iff k _ r 0 (by simp)

lemma tO_eq : algebraMap (Polynomial k) (integralClosure (Polynomial k) (KK k)) Polynomial.X =
    zO k ^ 2 * ⟨(algebraMap (Polynomial k) (KK k)) (1 + Polynomial.X) + (algebraMap (Polynomial k) (KK k)) (-1) * z k, lin_mem_O k _ _⟩ := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, zO, Subalgebra.coe_algebraMap]
  have h := hrel' k
  simp only [map_add, map_neg, map_one]
  linear_combination (z k - 1) * h

lemma ram_gt : 1 < (Ideal.span {(Polynomial.X : (Polynomial k))}).ramificationIdx' (P k) := by
  have hmap : Ideal.map (algebraMap (Polynomial k) (integralClosure (Polynomial k) (KK k))) (Ideal.span {Polynomial.X}) =
      Ideal.span {algebraMap (Polynomial k) (integralClosure (Polynomial k) (KK k)) Polynomial.X} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hmem : ∀ n : ℕ, Ideal.map (algebraMap (Polynomial k) (integralClosure (Polynomial k) (KK k)))
      (Ideal.span {Polynomial.X}) ≤ P k ^ n ↔ zO k ^ n ∣
        algebraMap (Polynomial k) (integralClosure (Polynomial k) (KK k)) Polynomial.X := by
    intro n
    rw [hmap, P, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
  have h2 : (2 : ℕ) ∈ {n : ℕ | Ideal.map (algebraMap (Polynomial k) (integralClosure (Polynomial k) (KK k)))
      (Ideal.span {Polynomial.X}) ≤ P k ^ n} := by
    simp only [Set.mem_ofPred_eq]
    rw [hmem, tO_eq]
    exact dvd_mul_right _ _
  have hbdd : BddAbove {n : ℕ | Ideal.map (algebraMap (Polynomial k) (integralClosure (Polynomial k) (KK k)))
      (Ideal.span {Polynomial.X}) ≤ P k ^ n} := by
    refine ⟨2, fun n hn => ?_⟩
    by_contra hlt
    push Not at hlt
    have hn' : zO k ^ n ∣ algebraMap (Polynomial k) (integralClosure (Polynomial k) (KK k)) Polynomial.X := (hmem n).mp hn
    have h3 : zO k ^ 3 ∣ algebraMap (Polynomial k) (integralClosure (Polynomial k) (KK k)) Polynomial.X :=
      (pow_dvd_pow _ hlt).trans hn'
    obtain ⟨c, hc⟩ := h3
    rw [tO_eq] at hc
    obtain ⟨e, f, he⟩ := O_repr k c
    have hc' := congrArg (fun x : integralClosure (Polynomial k) (KK k) => (x : KK k)) hc
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, zO, he] at hc'
    have hz2 : z k ^ 2 ≠ 0 := pow_ne_zero 2 (z_ne_zero k)
    have h4 : (algebraMap (Polynomial k) (KK k)) (1 + Polynomial.X) + (algebraMap (Polynomial k) (KK k)) (-1) * z k = z k * ((algebraMap (Polynomial k) (KK k)) e + (algebraMap (Polynomial k) (KK k)) f * z k) := by
      apply mul_left_cancel₀ hz2
      linear_combination hc'
    rw [z_mul_repr] at h4
    have h5 : (algebraMap (Polynomial k) (KK k)) (1 + Polynomial.X) + (algebraMap (Polynomial k) (KK k)) 0 * z k =
        (algebraMap (Polynomial k) (KK k)) (f * Polynomial.X) + (algebraMap (Polynomial k) (KK k)) (e + f * Polynomial.X + 1) * z k := by
      simp only [map_add, map_one, map_zero, map_neg, map_mul] at h4 ⊢
      linear_combination h4
    have h6 := (coeff_unique k h5).1
    have h7 : Polynomial.X ∣ (1 : (Polynomial k)) := by
      have : Polynomial.X ∣ 1 + Polynomial.X := Dvd.intro f (by rw [h6, mul_comm])
      exact (dvd_add_left (dvd_refl _)).mp this
    exact Polynomial.not_isUnit_X (isUnit_of_dvd_one h7)
  have := le_csSup hbdd h2
  exact lt_of_lt_of_le one_lt_two this

end OMA.Mo195653

open OMA.Mo195653 in
theorem OMA.solution : type_of% @OMA.S_mo_195653.main := by
  intro k _ _ _
  exact ⟨KK k, inferInstance, inferInstance, inferInstance, inferInstance, (RatFunc.X)⁻¹, y k,
    finrank_KK k, adjoin_y k, y_rel k, Polynomial.X, P k, Polynomial.irreducible_X,
    P_isPrime k, ⟨⟨zO k, rfl⟩⟩, P_under k, ram_gt k⟩
