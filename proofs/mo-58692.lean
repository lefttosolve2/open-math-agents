import OMAStatements.S_mo_58692

open Polynomial
namespace OMA.MO58692
noncomputable section
universe w
abbrev F := ULift.{w} ℂ
abbrev R := Polynomial F.{w}
instance rr : CommRing R.{w} := inferInstanceAs (CommRing (Polynomial F.{w}))
abbrev B := Polynomial R.{w}
instance br : CommRing B.{w} := inferInstanceAs (CommRing (Polynomial R.{w}))
abbrev A := Polynomial B.{w}
instance ar : CommRing A.{w} := inferInstanceAs (CommRing (Polynomial B.{w}))
instance rd : IsDomain R.{w} := inferInstanceAs (IsDomain (Polynomial F.{w}))
instance bd : IsDomain B.{w} := inferInstanceAs (IsDomain (Polynomial R.{w}))
instance ad : IsDomain A.{w} := inferInstanceAs (IsDomain (Polynomial B.{w}))
instance ra : Algebra ℂ R.{w} := inferInstanceAs (Algebra ℂ (Polynomial F.{w}))
instance ba : Algebra ℂ B.{w} := inferInstanceAs (Algebra ℂ (Polynomial R.{w}))
instance aa : Algebra ℂ A.{w} := inferInstanceAs (Algebra ℂ (Polynomial B.{w}))
abbrev x : R.{w} := X
abbrev u : B.{w} := C x
abbrev y : B.{w} := X
abbrev z : A.{w} := X
abbrev v : A.{w} := z - C (u ^ 4)
abbrev J : Ideal A.{w} := Ideal.span {v}
instance : HasQuotient A.{w} (Ideal A.{w}) := Ideal.instHasQuotient_1
abbrev D := A.{w} ⧸ J.{w}
abbrev pi : A.{w} →+* D.{w} := Ideal.Quotient.mk J
abbrev q : Ideal A.{w} := Ideal.comap (constantCoeff : A.{w} →+* B.{w}) (Ideal.span {y})
abbrev M : Ideal B.{w} := Ideal.comap (constantCoeff : B.{w} →+* R.{w}) (Ideal.span {x})
abbrev psi : A.{w} →+* B.{w} := evalRingHom (u ^ 4)
abbrev m : Ideal A.{w} := Ideal.comap psi M
abbrev L : Ideal A.{w} := q ⊔ J
abbrev t : A.{w} := z + C (u ^ 3 * y)

lemma dimR : ringKrullDim R.{w} = 1 := by simp [R]
lemma dimA : ringKrullDim A.{w} = 3 := by
  simp [A, B, R]
  norm_num
lemma smoothPoly (T : Type*) [CommRing T] : Algebra.Smooth T (Polynomial T) := by
  have : Algebra.Smooth T (MvPolynomial Unit T) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv T Unit)
lemma smoothR : Algebra.Smooth ℂ R.{w} := by
  have : Algebra.Smooth ℂ F.{w} := Algebra.Smooth.of_equiv (ULift.algEquiv : F.{w} ≃ₐ[ℂ] ℂ).symm
  have := smoothPoly F.{w}
  exact Algebra.Smooth.comp ℂ F.{w} R.{w}
lemma smoothB : Algebra.Smooth ℂ B.{w} := by
  have := smoothR.{w}
  have := smoothPoly R.{w}
  exact Algebra.Smooth.comp ℂ R.{w} B.{w}
lemma smoothA : Algebra.Smooth ℂ A.{w} := by
  have := smoothB.{w}
  have := smoothPoly B.{w}
  exact Algebra.Smooth.comp ℂ B.{w} A.{w}
abbrev e : D.{w} ≃ₐ[B.{w}] B.{w} := quotientSpanXSubCAlgEquiv (u ^ 4)
lemma smoothD : Algebra.Smooth ℂ D.{w} := by
  have := smoothB.{w}
  exact Algebra.Smooth.of_equiv (e.{w}.symm.restrictScalars ℂ)

lemma cc_C {T : Type*} [Semiring T] (a : T) : constantCoeff (C a) = a := by simp
lemma surjCoeff (T : Type*) [CommRing T] :
    Function.Surjective (constantCoeff : Polynomial T →+* T) := fun a => ⟨C a, cc_C a⟩
lemma surjPsi : Function.Surjective psi.{w} := fun b => ⟨C b, eval_C⟩
lemma spanPair {T : Type*} [CommRing T] (a b : T) :
    Ideal.span ({a,b} : Set T) = Ideal.span {a} ⊔ Ideal.span {b} := by
  rw [← Ideal.span_union, Set.singleton_union]
lemma mapPair {T S : Type*} [CommRing T] [CommRing S] (f : T →+* S) (a b : T) :
    Ideal.map f (Ideal.span {a,b}) = Ideal.span {f a, f b} := by
  rw [spanPair, spanPair, Ideal.map_sup]
  simp [Ideal.map_span]
lemma preimageCoeff {T : Type*} [CommRing T] (a : T) :
    Ideal.comap (constantCoeff : Polynomial T →+* T) (Ideal.span {a}) =
      Ideal.span {C a, X} := by
  have hm : Ideal.map (constantCoeff : Polynomial T →+* T) (Ideal.span {C a}) =
      Ideal.span {a} := by rw [Ideal.map_span]; simp
  rw [← hm, Ideal.comap_map_of_surjective' _ (surjCoeff T), ker_constantCoeff, spanPair]
lemma q_eq : q.{w} = Ideal.span {C y, z} := preimageCoeff y
lemma M_eq : M.{w} = Ideal.span {u, y} := preimageCoeff x

abbrev rho : A.{w} →+* R.{w} := (constantCoeff : B.{w} →+* R.{w}).comp constantCoeff
lemma surjRho : Function.Surjective rho.{w} := (surjCoeff R.{w}).comp (surjCoeff B.{w})
lemma kerRho : RingHom.ker rho.{w} = q := by
  change Ideal.comap (constantCoeff : A.{w} →+* B.{w}) (RingHom.ker (constantCoeff : B.{w} →+* R.{w})) = q
  rw [ker_constantCoeff]
instance : q.{w}.IsPrime := kerRho ▸ RingHom.ker_isPrime rho
instance : (Ideal.span {x.{w}} : Ideal R.{w}).IsMaximal := by
  have h : (RingHom.ker (constantCoeff : R.{w} →+* F.{w})).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (surjCoeff F.{w})
  rwa [ker_constantCoeff] at h
instance : M.{w}.IsMaximal := Ideal.comap_isMaximal_of_surjective _ (surjCoeff R.{w})
instance : m.{w}.IsMaximal := Ideal.comap_isMaximal_of_surjective _ surjPsi
lemma dimQ : ringKrullDim (A.{w} ⧸ q.{w}) = 1 := by
  rw [← kerRho, (RingHom.quotientKerEquivOfSurjective surjRho).ringKrullDim, dimR]
lemma v_not_mem : v.{w} ∉ q := by
  rw [← kerRho, RingHom.mem_ker]
  change constantCoeff (constantCoeff (z - C (u ^ 4))) ≠ (0 : R.{w})
  rw [map_sub, show constantCoeff z.{w} = 0 by simp [z], cc_C, zero_sub, map_neg, map_pow, cc_C]
  exact neg_ne_zero.mpr (pow_ne_zero _ X_ne_zero)
lemma primeT : Prime t.{w} := by
  have h := prime_X_sub_C (-(u.{w} ^ 3 * y))
  simpa [t, z] using h
lemma kerPsi : RingHom.ker psi.{w} = J := by rw [ker_evalRingHom]
lemma mapL : Ideal.map psi.{w} L = Ideal.span {y, u ^ 4} := by
  have hJ : Ideal.map psi.{w} J = ⊥ := by rw [← kerPsi]; exact Ideal.map_comap_of_surjective _ surjPsi _
  rw [Ideal.map_sup, hJ, sup_bot_eq, q_eq, mapPair, show psi.{w} (C y) = y from eval_C,
    show psi.{w} z = u ^ 4 from eval_X]
lemma radicalPre {T S : Type*} [CommRing T] [CommRing S] (f : T →+* S) (I : Ideal S) :
    (Ideal.comap f I).radical = Ideal.comap f I.radical := by
  ext a
  change (∃ k : ℕ, f (a ^ k) ∈ I) ↔ ∃ k : ℕ, f a ^ k ∈ I
  simp only [map_pow]
lemma Lrad : L.{w}.radical = m := by
  have he : Ideal.comap psi.{w} (Ideal.map psi L) = L := by
    rw [Ideal.comap_map_of_surjective' _ surjPsi, kerPsi, sup_eq_left.mpr le_sup_right]
  have hy : y.{w} ∈ M := by rw [M_eq]; exact Ideal.subset_span (by simp)
  have hu : u.{w} ∈ M := by rw [M_eq]; exact Ideal.subset_span (by simp)
  have hr : (Ideal.span ({y, u ^ 4} : Set B.{w})).radical = M := by
    apply le_antisymm
    · have hh : Ideal.span ({y, u ^ 4} : Set B.{w}) ≤ M := Ideal.span_le.mpr (by
        simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨hy, Ideal.pow_mem_of_mem _ hu _ (by decide)⟩)
      exact (Ideal.radical_mono hh).trans_eq (Ideal.IsPrime.radical inferInstance)
    · rw [M_eq]
      refine Ideal.span_le.mpr ?_
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨⟨4, Ideal.subset_span (by simp)⟩, Ideal.le_radical (Ideal.subset_span (by simp))⟩
  rw [← he, radicalPre, mapL, hr]

lemma lengthL : ∃ a : ℕ, 0 < a ∧ Module.length A.{w} (A.{w} ⧸ L.{w}) = (a : ENat) := by
  let p : A.{w} →+* (A.{w} ⧸ L.{w}) := Ideal.Quotient.mk L
  have hs : Function.Surjective p := Ideal.Quotient.mk_surjective
  have hle : L.{w} ≤ m := (Ideal.le_radical (I := L)).trans_eq Lrad
  have hn : L.{w} ≠ ⊤ := ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top inferInstance : m.{w} ≠ ⊤) hle
  have : Nontrivial (A.{w} ⧸ L.{w}) := Ideal.Quotient.nontrivial_iff.mpr hn
  have : Ring.KrullDimLE 0 (A.{w} ⧸ L.{w}) := Ring.KrullDimLE.mk₀ (by
    intro I hI
    have hc : (Ideal.comap p I).IsPrime := hI.comap _
    have hl : L.{w} ≤ Ideal.comap p I := by
      intro a ha
      change Ideal.Quotient.mk L a ∈ I
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact I.zero_mem
    have hm : m.{w} ≤ Ideal.comap p I := by
      rw [← Lrad, ← hc.radical]
      exact Ideal.radical_mono hl
    have he : Ideal.comap p I = m := ((inferInstance : m.{w}.IsMaximal).eq_of_le hc.ne_top hm).symm
    have hh := Ideal.map_eq_top_or_isMaximal_of_surjective p hs (inferInstance : m.{w}.IsMaximal)
    rw [← he, Ideal.map_comap_of_surjective p hs] at hh
    exact hh.resolve_left hI.ne_top)
  have : IsArtinianRing (A.{w} ⧸ L.{w}) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have : IsArtinian A.{w} (A.{w} ⧸ L.{w}) := isArtinian_of_surjective_algebraMap hs
  have hfin : Module.length A.{w} (A.{w} ⧸ L.{w}) ≠ ⊤ := Module.length_ne_top
  have hpos : 0 < Module.length A.{w} (A.{w} ⧸ L.{w}) := Module.length_pos
  refine ⟨(Module.length A.{w} (A.{w} ⧸ L.{w})).toNat, ?_, (ENat.natCast_toNat hfin).symm⟩
  exact_mod_cast ((ENat.natCast_toNat hfin).symm ▸ hpos)

abbrev eta : A.{w} →+* Polynomial R.{w} := mapRingHom (constantCoeff : B.{w} →+* R.{w})
lemma etaQ : Ideal.map eta.{w} q = Ideal.span {X} := by
  rw [q_eq, mapPair]
  have h : eta.{w} (C y) = 0 := by simp [eta, y]
  rw [h, show eta.{w} z = X by simp [eta, z], spanPair]
  simp
lemma orderQ (f : A.{w}) (hf : f ∈ q) (he : eta f = X) :
    OMA.S_mo_58692.HasAdicOrder (IsLocalRing.maximalIdeal (Localization.AtPrime q.{w}))
      (algebraMap A.{w} (Localization.AtPrime q.{w}) f) 1 := by
  rw [OMA.S_mo_58692.HasAdicOrder, ← Localization.AtPrime.map_eq_maximalIdeal, pow_one, ← Ideal.map_pow]
  refine ⟨Ideal.mem_map_of_mem _ hf, ?_⟩
  intro hm
  obtain ⟨s, hs, hsf⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff q.{w}.primeCompl _ (q ^ 2) f).mp hm
  have hh := Ideal.mem_map_of_mem eta hsf
  rw [Ideal.map_pow, etaQ, Ideal.span_singleton_pow, Ideal.mem_span_singleton, map_mul, he] at hh
  have hc := X_pow_dvd_iff.mp hh 1 (by decide)
  simp only [coeff_mul_X] at hc
  change (Polynomial.map (constantCoeff : B.{w} →+* R.{w}) s).coeff 0 = 0 at hc
  rw [coeff_map] at hc
  exact hs (kerRho ▸ (show s ∈ RingHom.ker rho from hc))
lemma orderZ : OMA.S_mo_58692.HasAdicOrder (IsLocalRing.maximalIdeal (Localization.AtPrime q.{w}))
    (algebraMap A.{w} (Localization.AtPrime q.{w}) z) 1 := by
  apply orderQ
  · rw [q_eq]; exact Ideal.subset_span (by simp)
  · simp [eta, z]
lemma orderT : OMA.S_mo_58692.HasAdicOrder (IsLocalRing.maximalIdeal (Localization.AtPrime q.{w}))
    (algebraMap A.{w} (Localization.AtPrime q.{w}) t) 1 := by
  have h : u ^ 3 * y ∈ (Ideal.span {y} : Ideal B.{w}) := Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  apply orderQ
  · change constantCoeff t.{w} ∈ (Ideal.span {y} : Ideal B.{w})
    rw [show t.{w} = z + C (u ^ 3 * y) from rfl, map_add, show constantCoeff z.{w} = 0 by simp [z], cc_C, zero_add]
    exact h
  · change Polynomial.map (constantCoeff : B.{w} →+* R.{w}) (z + C (u ^ 3 * y)) = X
    rw [Polynomial.map_add, show z.{w} = (X : A.{w}) from rfl, Polynomial.map_X, Polynomial.map_C,
      map_mul, show constantCoeff y.{w} = 0 by simp [y], mul_zero, C_0, add_zero]

abbrev g₁ : D.{w} := pi (C u)
abbrev g₂ : D.{w} := pi (C (u + y))
abbrev g : D.{w} := g₁ ^ 3
abbrev n : Ideal D.{w} := Ideal.map pi m
abbrev K : Ideal D.{w} := Ideal.span {g₁, g₂}
abbrev ee : D.{w} →+* B.{w} := e.toRingEquiv.toRingHom
lemma epi (a : A.{w}) : ee (pi a) = psi a := quotientSpanXSubCAlgEquiv_mk _ _
lemma e1 : ee.{w} g₁ = u := (epi _).trans eval_C
lemma e2 : ee.{w} g₂ = u + y := (epi _).trans eval_C
lemma eg : ee.{w} g = u ^ 3 := by rw [show g.{w} = g₁ ^ 3 from rfl, map_pow, e1]
lemma factorZ : pi.{w} z = g * g₁ := by
  apply e.injective
  change ee.{w} (pi z) = ee (g * g₁)
  rw [epi, show psi.{w} z = u ^ 4 from eval_X, map_mul, eg, e1, pow_succ]
lemma factorT : pi.{w} t = g * g₂ := by
  apply e.injective
  change ee.{w} (pi t) = ee (g * g₂)
  rw [epi, show t.{w} = z + C (u ^ 3 * y) from rfl, map_add, show psi.{w} z = u ^ 4 from eval_X,
    show psi.{w} (C (u ^ 3 * y)) = u ^ 3 * y from eval_C, map_mul, eg, e2, mul_add, ← pow_succ]
lemma mapN : Ideal.map ee.{w} n = M := by
  rw [Ideal.map_map, show ee.{w}.comp pi = psi from RingHom.ext epi]
  exact Ideal.map_comap_of_surjective _ surjPsi _
lemma spanAdd {T : Type*} [CommRing T] (a b : T) :
    Ideal.span ({a,a+b} : Set T) = Ideal.span {a,b} := by
  apply le_antisymm <;> apply Ideal.span_le.mpr <;>
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
  · exact ⟨Ideal.subset_span (by simp), Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))⟩
  · refine ⟨Ideal.subset_span (by simp), ?_⟩
    change b ∈ Ideal.span ({a,a+b} : Set T)
    have hh : a + b - a ∈ Ideal.span ({a,a+b} : Set T) :=
      Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    rwa [add_sub_cancel_left] at hh
lemma K_eq : K.{w} = n := by
  have h : Ideal.map ee.{w} K = Ideal.map ee n := by rw [mapN, mapPair, e1, e2, spanAdd, M_eq]
  simpa only [Ideal.comap_map_of_bijective ee.{w} e.bijective] using congrArg (Ideal.comap ee.{w}) h
lemma maxK : K.{w}.IsMaximal := by
  apply (Ideal.isMaximal_map_iff_of_bijective ee.{w} e.bijective).mp
  rw [K_eq, mapN]
  infer_instance
lemma Krad : K.{w}.radical = n := by
  have := maxK.{w}
  exact (Ideal.IsPrime.radical (show K.{w}.IsPrime from inferInstance)).trans K_eq
lemma lengthK : Module.length D.{w} (D.{w} ⧸ K.{w}) = 1 := by
  have : IsSimpleModule D.{w} (D.{w} ⧸ K.{w}) := isSimpleModule_iff_isCoatom.mpr maxK.out
  exact Module.length_eq_one _ _
lemma g₁mem : g₁.{w} ∈ n := K_eq ▸ Ideal.subset_span (show g₁ ∈ ({g₁,g₂} : Set D.{w}) by simp)
lemma orderG : OMA.S_mo_58692.HasAdicOrder n.{w} g 3 := by
  refine ⟨Ideal.pow_mem_pow g₁mem 3, ?_⟩
  intro h
  have hh := Ideal.mem_map_of_mem ee h
  rw [Ideal.map_pow, mapN, eg] at hh
  have hh' := Ideal.mem_map_of_mem (constantCoeff : B.{w} →+* R.{w}) hh
  rw [Ideal.map_pow, map_pow, show constantCoeff u.{w} = x from cc_C x,
    show Ideal.map (constantCoeff : B.{w} →+* R.{w}) M = Ideal.span {x} from Ideal.map_comap_of_surjective _ (surjCoeff R.{w}) _,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hh'
  have hc := X_pow_dvd_iff.mp hh' 3 (by decide)
  simp [x] at hc
lemma notUnitG : ¬ IsUnit g.{w} := by
  intro h
  have hu := h.map ((constantCoeff : R.{w} →+* F.{w}).comp ((constantCoeff : B.{w} →+* R.{w}).comp ee))
  change IsUnit (constantCoeff (constantCoeff (ee.{w} g))) at hu
  rw [eg, map_pow, cc_C, map_pow, show constantCoeff x.{w} = 0 by simp [x], zero_pow (by decide : 3 ≠ 0)] at hu
  exact not_isUnit_zero hu
instance : IsDomain D.{w} := Function.Injective.isDomain ee e.injective
lemma u_ne : u.{w} ≠ 0 := fun h => X_ne_zero (by simpa only [cc_C, map_zero] using congrArg (constantCoeff : B.{w} →+* R.{w}) h)
lemma nd1 : g₁.{w} ∈ nonZeroDivisors D.{w} := by
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro h
  exact u_ne (by simpa only [e1, map_zero] using congrArg ee.{w} h)
lemma nd2 : g₂.{w} ∈ nonZeroDivisors D.{w} := by
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro h
  have hh : u.{w} + y = 0 := by simpa only [e2, map_zero] using congrArg ee.{w} h
  exact (X_ne_zero : x.{w} ≠ 0) (by simpa only [map_add, cc_C, show constantCoeff y.{w} = 0 by simp [y], add_zero, map_zero] using congrArg (constantCoeff : B.{w} →+* R.{w}) hh)
lemma ndG : g.{w} ∈ nonZeroDivisors D.{w} := (nonZeroDivisors D.{w}).pow_mem nd1 3

end
end OMA.MO58692

open OMA.MO58692 in
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_58692.main) := by
  intro h
  have hv : v ≠ 0 := fun hz => v_not_mem (hz ▸ q.zero_mem)
  have h' := h A smoothA dimA m q v z t dimQ hv v_not_mem prime_X primeT smoothD Lrad
  obtain ⟨a, ha, hl⟩ := lengthL
  have hb := h' g g₁ g₂ a 1 3 ndG notUnitG nd1 nd2 factorZ factorT Krad hl ha (by decide) orderZ orderT orderG
  change (Int.toNat ((a : ℤ) * ((1 : ℤ) - (3 : ℤ)) ^ 2) : ENat) ≤ Module.length D (D ⧸ K) at hb
  rw [lengthK] at hb
  have h4 : ((1 : ℤ) - 3) ^ 2 = ((4 : ℕ) : ℤ) := by decide
  have ht : Int.toNat ((a : ℤ) * ((1 : ℤ) - (3 : ℤ)) ^ 2) = a * 4 := by
    rw [h4, ← Int.natCast_mul]
    rfl
  rw [ht] at hb
  have hc : a * 4 ≤ 1 := by exact_mod_cast hb
  omega
