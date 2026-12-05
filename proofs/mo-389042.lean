import OMAStatements.S_mo_389042

open Polynomial NumberField

namespace OMA.Sol389042

lemma hom_aeval {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) (f : ℤ[X]) :
    φ (aeval a f) = aeval (φ a) f :=
  (Polynomial.aeval_algHom_apply φ.toIntAlgHom a f).symm

lemma int_aeval {A : Type*} [CommRing A] (w : A) (hw : IsIntegral ℤ w) (h : ℤ[X]) :
    IsIntegral ℤ (aeval w h) := by
  have hm : aeval w h ∈ Algebra.adjoin ℤ ({w} : Set A) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨h, rfl⟩
  exact adjoin_le_integralClosure hw hm

lemma conj_of_pow (ω : ℂ) (p : ℕ) (hp : 0 < p) (h : ω ^ p = 1) :
    starRingEnd ℂ ω = ω ^ (p - 1) := by
  have hn : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h hp.ne'
  have h1 : ω * starRingEnd ℂ ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    norm_num
  have h2 : ω * ω ^ (p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp]
    exact h
  have hω : ω ≠ 0 := by
    rintro rfl
    simp at hn
  exact mul_left_cancel₀ hω (h1.trans h2.symm)

lemma key (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p)
    (f g : ℤ[X]) (hfg : aeval ζ f * aeval ζ g = 1) :
    (aeval ζ f * aeval (ζ ^ (p - 1)) g) ^ (2 * p) = 1 := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hζi : IsIntegral ℚ ζ := (hζ.isIntegral hp.out.pos).tower_top
  haveI hcyc : IsCyclotomicExtension {p} ℚ (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) := by
    change IsCyclotomicExtension {p} ℚ (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζi.isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  haveI : NumberField (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) :=
    IsCyclotomicExtension.numberField {p} ℚ _
  obtain ⟨z, hzdef⟩ : ∃ z : IntermediateField.adjoin ℚ ({ζ} : Set ℂ),
      z = IntermediateField.AdjoinSimple.gen ℚ ζ := ⟨_, rfl⟩
  have hzζ : algebraMap (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) ℂ z = ζ := by
    rw [hzdef, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hz : IsPrimitiveRoot z p := by
    rw [hzdef]
    exact IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  have hzi : IsIntegral ℤ z := hz.isIntegral hp.out.pos
  obtain ⟨x, hxdef⟩ : ∃ x : IntermediateField.adjoin ℚ ({ζ} : Set ℂ),
      x = aeval z f * aeval (z ^ (p - 1)) g := ⟨_, rfl⟩
  have hx : algebraMap (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) ℂ x =
      aeval ζ f * aeval (ζ ^ (p - 1)) g := by
    rw [hxdef, map_mul, hom_aeval, hom_aeval, map_pow, hzζ]
  have hfgL : aeval z f * aeval z g = 1 := by
    apply (algebraMap (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) ℂ).injective
    rw [map_mul, hom_aeval, hom_aeval, hzζ, map_one]
    exact hfg
  have hxi : IsIntegral ℤ x := by
    rw [hxdef]
    exact (int_aeval z hzi f).mul (int_aeval _ (hzi.pow _) g)
  have hnorm : ∀ φ : IntermediateField.adjoin ℚ ({ζ} : Set ℂ) →+* ℂ, ‖φ x‖ = 1 := by
    intro φ
    have hω : (φ z) ^ p = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
    have hc := conj_of_pow (φ z) p hp.out.pos hω
    have h1 : aeval (φ z) f * aeval (φ z) g = 1 := by
      rw [← hom_aeval, ← hom_aeval, ← map_mul, hfgL, map_one]
    rw [hxdef, map_mul, hom_aeval, hom_aeval, map_pow, ← hc,
      ← hom_aeval (starRingEnd ℂ) (φ z) g, norm_mul, Complex.norm_conj, ← norm_mul, h1, norm_one]
  obtain ⟨n, hn, hxn⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one
    (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) ℂ hxi hnorm
  have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hxn⟩
  haveI : NeZero (orderOf x) := ⟨hfin.orderOf_pos.ne'⟩
  have hdvd := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot (IsPrimitiveRoot.orderOf x)
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := p)] at hdvd
  have hodd : ¬ Even p := by
    rw [hp.out.even_iff]
    exact hp2
  rw [if_neg hodd] at hdvd
  have hx2 : x ^ (2 * p) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
  have := congrArg (algebraMap (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) ℂ) hx2
  rw [map_pow, hx, map_one] at this
  exact this

end OMA.Sol389042

open OMA.Sol389042 in
theorem OMA.solution : type_of% @OMA.S_mo_389042.main := by
  intro p hp ζ hζ ε
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hmem : ∀ y : Algebra.adjoin ℤ ({ζ} : Set ℂ), ∃ f : ℤ[X], aeval ζ f = (y : ℂ) := by
    intro y
    have hy : (y : ℂ) ∈ (aeval ζ : ℤ[X] →ₐ[ℤ] ℂ).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact y.2
    obtain ⟨f, hf⟩ := hy
    exact ⟨f, hf⟩
  obtain ⟨f, hf⟩ := hmem ε
  obtain ⟨g, hg⟩ := hmem (↑ε⁻¹)
  have hfg : aeval ζ f * aeval ζ g = 1 := by
    rw [hf, hg, ← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
  have hconjζ : starRingEnd ℂ ζ = ζ ^ (p - 1) := conj_of_pow ζ p hp.pos hζ.pow_eq_one
  have hconjε : starRingEnd ℂ ((ε : Algebra.adjoin ℤ ({ζ} : Set ℂ)) : ℂ) =
      aeval (ζ ^ (p - 1)) f := by
    rw [← hf, hom_aeval, hconjζ]
  have hcc : aeval (ζ ^ (p - 1)) f * aeval (ζ ^ (p - 1)) g = 1 := by
    rw [← hconjζ, ← hom_aeval, ← hom_aeval, ← map_mul, hfg, map_one]
  rcases eq_or_ne p 2 with rfl | hp2
  · refine ⟨0, ?_⟩
    rw [zpow_zero, one_mul, hconjε, ← hf]
    norm_num
  · have hu := key p hp2 ζ hζ f g hfg
    have hεu : ((ε : Algebra.adjoin ℤ ({ζ} : Set ℂ)) : ℂ) =
        (aeval ζ f * aeval (ζ ^ (p - 1)) g) *
          starRingEnd ℂ ((ε : Algebra.adjoin ℤ ({ζ} : Set ℂ)) : ℂ) := by
      rw [hconjε, ← hf, mul_assoc, mul_comm (aeval (ζ ^ (p - 1)) g), hcc, mul_one]
    have hsq : (aeval ζ f * aeval (ζ ^ (p - 1)) g) ^ p * (aeval ζ f * aeval (ζ ^ (p - 1)) g) ^ p
        = 1 := by
      rw [← pow_add, ← two_mul]
      exact hu
    rcases mul_self_eq_one_iff.mp hsq with h1 | h1
    · obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
      refine ⟨i, ?_⟩
      rw [zpow_natCast, hi]
      exact hεu
    · exfalso
      have hodd : Odd p := hp.odd_of_ne_two hp2
      have h2 : (-(aeval ζ f * aeval (ζ ^ (p - 1)) g)) ^ p = 1 := by
        rw [hodd.neg_pow, h1, neg_neg]
      obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h2
      have hint : IsIntegral ℤ ζ := hζ.isIntegral hp.pos
      have h0 : aeval ζ (f + X ^ i * f.comp (X ^ (p - 1))) = 0 := by
        simp only [map_add, map_mul, map_pow, aeval_X, aeval_comp]
        rw [hi, ← hconjε, hf]
        linear_combination hεu + (aeval (ζ ^ (p - 1)) g *
          starRingEnd ℂ ((ε : Algebra.adjoin ℤ ({ζ} : Set ℂ)) : ℂ)) * hf
      have h0' : aeval ζ (f * g - 1) = 0 := by
        simp only [map_sub, map_mul, map_one]
        rw [hfg, sub_self]
      have hd1 : cyclotomic p ℤ ∣ f + X ^ i * f.comp (X ^ (p - 1)) := by
        rw [cyclotomic_eq_minpoly hζ hp.pos]
        exact minpoly.isIntegrallyClosed_dvd hint h0
      have hd2 : cyclotomic p ℤ ∣ f * g - 1 := by
        rw [cyclotomic_eq_minpoly hζ hp.pos]
        exact minpoly.isIntegrallyClosed_dvd hint h0'
      have e1 := Polynomial.eval_dvd (x := 1) hd1
      have e2 := Polynomial.eval_dvd (x := 1) hd2
      rw [eval_one_cyclotomic_prime] at e1 e2
      simp only [eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul, eval_comp,
        eval_sub, eval_one] at e1 e2
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have e3 : (p : ℤ) ∣ 2 * eval 1 f := by
        rw [two_mul]
        exact e1
      rcases hpZ.dvd_or_dvd e3 with h | h
      · have hle := Int.le_of_dvd (by norm_num) h
        have h2le := hp.two_le
        omega
      · have h3 : (p : ℤ) ∣ eval 1 f * eval 1 g - (eval 1 f * eval 1 g - 1) :=
          dvd_sub (dvd_mul_of_dvd_left h _) e2
        rw [sub_sub_cancel] at h3
        have h4 := Int.eq_one_of_dvd_one (by positivity) h3
        have h5 := hp.one_lt
        omega
