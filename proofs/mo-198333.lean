import OMAStatements.S_mo_198333
import Mathlib

noncomputable section
namespace W165

open MvPolynomial

abbrev P2 := MvPolynomial (Fin 2) ℂ

def ww : Fin 2 → ℕ := ![2, 3]

def ff : Fin 2 → P2 := ![X 0 * X 1, X 0 ^ 3 + X 1 ^ 2]

lemma wt (m : Fin 2 →₀ ℕ) : Finsupp.weight ww m = 2 * m 0 + 3 * m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, ww, mul_comm]

lemma fin2_ext {m n : Fin 2 →₀ ℕ} (h0 : m 0 = n 0) (h1 : m 1 = n 1) : m = n := by
  ext i; fin_cases i <;> simp [h0, h1]

lemma sub_mem_X (i : Fin 2) (v : Fin 2 → P2) (hv : ∀ j, j ≠ i → v j = X j) (hvi : v i = 0)
    (p : P2) : p - aeval v p ∈ Ideal.span {(X i : P2)} := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add]
    convert add_mem hp hq using 1; ring
  | mul_X p j hp =>
    rw [map_mul, aeval_X]
    have e : p * X j - aeval v p * v j = (p - aeval v p) * X j + aeval v p * (X j - v j) := by
      ring
    rw [e]
    refine add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    by_cases h : j = i
    · subst h; rw [hvi, sub_zero]; exact Ideal.subset_span rfl
    · rw [hv j h, sub_self]; exact zero_mem _

def v0 : Fin 2 → P2 := ![0, X 1]
def v1 : Fin 2 → P2 := ![X 0, 0]

lemma dvd0 (p : P2) (h : aeval v0 p = 0) : X 0 ∣ p := by
  have := sub_mem_X 0 v0 (by intro j hj; fin_cases j <;> simp_all [v0]) (by simp [v0]) p
  rw [h, sub_zero] at this
  exact Ideal.mem_span_singleton.mp this

lemma dvd1 (p : P2) (h : aeval v1 p = 0) : X 1 ∣ p := by
  have := sub_mem_X 1 v1 (by intro j hj; fin_cases j <;> simp_all [v1]) (by simp [v1]) p
  rw [h, sub_zero] at this
  exact Ideal.mem_span_singleton.mp this

lemma dvd01 (p : P2) (h0 : aeval v0 p = 0) (h1 : aeval v1 p = 0) : X 0 * X 1 ∣ p := by
  obtain ⟨q, rfl⟩ := dvd1 p h1
  have : aeval v0 q = 0 := by
    rw [map_mul] at h0
    have hx : aeval v0 (X 1 : P2) = X 1 := by simp [v0]
    rw [hx] at h0
    exact (mul_eq_zero.mp h0).resolve_left (X_ne_zero _)
  obtain ⟨r, rfl⟩ := dvd0 q this
  exact ⟨r, by ring⟩


lemma I_le_ev (I : Ideal P2) (hI : I = Ideal.span (Set.range ff)) {A : Type} [CommRing A]
    [Algebra ℂ A] (v : Fin 2 → A) (h0 : v 0 * v 1 = 0) (h1 : v 0 ^ 3 + v 1 ^ 2 = 0) :
    ∀ a ∈ I, aeval v a = 0 := by
  intro a ha
  rw [hI] at ha
  have : Ideal.span (Set.range ff) ≤ RingHom.ker (aeval v : P2 →ₐ[ℂ] A).toRingHom := by
    rw [Ideal.span_le, Set.range_subset_iff]
    intro i; fin_cases i <;> simp [ff, h0, h1]
  exact this ha

lemma one_not_mem : (1 : P2) ∉ Ideal.span (Set.range ff) := by
  intro h
  have := I_le_ev _ rfl (fun _ => (0 : ℂ)) (by simp) (by simp) 1 h
  simp at this

lemma reg : RingTheory.Sequence.IsRegular P2 (List.ofFn ff) := by
  have hl : List.ofFn ff = [X 0 * X 1, X 0 ^ 3 + X 1 ^ 2] := by simp [ff]
  rw [hl, RingTheory.Sequence.isRegular_iff]
  refine ⟨?_, ?_⟩
  · rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨?_, ?_⟩
    · intro a b hab
      exact mul_left_cancel₀ (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) hab
    · intro a b hab
      induction a using Submodule.Quotient.induction_on with | _ a => ?_
      induction b using Submodule.Quotient.induction_on with | _ b => ?_
      simp only [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hab ⊢
      rw [Submodule.mem_smul_pointwise_iff_exists] at hab ⊢
      obtain ⟨c, -, hc⟩ := hab
      have hd : X 0 * X 1 ∣ (X 0 ^ 3 + X 1 ^ 2) * (a - b) := ⟨c, by rw [mul_sub]; exact hc.symm⟩
      have e0 : aeval v0 ((X 0 ^ 3 + X 1 ^ 2) * (a - b)) = 0 := by
        obtain ⟨t, ht⟩ := hd; rw [ht]; simp [v0]
      have e1 : aeval v1 ((X 0 ^ 3 + X 1 ^ 2) * (a - b)) = 0 := by
        obtain ⟨t, ht⟩ := hd; rw [ht]; simp [v1]
      have f0 : aeval v0 (a - b) = 0 := by
        rw [map_mul] at e0
        have : aeval v0 (X 0 ^ 3 + X 1 ^ 2 : P2) ≠ 0 := by simp [v0, X_ne_zero]
        exact (mul_eq_zero.mp e0).resolve_left this
      have f1 : aeval v1 (a - b) = 0 := by
        rw [map_mul] at e1
        have : aeval v1 (X 0 ^ 3 + X 1 ^ 2 : P2) ≠ 0 := by simp [v1, X_ne_zero]
        exact (mul_eq_zero.mp e1).resolve_left this
      obtain ⟨t, ht⟩ := dvd01 _ f0 f1
      exact ⟨t, trivial, by rw [ht]; rfl⟩
  · intro h
    apply one_not_mem
    have h1 : (1 : P2) ∈ (⊤ : Submodule P2 P2) := trivial
    rw [h, Ideal.ofList, smul_eq_mul, Ideal.mul_top] at h1
    have hs : {r | r ∈ [X 0 * X 1, X 0 ^ 3 + X 1 ^ 2]} = Set.range ff := by
      ext x; simp only [Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_range, Fin.exists_fin_two, ff, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> rintro (h | h) <;> simp [h]
    rwa [hs] at h1

lemma xpow4 : (X 0 ^ 4 : P2) ∈ Ideal.span (Set.range ff) := by
  have e : (X 0 ^ 4 : P2) = X 0 * ff 1 - X 1 * ff 0 := by simp [ff]; ring
  rw [e]
  exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))

lemma ypow3 : (X 1 ^ 3 : P2) ∈ Ideal.span (Set.range ff) := by
  have e : (X 1 ^ 3 : P2) = X 1 * ff 1 - X 0 ^ 2 * ff 0 := by simp [ff]; ring
  rw [e]
  exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))

lemma artin : IsArtinianRing (P2 ⧸ Ideal.span (Set.range ff)) := by
  set I := Ideal.span (Set.range ff)
  have hadj : Algebra.adjoin ℂ ((Ideal.Quotient.mkₐ ℂ I) '' Set.range X) = ⊤ := by
    rw [Algebra.adjoin_image, adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective ℂ I
  have hfin : Module.Finite ℂ (P2 ⧸ I) := by
    refine ⟨?_⟩
    rw [← Algebra.top_toSubmodule, ← hadj]
    refine fg_adjoin_of_finite ((Set.finite_range _).image _) ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · refine ⟨Polynomial.X ^ 4, Polynomial.monic_X_pow 4, ?_⟩
      simp only [Polynomial.eval₂_X_pow]
      rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact xpow4
    · refine ⟨Polynomial.X ^ 3, Polynomial.monic_X_pow 3, ?_⟩
      simp only [Polynomial.eval₂_X_pow]
      rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact ypow3
  exact IsArtinianRing.of_finite ℂ _


lemma wtX0 (d : Fin 2 →₀ ℕ) (h : Finsupp.weight ww d = 2) : d = Finsupp.single 0 1 := by
  rw [wt] at h; apply fin2_ext <;> simp <;> omega

lemma wtX1 (d : Fin 2 →₀ ℕ) (h : Finsupp.weight ww d = 3) : d = Finsupp.single 1 1 := by
  rw [wt] at h; apply fin2_ext <;> simp <;> omega

lemma wt0 (d : Fin 2 →₀ ℕ) (h : Finsupp.weight ww d = 0) : d = 0 := by
  rw [wt] at h; apply fin2_ext <;> simp <;> omega

def MM : Ideal P2 :=
  Ideal.span ((fun s => monomial s (1 : ℂ)) '' {Finsupp.single 0 2, Finsupp.single 1 2})

lemma xy_not_mem : (X 0 * X 1 : P2) ∉ MM := by
  intro h
  rw [MM, mem_ideal_span_monomial_image] at h
  have e : (X 0 * X 1 : P2) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [X, monomial_mul]
  rw [e] at h
  obtain ⟨s, hs, hle⟩ := h _ (by rw [support_monomial, if_neg one_ne_zero]; exact Finset.mem_singleton_self _)
  rcases hs with rfl | rfl
  · have := (Finsupp.single_le_iff).mp hle; simp at this
  · have := (Finsupp.single_le_iff).mp hle; simp at this

lemma mem_MM (g : P2) (d k : ℕ) (j : Fin 2) (hd : IsWeightedHomogeneous ww g d)
    (hd' : d = k * ww j) (hk : 2 ≤ k) : g ∈ MM := by
  rw [MM, mem_ideal_span_monomial_image]
  intro m hm
  have hw := hd (mem_support_iff.mp hm)
  rw [wt] at hw
  by_cases h0 : 2 ≤ m 0
  · exact ⟨Finsupp.single 0 2, by simp, Finsupp.single_le_iff.mpr h0⟩
  by_cases h1 : 2 ≤ m 1
  · exact ⟨Finsupp.single 1 2, by simp, Finsupp.single_le_iff.mpr h1⟩
  exfalso
  fin_cases j <;> simp [ww] at hd' <;> omega

def chi0 : (P2 ⧸ Ideal.span (Set.range ff)) →ₐ[ℂ] DualNumber ℂ :=
  Ideal.Quotient.liftₐ _ (aeval ![DualNumber.eps, 0])
    (I_le_ev _ rfl _ (by simp) (by simp [pow_succ, DualNumber.eps_mul_eps]))

def chi1 : (P2 ⧸ Ideal.span (Set.range ff)) →ₐ[ℂ] DualNumber ℂ :=
  Ideal.Quotient.liftₐ _ (aeval ![0, DualNumber.eps])
    (I_le_ev _ rfl _ (by simp) (by simp [DualNumber.eps_pow_two]))

lemma chi0_mk (p : P2) : chi0 (Ideal.Quotient.mk _ p) = aeval ![DualNumber.eps, 0] p := rfl
lemma chi1_mk (p : P2) : chi1 (Ideal.Quotient.mk _ p) = aeval ![0, DualNumber.eps] p := rfl

theorem sol : type_of% @OMA.S_mo_198333.main := by
  intro H
  have hhom : ∀ i, ∃ d, IsWeightedHomogeneous ww (ff i) d := by
    intro i; fin_cases i
    · exact ⟨_, (isWeightedHomogeneous_X ℂ ww 0).mul (isWeightedHomogeneous_X ℂ ww 1)⟩
    · refine ⟨6, ?_⟩
      have a := (isWeightedHomogeneous_X ℂ ww 0).pow 3
      have b := (isWeightedHomogeneous_X ℂ ww 1).pow 2
      simp only [ww, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at a b
      exact a.add b
  obtain ⟨φ, g, hsurj, hX, hker, hg⟩ :=
    H 2 ww ff (by intro j; fin_cases j <;> simp [ww]) hhom reg artin
  obtain ⟨p0, hp0, e0⟩ := hX 0
  obtain ⟨p1, hp1, e1⟩ := hX 1
  have q0 := hp0.eq_monomial_of_unique_weight (fun d hd => wtX0 d (by simpa [ww] using hd))
  have q1 := hp1.eq_monomial_of_unique_weight (fun d hd => wtX1 d (by simpa [ww] using hd))
  set c0 := coeff (Finsupp.single 0 1) p0
  set c1 := coeff (Finsupp.single 1 1) p1
  have memker : ∀ x, x ∈ RingHom.ker φ.toRingHom ↔ φ x = 0 := fun x => RingHom.mem_ker
  have gker : ∀ i, φ (g i) = 0 := by
    intro i; rw [← memker, hker]; exact Ideal.subset_span ⟨i, rfl⟩
  have not1 : φ 1 ≠ 0 := by
    rw [map_one]; intro h
    rw [← map_one (Ideal.Quotient.mk (Ideal.span (Set.range ff))),
      Ideal.Quotient.eq_zero_iff_mem] at h
    exact one_not_mem h
  have notX0 : φ (X 0) ≠ 0 := by
    intro h
    have hc : chi0.comp φ = (Algebra.ofId ℂ (DualNumber ℂ)).comp (aeval (fun _ => (0 : ℂ))) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp [h]
      · simp [e1, chi1_mk, chi0_mk, q1, aeval_monomial]
    obtain ⟨P, hP⟩ := hsurj (Ideal.Quotient.mk _ (X 0))
    have := congrArg (fun t => TrivSqZeroExt.snd (chi0 t)) hP
    have h2 := congrArg (fun F => TrivSqZeroExt.snd (F P)) hc
    simp only [AlgHom.comp_apply] at h2
    rw [h2, chi0_mk] at this
    simp at this
    rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl] at this
    exact zero_ne_one this
  have notX1 : φ (X 1) ≠ 0 := by
    intro h
    have hc : chi1.comp φ = (Algebra.ofId ℂ (DualNumber ℂ)).comp (aeval (fun _ => (0 : ℂ))) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp [e0, chi1_mk, chi0_mk, q0, aeval_monomial]
      · simp [h]
    obtain ⟨P, hP⟩ := hsurj (Ideal.Quotient.mk _ (X 1))
    have := congrArg (fun t => TrivSqZeroExt.snd (chi1 t)) hP
    have h2 := congrArg (fun F => TrivSqZeroExt.snd (F P)) hc
    simp only [AlgHom.comp_apply] at h2
    rw [h2, chi1_mk] at this
    simp at this
    rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl] at this
    exact zero_ne_one this
  have gM : ∀ i, g i ∈ MM := by
    intro i
    obtain ⟨⟨d, hd⟩, j, k, r, hgi, hr⟩ := hg i
    have hc : coeff (Finsupp.single j k) (g i) = 1 := by
      rw [hgi, coeff_add, coeff_X_pow]
      have : coeff (Finsupp.single j k) r = 0 := by
        by_contra hne
        have := hr _ (mem_support_iff.mpr hne)
        simp at this
      simp [this]
    have hdw : Finsupp.weight ww (Finsupp.single j k) = d := hd (by rw [hc]; exact one_ne_zero)
    have hdk : d = k * ww j := by
      rw [← hdw, wt]; fin_cases j <;> simp [ww] <;> ring
    rcases Nat.lt_or_ge k 2 with hk | hk
    · exfalso
      interval_cases k
      · have hd0 : d = 0 := by simpa using hdk
        subst hd0
        have := hd.eq_monomial_of_unique_weight (fun d' hd' => wt0 d' hd')
        simp only [Finsupp.single_zero] at hc
        rw [hc] at this
        apply not1; rw [← gker i, this]; simp
      · fin_cases j
        · have hd2 : d = 2 := by simpa [ww] using hdk
          subst hd2
          have := hd.eq_monomial_of_unique_weight (fun d' hd' => wtX0 d' hd')
          have hc' : coeff (Finsupp.single 0 1) (g i) = 1 := hc
          rw [hc'] at this
          apply notX0; rw [← gker i, this]; rfl
        · have hd3 : d = 3 := by simpa [ww] using hdk
          subst hd3
          have := hd.eq_monomial_of_unique_weight (fun d' hd' => wtX1 d' hd')
          have hc' : coeff (Finsupp.single 1 1) (g i) = 1 := hc
          rw [hc'] at this
          apply notX1; rw [← gker i, this]; rfl
    · exact mem_MM _ d k j hd hdk hk
  have xyker : φ (X 0 * X 1) = 0 := by
    rw [map_mul, e0, e1, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, q0, q1]
    have : (monomial (Finsupp.single 0 1) c0 * monomial (Finsupp.single 1 1) c1 : P2)
        = C (c0 * c1) * ff 0 := by
      simp [ff, X, monomial_mul]
      rw [← map_mul, C_mul_monomial, mul_one]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
  apply xy_not_mem
  have hle : RingHom.ker φ.toRingHom ≤ MM := by
    rw [hker, Ideal.span_le, Set.range_subset_iff]; exact gM
  exact hle ((memker _).mpr xyker)

end W165

theorem OMA.solution : type_of% @OMA.S_mo_198333.main := W165.sol
