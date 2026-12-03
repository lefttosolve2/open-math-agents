import OMAStatements.S_mo_317137
import Mathlib

namespace W234

open Polynomial

noncomputable def A : ℂ[X] := X ^ 4 - C 1

lemma A_natDegree : A.natDegree = 4 := by
  unfold A; exact natDegree_X_pow_sub_C

lemma A_ne_zero : A ≠ 0 := by
  intro h; have := A_natDegree; rw [h] at this; simp at this

lemma key (c : RatFunc ℂ) (q : ℂ[X]) (hq : q ≠ 0)
    (h : c ^ 2 * algebraMap ℂ[X] (RatFunc ℂ) A = algebraMap ℂ[X] (RatFunc ℂ) q) :
    4 ≤ q.natDegree := by
  have hc : c = algebraMap ℂ[X] (RatFunc ℂ) c.num / algebraMap ℂ[X] (RatFunc ℂ) c.denom :=
    (RatFunc.num_div_denom c).symm
  have hinj := IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  have hD : algebraMap ℂ[X] (RatFunc ℂ) c.denom ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (RatFunc.denom_ne_zero c)
  have e : c.num ^ 2 * A = q * c.denom ^ 2 := by
    apply hinj
    rw [hc] at h
    simp only [map_mul, map_pow]
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hD)] at h
    exact h
  have hdvd : c.denom ^ 2 ∣ A * c.num ^ 2 := ⟨q, by rw [mul_comm, e]; ring⟩
  have hdvd2 : c.denom ^ 2 ∣ A :=
    (IsCoprime.pow (RatFunc.isCoprime_num_denom c).symm).dvd_of_dvd_mul_right hdvd
  have hsq : Squarefree A := (separable_X_pow_sub_C (1 : ℂ) (by norm_num) one_ne_zero).squarefree
  have hu : IsUnit c.denom := hsq c.denom (by simpa [sq] using hdvd2)
  have hD0 : c.denom.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  have hN : c.num ≠ 0 := by
    intro hN
    rw [hN] at e
    simp [RatFunc.denom_ne_zero c] at e
    exact hq e
  have := congrArg natDegree e
  rw [natDegree_mul (pow_ne_zero 2 hN) A_ne_zero, natDegree_mul hq (pow_ne_zero 2 (RatFunc.denom_ne_zero c)),
    natDegree_pow, natDegree_pow, hD0, A_natDegree] at this
  omega

end W234

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_317137.main) := by
  intro h
  set a : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) W234.A with ha
  have hinj := IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  have ha0 : a ≠ 0 := (map_ne_zero_iff _ hinj).mpr W234.A_ne_zero
  have hirr : Irreducible (X ^ 2 - C a) := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb; exact ha0 hb.symm
    have := W234.key b⁻¹ 1 one_ne_zero (by rw [← ha, ← hb, map_one]; field_simp)
    simp at this
  have hdeg : (2 : ℤ) ∣ a.intDegree := by
    rw [ha, RatFunc.intDegree_polynomial, W234.A_natDegree]; norm_num
  obtain ⟨f, hf1, q, hq, hfq⟩ := h 2 a two_pos ha0 hirr hdeg 1
  have := Fact.mk hirr
  let ζ : rootsOfUnity 2 (RatFunc ℂ) := ⟨-1, by rw [mem_rootsOfUnity]; simp⟩
  have hσ := hf1 ζ
  have hP : (X ^ 2 - C a).Monic := monic_X_pow_sub_C a two_ne_zero
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective f
  have hgr : AdjoinRoot.mk (X ^ 2 - C a) g = AdjoinRoot.mk (X ^ 2 - C a) (g %ₘ (X ^ 2 - C a)) := by
    conv_lhs => rw [← modByMonic_add_div g (X ^ 2 - C a)]
    simp [AdjoinRoot.mk_self]
  have hrdeg : (g %ₘ (X ^ 2 - C a)).natDegree ≤ 1 := by
    have hne : (X ^ 2 - C a) ≠ 1 := by
      intro h1; have := congrArg natDegree h1; rw [natDegree_X_pow_sub_C] at this; simp at this
    have := natDegree_modByMonic_lt g hP hne
    rw [natDegree_X_pow_sub_C] at this
    omega
  generalize g %ₘ (X ^ 2 - C a) = r at hgr hrdeg
  have hr2 : r = C (r.coeff 1) * X + C (r.coeff 0) := eq_X_add_C_of_natDegree_le_one hrdeg
  set c1 := r.coeff 1
  set c0 := r.coeff 0
  have hf : AdjoinRoot.mk (X ^ 2 - C a) g =
      algebraMap (RatFunc ℂ) _ c1 * AdjoinRoot.root _ + algebraMap (RatFunc ℂ) _ c0 := by
    rw [hgr, hr2]; simp [AdjoinRoot.algebraMap_eq]
  rw [hf] at hσ hfq
  simp only [map_add, map_mul, AlgEquiv.commutes, autAdjoinRootXPowSubC_root] at hσ
  have hζ : ((ζ : (RatFunc ℂ)ˣ) : RatFunc ℂ) = -1 := rfl
  simp only [hζ, Fin.val_one, pow_one, Algebra.smul_def] at hσ
  have h0 : algebraMap (RatFunc ℂ) (AdjoinRoot (X ^ 2 - C a)) (2 * c0) = 0 := by
    rw [map_mul, map_ofNat]
    simp only [map_neg, map_one] at hσ
    linear_combination hσ
  have hc0 : c0 = 0 := by
    have := (algebraMap (RatFunc ℂ) (AdjoinRoot (X ^ 2 - C a))).injective (h0.trans (map_zero _).symm)
    simpa using this
  rw [hc0, map_zero, add_zero, mul_pow, root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq,
    ← map_pow, ← map_mul] at hfq
  have hfq2 := (algebraMap (RatFunc ℂ) (AdjoinRoot (X ^ 2 - C a))).injective hfq
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have := W234.key c1 q hq0 hfq2
  omega
