import OMAStatements.S_mo_200814
import Mathlib

open OMA.S_mo_200814

/-!
Disproof: `K = ℚ(√2)` (here `AdjoinRoot (X ^ 2 - 2)` over `ℚ`) is a totally real number field,
and no primitive element of it works. A primitive element has minimal polynomial
`X ^ 2 + p X + q` with `p ^ 2 - 4 q = 2 b ^ 2`, `b ≠ 0`. If an antiderivative `F` split as
`(1/3)(X - x)(X - y)(X - z)`, then with `u = x - y`, `v = y - z` one gets
`(2u)^2 + (2u)(2v) + (2v)^2 = 2 (3b)^2`, and `X^2 + XY + Y^2 = 2 Z^2` has no rational solution
with `Z ≠ 0` (infinite descent at the prime 2).
-/

open Polynomial

namespace OMA.P_mo_200814

noncomputable abbrev P : ℚ[X] := X ^ 2 - C 2

lemma P_monic : P.Monic := monic_X_pow_sub_C _ (by norm_num)

lemma P_natDegree : P.natDegree = 2 := natDegree_X_pow_sub_C

lemma P_degree : P.degree = 2 := by
  rw [degree_eq_natDegree P_monic.ne_zero, P_natDegree]; rfl

lemma not_sq_two (b : ℚ) : b ^ 2 ≠ 2 := by
  intro h
  apply irrational_sqrt_two
  refine ⟨|b|, ?_⟩
  have h' : ((b : ℝ)) ^ 2 = 2 := by exact_mod_cast h
  rw [← h', Real.sqrt_sq_eq_abs]; push_cast; rfl

lemma P_irred : Irreducible P := X_pow_sub_C_irreducible_of_prime Nat.prime_two not_sq_two

instance : Fact (Irreducible P) := ⟨P_irred⟩

abbrev K := AdjoinRoot P

instance : FiniteDimensional ℚ K := P_monic.finite_adjoinRoot

instance : NumberField K := ⟨⟩

lemma root_sq : (AdjoinRoot.root P) ^ 2 = 2 := by
  have h := AdjoinRoot.eval₂_root P
  simp only [P, eval₂_sub, eval₂_X_pow, eval₂_ofNat, map_ofNat] at h
  exact sub_eq_zero.mp h

lemma sq_two_real (z : ℂ) (hz : z ^ 2 = 2) : (starRingEnd ℂ) z = z := by
  rw [Complex.conj_eq_iff_im]
  have h1 := congrArg Complex.re hz
  have h2 := congrArg Complex.im hz
  rw [pow_two, Complex.mul_re] at h1
  rw [pow_two, Complex.mul_im] at h2
  simp only [Complex.re_ofNat, Complex.im_ofNat] at h1 h2
  have h3 : z.re * z.im = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · rw [h4] at h1; nlinarith
  · exact h4

instance : NumberField.IsTotallyReal K where
  isReal w := by
    rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
    apply AdjoinRoot.ringHom_ext
    · exact Subsingleton.elim _ _
    · simp only [NumberField.ComplexEmbedding.conjugate_coe_eq]
      apply sq_two_real
      rw [← map_pow, root_sq, map_ofNat]

lemma lin_indep (x y : ℚ) (h : AdjoinRoot.of P x + AdjoinRoot.of P y * AdjoinRoot.root P = 0) :
    x = 0 ∧ y = 0 := by
  have hm : AdjoinRoot.mk P (C x + C y * X) = 0 := by
    simpa [AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h
  rw [AdjoinRoot.mk_eq_zero] at hm
  have h0 : C x + C y * X = 0 := by
    by_contra hne
    have h1 := degree_le_of_dvd hm hne
    have h2 : (C x + C y * X).degree ≤ 1 := by compute_degree
    rw [P_degree] at h1
    have := h1.trans h2
    exact absurd this (by decide)
  have e0 := congrArg (fun g => coeff g 0) h0
  have e1 := congrArg (fun g => coeff g 1) h0
  simp at e0 e1
  exact ⟨e0, e1⟩

lemma coords (β : K) : ∃ a b : ℚ, β = AdjoinRoot.of P a + AdjoinRoot.of P b * AdjoinRoot.root P := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective β
  have hl := AdjoinRoot.mk_leftInverse P_monic (AdjoinRoot.mk P g)
  rw [AdjoinRoot.modByMonicHom_mk] at hl
  have hd : (g %ₘ P).degree ≤ 1 := by
    have := degree_modByMonic_lt g P_monic
    rw [P_degree] at this
    exact Order.le_of_lt_succ this
  rw [eq_X_add_C_of_degree_le_one hd] at hl
  refine ⟨(g %ₘ P).coeff 0, (g %ₘ P).coeff 1, ?_⟩
  rw [← hl]
  simp [AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  ring


lemma zmod_key : ∀ a b : ZMod 2, a ^ 2 + a * b + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide

lemma zmod_key2 : ∀ a : ZMod 2, a ^ 2 = 0 → a = 0 := by decide

lemma descent_nat (n : ℕ) : ∀ U V W : ℤ, W.natAbs = n → U ^ 2 + U * V + V ^ 2 = 2 * W ^ 2 → W = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U V W hn h
  by_contra hW
  have h2 := congrArg (Int.cast : ℤ → ZMod 2) h
  push_cast at h2
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul] at h2
  obtain ⟨hU, hV⟩ := zmod_key _ _ h2
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hU hV
  obtain ⟨U', rfl⟩ := hU
  obtain ⟨V', rfl⟩ := hV
  have h3 : W ^ 2 = 2 * (U' ^ 2 + U' * V' + V' ^ 2) := by
    have := h; ring_nf at this ⊢; linarith
  have h4 := congrArg (Int.cast : ℤ → ZMod 2) h3
  push_cast at h4
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul] at h4
  have hW2 := zmod_key2 _ h4
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hW2
  obtain ⟨W', rfl⟩ := hW2
  have h5 : U' ^ 2 + U' * V' + V' ^ 2 = 2 * W' ^ 2 := by
    have := h3; ring_nf at this ⊢; linarith
  have hW' : W' ≠ 0 := by rintro rfl; simp at hW
  have hlt : W'.natAbs < n := by
    rw [← hn, Int.natAbs_mul]
    have := Int.natAbs_pos.mpr hW'
    simp
    omega
  exact hW' (ih _ hlt U' V' W' rfl h5)

lemma rat_descent (u v w : ℚ) (h : u ^ 2 + u * v + v ^ 2 = 2 * w ^ 2) : w = 0 := by
  have hu : (u.num : ℚ) = u * u.den := (Rat.mul_den_eq_num u).symm
  have hv : (v.num : ℚ) = v * v.den := (Rat.mul_den_eq_num v).symm
  have hw : (w.num : ℚ) = w * w.den := (Rat.mul_den_eq_num w).symm
  have key : (u.num * (v.den : ℤ) * (w.den : ℤ)) ^ 2
      + (u.num * (v.den : ℤ) * (w.den : ℤ)) * (v.num * (u.den : ℤ) * (w.den : ℤ))
      + (v.num * (u.den : ℤ) * (w.den : ℤ)) ^ 2 = 2 * (w.num * (u.den : ℤ) * (v.den : ℤ)) ^ 2 := by
    have : ((u.num * (v.den : ℤ) * (w.den : ℤ) : ℤ) : ℚ) ^ 2
      + ((u.num * (v.den : ℤ) * (w.den : ℤ) : ℤ) : ℚ) * ((v.num * (u.den : ℤ) * (w.den : ℤ) : ℤ) : ℚ)
      + ((v.num * (u.den : ℤ) * (w.den : ℤ) : ℤ) : ℚ) ^ 2
        = 2 * ((w.num * (u.den : ℤ) * (v.den : ℤ) : ℤ) : ℚ) ^ 2 := by
      push_cast
      rw [hu, hv, hw]
      linear_combination ((u.den : ℚ) * v.den * w.den) ^ 2 * h
    exact_mod_cast this
  have h0 := descent_nat _ _ _ _ rfl key
  simp [Rat.den_ne_zero] at h0
  exact h0

lemma antideriv (p q b : ℚ) (hb : b ≠ 0) (hd : p ^ 2 - 4 * q = 2 * b ^ 2) (F : ℚ[X])
    (hF : derivative F = X ^ 2 + C p * X + C q) : ¬ F.Splits := by
  intro hs
  have hc : ∀ n : ℕ, F.coeff (n + 1) = (X ^ 2 + C p * X + C q : ℚ[X]).coeff n / (n + 1) := by
    intro n
    rw [← hF, coeff_derivative]
    field_simp
  have hF' : F = C (1 / 3) * X ^ 3 + C (p / 2) * X ^ 2 + C q * X + C (F.coeff 0) := by
    ext n
    rcases n with _ | n
    · simp
    rw [hc]
    rcases n with _ | _ | _ | n
    · simp [coeff_X, coeff_C, coeff_X_pow]
    · simp [coeff_X, coeff_C, coeff_X_pow]
      norm_num
    · simp [coeff_X, coeff_C, coeff_X_pow]
      norm_num
    · simp [coeff_X, coeff_C, coeff_X_pow]
  have hdeg : F.natDegree = 3 := by
    rw [hF']; compute_degree!
  have hcard := splits_iff_card_roots.mp hs
  rw [hdeg] at hcard
  obtain ⟨x, y, z, hxyz⟩ := Multiset.card_eq_three.mp hcard
  have hprod := hs.eq_prod_roots
  rw [hxyz] at hprod
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton,
    Multiset.prod_singleton] at hprod
  have hlc : F.leadingCoeff = 1 / 3 := by
    rw [leadingCoeff, hdeg, hc]
    simp [coeff_X, coeff_C, coeff_X_pow]
    norm_num
  rw [hlc] at hprod
  have E : C (1 / 3) * X ^ 3 + C (p / 2) * X ^ 2 + C q * X + C (F.coeff 0)
      = C (1 / 3) * (X ^ 3 - C (x + y + z) * X ^ 2 + C (x * y + x * z + y * z) * X
        - C (x * y * z)) := by
    rw [← hF', hprod]
    simp only [map_add, map_mul]
    ring
  have e2 := congrArg (fun g => coeff g 2) E
  have e1 := congrArg (fun g => coeff g 1) E
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X,
    coeff_C_mul_X_pow, coeff_C_mul_X] at e2 e1
  norm_num at e2 e1
  have := rat_descent (2 * (x - y)) (2 * (y - z)) (3 * b) (by
    linear_combination (12 * (x + y + z) - 18 * p) * e2 + 36 * e1 + 9 * hd)
  exact hb (by linarith)


lemma hmap (r : ℚ) : algebraMap ℚ K r = AdjoinRoot.of P r :=
  RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ K) (AdjoinRoot.of P)) r

lemma key (α : K) (hα : IntermediateField.adjoin ℚ {α} = ⊤) :
    ∃ p q b : ℚ, b ≠ 0 ∧ minpoly ℚ α = X ^ 2 + C p * X + C q ∧ p ^ 2 - 4 * q = 2 * b ^ 2 := by
  have hfin : Module.finrank ℚ K = 2 := by
    rw [(AdjoinRoot.powerBasis P_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim, P_natDegree]
  have hint : IsIntegral ℚ α := .of_finite ℚ α
  have hdeg : (minpoly ℚ α).natDegree = 2 := by
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top', hfin]
  have hmon : (minpoly ℚ α).Monic := minpoly.monic hint
  have hf : minpoly ℚ α = X ^ 2 + C ((minpoly ℚ α).coeff 1) * X + C ((minpoly ℚ α).coeff 0) := by
    ext n
    rcases n with _ | _ | _ | n
    · simp
    · simp [coeff_X]
    · simp [coeff_X]
      have := hmon.coeff_natDegree
      rw [hdeg] at this
      exact this
    · simp [coeff_X, coeff_C, coeff_X_pow]
      apply coeff_eq_zero_of_natDegree_lt
      omega
  set p := (minpoly ℚ α).coeff 1
  set q := (minpoly ℚ α).coeff 0
  have ha : α ^ 2 + algebraMap ℚ K p * α + algebraMap ℚ K q = 0 := by
    have := minpoly.aeval ℚ α
    rw [hf] at this
    simpa using this
  obtain ⟨a, b, hab⟩ := coords (2 * α + algebraMap ℚ K p)
  have hsq : (2 * α + algebraMap ℚ K p) ^ 2 = algebraMap ℚ K (p ^ 2 - 4 * q) := by
    rw [map_sub, map_pow, map_mul, map_ofNat]
    linear_combination 4 * ha
  rw [hab] at hsq
  have hlin : AdjoinRoot.of P (a ^ 2 + 2 * b ^ 2 - (p ^ 2 - 4 * q))
      + AdjoinRoot.of P (2 * a * b) * AdjoinRoot.root P = 0 := by
    have hr := root_sq
    rw [hmap] at hsq
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hsq ⊢
    linear_combination hsq - (AdjoinRoot.of P b) ^ 2 * hr
  obtain ⟨h1, h2⟩ := lin_indep _ _ hlin
  have hb : b ≠ 0 := by
    rintro rfl
    have hα' : α = algebraMap ℚ K ((a - p) / 2) := by
      rw [hmap] at hab ⊢
      simp only [map_zero, zero_mul, add_zero] at hab
      rw [map_div₀, map_sub, map_ofNat]
      linear_combination hab / 2
    rw [hα', minpoly.eq_X_sub_C] at hdeg
    simp at hdeg
  have ha0 : a = 0 := by
    have : a * b = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hb
  refine ⟨p, q, b, hb, hf, ?_⟩
  rw [ha0] at h1
  linarith

end OMA.P_mo_200814

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200814.main) := by
  intro h
  obtain ⟨α, hα, F, hF, hs⟩ := h OMA.P_mo_200814.K
  obtain ⟨p, q, b, hb, hf, hd⟩ := OMA.P_mo_200814.key α hα
  exact OMA.P_mo_200814.antideriv p q b hb hd F (hF.trans hf) hs
