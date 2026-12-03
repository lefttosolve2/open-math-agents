import OMAStatements.S_mo_491022
import Mathlib

namespace OMA.MO491022

open Cardinal

abbrev K := AlgebraicClosure ℚ_[2]

lemma card_F : #ℚ_[2] = 𝔠 := by
  apply le_antisymm
  · have h1 : #ℚ_[2] ≤ #(CauSeq ℚ (padicNorm 2)) :=
      Cardinal.mk_le_of_surjective (f := CauSeq.Completion.mk) Quotient.mk_surjective
    have h2 : #(CauSeq ℚ (padicNorm 2)) ≤ #(ℕ → ℚ) := Cardinal.mk_subtype_le _
    have h3 : #(ℕ → ℚ) = 𝔠 := by
      rw [← Cardinal.power_def]
      simp
    exact h1.trans (h2.trans h3.le)
  · exact continuum_le_cardinal_of_nontriviallyNormedField ℚ_[2]

lemma card_K : #K = 𝔠 := by
  apply le_antisymm
  · have := Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[2] K
    rw [card_F, max_eq_left Cardinal.aleph0_le_continuum] at this
    exact this
  · rw [← card_F]
    exact Cardinal.mk_le_of_injective (algebraMap ℚ_[2] K).injective

lemma exists_hom : Nonempty (ℝ →+* K) := by
  have h1 : Nonempty (ℂ ≃ K) := Cardinal.eq.mp (by rw [card_K, Cardinal.mk_complex])
  have h2 : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero h2 h1
  exact ⟨e.toRingHom.comp Complex.ofRealHom⟩


open Polynomial

section val

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
  (hint : ∀ z : ℤ_[2], v (algebraMap ℤ_[2] K z) ≤ 1) (h2 : v 2 < 1)

include hint in
lemma L0 (x : K) : ∃ n : ℕ, v (2 ^ n * x) ≤ 1 := by
  have halg : IsAlgebraic ℤ_[2] x :=
    (IsFractionRing.isAlgebraic_iff ℤ_[2] ℚ_[2] K).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨y, hy0, hyint⟩ := halg.exists_integral_multiple
  let φ : ℤ_[2] →+* v.integer := (algebraMap ℤ_[2] K).codRestrict v.integer (fun z => hint z)
  have h1 : IsIntegral v.integer (y • x) := by
    have := IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext z; rfl) hyint
    simpa using this
  have h2' : v (y • x) ≤ 1 := (Valuation.integer.integers v).mem_of_integral h1
  refine ⟨y.valuation, ?_⟩
  have hspec := PadicInt.unitCoeff_spec hy0
  set u := PadicInt.unitCoeff hy0 with hu_def
  have hu : v (algebraMap ℤ_[2] K ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2])) ≤ 1 := hint _
  have e1 : algebraMap ℤ_[2] K y = algebraMap ℤ_[2] K (u : ℤ_[2]) * 2 ^ y.valuation := by
    conv_lhs => rw [hspec]
    rw [map_mul, map_pow, map_natCast]
    norm_num
  have e2 : algebraMap ℤ_[2] K ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * algebraMap ℤ_[2] K (u : ℤ_[2]) = 1 := by
    rw [← map_mul]; simp
  have e : (2:K) ^ y.valuation * x =
      algebraMap ℤ_[2] K ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * (y • x) := by
    rw [Algebra.smul_def, e1]
    calc (2:K) ^ y.valuation * x = 1 * ((2:K) ^ y.valuation * x) := by ring
      _ = _ := by rw [← e2]; ring
  rw [e, map_mul]
  exact mul_le_one' hu h2'

include hint in
lemma Lnorm (c : ℚ_[2]) (N : ℕ) (hc : ‖c‖ ≤ (2:ℝ) ^ (-(N:ℤ))) :
    v (algebraMap ℚ_[2] K c) ≤ v 2 ^ N := by
  have hz : ‖c / 2 ^ N‖ ≤ 1 := by
    have h1 : ‖(2:ℚ_[2]) ^ N‖ = (2:ℝ) ^ (-(N:ℤ)) := by
      have := Padic.norm_p_pow (p := 2) N
      simpa using this
    rw [norm_div, h1]
    exact div_le_one_of_le₀ hc (by positivity)
  set z : ℤ_[2] := ⟨c / 2 ^ N, hz⟩ with hzdef
  have e : algebraMap ℚ_[2] K c = 2 ^ N * algebraMap ℤ_[2] K z := by
    rw [IsScalarTower.algebraMap_apply ℤ_[2] ℚ_[2] K]
    have : (algebraMap ℤ_[2] ℚ_[2]) z = c / 2 ^ N := rfl
    rw [this, map_div₀, map_pow, map_ofNat]
    field_simp
  rw [e, map_mul, map_pow]
  exact mul_le_of_le_one_right' (hint _)

include hint h2 in
lemma L1 (x : K) (hx : v x ≤ 1) : ∃ β : K, IsAlgebraic ℚ β ∧ v (x - β) ≤ v 2 := by
  set f := minpoly ℚ_[2] x with hf
  have hfm : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  set d := f.natDegree with hd
  have hεpos : (0:ℝ) < (2:ℝ) ^ (-((d + 1 : ℕ) : ℤ)) := by positivity
  choose r hr using fun i : ℕ => Padic.rat_dense 2 (f.coeff i) hεpos
  set s : ℚ[X] := ∑ i ∈ Finset.range d, C (r i) * X ^ i with hs
  have hdeg : s.degree < d := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr (fun i hi => ?_)
    exact (Polynomial.degree_C_mul_X_pow_le i (r i)).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  set g : ℚ[X] := X ^ d + s with hg
  have hgm : g.Monic := monic_X_pow_add hdeg
  have hgd : g.natDegree = d := by
    rw [hg, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  -- values at x
  have hfx : aeval x f = 0 := minpoly.aeval _ _
  have hfx' : x ^ d + ∑ i ∈ Finset.range d, algebraMap ℚ_[2] K (f.coeff i) * x ^ i = 0 := by
    rw [← hfx]
    conv_rhs => rw [hfm.as_sum]
    simp [map_sum]
    rfl
  have hgx : aeval x g = x ^ d + ∑ i ∈ Finset.range d, algebraMap ℚ K (r i) * x ^ i := by
    simp [hg, hs, map_sum]
  have hdiff : aeval x g = ∑ i ∈ Finset.range d,
      algebraMap ℚ_[2] K ((r i : ℚ_[2]) - f.coeff i) * x ^ i := by
    have e : ∀ i, algebraMap ℚ_[2] K ((r i : ℚ_[2]) - f.coeff i) * x ^ i =
        algebraMap ℚ K (r i) * x ^ i - algebraMap ℚ_[2] K (f.coeff i) * x ^ i := by
      intro i
      rw [map_sub, sub_mul, map_ratCast]
      simp
    simp only [e, Finset.sum_sub_distrib]
    rw [hgx]
    linear_combination hfx'
  have hsmall : v (aeval x g) ≤ v 2 ^ (d + 1) := by
    rw [hdiff]
    refine Valuation.map_sum_le v (fun i _ => ?_)
    rw [map_mul, map_pow]
    have h1 : v (algebraMap ℚ_[2] K ((r i : ℚ_[2]) - f.coeff i)) ≤ v 2 ^ (d + 1) := by
      refine Lnorm v hint _ (d + 1) ?_
      rw [← norm_neg, neg_sub]
      exact (hr i).le
    calc v (algebraMap ℚ_[2] K ((r i : ℚ_[2]) - f.coeff i)) * v x ^ i
        ≤ v 2 ^ (d + 1) * 1 := mul_le_mul' h1 (pow_le_one₀ zero_le hx)
      _ = v 2 ^ (d + 1) := mul_one _
  -- roots
  have hsplit : (g.map (algebraMap ℚ K)).Splits := IsAlgClosed.splits _
  have hprod := hsplit.aeval_eq_prod_aroots_of_monic hgm x
  by_contra hcon
  push Not at hcon
  have hall : ∀ γ ∈ ((g.aroots K).map (fun β => v (x - β))), v 2 ≤ γ := by
    intro γ hγ
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hγ
    have hβalg : IsAlgebraic ℚ β := ⟨g, hgm.ne_zero, (mem_aroots.mp hβ).2⟩
    exact (hcon β hβalg).le
  have h3 := Multiset.pow_card_le_prod hall
  rw [Multiset.card_map] at h3
  have hcard : Multiset.card (g.aroots K) ≤ d := by
    have := Polynomial.card_roots' (g.map (algebraMap ℚ K))
    rw [natDegree_map, hgd] at this
    exact this
  have h4 : v (aeval x g) = ((g.aroots K).map (fun β => v (x - β))).prod := by
    rw [hprod, map_multiset_prod, Multiset.map_map]
    rfl
  have hv2pos : 0 < v 2 := by
    rw [Valuation.pos_iff]
    norm_num
  have h5 : v 2 ^ (d + 1) < v 2 ^ Multiset.card (g.aroots K) :=
    pow_lt_pow_right_of_lt_one₀ hv2pos h2 (by omega)
  rw [← h4] at h3
  exact absurd (h5.trans_le h3) (not_lt.mpr hsmall)

include hint h2 in
lemma L3 : ∀ (N : ℕ) (x : K), v x ≤ 1 → ∃ β : K, IsAlgebraic ℚ β ∧ v (x - β) ≤ v 2 ^ N := by
  have hv2pos : 0 < v 2 := by
    rw [Valuation.pos_iff]
    norm_num
  intro N
  induction N with
  | zero =>
    intro x hx
    exact ⟨0, isAlgebraic_zero, by simpa using hx⟩
  | succ N ih =>
    intro x hx
    obtain ⟨β1, hβ1, h1⟩ := L1 v hint h2 x hx
    have hx' : v ((x - β1) / 2) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ hv2pos).mpr h1
    obtain ⟨β', hβ', h'⟩ := ih _ hx'
    have h2alg : IsAlgebraic ℚ (2 : K) := by
      have := isAlgebraic_algebraMap (R := ℚ) (A := K) 2
      simpa using this
    refine ⟨β1 + 2 * β', hβ1.add (h2alg.mul hβ'), ?_⟩
    have e : x - (β1 + 2 * β') = 2 * ((x - β1) / 2 - β') := by
      field_simp
      ring
    rw [e, map_mul, pow_succ']
    exact mul_le_mul' le_rfl h'

include hint h2 in
lemma L3' (x : K) (N : ℕ) : ∃ β : K, IsAlgebraic ℚ β ∧ v (x - β) ≤ v 2 ^ N := by
  have hv2pos : 0 < v 2 := by
    rw [Valuation.pos_iff]
    norm_num
  obtain ⟨n, hn⟩ := L0 v hint x
  obtain ⟨β, hβ, h⟩ := L3 v hint h2 (N + n) (2 ^ n * x) hn
  refine ⟨algebraMap ℚ K ((2:ℚ) ^ n)⁻¹ * β, (isAlgebraic_algebraMap _).mul hβ, ?_⟩
  have e : x - algebraMap ℚ K ((2:ℚ) ^ n)⁻¹ * β = (2 ^ n * x - β) / 2 ^ n := by
    simp only [map_inv₀, map_pow, map_ofNat]
    field_simp
  rw [e, map_div₀, map_pow, div_le_iff₀ (pow_pos hv2pos n), ← pow_add]
  exact h

include hint h2 in
lemma L4 (x : K) (hx : x ≠ 0) : ∃ β : K, IsAlgebraic ℚ β ∧ v β = v x := by
  have hv2pos : 0 < v 2 := by
    rw [Valuation.pos_iff]
    norm_num
  have hvxpos : 0 < v x := by
    rw [Valuation.pos_iff]
    exact hx
  obtain ⟨n, hn⟩ := L0 v hint x⁻¹
  have hvx : v 2 ^ n ≤ v x := by
    rw [map_mul, map_pow, map_inv₀, ← div_eq_mul_inv, div_le_one₀ hvxpos] at hn
    exact hn
  obtain ⟨β, hβ, h⟩ := L3' v hint h2 x (n + 1)
  have hlt : v (x - β) < v x :=
    h.trans_lt ((pow_lt_pow_right_of_lt_one₀ hv2pos h2 (Nat.lt_succ_self n)).trans_le hvx)
  refine ⟨β, hβ, ?_⟩
  calc v β = v (x - (x - β)) := by ring_nf
    _ = v x := Valuation.map_sub_eq_of_lt_left v hlt

end val

lemma exists_val : ∃ A : ValuationSubring K,
    (∀ z : ℤ_[2], A.valuation (algebraMap ℤ_[2] K z) ≤ 1) ∧ A.valuation 2 < 1 := by
  obtain ⟨A, h, hloc⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap ℤ_[2] K)
  refine ⟨A, fun z => (A.valuation_le_one_iff _).mpr (h z), ?_⟩
  let a : A := ⟨algebraMap ℤ_[2] K 2, h 2⟩
  have ha : a ∈ IsLocalRing.maximalIdeal A := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h2u : IsUnit (2 : ℤ_[2]) := hloc.map_nonunit 2 hu
    have := PadicInt.p_nonunit (p := 2)
    exact this (by simpa using h2u)
  have := (A.valuation_lt_one_iff a).mp ha
  have e : (a : K) = 2 := map_ofNat (algebraMap ℤ_[2] K) 2
  rw [e] at this
  exact this

theorem solution_aux : type_of% @OMA.S_mo_491022.main := by
  obtain ⟨φ⟩ := exists_hom
  obtain ⟨A, hint, h2⟩ := exists_val
  set v := A.valuation with hv
  have hv2pos : 0 < v 2 := by
    rw [Valuation.pos_iff]
    norm_num
  refine ⟨{t : ℝ | v (φ t) ≤ 1}, ⟨0, by simp⟩, ?_, ?_⟩
  · intro huniv
    have hmem : (1 / 2 : ℝ) ∈ {t : ℝ | v (φ t) ≤ 1} := huniv ▸ Set.mem_univ _
    have e : φ (1 / 2) = (2:K)⁻¹ := by rw [one_div, map_inv₀, map_ofNat]
    simp only [Set.mem_ofPred_eq, e, map_inv₀] at hmem
    have := (inv_le_one₀ hv2pos).mp hmem
    exact absurd h2 (not_lt.mpr this)
  · have hc : Countable {β : K // IsAlgebraic ℚ β} := (Algebraic.countable ℚ K).to_subtype
    let G : {β : K // IsAlgebraic ℚ β} × {β : K // IsAlgebraic ℚ β} → Set ℝ :=
      fun pr => {s : ℝ | v (φ s - pr.1.1) ≤ v pr.2.1}
    refine (Set.countable_range G).mono ?_
    rintro S ⟨x, y, hy, rfl⟩
    have hφy : φ y ≠ 0 := (map_ne_zero φ).mpr hy
    have hvypos : 0 < v (φ y) := by
      rw [Valuation.pos_iff]
      exact hφy
    obtain ⟨β', hβ', hvβ'⟩ := L4 v hint h2 (φ y) hφy
    obtain ⟨n, hn⟩ := L0 v hint (φ y)⁻¹
    have hvy : v 2 ^ n ≤ v (φ y) := by
      rw [map_mul, map_pow, map_inv₀, ← div_eq_mul_inv, div_le_one₀ hvypos] at hn
      exact hn
    obtain ⟨β, hβ, hvβ⟩ := L3' v hint h2 (φ x) n
    have hx0 : v (φ x - β) ≤ v (φ y) := hvβ.trans hvy
    refine ⟨(⟨β, hβ⟩, ⟨β', hβ'⟩), ?_⟩
    ext s
    simp only [G, Set.mem_ofPred_eq, Set.mem_image]
    rw [hvβ']
    constructor
    · intro h
      refine ⟨(s - x) / y, ?_, by field_simp; ring⟩
      rw [map_div₀, map_sub, map_div₀, div_le_one₀ hvypos]
      have e : φ s - φ x = (φ s - β) - (φ x - β) := by ring
      rw [e]
      exact v.map_sub_le h hx0
    · rintro ⟨t, ht, rfl⟩
      have e : φ (x + y * t) - β = (φ x - β) + φ y * φ t := by
        rw [map_add, map_mul]
        ring
      rw [e]
      refine v.map_add_le hx0 ?_
      rw [map_mul]
      exact mul_le_of_le_one_right' ht

end OMA.MO491022

theorem OMA.solution : type_of% @OMA.S_mo_491022.main :=
  OMA.MO491022.solution_aux
