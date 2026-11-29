import OMAStatements.S_arxiv_2611_31549

/-!
# A Hereditarily Atomic Domain without ACCP

Formalizes Theorem 1.1 of Matthew Toeniskoetter, A Hereditarily Atomic Domain without ACCP
(arXiv:2611.31549): there exists a subring `D ≤ RatFunc ℚ` with fraction field `RatFunc ℚ`
such that every subring `S ≤ D` is atomic while `D` fails ACCP.
-/

namespace OMA.Arxiv261131549

open Polynomial
open scoped BigOperators

abbrev RF := RatFunc
abbrev Qbar := AlgebraicClosure ℚ
noncomputable abbrev ιQ := algebraMap ℚ[X] (RF ℚ)
noncomputable abbrev ιP (K : Type*) [Field K] := algebraMap K[X] (RF K)
noncomputable abbrev ιC (K : Type*) [Field K] := algebraMap K (RF K)

abbrev PNat := {p : ℕ // p.Prime}

instance (p : PNat) : Fact p.1.Prime := ⟨p.2⟩

noncomputable def nPr (j : ℕ) : PNat :=
  ⟨Nat.nth Nat.Prime j, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j⟩

lemma nthPrime_strictMono : StrictMono (fun j => (nPr j).1) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma nthPrime_zero : (nPr 0).1 = 2 := by
  have h0 : Nat.count Nat.Prime 2 = 0 := by
    rw [Nat.count_eq_zero ⟨2, Nat.prime_two⟩]
    exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0).two_le
  have := Nat.nth_count Nat.prime_two
  rw [h0] at this
  exact this

lemma count_qpoly : Countable ℚ[X] := by
  let enc : ℚ[X] → List ℚ := fun P =>
    List.ofFn (fun i : Fin (P.natDegree + 1) => P.coeff i.1)
  refine Function.Injective.countable (f := enc) fun P Q h => ?_
  have hlen : P.natDegree + 1 = Q.natDegree + 1 := by
    have := congrArg List.length h
    simpa [enc] using this
  ext n
  by_cases hn : n < P.natDegree + 1
  · have hnQ : n < Q.natDegree + 1 := by omega
    have hget := congrArg (fun l => l[n]?) h
    rw [List.getElem?_ofFn, List.getElem?_ofFn] at hget
    simp only [hn, hnQ, ↓reduceDIte, Option.some.injEq] at hget
    exact hget
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

lemma finite_roots_set {K : Type*} [CommRing K] [IsDomain K] {P : K[X]} (hP : P ≠ 0) :
    {x : K | P.IsRoot x}.Finite := by
  classical
  refine (P.roots.toFinset.finite_toSet).subset fun x hx => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
  exact hx

lemma countable_algebraic_elements (K : Type*) [Field K] [Algebra ℚ K] :
    Set.Countable {x : K | IsAlgebraic ℚ x} := by
  have : Countable ℚ[X] := count_qpoly
  have hsub : {x : K | IsAlgebraic ℚ x} ⊆
      ⋃ P : {P : ℚ[X] // P ≠ 0}, {x : K | Polynomial.aeval x P.1 = 0} := by
    intro x hx
    rcases hx with ⟨P, hP, hPx⟩
    exact Set.mem_iUnion.mpr ⟨⟨P, hP⟩, hPx⟩
  refine Set.Countable.mono hsub ?_
  refine Set.countable_iUnion fun P => ?_
  have hfin : ({x : K | (P.1.map (algebraMap ℚ K)).IsRoot x}).Finite :=
    finite_roots_set (Polynomial.map_ne_zero P.2)
  refine hfin.countable.mono ?_
  intro x hx
  simpa [Polynomial.IsRoot, aeval_def, eval_map] using hx

lemma count_qbar : Countable (Qbar) := by
  have : Algebra.IsAlgebraic ℚ (Qbar) := AlgebraicClosure.isAlgebraic ℚ
  have hcov : (Set.univ : Set (Qbar)) =
      {x : Qbar | IsAlgebraic ℚ x} := by
    ext x
    simp only [Set.mem_univ, Set.mem_ofPred_eq, true_iff]
    exact Algebra.IsAlgebraic.isAlgebraic x
  have hc : (Set.univ : Set (Qbar)).Countable := by
    rw [hcov]
    exact countable_algebraic_elements (Qbar)
  exact Set.countable_univ_iff.mp hc

lemma uncountable_nat_to_bool : Uncountable (ℕ → Bool) := by
  rw [uncountable_iff_forall_not_surjective]
  intro g hg
  obtain ⟨n, hn⟩ := hg (fun k => !(g k k))
  have := congrFun hn n
  cases h : g n n <;> simp [h] at this

lemma uncount_zp (p : ℕ) [Fact p.Prime] : Uncountable ℤ_[p] := by
  have : Uncountable (ℕ → Bool) := uncountable_nat_to_bool
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  let f : (ℕ → Bool) → ℤ_[p] := fun s =>
    ∑' n : ℕ, (if s n then (1 : ℤ_[p]) else 0) * (p : ℤ_[p]) ^ n
  have hsum : ∀ s : ℕ → Bool,
      Summable (fun n : ℕ => (if s n then (1 : ℤ_[p]) else 0) * (p : ℤ_[p]) ^ n) := by
    intro s
    refine Summable.of_norm_bounded (g := fun n : ℕ => ((p : ℝ)⁻¹) ^ n)
      (summable_geometric_of_lt_one (by positivity) hpinv) fun n => ?_
    rw [norm_mul, norm_pow, PadicInt.norm_p]
    have hle : ‖if s n then (1 : ℤ_[p]) else 0‖ ≤ 1 := by
      split_ifs <;> simp
    simpa [inv_pow] using mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ n)
  have hinj : Function.Injective f := by
    intro s t hst
    by_contra hne
    have hex : ∃ n, s n ≠ t n := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    let k := Nat.find hex
    have hk : s k ≠ t k := Nat.find_spec hex
    have hlt : ∀ n < k, s n = t n := fun n hn => by
      by_contra h
      exact Nat.find_min hex hn h
    have hdiff0 : f s - f t = 0 := sub_eq_zero.mpr hst
    have hsum_sub : f s - f t =
        ∑' n : ℕ, ((if s n then (1 : ℤ_[p]) else 0) - (if t n then (1 : ℤ_[p]) else 0)) * (p : ℤ_[p]) ^ n := by
      dsimp [f]
      rw [← (hsum s).tsum_sub (hsum t)]
      congr 1; ext n; ring
    have hsplit := ((hsum s).sub (hsum t)).sum_add_tsum_nat_add (k + 1)
    have hterm : ∀ n, ((if s n then (1 : ℤ_[p]) else 0) * (p : ℤ_[p]) ^ n -
        (if t n then (1 : ℤ_[p]) else 0) * (p : ℤ_[p]) ^ n) =
        ((if s n then (1 : ℤ_[p]) else 0) - (if t n then (1 : ℤ_[p]) else 0)) * (p : ℤ_[p]) ^ n :=
      fun n => by ring
    simp_rw [hterm] at hsplit
    rw [← hsum_sub, hdiff0] at hsplit
    have hfin : ∑ i ∈ Finset.range (k + 1),
        ((if s i then (1 : ℤ_[p]) else 0) - (if t i then (1 : ℤ_[p]) else 0)) * (p : ℤ_[p]) ^ i =
        ((if s k then (1 : ℤ_[p]) else 0) - (if t k then (1 : ℤ_[p]) else 0)) * (p : ℤ_[p]) ^ k := by
      rw [Finset.sum_range_succ]
      have h0 : ∑ i ∈ Finset.range k,
          ((if s i then (1 : ℤ_[p]) else 0) - (if t i then (1 : ℤ_[p]) else 0)) * (p : ℤ_[p]) ^ i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [hlt i (Finset.mem_range.mp hi), sub_self, zero_mul]
      rw [h0, zero_add]
    rw [hfin] at hsplit
    have hnorm_head : ‖((if s k then (1 : ℤ_[p]) else 0) - (if t k then (1 : ℤ_[p]) else 0)) * (p : ℤ_[p]) ^ k‖ =
        ((p : ℝ)⁻¹) ^ k := by
      rw [norm_mul, norm_pow, PadicInt.norm_p]
      cases hs : s k <;> cases ht : t k
      · exact absurd (hs.trans ht.symm) hk
      · simp
      · simp
      · exact absurd (hs.trans ht.symm) hk
    have hsum_shift : Summable (fun i : ℕ => ((if s (i + (k + 1)) then (1 : ℤ_[p]) else 0) -
        (if t (i + (k + 1)) then (1 : ℤ_[p]) else 0)) * (p : ℤ_[p]) ^ i) := by
      refine Summable.of_norm_bounded (g := fun i : ℕ => ((p : ℝ)⁻¹) ^ i)
        (summable_geometric_of_lt_one (by positivity) hpinv) fun i => ?_
      rw [norm_mul, norm_pow, PadicInt.norm_p]
      have hle : ‖((if s (i + (k + 1)) then (1 : ℤ_[p]) else 0) -
          (if t (i + (k + 1)) then (1 : ℤ_[p]) else 0))‖ ≤ 1 := PadicInt.norm_le_one _
      simpa [inv_pow] using mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ i)
    have htail_le : ‖∑' i : ℕ, ((if s (i + (k + 1)) then (1 : ℤ_[p]) else 0) -
        (if t (i + (k + 1)) then (1 : ℤ_[p]) else 0)) * (p : ℤ_[p]) ^ (i + (k + 1))‖ ≤
        ((p : ℝ)⁻¹) ^ (k + 1) := by
      have htsum_eq : (∑' i : ℕ, ((if s (i + (k + 1)) then (1 : ℤ_[p]) else 0) -
          (if t (i + (k + 1)) then (1 : ℤ_[p]) else 0)) * (p : ℤ_[p]) ^ (i + (k + 1))) =
          (p : ℤ_[p]) ^ (k + 1) * ∑' i : ℕ, ((if s (i + (k + 1)) then (1 : ℤ_[p]) else 0) -
          (if t (i + (k + 1)) then (1 : ℤ_[p]) else 0)) * (p : ℤ_[p]) ^ i := by
        have hm := (hsum_shift.hasSum.mul_left ((p : ℤ_[p]) ^ (k + 1))).tsum_eq
        rw [← hm]
        congr 1; ext i; ring
      rw [htsum_eq, norm_mul, norm_pow, PadicInt.norm_p]
      have h1 : ‖∑' i : ℕ, ((if s (i + (k + 1)) then (1 : ℤ_[p]) else 0) -
          (if t (i + (k + 1)) then (1 : ℤ_[p]) else 0)) * (p : ℤ_[p]) ^ i‖ ≤ 1 :=
        PadicInt.norm_le_one _
      simpa using mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ (k + 1))
    have heq_neg : ((if s k then (1 : ℤ_[p]) else 0) - (if t k then (1 : ℤ_[p]) else 0)) * (p : ℤ_[p]) ^ k =
        -(∑' i : ℕ, ((if s (i + (k + 1)) then (1 : ℤ_[p]) else 0) -
          (if t (i + (k + 1)) then (1 : ℤ_[p]) else 0)) * (p : ℤ_[p]) ^ (i + (k + 1))) :=
      eq_neg_of_add_eq_zero_left hsplit
    have hle : ((p : ℝ)⁻¹) ^ k ≤ ((p : ℝ)⁻¹) ^ (k + 1) := by
      rw [← hnorm_head, heq_neg, norm_neg]
      exact htail_le
    have hlt' : ((p : ℝ)⁻¹) ^ (k + 1) < ((p : ℝ)⁻¹) ^ k := by
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (by positivity) hpinv
    linarith
  exact Function.Injective.uncountable hinj

lemma exists_transcendental_affine (p : ℕ) [Fact p.Prime] (a b : ℚ_[p]) (hb : b ≠ 0) :
    ∃ x : ℤ_[p], ¬ IsAlgebraic ℚ (a + b * (x : ℚ_[p])) := by
  have : Uncountable ℤ_[p] := uncount_zp p
  let g : ℤ_[p] → ℚ_[p] := fun x => a + b * (x : ℚ_[p])
  have hg : Function.Injective g := by
    intro x y hxy
    have h1 : b * (x : ℚ_[p]) = b * (y : ℚ_[p]) := add_left_cancel hxy
    exact Subtype.ext (mul_left_cancel₀ hb h1)
  have hnc : ¬ (Set.range g).Countable := by
    intro hc
    have hcu : (Set.univ : Set ℤ_[p]).Countable := by
      have : g ⁻¹' Set.range g = Set.univ := Set.preimage_range g
      rw [← this]
      exact hc.preimage hg
    exact not_countable_iff.mpr inferInstance (Set.countable_univ_iff.mp hcu)
  by_contra hall
  push Not at hall
  have hsub : Set.range g ⊆ {y : ℚ_[p] | IsAlgebraic ℚ y} := by
    rintro y ⟨x, rfl⟩
    exact hall x
  exact hnc ((countable_algebraic_elements ℚ_[p]).mono hsub)

lemma pnorm_add_l {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]} (h : ‖y‖ < ‖x‖) :
    ‖x + y‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · exact (Padic.nonarchimedean x y).trans (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have h1 : ‖x‖ = ‖(x + y) + (-y)‖ := by rw [add_neg_cancel_right]
    have h2 : ‖x‖ ≤ max ‖x + y‖ ‖-y‖ := by rw [h1]; exact Padic.nonarchimedean _ _
    rw [norm_neg] at h2
    have : max ‖x + y‖ ‖y‖ < ‖x‖ := max_lt hlt h
    linarith

lemma pval_of_norm {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0) {n : ℤ}
    (h : ‖x‖ = (p : ℝ) ^ (-n)) : x.valuation = n := by
  have h1 := Padic.norm_eq_zpow_neg_valuation hx
  rw [h] at h1
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h2 : -n = -x.valuation := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [zpow_lt_zpow_right₀ hp1 hlt]
    · linarith [zpow_lt_zpow_right₀ hp1 hgt]
  omega

lemma exists_primary_point (p : PNat) :
    ∃ α : ℚ_[p.1], ¬ IsAlgebraic ℚ α ∧ ‖α‖ ≤ 1 ∧
      α.valuation = if p.1 = 2 then 2 else 1 := by
  let e : ℕ := if p.1 = 2 then 2 else 1
  obtain ⟨x, hx⟩ := exists_transcendental_affine p.1 ((p.1 : ℚ_[p.1]) ^ e) ((p.1 : ℚ_[p.1]) ^ (e + 1))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero))
  refine ⟨(p.1 : ℚ_[p.1]) ^ e + (p.1 : ℚ_[p.1]) ^ (e + 1) * (x : ℚ_[p.1]), hx, ?_, ?_⟩
  · have hfac : (p.1 : ℚ_[p.1]) ^ e + (p.1 : ℚ_[p.1]) ^ (e + 1) * (x : ℚ_[p.1]) =
        ((p.1 : ℤ_[p.1]) ^ e * (1 + (p.1 : ℤ_[p.1]) * x) : ℤ_[p.1]) := by
      push_cast; ring
    rw [hfac]
    exact PadicInt.norm_le_one _
  · have hfac : (p.1 : ℚ_[p.1]) ^ e + (p.1 : ℚ_[p.1]) ^ (e + 1) * (x : ℚ_[p.1]) =
        (p.1 : ℚ_[p.1]) ^ e * (1 + (p.1 : ℚ_[p.1]) * (x : ℚ_[p.1])) := by ring
    rw [hfac]
    have hu_norm : ‖(1 : ℚ_[p.1]) + (p.1 : ℚ_[p.1]) * (x : ℚ_[p.1])‖ = 1 := by
      have hlt : ‖(p.1 : ℚ_[p.1]) * (x : ℚ_[p.1])‖ < ‖(1 : ℚ_[p.1])‖ := by
        rw [norm_one, norm_mul, Padic.norm_p]
        have hxle : ‖(x : ℚ_[p.1])‖ ≤ 1 := PadicInt.norm_le_one x
        have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
        calc (p.1 : ℝ)⁻¹ * ‖(x : ℚ_[p.1])‖ ≤ (p.1 : ℝ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hxle (by positivity)
          _ = (p.1 : ℝ)⁻¹ := mul_one _
          _ < 1 := inv_lt_one_of_one_lt₀ hp1
      rw [pnorm_add_l hlt, norm_one]
    have hu_ne : (1 : ℚ_[p.1]) + (p.1 : ℚ_[p.1]) * (x : ℚ_[p.1]) ≠ 0 := by
      intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
    have hu_val : ((1 : ℚ_[p.1]) + (p.1 : ℚ_[p.1]) * (x : ℚ_[p.1])).valuation = 0 :=
      pval_of_norm hu_ne (by simpa using hu_norm)
    rw [Padic.valuation_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)) hu_ne,
        Padic.valuation_pow, Padic.valuation_p, hu_val]
    simp [e]

lemma exists_guard_point (p : PNat) (w : ℕ) (hw1 : 0 < w) (hw2 : w < p.1) :
    ∃ β : ℚ_[p.1], ¬ IsAlgebraic ℚ β ∧ ‖β‖ ≤ 1 ∧ ‖β - (w : ℚ_[p.1])‖ < 1 ∧ β.valuation = 0 := by
  obtain ⟨x, hx⟩ := exists_transcendental_affine p.1 (w : ℚ_[p.1]) (p.1 : ℚ_[p.1])
    (Nat.cast_ne_zero.mpr p.2.ne_zero)
  let β : ℚ_[p.1] := (w : ℚ_[p.1]) + (p.1 : ℚ_[p.1]) * (x : ℚ_[p.1])
  have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
  have hdiff : ‖β - (w : ℚ_[p.1])‖ < 1 := by
    have : β - (w : ℚ_[p.1]) = (p.1 : ℚ_[p.1]) * (x : ℚ_[p.1]) := by ring
    rw [this, norm_mul, Padic.norm_p]
    calc (p.1 : ℝ)⁻¹ * ‖(x : ℚ_[p.1])‖ ≤ (p.1 : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one x) (by positivity)
      _ = (p.1 : ℝ)⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hw_norm : ‖(w : ℚ_[p.1])‖ = 1 := by
    have hndvd : ¬ p.1 ∣ w := Nat.not_dvd_of_pos_of_lt hw1 hw2
    have hw0 : (w : ℚ_[p.1]) ≠ 0 := Nat.cast_ne_zero.mpr hw1.ne'
    rw [Padic.norm_eq_zpow_neg_valuation hw0, Padic.valuation_natCast,
        padicValNat.eq_zero_of_not_dvd hndvd]
    simp
  have hβ_norm : ‖β‖ = 1 := by
    have hlt : ‖(p.1 : ℚ_[p.1]) * (x : ℚ_[p.1])‖ < ‖(w : ℚ_[p.1])‖ := by
      rw [hw_norm]
      simpa [β] using hdiff
    rw [show β = (w : ℚ_[p.1]) + (p.1 : ℚ_[p.1]) * (x : ℚ_[p.1]) from rfl,
        pnorm_add_l hlt, hw_norm]
  have hβ_ne : β ≠ 0 := by intro h; rw [h, norm_zero] at hβ_norm; norm_num at hβ_norm
  have hβ_val : β.valuation = 0 := pval_of_norm hβ_ne (by simpa using hβ_norm)
  exact ⟨β, hx, hβ_norm.le, hdiff, hβ_val⟩

noncomputable def evRF {K : Type*} [Field K] [Algebra ℚ K]
    (γ : K) (hγ : ¬ IsAlgebraic ℚ γ) : RF ℚ →+* K :=
  IsLocalization.lift (M := nonZeroDivisors ℚ[X])
    (g := (Polynomial.aeval γ).toRingHom) fun ⟨P, hP⟩ => by
      have hP0 : P ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hP
      have hne : Polynomial.aeval γ P ≠ 0 := fun h => hγ ⟨P, hP0, h⟩
      exact isUnit_iff_ne_zero.mpr hne

lemma evRF_alg {K : Type*} [Field K] [Algebra ℚ K]
    (γ : K) (hγ : ¬ IsAlgebraic ℚ γ) (P : ℚ[X]) :
    evRF γ hγ (ιQ P) = Polynomial.aeval γ P := by
  simp [evRF]

lemma evalRatFunc_X {K : Type*} [Field K] [Algebra ℚ K]
    (γ : K) (hγ : ¬ IsAlgebraic ℚ γ) :
    evRF γ hγ RatFunc.X = γ := by
  rw [RatFunc.X, evRF_alg, Polynomial.aeval_X]

/-! ### Polynomial order valuation on `RF ℚ` -/

noncomputable def pfOrd (h P : ℚ[X]) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors P).count h

noncomputable def pOrd (h : ℚ[X]) (f : RF ℚ) : ℤ :=
  (pfOrd h f.num : ℤ) - (pfOrd h f.denom : ℤ)

lemma pfOrd_mul {h P Q : ℚ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    pfOrd h (P * Q) = pfOrd h P + pfOrd h Q := by
  simp [pfOrd, UniqueFactorizationMonoid.normalizedFactors_mul hP hQ]

lemma polyOrd_eq_sub {h P Q : ℚ[X]} {f : RF ℚ}
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hf : f = ιQ P / ιQ Q) :
    pOrd h f = (pfOrd h P : ℤ) - (pfOrd h Q : ℤ) := by
  have hf0 : f ≠ 0 := by
    rw [hf]
    exact div_ne_zero (RatFunc.algebraMap_ne_zero hP) (RatFunc.algebraMap_ne_zero hQ)
  have hnum0 : f.num ≠ 0 := RatFunc.num_ne_zero hf0
  have hden0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hcross : f.num * Q = P * f.denom := by
    apply RatFunc.algebraMap_injective ℚ
    simp only [map_mul]
    have h1 : ιQ f.num /
        ιQ f.denom =
        ιQ P /
        ιQ Q := by
      rw [RatFunc.num_div_denom, hf]
    have hQ' : ιQ Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ
    have hD' : ιQ f.denom ≠ 0 := RatFunc.algebraMap_ne_zero hden0
    exact (div_eq_div_iff hD' hQ').mp h1
  have hc := congrArg (pfOrd h) hcross
  rw [pfOrd_mul hnum0 hQ, pfOrd_mul hP hden0] at hc
  dsimp [pOrd]
  omega

lemma pOrd_mul {h : ℚ[X]} {f g : RF ℚ} (hf : f ≠ 0) (hg : g ≠ 0) :
    pOrd h (f * g) = pOrd h f + pOrd h g := by
  have hnumf : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hdenf : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hnumg : g.num ≠ 0 := RatFunc.num_ne_zero hg
  have hdeng : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hfg : f * g = ιQ (f.num * g.num) /
      ιQ (f.denom * g.denom) := by
    rw [map_mul, map_mul, ← div_mul_div_comm, RatFunc.num_div_denom, RatFunc.num_div_denom]
  rw [polyOrd_eq_sub (mul_ne_zero hnumf hnumg) (mul_ne_zero hdenf hdeng) hfg,
      pfOrd_mul hnumf hnumg, pfOrd_mul hdenf hdeng]
  dsimp [pOrd]
  omega

lemma pOrd_alg {h P : ℚ[X]} (hP : P ≠ 0) :
    pOrd h (ιQ P) = (pfOrd h P : ℤ) := by
  have h1 : ιQ P =
      ιQ P / ιQ 1 := by
    simp
  rw [polyOrd_eq_sub hP one_ne_zero h1]
  simp [pfOrd]

lemma pOrd_inv {h : ℚ[X]} {f : RF ℚ} (hf : f ≠ 0) :
    pOrd h f⁻¹ = -pOrd h f := by
  have h1 : pOrd h (f * f⁻¹) = pOrd h f + pOrd h f⁻¹ := pOrd_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf] at h1
  have h0 : pOrd h 1 = 0 := by
    simpa [pfOrd] using (pOrd_alg (h := h) (P := 1) one_ne_zero)
  omega

/-! ### Part 2: Local Interpolation and Rational Coefficient Choice -/

lemma locInterp (p : ℕ) [Fact p.Prime] (α β u v : ℚ_[p])
    (hαβ : α ≠ β) (hα : α ≠ 0) (hβ : β ≠ 0) (d : ℕ) (hd : 3 ≤ d) :
    ∃ J : Polynomial ℚ_[p],
      J.Monic ∧ J.natDegree = d ∧ J.coeff 0 = 0 ∧
      ∀ c0 : ℚ_[p],
        let L : Polynomial ℚ_[p] := (X - C α) * (X - C β)
        let P : Polynomial ℚ_[p] := J + C (c0 / (α * β)) * L
        P.Monic ∧ P.natDegree = d ∧ P.coeff 0 = c0 ∧
        P.eval α = u ∧ P.eval β = v ∧
        P.derivative.eval α = J.derivative.eval α + c0 * ((α - β) / (α * β)) ∧
        P.derivative.eval β = J.derivative.eval β + c0 * ((β - α) / (α * β)) := by
  let L : Polynomial ℚ_[p] := (X - C α) * (X - C β)
  have hL0 : L.eval 0 = α * β := by simp [L]
  have hL0_ne : α * β ≠ 0 := mul_ne_zero hα hβ
  have hL_deg : L.natDegree ≤ 2 := by
    dsimp [L]
    calc ((X - C α) * (X - C β)).natDegree
        ≤ (X - C α).natDegree + (X - C β).natDegree := natDegree_mul_le
      _ = 1 + 1 := by rw [natDegree_X_sub_C, natDegree_X_sub_C]
      _ = 2 := rfl
  let a1 : ℚ_[p] := ((u - α ^ d) - (v - β ^ d)) / (α - β)
  let a0 : ℚ_[p] := (u - α ^ d) - a1 * α
  let A : Polynomial ℚ_[p] := C a1 * X + C a0
  have hA_deg : A.natDegree ≤ 1 := by
    calc (C a1 * X + C a0).natDegree
        ≤ max (C a1 * X).natDegree (C a0).natDegree := natDegree_add_le _ _
      _ ≤ max 1 0 := max_le_max ((natDegree_C_mul_le a1 X).trans (by simp)) (by simp)
      _ = 1 := by norm_num
  have hAα : A.eval α = u - α ^ d := by simp [A, a0]
  have hAβ : A.eval β = v - β ^ d := by
    have hsub : α - β ≠ 0 := sub_ne_zero.mpr hαβ
    simp only [A, a0, a1, eval_add, eval_mul, eval_C, eval_X]
    field_simp [hsub]
    ring
  let J : Polynomial ℚ_[p] := X ^ d + A - C (a0 / (α * β)) * L
  have hrem_deg : (A - C (a0 / (α * β)) * L).natDegree < d := by
    have h1 : (A - C (a0 / (α * β)) * L).natDegree ≤ 2 := by
      calc (A - C (a0 / (α * β)) * L).natDegree
          ≤ max A.natDegree (C (a0 / (α * β)) * L).natDegree := natDegree_sub_le _ _
        _ ≤ max 1 2 := max_le_max hA_deg ((natDegree_C_mul_le _ _).trans hL_deg)
        _ = 2 := by norm_num
    omega
  have hJ_eq : J = X ^ d + (A - C (a0 / (α * β)) * L) := by simp [J, add_sub_assoc]
  have hrem_lt_deg : (A - C (a0 / (α * β)) * L).degree < (X ^ d : Polynomial ℚ_[p]).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hrem_deg)
  have hJ_monic : J.Monic := by
    rw [hJ_eq]
    exact (monic_X_pow d).add_of_left hrem_lt_deg
  have hJ_deg : J.natDegree = d := by
    rw [hJ_eq, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow d
    · rw [natDegree_X_pow]; exact hrem_deg
  have hJ0 : J.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    have hd0 : d ≠ 0 := by omega
    simp only [J, A, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C, hL0,
      zero_pow hd0, mul_zero, zero_add]
    field_simp [hL0_ne]
    ring
  refine ⟨J, hJ_monic, hJ_deg, hJ0, fun c0 => ?_⟩
  dsimp only
  have hCL_ndeg : (C (c0 / (α * β)) * L).natDegree < J.natDegree := by
    rw [hJ_deg]
    exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans hL_deg) (by omega)
  have hCL_deg : (C (c0 / (α * β)) * L).degree < J.degree := by
    rw [degree_eq_natDegree hJ_monic.ne_zero]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hCL_ndeg)
  refine ⟨hJ_monic.add_of_left hCL_deg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt hCL_ndeg, hJ_deg]
  · rw [coeff_add, hJ0, zero_add, coeff_zero_eq_eval_zero, eval_mul, eval_C, hL0]
    field_simp [hL0_ne]
  · simp only [J, L, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, sub_self,
      zero_mul, mul_zero, sub_zero, hAα]
    ring
  · simp only [J, L, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, sub_self,
      mul_zero, sub_zero, hAβ]
    ring
  · simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_sub, derivative_X, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one,
      eval_zero]
    ring
  · simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_sub, derivative_X, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one,
      eval_zero]
    ring

lemma mvPolynomial_ne_zero_on_infinite_prod {K : Type*} [CommRing K] [IsDomain K] :
    ∀ {n : ℕ} (G : MvPolynomial (Fin n) K), G ≠ 0 →
      ∀ S : Fin n → Set K, (∀ j, (S j).Infinite) →
        ∃ c : Fin n → K, (∀ j, c j ∈ S j) ∧ MvPolynomial.eval c G ≠ 0
  | 0, G, hG, S, _ => by
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    intro h0
    have hconst : G = MvPolynomial.C (MvPolynomial.eval Fin.elim0 G) :=
      MvPolynomial.eq_C_of_isEmpty G |> fun h => by
        have h1 : MvPolynomial.eval Fin.elim0 G = MvPolynomial.constantCoeff G := by
          rw [h, MvPolynomial.eval_C, MvPolynomial.constantCoeff_C]
        rw [h1]; exact h
    rw [h0, map_zero] at hconst
    exact hG hconst
  | n + 1, G, hG, S, hS => by
    let e := MvPolynomial.finSuccEquiv K n
    have heG : e G ≠ 0 := by intro h; exact hG (e.injective (by simpa using h))
    let coeff0 : MvPolynomial (Fin n) K := (e G).leadingCoeff
    have hcoeff0 : coeff0 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr heG
    obtain ⟨c', hc'S, hc'⟩ :=
      mvPolynomial_ne_zero_on_infinite_prod coeff0 hcoeff0 (fun j => S j.succ) (fun j => hS j.succ)
    let Q : K[X] := (e G).map (MvPolynomial.eval c')
    have hQ : Q ≠ 0 := by
      intro hQ0
      have := congrArg (fun p => p.coeff (e G).natDegree) hQ0
      simp only [Q, coeff_map, coeff_zero, Polynomial.coeff_natDegree] at this
      exact hc' this
    have hfin : ({x : K | Q.IsRoot x}).Finite := finite_roots_set hQ
    obtain ⟨x, hxS, hxnot⟩ := ((hS 0).sdiff hfin).nonempty
    refine ⟨Fin.cons x c', ?_, ?_⟩
    · intro j
      refine Fin.cases hxS (fun i => hc'S i) j
    · have heval : MvPolynomial.eval (Fin.cons x c') G = Q.eval x := by
        simpa [Q, e] using MvPolynomial.eval_eq_eval_mv_eval' c' x G
      rw [heval]
      exact hxnot

lemma padicInt_p_dvd_of_norm_lt_one (ℓ : PNat) (x : ℤ_[ℓ.1]) (hx : ‖(x : ℚ_[ℓ.1])‖ < 1) :
    (ℓ.1 : ℤ_[ℓ.1]) ∣ x := by
  by_cases hx0 : x = 0
  · subst hx0; exact dvd_zero _
  · have hx0' : (x : ℚ_[ℓ.1]) ≠ 0 := PadicInt.coe_ne_zero.mpr hx0
    have hval_pos : 1 ≤ (x : ℚ_[ℓ.1]).valuation := by
      have hp1 : (1 : ℝ) < (ℓ.1 : ℝ) := by exact_mod_cast ℓ.2.one_lt
      rw [Padic.norm_eq_zpow_neg_valuation hx0'] at hx
      by_contra hle
      push Not at hle
      have hge : (1 : ℝ) ≤ (ℓ.1 : ℝ) ^ (-(x : ℚ_[ℓ.1]).valuation : ℤ) :=
        one_le_zpow₀ hp1.le (by omega)
      linarith
    have hdiv_norm : ‖(x : ℚ_[ℓ.1]) / (ℓ.1 : ℚ_[ℓ.1])‖ ≤ 1 := by
      rw [Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv,
          Padic.valuation_mul hx0' (inv_ne_zero (Nat.cast_ne_zero.mpr ℓ.2.ne_zero)),
          Padic.valuation_inv, Padic.valuation_p]
      omega
    refine ⟨(⟨(x : ℚ_[ℓ.1]) / (ℓ.1 : ℚ_[ℓ.1]), hdiv_norm⟩ : ℤ_[ℓ.1]), ?_⟩
    apply Subtype.ext
    change (x : ℚ_[ℓ.1]) = (ℓ.1 : ℚ_[ℓ.1]) * ((x : ℚ_[ℓ.1]) / (ℓ.1 : ℚ_[ℓ.1]))
    field_simp [Nat.cast_ne_zero.mpr ℓ.2.ne_zero]

lemma padicInt_span_p_isPrime (ℓ : PNat) :
    (Ideal.span {(ℓ.1 : ℤ_[ℓ.1])}).IsPrime := by
  rw [Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr ℓ.2.ne_zero)]
  refine ⟨Nat.cast_ne_zero.mpr ℓ.2.ne_zero, ?_, ?_⟩
  · intro hu
    have h1 : ‖((ℓ.1 : ℤ_[ℓ.1]) : ℚ_[ℓ.1])‖ = 1 := by
      rcases hu with ⟨u, hu⟩
      have hmul : ‖((u : ℤ_[ℓ.1]) : ℚ_[ℓ.1])‖ * ‖(((u⁻¹ : ℤ_[ℓ.1]ˣ) : ℤ_[ℓ.1]) : ℚ_[ℓ.1])‖ = 1 := by
        rw [← norm_mul, ← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one, norm_one]
      have hle1 : ‖((u : ℤ_[ℓ.1]) : ℚ_[ℓ.1])‖ ≤ 1 := PadicInt.norm_le_one _
      have hle2 : ‖(((u⁻¹ : ℤ_[ℓ.1]ˣ) : ℤ_[ℓ.1]) : ℚ_[ℓ.1])‖ ≤ 1 := PadicInt.norm_le_one _
      have hge1 : 1 ≤ ‖((u : ℤ_[ℓ.1]) : ℚ_[ℓ.1])‖ := by nlinarith [norm_nonneg ((u : ℤ_[ℓ.1]) : ℚ_[ℓ.1])]
      rw [← hu]; exact le_antisymm hle1 hge1
    simp only [PadicInt.coe_natCast, Padic.norm_p] at h1
    have hp1 : (1 : ℝ) < (ℓ.1 : ℝ) := by exact_mod_cast ℓ.2.one_lt
    linarith [inv_lt_one_of_one_lt₀ hp1]
  · intro a b hab
    rcases hab with ⟨c, hc⟩
    have hnorm : ‖(a : ℚ_[ℓ.1])‖ * ‖(b : ℚ_[ℓ.1])‖ < 1 := by
      rw [← norm_mul, ← PadicInt.coe_mul, hc, PadicInt.coe_mul, norm_mul,
          PadicInt.coe_natCast, Padic.norm_p]
      have hc1 : ‖(c : ℚ_[ℓ.1])‖ ≤ 1 := PadicInt.norm_le_one c
      have hp1 : (1 : ℝ) < (ℓ.1 : ℝ) := by exact_mod_cast ℓ.2.one_lt
      calc (ℓ.1 : ℝ)⁻¹ * ‖(c : ℚ_[ℓ.1])‖ ≤ (ℓ.1 : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hc1 (by positivity)
        _ = (ℓ.1 : ℝ)⁻¹ := mul_one _
        _ < 1 := inv_lt_one_of_one_lt₀ hp1
    by_cases ha : ‖(a : ℚ_[ℓ.1])‖ < 1
    · exact Or.inl (padicInt_p_dvd_of_norm_lt_one ℓ a ha)
    · push Not at ha
      have ha1 : ‖(a : ℚ_[ℓ.1])‖ = 1 := le_antisymm (PadicInt.norm_le_one a) ha
      rw [ha1, one_mul] at hnorm
      exact Or.inr (padicInt_p_dvd_of_norm_lt_one ℓ b hnorm)

lemma irreducible_of_eisenstein_at_prime (ℓ : PNat) (P : ℚ[X])
    (hmonic : P.Monic) (hdeg : 1 ≤ P.natDegree)
    (hint : ∀ j, ‖(P.coeff j : ℚ_[ℓ.1])‖ ≤ 1)
    (hlow : ∀ j < P.natDegree, ‖(((P.comp (X + 1)).coeff j : ℚ) : ℚ_[ℓ.1])‖ < 1)
    (hconst : ‖((P.eval 1 : ℚ) : ℚ_[ℓ.1])‖ = (ℓ.1 : ℝ)⁻¹) :
    Irreducible P := by
  let coeffZ : ℕ → ℤ_[ℓ.1] := fun j => ⟨(P.coeff j : ℚ_[ℓ.1]), hint j⟩
  let Pz : ℤ_[ℓ.1][X] :=
    ∑ j ∈ Finset.range (P.natDegree + 1), C (coeffZ j) * X ^ j
  have hPz_coeff : ∀ j, ((Pz.coeff j : ℤ_[ℓ.1]) : ℚ_[ℓ.1]) = (P.coeff j : ℚ_[ℓ.1]) := by
    intro j
    have h1 : Pz.coeff j = if j < P.natDegree + 1 then coeffZ j else 0 := by
      simp [Pz, coeff_C_mul, coeff_X_pow]
    rw [h1]
    split_ifs with hj
    · rfl
    · have : P.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this]
  have hPz_map : Pz.map (algebraMap ℤ_[ℓ.1] ℚ_[ℓ.1]) = P.map (algebraMap ℚ ℚ_[ℓ.1]) := by
    ext j
    simp [coeff_map, hPz_coeff j]
  have hPz_deg : Pz.natDegree = P.natDegree := by
    have h1 := congrArg Polynomial.natDegree hPz_map
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ_[ℓ.1] ℚ_[ℓ.1]),
        natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[ℓ.1]).injective] at h1
    exact h1
  have hPz_monic : Pz.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hPz_deg]
    apply Subtype.ext
    simpa [hPz_coeff] using congrArg (algebraMap ℚ ℚ_[ℓ.1]) hmonic.leadingCoeff
  let Qz : ℤ_[ℓ.1][X] := Pz.comp (X + 1)
  have hQz_map : Qz.map (algebraMap ℤ_[ℓ.1] ℚ_[ℓ.1]) =
      (P.comp (X + 1)).map (algebraMap ℚ ℚ_[ℓ.1]) := by
    simp [Qz, Polynomial.map_comp, hPz_map]
  have hX1_deg : (X + (1 : ℤ_[ℓ.1][X])).natDegree = 1 := by
    simpa using (natDegree_X_add_C (1 : ℤ_[ℓ.1]))
  have hQz_monic : Qz.Monic := by
    refine hPz_monic.comp (by simpa using monic_X_add_C (1 : ℤ_[ℓ.1])) ?_
    rw [hX1_deg]; decide
  have hQz_deg : Qz.natDegree = P.natDegree := by
    rw [natDegree_comp, hPz_deg, hX1_deg, mul_one]
  let 𝓟 : Ideal ℤ_[ℓ.1] := Ideal.span {(ℓ.1 : ℤ_[ℓ.1])}
  have h𝓟_prime : 𝓟.IsPrime := padicInt_span_p_isPrime ℓ
  have h𝓟_ne_top : 𝓟 ≠ ⊤ := h𝓟_prime.ne_top
  have hEis : Qz.IsEisensteinAt 𝓟 := by
    refine hQz_monic.isEisensteinAt_of_mem_of_notMem h𝓟_ne_top ?_ ?_
    · intro j hj
      rw [Ideal.mem_span_singleton]
      apply padicInt_p_dvd_of_norm_lt_one
      have h1 : ((Qz.coeff j : ℤ_[ℓ.1]) : ℚ_[ℓ.1]) = (((P.comp (X + 1)).coeff j : ℚ) : ℚ_[ℓ.1]) := by
        have := congrArg (fun q => q.coeff j) hQz_map
        simpa [coeff_map] using this
      rw [h1]
      exact hlow j (hQz_deg ▸ hj)
    · intro hmem2
      have hsq : 𝓟 ^ 2 = Ideal.span {((ℓ.1 : ℤ_[ℓ.1]) ^ 2)} := by
        simp [𝓟, Ideal.span_singleton_pow]
      rw [hsq, Ideal.mem_span_singleton] at hmem2
      rcases hmem2 with ⟨r, hr⟩
      have h0 : ((Qz.coeff 0 : ℤ_[ℓ.1]) : ℚ_[ℓ.1]) = ((P.eval 1 : ℚ) : ℚ_[ℓ.1]) := by
        have h1 : ((Qz.coeff 0 : ℤ_[ℓ.1]) : ℚ_[ℓ.1]) =
            (((P.comp (X + 1)).coeff 0 : ℚ) : ℚ_[ℓ.1]) := by
          have := congrArg (fun q => q.coeff 0) hQz_map
          simpa [coeff_map] using this
        rw [h1, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_one, zero_add]
      have hnorm_le : ‖(Qz.coeff 0 : ℚ_[ℓ.1])‖ ≤ ((ℓ.1 : ℝ)⁻¹) ^ 2 := by
        have hr' : (Qz.coeff 0 : ℚ_[ℓ.1]) = (ℓ.1 : ℚ_[ℓ.1]) ^ 2 * (r : ℚ_[ℓ.1]) := by
          have := congrArg (algebraMap ℤ_[ℓ.1] ℚ_[ℓ.1]) hr
          simpa using this
        rw [hr', norm_mul, norm_pow, Padic.norm_p]
        have hr1 : ‖(r : ℚ_[ℓ.1])‖ ≤ 1 := PadicInt.norm_le_one r
        simpa using mul_le_mul_of_nonneg_left hr1 (by positivity : (0 : ℝ) ≤ ((ℓ.1 : ℝ)⁻¹) ^ 2)
      rw [h0, hconst] at hnorm_le
      have hp1 : (1 : ℝ) < (ℓ.1 : ℝ) := by exact_mod_cast ℓ.2.one_lt
      have hlt : ((ℓ.1 : ℝ)⁻¹) ^ 2 < (ℓ.1 : ℝ)⁻¹ := by
        rw [sq]
        exact mul_lt_of_lt_one_right (by positivity) (inv_lt_one_of_one_lt₀ hp1)
      linarith
  have hQz_irr : Irreducible Qz :=
    hEis.irreducible h𝓟_prime hQz_monic.isPrimitive (by omega)
  have hPz_irr : Irreducible Pz := by
    refine ⟨?_, ?_⟩
    · intro hu
      rcases hu with ⟨u, hu⟩
      have hqu : IsUnit Qz := by
        refine ⟨⟨Qz, ((u⁻¹ : ℤ_[ℓ.1][X]ˣ) : ℤ_[ℓ.1][X]).comp (X + 1), ?_, ?_⟩, rfl⟩
        · rw [← Polynomial.mul_comp, ← hu, Units.mul_inv, Polynomial.one_comp]
        · rw [← Polynomial.mul_comp, ← hu, Units.inv_mul, Polynomial.one_comp]
      exact hQz_irr.not_isUnit hqu
    · intro A B hAB
      have hqAB : Qz = A.comp (X + 1) * B.comp (X + 1) := by
        rw [← Polynomial.mul_comp, ← hAB]
      rcases hQz_irr.isUnit_or_isUnit hqAB with hA | hB
      · left
        rcases hA with ⟨u, hu⟩
        have hcompA : (A.comp (X + 1)).comp (X - 1) = A := by simp [Polynomial.comp_assoc]
        refine ⟨⟨A, ((u⁻¹ : ℤ_[ℓ.1][X]ˣ) : ℤ_[ℓ.1][X]).comp (X - 1), ?_, ?_⟩, rfl⟩
        · rw [← hcompA, ← Polynomial.mul_comp, ← hu, Units.mul_inv, Polynomial.one_comp]
        · rw [← hcompA, ← Polynomial.mul_comp, ← hu, Units.inv_mul, Polynomial.one_comp]
      · right
        rcases hB with ⟨u, hu⟩
        have hcompB : (B.comp (X + 1)).comp (X - 1) = B := by simp [Polynomial.comp_assoc]
        refine ⟨⟨B, ((u⁻¹ : ℤ_[ℓ.1][X]ˣ) : ℤ_[ℓ.1][X]).comp (X - 1), ?_, ?_⟩, rfl⟩
        · rw [← hcompB, ← Polynomial.mul_comp, ← hu, Units.mul_inv, Polynomial.one_comp]
        · rw [← hcompB, ← Polynomial.mul_comp, ← hu, Units.inv_mul, Polynomial.one_comp]
  have hP_qp_irr : Irreducible (P.map (algebraMap ℚ ℚ_[ℓ.1])) := by
    rw [← hPz_map]
    exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      hPz_monic.isPrimitive).mp hPz_irr
  refine ⟨?_, ?_⟩
  · intro hu
    exact hP_qp_irr.not_isUnit (hu.map (Polynomial.mapRingHom (algebraMap ℚ ℚ_[ℓ.1])))
  · intro A B hAB
    have hmap : P.map (algebraMap ℚ ℚ_[ℓ.1]) =
        A.map (algebraMap ℚ ℚ_[ℓ.1]) * B.map (algebraMap ℚ ℚ_[ℓ.1]) := by
      rw [hAB, Polynomial.map_mul]
    rcases hP_qp_irr.isUnit_or_isUnit hmap with hA | hB
    · left
      have hA0 : A ≠ 0 := by intro h; rw [h, zero_mul] at hAB; exact hmonic.ne_zero hAB
      have hdegA : A.natDegree = 0 := by
        have := natDegree_eq_zero_of_isUnit hA
        rwa [natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[ℓ.1]).injective] at this
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hA0, hdegA]; rfl
    · right
      have hB0 : B ≠ 0 := by intro h; rw [h, mul_zero] at hAB; exact hmonic.ne_zero hAB
      have hdegB : B.natDegree = 0 := by
        have := natDegree_eq_zero_of_isUnit hB
        rwa [natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[ℓ.1]).injective] at this
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hB0, hdegB]; rfl

lemma padic_appr_nat (p : PNat) (x : ℚ_[p.1]) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ∃ a : ℕ, ‖(a : ℚ_[p.1]) - x‖ ≤ ((p.1 : ℝ)⁻¹) ^ n := by
  let xz : ℤ_[p.1] := ⟨x, hx⟩
  refine ⟨xz.appr n, ?_⟩
  have hspec := PadicInt.appr_spec n xz
  rw [Ideal.mem_span_singleton] at hspec
  rcases hspec with ⟨r, hr⟩
  have hr' : x - (xz.appr n : ℚ_[p.1]) = (p.1 : ℚ_[p.1]) ^ n * (r : ℚ_[p.1]) := by
    have h1 := congrArg (fun z : ℤ_[p.1] => (z : ℚ_[p.1])) hr
    rw [PadicInt.coe_sub, PadicInt.coe_natCast, PadicInt.coe_mul, PadicInt.coe_pow,
        PadicInt.coe_natCast] at h1
    exact h1
  rw [norm_sub_rev, hr', norm_mul, norm_pow, Padic.norm_p]
  have hr1 : ‖(r : ℚ_[p.1])‖ ≤ 1 := PadicInt.norm_le_one r
  simpa using mul_le_mul_of_nonneg_left hr1 (by positivity : (0 : ℝ) ≤ ((p.1 : ℝ)⁻¹) ^ n)

lemma padic_norm_int_le_of_dvd (p : PNat) {n : ℕ} {z : ℤ} (h : (p.1 : ℤ) ^ n ∣ z) :
    ‖(z : ℚ_[p.1])‖ ≤ ((p.1 : ℝ)⁻¹) ^ n := by
  rcases h with ⟨k, rfl⟩
  push_cast
  rw [norm_mul, norm_pow, Padic.norm_p]
  have hk : ‖(k : ℚ_[p.1])‖ ≤ 1 := by
    change ‖((k : ℤ_[p.1]) : ℚ_[p.1])‖ ≤ 1
    exact PadicInt.norm_le_one _
  simpa using mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ ((p.1 : ℝ)⁻¹) ^ n)

lemma pnorm_nat1 (p : PNat) {b : ℕ} (hb : ¬ p.1 ∣ b) :
    ‖(b : ℚ_[p.1])‖ = 1 := by
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero _)
  have hb' : (b : ℚ_[p.1]) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  rw [Padic.norm_eq_zpow_neg_valuation hb', Padic.valuation_natCast,
      padicValNat.eq_zero_of_not_dvd hb]
  simp

lemma exists_nat_modEq_finset (S : Finset PNat) (ℓ : PNat) (hℓS : ℓ ∉ S)
    (modS : PNat → ℕ) (targetS : PNat → ℕ) (targetL : ℕ) :
    ∃ x0 : ℕ, x0 ≡ targetL [MOD ℓ.1 ^ 2] ∧
      ∀ p ∈ S, x0 ≡ targetS p [MOD p.1 ^ modS p] := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨targetL, Nat.ModEq.refl _, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert p S' hpS' ih =>
    have hℓS' : ℓ ∉ S' := fun h => hℓS (Finset.mem_insert_of_mem h)
    have hpℓ : p ≠ ℓ := fun h => hℓS (h ▸ Finset.mem_insert_self p S')
    obtain ⟨x0', hxL', hxS'⟩ := ih hℓS'
    let M' : ℕ := ℓ.1 ^ 2 * ∏ q ∈ S', q.1 ^ modS q
    have hcop : Nat.Coprime (p.1 ^ modS p) M' := by
      refine Nat.Coprime.pow_left _ ?_
      refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.Coprime.pow_right _ ?_
        exact (p.2.coprime_iff_not_dvd.mpr fun hd =>
          hpℓ (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 ℓ.2).mp hd)))
      · refine Nat.Coprime.prod_right fun q hq => ?_
        refine Nat.Coprime.pow_right _ ?_
        have hpq : p ≠ q := fun h => hpS' (h ▸ hq)
        exact p.2.coprime_iff_not_dvd.mpr fun hd =>
          hpq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp hd))
    let k := Nat.chineseRemainder hcop (targetS p) x0'
    refine ⟨k.val, ?_, ?_⟩
    · have hk2 : k.val ≡ x0' [MOD M'] := k.property.2
      exact (hk2.of_dvd (dvd_mul_right _ _)).trans hxL'
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact k.property.1
      · have hk2 : k.val ≡ x0' [MOD M'] := k.property.2
        have hdvd : q.1 ^ modS q ∣ M' :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq') _
        exact (hk2.of_dvd hdvd).trans (hxS' q hq')

lemma padic_int_dvd_of_norm_lt_one (p : PNat) {z : ℤ} (hz : ‖(z : ℚ_[p.1])‖ < 1) :
    (p.1 : ℤ) ∣ z := by
  by_contra hndvd
  have h1 : ‖(z : ℚ_[p.1])‖ = 1 := by
    have hz0 : z ≠ 0 := fun h => hndvd (h ▸ dvd_zero _)
    have hz' : (z : ℚ_[p.1]) ≠ 0 := Int.cast_ne_zero.mpr hz0
    rw [Padic.norm_eq_zpow_neg_valuation hz', Padic.valuation_intCast]
    have hndvd' : ¬ p.1 ∣ z.natAbs := fun h => hndvd (Int.natCast_dvd.mpr h)
    have h0 : padicValInt p.1 z = 0 := by
      simp [padicValInt, padicValNat.eq_zero_of_not_dvd hndvd']
    rw [h0]; simp
  linarith

lemma padic_poly_norm_sub_lt_one_comp_add_one (ℓ : PNat) (P Q : ℚ[X])
    (h : ∀ j, ‖((P.coeff j : ℚ) : ℚ_[ℓ.1]) - ((Q.coeff j : ℚ) : ℚ_[ℓ.1])‖ < 1) :
    ∀ j, ‖(((P.comp (X + 1)).coeff j : ℚ) : ℚ_[ℓ.1]) -
        (((Q.comp (X + 1)).coeff j : ℚ) : ℚ_[ℓ.1])‖ < 1 := by
  let R : ℚ[X] := P - Q
  have hR : ∀ j, ‖(R.coeff j : ℚ_[ℓ.1])‖ < 1 := by
    intro j
    simpa [R, coeff_sub] using h j
  have hcomp : P.comp (X + 1) - Q.comp (X + 1) = R.comp (X + 1) := by
    simp [R, Polynomial.sub_comp]
  intro j
  have hsub : (((P.comp (X + 1)).coeff j : ℚ) : ℚ_[ℓ.1]) -
      (((Q.comp (X + 1)).coeff j : ℚ) : ℚ_[ℓ.1]) =
      (((R.comp (X + 1)).coeff j : ℚ) : ℚ_[ℓ.1]) := by
    rw [← Rat.cast_sub, ← coeff_sub, hcomp]
  rw [hsub]
  have hRcomp : R.comp (X + 1) = ∑ i ∈ Finset.range (R.natDegree + 1),
      C (R.coeff i) * (X + 1) ^ i := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow R]
    simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.pow_comp]
  rw [hRcomp, Polynomial.finsetSum_coeff]
  push_cast
  have hsum_lt : ∀ (s : Finset ℕ) (f : ℕ → ℚ_[ℓ.1]), (∀ i ∈ s, ‖f i‖ < 1) → ‖∑ i ∈ s, f i‖ < 1 := by
    intro s f hf
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      exact (Padic.nonarchimedean _ _).trans_lt
        (max_lt (hf a (Finset.mem_insert_self a s'))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  refine hsum_lt _ _ fun i _ => ?_
  rw [coeff_C_mul, Rat.cast_mul, norm_mul]
  have hbin : ‖((((X + 1 : ℚ[X]) ^ i).coeff j : ℚ) : ℚ_[ℓ.1])‖ ≤ 1 := by
    have hcoeff : ((X + 1 : ℚ[X]) ^ i).coeff j = ((i.choose j : ℕ) : ℚ) := by
      have h1 : (X + 1 : ℚ[X]) ^ i = ∑ k ∈ Finset.range (i + 1),
          C ((i.choose k : ℕ) : ℚ) * X ^ k := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [mul_comm]
      rw [h1, Polynomial.finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      by_cases hji : j ∈ Finset.range (i + 1)
      · simp [hji]
      · simp only [hji, ↓reduceIte]
        rw [Finset.mem_range] at hji
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [hcoeff]
    change ‖((((i.choose j : ℕ) : ℤ_[ℓ.1]) : ℚ_[ℓ.1]))‖ ≤ 1
    exact PadicInt.norm_le_one _
  calc ‖(R.coeff i : ℚ_[ℓ.1])‖ * ‖((((X + 1 : ℚ[X]) ^ i).coeff j : ℚ) : ℚ_[ℓ.1])‖
      ≤ ‖(R.coeff i : ℚ_[ℓ.1])‖ * 1 := mul_le_mul_of_nonneg_left hbin (norm_nonneg _)
    _ = ‖(R.coeff i : ℚ_[ℓ.1])‖ := mul_one _
    _ < 1 := hR i

noncomputable def mkMon (d : ℕ) (c : Fin (d - 1) → ℚ) (c0 : ℚ) : ℚ[X] :=
  X ^ d + (∑ j : Fin (d - 1), C (c j) * X ^ (j.1 + 1)) + C c0

lemma mkMonicPoly_props {d : ℕ} (hd : 2 ≤ d) (c : Fin (d - 1) → ℚ) (c0 : ℚ) :
    let P := mkMon d c c0
    P.Monic ∧ P.natDegree = d ∧ P.coeff 0 = c0 ∧
    (∀ j : Fin (d - 1), P.coeff (j.1 + 1) = c j) ∧
    P.eval 1 = 1 + (∑ j : Fin (d - 1), c j) + c0 := by
  dsimp only
  let P := mkMon d c c0
  have hrem_deg : ((∑ j : Fin (d - 1), C (c j) * X ^ (j.1 + 1)) + C c0).natDegree < d := by
    have hsum_le : (∑ j : Fin (d - 1), C (c j) * X ^ (j.1 + 1)).natDegree < d := by
      refine (natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun j _ => ?_⟩
      exact ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])).trans_lt (by omega)
    calc ((∑ j : Fin (d - 1), C (c j) * X ^ (j.1 + 1)) + C c0).natDegree
        ≤ max (∑ j : Fin (d - 1), C (c j) * X ^ (j.1 + 1)).natDegree (C c0).natDegree :=
          natDegree_add_le _ _
      _ < d := max_lt hsum_le (by simp; omega)
  have hP_eq : P = X ^ d + ((∑ j : Fin (d - 1), C (c j) * X ^ (j.1 + 1)) + C c0) := by
    simp [P, mkMon, add_assoc]
  have hP_monic : P.Monic := by
    rw [hP_eq]
    refine (monic_X_pow d).add_of_left ?_
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hrem_deg)
  have hP_deg : P.natDegree = d := by
    rw [hP_eq, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow d
    · rw [natDegree_X_pow]; exact hrem_deg
  have hP_coeff0 : P.coeff 0 = c0 := by
    have hd0 : (0 : ℕ) ≠ d := by omega
    simp [P, mkMon, coeff_X_pow, hd0]
  have hP_coeff_mid : ∀ j : Fin (d - 1), P.coeff (j.1 + 1) = c j := by
    intro j
    have hjd : j.1 + 1 ≠ d := by omega
    have hj0 : j.1 + 1 ≠ 0 := by omega
    simp only [P, mkMon, coeff_add, coeff_X_pow, hjd, ↓reduceIte, zero_add,
      Polynomial.finsetSum_coeff, coeff_C_mul, coeff_C, hj0, add_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hP_eval1 : P.eval 1 = 1 + (∑ j : Fin (d - 1), c j) + c0 := by
    simp [P, mkMon, Polynomial.eval_finsetSum]
  exact ⟨hP_monic, hP_deg, hP_coeff0, hP_coeff_mid, hP_eval1⟩

lemma eisenstein_targets_at_prime (ℓ : PNat) {d : ℕ} (hd : 2 ≤ d) (c0 : ℚ)
    (hc0_int : ‖(c0 : ℚ_[ℓ.1])‖ ≤ 1)
    (hc0_mod : ‖(c0 : ℚ_[ℓ.1]) - (-1 : ℚ_[ℓ.1]) ^ d‖ < 1) :
    ∃ (c0_nat : ℕ) (r1 : Fin (d - 1) → ℤ),
      ‖(c0_nat : ℚ_[ℓ.1]) - (c0 : ℚ_[ℓ.1])‖ ≤ ((ℓ.1 : ℝ)⁻¹) ^ 2 ∧
      (∀ j : Fin (d - 1), (ℓ.1 : ℤ) ∣ r1 j - ((X - 1 : ℤ[X]) ^ d).coeff (j.1 + 1)) ∧
      1 + (∑ j : Fin (d - 1), r1 j) + (c0_nat : ℤ) = (ℓ.1 : ℤ) := by
  obtain ⟨c0_nat, hc0_nat⟩ := padic_appr_nat ℓ (c0 : ℚ_[ℓ.1]) hc0_int 2
  let R0 : ℤ[X] := (X - 1 : ℤ[X]) ^ d
  let r0 : Fin (d - 1) → ℤ := fun j => R0.coeff (j.1 + 1)
  have hR0_sum : 1 + (∑ j : Fin (d - 1), r0 j) + (-1 : ℤ) ^ d = 0 := by
    have hev : R0.eval 1 = 0 := by simp [R0, zero_pow (by omega : d ≠ 0)]
    have hXsub1 : (X - 1 : ℤ[X]) = X - C (1 : ℤ) := by simp
    have hdegR0 : R0.natDegree = d := by
      dsimp [R0]; rw [hXsub1, natDegree_pow, natDegree_X_sub_C, mul_one]
    have hcoeff0 : R0.coeff 0 = (-1 : ℤ) ^ d := by rw [coeff_zero_eq_eval_zero]; simp [R0]
    have hcoeffd : R0.coeff d = 1 := by
      have hlc : R0.coeff R0.natDegree = 1 := by
        dsimp [R0]; rw [hXsub1]; exact ((monic_X_sub_C (1 : ℤ)).pow d).leadingCoeff
      rwa [hdegR0] at hlc
    have hexp : R0.eval 1 = ∑ i ∈ Finset.range (d + 1), R0.coeff i := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt hdegR0 (Nat.lt_succ_self d))]; simp
    have hmid : ∑ i ∈ Finset.range (d - 1), R0.coeff (i + 1) = ∑ j : Fin (d - 1), r0 j := by
      rw [← Fin.sum_univ_eq_sum_range]
    have hd1 : d = (d - 1) + 1 := by omega
    have hsum' : ∑ i ∈ Finset.range d, R0.coeff i =
        (∑ j : Fin (d - 1), r0 j) + (-1 : ℤ) ^ d := by
      conv_lhs => rw [hd1]
      rw [Finset.sum_range_succ', hcoeff0, hmid]
    rw [hev] at hexp
    rw [Finset.sum_range_succ, hcoeffd, hsum'] at hexp
    linarith
  have hc0_diff_lt : ‖(((c0_nat : ℤ) - (-1 : ℤ) ^ d : ℤ) : ℚ_[ℓ.1])‖ < 1 := by
    have hsplit : (((c0_nat : ℤ) - (-1 : ℤ) ^ d : ℤ) : ℚ_[ℓ.1]) =
        ((c0_nat : ℚ_[ℓ.1]) - (c0 : ℚ_[ℓ.1])) + ((c0 : ℚ_[ℓ.1]) - (-1 : ℚ_[ℓ.1]) ^ d) := by
      push_cast; ring
    rw [hsplit]
    have hp1 : (1 : ℝ) < (ℓ.1 : ℝ) := by exact_mod_cast ℓ.2.one_lt
    have hlt2 : ((ℓ.1 : ℝ)⁻¹) ^ 2 < 1 :=
      pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) (by decide)
    exact (Padic.nonarchimedean _ _).trans_lt (max_lt (hc0_nat.trans_lt hlt2) hc0_mod)
  obtain ⟨s, hs⟩ := padic_int_dvd_of_norm_lt_one ℓ hc0_diff_lt
  let r1 : Fin (d - 1) → ℤ := fun j => if j.1 = 0 then r0 j + (1 - s) * (ℓ.1 : ℤ) else r0 j
  refine ⟨c0_nat, r1, hc0_nat, ?_, ?_⟩
  · intro j; dsimp [r1, r0]; split_ifs
    · refine ⟨1 - s, by ring⟩
    · exact ⟨0, by ring⟩
  · have hsum_diff : (∑ j : Fin (d - 1), r1 j) - (∑ j : Fin (d - 1), r0 j) =
        (1 - s) * (ℓ.1 : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin (d - 1), r1 j - r0 j =
          if j = ⟨0, by omega⟩ then (1 - s) * (ℓ.1 : ℤ) else 0 := by
        intro j
        by_cases h0 : j.1 = 0
        · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
          simp [r1, hj]
        · have hj : j ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
          simp [r1, h0, hj]
      simp [hterm]
    linarith

lemma eisenstein_of_approx_targets (ℓ : PNat) {d : ℕ} (hd : 2 ≤ d)
    (c : Fin (d - 1) → ℚ) (c0 : ℚ) (c0_nat : ℕ) (r1 : Fin (d - 1) → ℤ)
    (hc0_mod : ‖(c0 : ℚ_[ℓ.1]) - (-1 : ℚ_[ℓ.1]) ^ d‖ < 1)
    (hc0_nat : ‖(c0_nat : ℚ_[ℓ.1]) - (c0 : ℚ_[ℓ.1])‖ ≤ ((ℓ.1 : ℝ)⁻¹) ^ 2)
    (hr1_mod : ∀ j : Fin (d - 1), (ℓ.1 : ℤ) ∣ r1 j - ((X - 1 : ℤ[X]) ^ d).coeff (j.1 + 1))
    (hr1_sum : 1 + (∑ j : Fin (d - 1), r1 j) + (c0_nat : ℤ) = (ℓ.1 : ℤ))
    (hc_approx : ∀ j : Fin (d - 1), ‖(c j : ℚ_[ℓ.1]) - (r1 j : ℚ_[ℓ.1])‖ ≤ ((ℓ.1 : ℝ)⁻¹) ^ 2)
    (hP_int_L : ∀ i, ‖((mkMon d c c0).coeff i : ℚ_[ℓ.1])‖ ≤ 1) :
    (∀ j < d, ‖((((mkMon d c c0).comp (X + 1)).coeff j : ℚ) : ℚ_[ℓ.1])‖ < 1) ∧
    Irreducible (mkMon d c c0) := by
  obtain ⟨hP_monic, hP_deg, hP_coeff0, hP_coeff_mid, hP_eval1_eq⟩ := mkMonicPoly_props hd c c0
  let P := mkMon d c c0
  let R0 : ℤ[X] := (X - 1 : ℤ[X]) ^ d
  have hp1L : (1 : ℝ) < (ℓ.1 : ℝ) := by exact_mod_cast ℓ.2.one_lt
  have hlt1L : (ℓ.1 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1L
  have hlt2L : ((ℓ.1 : ℝ)⁻¹) ^ 2 < 1 := pow_lt_one₀ (by positivity) hlt1L (by decide)
  have hXsub1 : (X - 1 : ℤ[X]) = X - C (1 : ℤ) := by simp
  have hdegR0 : R0.natDegree = d := by
    dsimp [R0]; rw [hXsub1, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hP_low : ∀ j < d, ‖(((P.comp (X + 1)).coeff j : ℚ) : ℚ_[ℓ.1])‖ < 1 := by
    have hcoeff_diff : ∀ i, ‖((P.coeff i : ℚ) : ℚ_[ℓ.1]) -
        ((((X - 1 : ℚ[X]) ^ d).coeff i : ℚ) : ℚ_[ℓ.1])‖ < 1 := by
      intro i
      have hQ_coeff : ((X - 1 : ℚ[X]) ^ d).coeff i = ((R0.coeff i : ℤ) : ℚ) := by
        have hmap : R0.map (algebraMap ℤ ℚ) = (X - 1 : ℚ[X]) ^ d := by simp [R0]
        rw [← hmap, coeff_map]; rfl
      rw [hQ_coeff]
      by_cases hi0 : i = 0
      · rw [hi0, hP_coeff0]
        have hR00 : R0.coeff 0 = (-1 : ℤ) ^ d := by rw [coeff_zero_eq_eval_zero]; simp [R0]
        rw [hR00]; simpa using hc0_mod
      · by_cases hid : i < d
        · let j : Fin (d - 1) := ⟨i - 1, by omega⟩
          have heq : i = j.1 + 1 := by dsimp [j]; omega
          rw [heq, hP_coeff_mid j]
          have htri : (c j : ℚ_[ℓ.1]) - ((R0.coeff (j.1 + 1) : ℤ) : ℚ_[ℓ.1]) =
              ((c j : ℚ_[ℓ.1]) - (r1 j : ℚ_[ℓ.1])) +
              ((r1 j - R0.coeff (j.1 + 1) : ℤ) : ℚ_[ℓ.1]) := by push_cast; ring
          have hdvd1 : ((ℓ.1 : ℤ) ^ 1) ∣ (r1 j - R0.coeff (j.1 + 1)) := by
            rw [pow_one]; exact hr1_mod j
          have h1 : ‖((r1 j - R0.coeff (j.1 + 1) : ℤ) : ℚ_[ℓ.1])‖ ≤ (ℓ.1 : ℝ)⁻¹ := by
            simpa [pow_one] using padic_norm_int_le_of_dvd ℓ hdvd1
          rw [Rat.cast_intCast, htri]
          exact (Padic.nonarchimedean _ _).trans_lt
            (max_lt ((hc_approx j).trans_lt hlt2L) (h1.trans_lt hlt1L))
        · by_cases hieq : i = d
          · have hR0d : R0.coeff d = 1 := by
              have hlc : R0.coeff R0.natDegree = 1 := by
                dsimp [R0]; rw [hXsub1]; exact ((monic_X_sub_C (1 : ℤ)).pow d).leadingCoeff
              rwa [hdegR0] at hlc
            have hPd : P.coeff d = 1 := by
              have hlc : P.coeff P.natDegree = 1 := hP_monic.leadingCoeff
              rwa [hP_deg] at hlc
            rw [hieq, hPd, hR0d]; simp
          · rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by change (mkMon d c c0).natDegree < i; omega),
                coeff_eq_zero_of_natDegree_lt (show R0.natDegree < i by omega)]; simp
    intro j hj
    have hcomp := padic_poly_norm_sub_lt_one_comp_add_one ℓ P ((X - 1 : ℚ[X]) ^ d) hcoeff_diff j
    have hQcomp : ((X - 1 : ℚ[X]) ^ d).comp (X + 1) = X ^ d := by simp [Polynomial.pow_comp]
    rw [hQcomp, coeff_X_pow, if_neg (by omega)] at hcomp
    simpa using hcomp
  have hP_eval1 : ‖((P.eval 1 : ℚ) : ℚ_[ℓ.1])‖ = (ℓ.1 : ℝ)⁻¹ := by
    have hdiff : ((P.eval 1 : ℚ) : ℚ_[ℓ.1]) - (ℓ.1 : ℚ_[ℓ.1]) =
        (∑ j : Fin (d - 1), ((c j : ℚ_[ℓ.1]) - (r1 j : ℚ_[ℓ.1]))) +
        ((c0 : ℚ_[ℓ.1]) - (c0_nat : ℚ_[ℓ.1])) := by
      rw [hP_eval1_eq]
      have hsum_cast : (1 : ℚ_[ℓ.1]) + (∑ j : Fin (d - 1), (r1 j : ℚ_[ℓ.1])) + (c0_nat : ℚ_[ℓ.1]) =
          (ℓ.1 : ℚ_[ℓ.1]) := by exact_mod_cast hr1_sum
      push_cast
      rw [Finset.sum_sub_distrib]
      linear_combination hsum_cast
    have hsum_le : ∀ (s : Finset (Fin (d - 1))) (f : Fin (d - 1) → ℚ_[ℓ.1]),
        (∀ j ∈ s, ‖f j‖ ≤ ((ℓ.1 : ℝ)⁻¹) ^ 2) → ‖∑ j ∈ s, f j‖ ≤ ((ℓ.1 : ℝ)⁻¹) ^ 2 := by
      intro s f hf
      induction s using Finset.induction with
      | empty => simp
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha]
        exact (Padic.nonarchimedean _ _).trans
          (max_le (hf a (Finset.mem_insert_self a s'))
            (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))
    have hdiff_le : ‖((P.eval 1 : ℚ) : ℚ_[ℓ.1]) - (ℓ.1 : ℚ_[ℓ.1])‖ ≤ ((ℓ.1 : ℝ)⁻¹) ^ 2 := by
      rw [hdiff]
      exact (Padic.nonarchimedean _ _).trans
        (max_le (hsum_le _ _ fun j _ => hc_approx j) (by rw [norm_sub_rev]; exact hc0_nat))
    have hlt : ‖((P.eval 1 : ℚ) : ℚ_[ℓ.1]) - (ℓ.1 : ℚ_[ℓ.1])‖ < ‖(ℓ.1 : ℚ_[ℓ.1])‖ := by
      rw [Padic.norm_p]
      refine hdiff_le.trans_lt ?_
      rw [sq]
      exact mul_lt_of_lt_one_right (by positivity) hlt1L
    have heq : ((P.eval 1 : ℚ) : ℚ_[ℓ.1]) = (ℓ.1 : ℚ_[ℓ.1]) + (((P.eval 1 : ℚ) : ℚ_[ℓ.1]) - (ℓ.1 : ℚ_[ℓ.1])) := by ring
    rw [heq, pnorm_add_l hlt, Padic.norm_p]
  exact ⟨hP_low, irreducible_of_eisenstein_at_prime ℓ P hP_monic (by change 1 ≤ (mkMon d c c0).natDegree; omega)
    hP_int_L (by change ∀ j < (mkMon d c c0).natDegree, _; rwa [hP_deg]) hP_eval1⟩

lemma ratCoeffs (S : Finset PNat) (ℓ : PNat) (hℓS : ℓ ∉ S)
    (d : ℕ) (hd : 2 ≤ d) (c0 : ℚ)
    (hc0_int : ∀ q : PNat, q ∉ S → ‖(c0 : ℚ_[q.1])‖ ≤ 1)
    (hc0_mod : ‖(c0 : ℚ_[ℓ.1]) - (-1 : ℚ_[ℓ.1]) ^ d‖ < 1)
    (u : ∀ p ∈ S, Fin (d - 1) → ℚ_[p.1])
    (k : ∀ p ∈ S, ℕ)
    (m : ℕ) (G : Fin m → MvPolynomial (Fin (d - 1)) (Qbar))
    (hG : ∀ r, G r ≠ 0) :
    ∃ c : Fin (d - 1) → ℚ,
      let P : ℚ[X] := mkMon d c c0
      P.Monic ∧ P.natDegree = d ∧ P.coeff 0 = c0 ∧
      (∀ j : Fin (d - 1), P.coeff (j.1 + 1) = c j) ∧
      (∀ q : PNat, q ∉ S → ∀ j, ‖(P.coeff j : ℚ_[q.1])‖ ≤ 1) ∧
      (∀ (p : PNat) (hp : p ∈ S) (j : Fin (d - 1)),
        ‖(c j : ℚ_[p.1]) - u p hp j‖ ≤ ((p.1 : ℝ)⁻¹) ^ (k p hp)) ∧
      (∀ j < d, ‖(((P.comp (X + 1)).coeff j : ℚ) : ℚ_[ℓ.1])‖ < 1) ∧
      Irreducible P ∧
      (∀ r : Fin m, MvPolynomial.eval (fun j => algebraMap ℚ (Qbar) (c j)) (G r) ≠ 0) := by
  classical
  have hex_e : ∀ p : PNat, ∃ e : ℕ, ∀ hp : p ∈ S, ∀ j : Fin (d - 1),
      ‖(p.1 : ℚ_[p.1]) ^ e * u p hp j‖ ≤ 1 := by
    intro p
    by_cases hp : p ∈ S
    · let e : ℕ := Finset.univ.sup fun j : Fin (d - 1) => (-(u p hp j).valuation).toNat
      refine ⟨e, fun hp' j => ?_⟩
      by_cases hu0 : u p hp' j = 0
      · simp [hu0]
      · rw [Padic.norm_le_one_iff_val_nonneg,
            Padic.valuation_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)) hu0,
            Padic.valuation_pow, Padic.valuation_p]
        have hle : (-(u p hp' j).valuation).toNat ≤ e :=
          Finset.le_sup (f := fun j : Fin (d - 1) => (-(u p hp j).valuation).toNat) (Finset.mem_univ j)
        omega
    · exact ⟨0, fun hp' => absurd hp' hp⟩
  choose e he using hex_e
  let b : ℕ := ∏ p ∈ S, p.1 ^ e p
  have hb_pos : 0 < b := Finset.prod_pos fun p _ => pow_pos p.2.pos _
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have hb_ndvd : ∀ q : PNat, q ∉ S → ¬ q.1 ∣ b := by
    intro q hq hdvd
    rw [Prime.dvd_finsetProd_iff q.2.prime] at hdvd
    rcases hdvd with ⟨p, hpS, hqp⟩
    have : q = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).mp (q.2.dvd_of_dvd_pow hqp))
    exact hq (this ▸ hpS)
  have hb_norm_out : ∀ q : PNat, q ∉ S → ‖(b : ℚ_[q.1])‖ = 1 :=
    fun q hq => pnorm_nat1 q (hb_ndvd q hq)
  have hb_norm_in : ∀ p ∈ S, ‖(b : ℚ_[p.1])‖ = ((p.1 : ℝ)⁻¹) ^ e p := by
    intro p hpS
    have hsplit : b = p.1 ^ e p * ∏ q ∈ S.erase p, q.1 ^ e q :=
      (Finset.mul_prod_erase S (fun q => q.1 ^ e q) hpS).symm
    have hndvd : ¬ p.1 ∣ ∏ q ∈ S.erase p, q.1 ^ e q := by
      intro hdvd
      rw [Prime.dvd_finsetProd_iff p.2.prime] at hdvd
      rcases hdvd with ⟨q, hq, hpq⟩
      have := (Nat.prime_dvd_prime_iff_eq p.2 q.2).mp (p.2.dvd_of_dvd_pow hpq)
      exact (Finset.mem_erase.mp hq).1 (Subtype.ext this).symm
    rw [hsplit, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p,
        pnorm_nat1 p hndvd, mul_one]
  have hex_ap : ∀ p : PNat, ∀ j : Fin (d - 1),
      ∃ a : ℕ, ∀ hp : p ∈ S,
        ‖(a : ℚ_[p.1]) - (b : ℚ_[p.1]) * u p hp j‖ ≤ ((p.1 : ℝ)⁻¹) ^ (k p hp + e p) := by
    intro p j
    by_cases hp : p ∈ S
    · have hbu : ‖(b : ℚ_[p.1]) * u p hp j‖ ≤ 1 := by
        have hsplit : b = p.1 ^ e p * ∏ q ∈ S.erase p, q.1 ^ e q :=
          (Finset.mul_prod_erase S (fun q => q.1 ^ e q) hp).symm
        rw [hsplit, Nat.cast_mul, Nat.cast_pow, mul_comm ((p.1 : ℚ_[p.1]) ^ e p), mul_assoc, norm_mul]
        have h1 : ‖((∏ q ∈ S.erase p, q.1 ^ e q : ℕ) : ℚ_[p.1])‖ ≤ 1 := by
          change ‖(((∏ q ∈ S.erase p, q.1 ^ e q : ℕ) : ℤ_[p.1]) : ℚ_[p.1])‖ ≤ 1
          exact PadicInt.norm_le_one _
        calc _ ≤ 1 * 1 := mul_le_mul h1 (he p hp j) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      obtain ⟨a, ha⟩ := padic_appr_nat p ((b : ℚ_[p.1]) * u p hp j) hbu (k p hp + e p)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hp' => absurd hp' hp⟩
  choose aS haS using hex_ap
  obtain ⟨c0_nat, r1, hc0_nat, hr1_mod, hr1_sum⟩ :=
    eisenstein_targets_at_prime ℓ hd c0 (hc0_int ℓ hℓS) hc0_mod
  let targetL : Fin (d - 1) → ℕ := fun j => (((b : ℤ) * r1 j) % ((ℓ.1 ^ 2 : ℕ) : ℤ)).toNat
  have htargetL_mod : ∀ j : Fin (d - 1), ((ℓ.1 : ℤ) ^ 2) ∣ ((targetL j : ℤ) - (b : ℤ) * r1 j) := by
    intro j
    have hm_pos : (0 : ℤ) < ((ℓ.1 ^ 2 : ℕ) : ℤ) := by exact_mod_cast pow_pos ℓ.2.pos 2
    have hval : (targetL j : ℤ) = ((b : ℤ) * r1 j) % ((ℓ.1 ^ 2 : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hm_pos.ne')
    rw [hval]
    have hdiv := Int.emod_add_mul_ediv ((b : ℤ) * r1 j) ((ℓ.1 ^ 2 : ℕ) : ℤ)
    refine ⟨-((b : ℤ) * r1 j / ((ℓ.1 ^ 2 : ℕ) : ℤ)), ?_⟩
    push_cast at hdiv ⊢; linarith
  let modS : PNat → ℕ := fun p => if hp : p ∈ S then k p hp + e p else 0
  have hex_x0 : ∀ j : Fin (d - 1), ∃ x0 : ℕ,
      x0 ≡ targetL j [MOD ℓ.1 ^ 2] ∧ ∀ p ∈ S, x0 ≡ aS p j [MOD p.1 ^ modS p] :=
    fun j => exists_nat_modEq_finset S ℓ hℓS modS (fun p => aS p j) (targetL j)
  choose x0 hx0L hx0S using hex_x0
  let M : ℕ := ℓ.1 ^ 2 * ∏ p ∈ S, p.1 ^ modS p
  have hM_pos : 0 < M := mul_pos (pow_pos ℓ.2.pos 2) (Finset.prod_pos fun p _ => pow_pos p.2.pos _)
  let K := Qbar
  let Gprod : MvPolynomial (Fin (d - 1)) K := ∏ r : Fin m, G r
  have hGprod : Gprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => hG r
  let valMap : Fin (d - 1) → ℕ → ℚ := fun j t => ((x0 j + M * t : ℕ) : ℚ) / (b : ℚ)
  let sets : Fin (d - 1) → Set K := fun j => Set.range (fun t : ℕ => algebraMap ℚ K (valMap j t))
  have hsets_inf : ∀ j : Fin (d - 1), (sets j).Infinite := by
    intro j
    refine Set.infinite_range_of_injective fun t1 t2 ht => ?_
    have hq : valMap j t1 = valMap j t2 := (algebraMap ℚ K).injective ht
    have hnum : ((x0 j + M * t1 : ℕ) : ℚ) = ((x0 j + M * t2 : ℕ) : ℚ) := (div_left_inj' hb_ne).mp hq
    exact Nat.eq_of_mul_eq_mul_left hM_pos (Nat.add_left_cancel (Nat.cast_injective hnum))
  obtain ⟨cK, hcK_mem, hcK_ne⟩ := mvPolynomial_ne_zero_on_infinite_prod Gprod hGprod sets hsets_inf
  have hex_t : ∀ j : Fin (d - 1), ∃ t : ℕ, algebraMap ℚ K (valMap j t) = cK j := fun j => hcK_mem j
  choose t ht using hex_t
  let c : Fin (d - 1) → ℚ := fun j => valMap j (t j)
  refine ⟨c, ?_⟩
  dsimp only
  obtain ⟨hP_monic, hP_deg, hP_coeff0, hP_coeff_mid, _⟩ := mkMonicPoly_props hd c c0
  have hP_int : ∀ q : PNat, q ∉ S → ∀ i, ‖((mkMon d c c0).coeff i : ℚ_[q.1])‖ ≤ 1 := by
    intro q hq i
    by_cases hi0 : i = 0
    · rw [hi0, hP_coeff0]; exact hc0_int q hq
    · by_cases hid : i < d
      · let j : Fin (d - 1) := ⟨i - 1, by omega⟩
        have heq : i = j.1 + 1 := by dsimp [j]; omega
        rw [heq, hP_coeff_mid j]
        dsimp [c, valMap]
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, norm_div, hb_norm_out q hq, div_one]
        change ‖(((x0 j + M * t j : ℕ) : ℤ_[q.1]) : ℚ_[q.1])‖ ≤ 1
        exact PadicInt.norm_le_one _
      · by_cases hieq : i = d
        · have hPd : (mkMon d c c0).coeff d = 1 := by
            have hlc : (mkMon d c c0).coeff (mkMon d c c0).natDegree = 1 := hP_monic.leadingCoeff
            rwa [hP_deg] at hlc
          rw [hieq, hPd]; simp
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hc_approx_S : ∀ (p : PNat) (hp : p ∈ S) (j : Fin (d - 1)),
      ‖(c j : ℚ_[p.1]) - u p hp j‖ ≤ ((p.1 : ℝ)⁻¹) ^ (k p hp) := by
    intro p hp j
    have hmod_eq : modS p = k p hp + e p := dif_pos hp
    have hdvd_M : p.1 ^ (k p hp + e p) ∣ M :=
      hmod_eq ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _
    have hmodeq : x0 j + M * t j ≡ aS p j [MOD p.1 ^ (k p hp + e p)] := by
      have h1 : x0 j + M * t j ≡ x0 j + 0 [MOD p.1 ^ (k p hp + e p)] :=
        Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdvd_M _))
      rw [add_zero] at h1
      exact h1.trans (hmod_eq ▸ hx0S j p hp)
    have hdvd_diff : ((p.1 : ℤ) ^ (k p hp + e p)) ∣ ((x0 j + M * t j : ℕ) : ℤ) - (aS p j : ℤ) := by
      exact_mod_cast (Int.natCast_modEq_iff.mpr hmodeq).symm.dvd
    have hnorm1 : ‖(((x0 j + M * t j : ℕ) : ℚ_[p.1]) - (aS p j : ℚ_[p.1]))‖ ≤
        ((p.1 : ℝ)⁻¹) ^ (k p hp + e p) := by simpa using padic_norm_int_le_of_dvd p hdvd_diff
    have hnorm2 : ‖((x0 j + M * t j : ℕ) : ℚ_[p.1]) - (b : ℚ_[p.1]) * u p hp j‖ ≤
        ((p.1 : ℝ)⁻¹) ^ (k p hp + e p) := by
      have htri : ((x0 j + M * t j : ℕ) : ℚ_[p.1]) - (b : ℚ_[p.1]) * u p hp j =
          (((x0 j + M * t j : ℕ) : ℚ_[p.1]) - (aS p j : ℚ_[p.1])) +
          ((aS p j : ℚ_[p.1]) - (b : ℚ_[p.1]) * u p hp j) := by ring
      rw [htri]
      exact (Padic.nonarchimedean _ _).trans (max_le hnorm1 (haS p j hp))
    have hdiv_eq : (c j : ℚ_[p.1]) - u p hp j =
        (((x0 j + M * t j : ℕ) : ℚ_[p.1]) - (b : ℚ_[p.1]) * u p hp j) / (b : ℚ_[p.1]) := by
      dsimp [c, valMap]
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      field_simp [Nat.cast_ne_zero.mpr hb_pos.ne']
    rw [hdiv_eq, norm_div, hb_norm_in p hp, pow_add] at *
    have hpos : (0 : ℝ) < ((p.1 : ℝ)⁻¹) ^ e p := pow_pos (inv_pos.mpr (by exact_mod_cast p.2.pos)) _
    exact (div_le_iff₀ hpos).mpr hnorm2
  have hc_approx_L : ∀ j : Fin (d - 1),
      ‖(c j : ℚ_[ℓ.1]) - (r1 j : ℚ_[ℓ.1])‖ ≤ ((ℓ.1 : ℝ)⁻¹) ^ 2 := by
    intro j
    have hdvd_M : ℓ.1 ^ 2 ∣ M := dvd_mul_right _ _
    have hmodeq : x0 j + M * t j ≡ targetL j [MOD ℓ.1 ^ 2] := by
      have h1 : x0 j + M * t j ≡ x0 j + 0 [MOD ℓ.1 ^ 2] :=
        Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdvd_M _))
      rw [add_zero] at h1
      exact h1.trans (hx0L j)
    have hdvd1 : ((ℓ.1 : ℤ) ^ 2) ∣ ((x0 j + M * t j : ℕ) : ℤ) - (targetL j : ℤ) := by
      exact_mod_cast (Int.natCast_modEq_iff.mpr hmodeq).symm.dvd
    have hdvd2 : ((ℓ.1 : ℤ) ^ 2) ∣ ((x0 j + M * t j : ℕ) : ℤ) - (b : ℤ) * r1 j := by
      have : ((x0 j + M * t j : ℕ) : ℤ) - (b : ℤ) * r1 j =
          (((x0 j + M * t j : ℕ) : ℤ) - (targetL j : ℤ)) +
          ((targetL j : ℤ) - (b : ℤ) * r1 j) := by ring
      rw [this]; exact dvd_add hdvd1 (htargetL_mod j)
    have hnorm_num : ‖(((x0 j + M * t j : ℕ) : ℚ_[ℓ.1]) - (b : ℚ_[ℓ.1]) * (r1 j : ℚ_[ℓ.1]))‖ ≤
        ((ℓ.1 : ℝ)⁻¹) ^ 2 := by simpa using padic_norm_int_le_of_dvd ℓ hdvd2
    have hdiv_eq : (c j : ℚ_[ℓ.1]) - (r1 j : ℚ_[ℓ.1]) =
        (((x0 j + M * t j : ℕ) : ℚ_[ℓ.1]) - (b : ℚ_[ℓ.1]) * (r1 j : ℚ_[ℓ.1])) / (b : ℚ_[ℓ.1]) := by
      dsimp [c, valMap]
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      field_simp [Nat.cast_ne_zero.mpr hb_pos.ne']
    rw [hdiv_eq, norm_div, hb_norm_out ℓ hℓS, div_one]
    exact hnorm_num
  obtain ⟨hP_low, hP_irr⟩ := eisenstein_of_approx_targets ℓ hd c c0 c0_nat r1
    hc0_mod hc0_nat hr1_mod hr1_sum hc_approx_L (hP_int ℓ hℓS)
  have hG_ne : ∀ r : Fin m,
      MvPolynomial.eval (fun j => algebraMap ℚ K (c j)) (G r) ≠ 0 := by
    have heq_c : (fun j => algebraMap ℚ K (c j)) = cK := funext fun j => ht j
    rw [heq_c]
    intro r hr
    apply hcK_ne
    dsimp [Gprod]
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) hr
  exact ⟨hP_monic, hP_deg, hP_coeff0, hP_coeff_mid, hP_int, hc_approx_S, hP_low, hP_irr, hG_ne⟩

/-! ### Part 3: Prescribed Valuations, `A_s` Membership, Guard Residues, and Stagewise Construction -/

def bIdx : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * n + 1

def qIdx (n : ℕ) : ℕ := 2 * n + 2

def pVal (i j : ℕ) : ℕ :=
  if i = 0 then (if j = 0 then 3 else 0)
  else if i % 2 = 1 then (if j = i + 1 then 3 else 0)
  else
    let n := (i - 2) / 2
    if j = 2 * n then 2
    else if j = 2 * n + 1 then 1
    else if j = 2 * n + 2 then 2
    else 0

lemma prescribedVal_bIdx (n j : ℕ) :
    pVal (bIdx n) j = if j = 2 * n then 3 else 0 := by
  cases n with
  | zero => simp [bIdx, pVal]
  | succ m =>
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    simp only [bIdx, pVal, Nat.succ_ne_zero, ↓reduceIte, h2]
    have heq : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    simp [heq]

lemma prescribedVal_qIdx (n j : ℕ) :
    pVal (qIdx n) j =
      if j = 2 * n then 2 else if j = 2 * n + 1 then 1 else if j = 2 * n + 2 then 2 else 0 := by
  simp [qIdx, pVal]

lemma prescribedVal_support_bound (i j : ℕ) (h : i + 2 < j) : pVal i j = 0 := by
  unfold pVal
  by_cases h1 : i = 0
  · simp [h1, show j ≠ 0 by omega]
  · by_cases h2 : i % 2 = 1
    · simp [h1, h2, show j ≠ i + 1 by omega]
    · simp only [h1, h2, ↓reduceIte]
      have ha : j ≠ 2 * ((i - 2) / 2) := by omega
      have hb : j ≠ 2 * ((i - 2) / 2) + 1 := by omega
      have hc : j ≠ 2 * ((i - 2) / 2) + 2 := by omega
      simp [ha, hb, hc]

/-- Polynomials in `A_s = ℤ_p[p^s X] ⊆ ℚ_p[X]`. -/
def InAs (p : PNat) (s : ℕ) (P : ℚ_[p.1][X]) : Prop :=
  ∀ j : ℕ, ‖P.coeff j‖ ≤ ((p.1 : ℝ)⁻¹) ^ (s * j)

lemma inAs_zero (p : PNat) (s : ℕ) : InAs p s 0 := by
  intro j; simp

lemma inAs_one (p : PNat) (s : ℕ) : InAs p s 1 := by
  intro j
  rw [coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

lemma inAs_C (p : PNat) (s : ℕ) {c : ℚ_[p.1]} (hc : ‖c‖ ≤ 1) : InAs p s (C c) := by
  intro j
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hc
  · simp

lemma inAs_add {p : PNat} {s : ℕ} {P Q : ℚ_[p.1][X]}
    (hP : InAs p s P) (hQ : InAs p s Q) : InAs p s (P + Q) := by
  intro j
  rw [coeff_add]
  exact (Padic.nonarchimedean _ _).trans (max_le (hP j) (hQ j))

lemma inAs_sub {p : PNat} {s : ℕ} {P Q : ℚ_[p.1][X]}
    (hP : InAs p s P) (hQ : InAs p s Q) : InAs p s (P - Q) := by
  intro j
  rw [coeff_sub, sub_eq_add_neg]
  refine (Padic.nonarchimedean _ _).trans (max_le (hP j) ?_)
  rw [norm_neg]; exact hQ j

lemma inAs_mul {p : PNat} {s : ℕ} {P Q : ℚ_[p.1][X]}
    (hP : InAs p s P) (hQ : InAs p s Q) : InAs p s (P * Q) := by
  intro j
  rw [coeff_mul]
  have hsum_le : ∀ (t : Finset (ℕ × ℕ)),
      (∀ x ∈ t, ‖P.coeff x.1 * Q.coeff x.2‖ ≤ ((p.1 : ℝ)⁻¹) ^ (s * j)) →
      ‖∑ x ∈ t, P.coeff x.1 * Q.coeff x.2‖ ≤ ((p.1 : ℝ)⁻¹) ^ (s * j) := by
    intro t ht
    classical
    induction t using Finset.induction with
    | empty => simp
    | @insert a t' ha ih =>
      rw [Finset.sum_insert ha]
      exact (Padic.nonarchimedean _ _).trans
        (max_le (ht a (Finset.mem_insert_self a t')) (ih fun x hx => ht x (Finset.mem_insert_of_mem hx)))
  refine hsum_le _ fun x hx => ?_
  have hxj : x.1 + x.2 = j := by simpa using hx
  rw [norm_mul]
  calc ‖P.coeff x.1‖ * ‖Q.coeff x.2‖
      ≤ ((p.1 : ℝ)⁻¹) ^ (s * x.1) * ((p.1 : ℝ)⁻¹) ^ (s * x.2) :=
        mul_le_mul (hP x.1) (hQ x.2) (norm_nonneg _) (by positivity)
    _ = ((p.1 : ℝ)⁻¹) ^ (s * x.1 + s * x.2) := (pow_add _ _ _).symm
    _ = ((p.1 : ℝ)⁻¹) ^ (s * j) := by rw [← mul_add, hxj]

lemma inAs_pow {p : PNat} {s : ℕ} {P : ℚ_[p.1][X]} (hP : InAs p s P) (n : ℕ) :
    InAs p s (P ^ n) := by
  induction n with
  | zero => simpa using inAs_one p s
  | succ k ih => rw [pow_succ]; exact inAs_mul ih hP

lemma inAs_scaled_linear (p : PNat) (s : ℕ) {γ : ℚ_[p.1]} (hγ : ‖γ‖ ≤ 1) :
    InAs p s (C ((p.1 : ℚ_[p.1]) ^ s) * (X - C γ)) := by
  intro j
  have hexp : C ((p.1 : ℚ_[p.1]) ^ s) * (X - C γ) =
      C ((p.1 : ℚ_[p.1]) ^ s) * X - C ((p.1 : ℚ_[p.1]) ^ s * γ) := by
    rw [mul_sub, map_mul]
  rw [hexp, coeff_sub, coeff_C_mul_X, coeff_C]
  rcases j with _ | _ | j
  · simp only [zero_ne_one, ↓reduceIte, zero_sub, norm_neg, norm_mul, norm_pow,
      Padic.norm_p, mul_zero, pow_zero]
    have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
    have hps : ((p.1 : ℝ)⁻¹) ^ s ≤ 1 := pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1).le
    calc ((p.1 : ℝ)⁻¹) ^ s * ‖γ‖ ≤ 1 * 1 := mul_le_mul hps hγ (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · simp
  · simp

lemma inAs_g (p : PNat) (s : ℕ) {α β : ℚ_[p.1]} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) :
    InAs p s (C ((p.1 : ℚ_[p.1]) ^ (2 * s)) * ((X - C α) * (X - C β))) := by
  have heq : C ((p.1 : ℚ_[p.1]) ^ (2 * s)) * ((X - C α) * (X - C β)) =
      (C ((p.1 : ℚ_[p.1]) ^ s) * (X - C α)) * (C ((p.1 : ℚ_[p.1]) ^ s) * (X - C β)) := by
    rw [show 2 * s = s + s by omega, pow_add, map_mul]; ring
  rw [heq]
  exact inAs_mul (inAs_scaled_linear p s hα) (inAs_scaled_linear p s hβ)

lemma exists_pow_mul_inAs (p : PNat) (s : ℕ) (P : ℚ_[p.1][X]) :
    ∃ e : ℕ, InAs p s (C ((p.1 : ℚ_[p.1]) ^ e) * P) := by
  let e : ℕ := Finset.sup (Finset.range (P.natDegree + 1))
    fun j => s * j + (-(P.coeff j).valuation).toNat
  refine ⟨e, fun j => ?_⟩
  rw [coeff_C_mul, norm_mul, norm_pow, Padic.norm_p]
  by_cases hj : j < P.natDegree + 1
  · by_cases hc0 : P.coeff j = 0
    · simp [hc0]
    · have hle : s * j + (-(P.coeff j).valuation).toNat ≤ e :=
        Finset.le_sup (f := fun j => s * j + (-(P.coeff j).valuation).toNat) (Finset.mem_range.mpr hj)
      rw [Padic.norm_eq_zpow_neg_valuation hc0]
      have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
      have h1 : ((p.1 : ℝ)⁻¹) ^ e * (p.1 : ℝ) ^ (-(P.coeff j).valuation : ℤ) =
          (p.1 : ℝ) ^ (-(e : ℤ) - (P.coeff j).valuation) := by
        rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by positivity), sub_eq_add_neg]
      have h2 : ((p.1 : ℝ)⁻¹) ^ (s * j) = (p.1 : ℝ) ^ (-((s * j : ℕ) : ℤ)) := by
        rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      rw [h1, h2]
      exact zpow_le_zpow_right₀ hp1.le (by omega)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

lemma inAs_pow_sub_pow {p : PNat} {s k : ℕ} {f g : ℚ_[p.1][X]}
    (hf : InAs p s f) (hg : InAs p s g)
    (hdiff : ∃ r : ℚ_[p.1][X], InAs p s r ∧ g - f = C ((p.1 : ℚ_[p.1]) ^ k) * r)
    (a : ℕ) :
    ∃ u : ℚ_[p.1][X], InAs p s u ∧ g ^ a - f ^ a = C ((p.1 : ℚ_[p.1]) ^ k) * u := by
  rcases hdiff with ⟨r, hr, hgf⟩
  induction a with
  | zero => exact ⟨0, inAs_zero p s, by simp⟩
  | succ m ih =>
    rcases ih with ⟨u, hu, hmu⟩
    refine ⟨g * u + r * f ^ m, inAs_add (inAs_mul hg hu) (inAs_mul hr (inAs_pow hf m)), ?_⟩
    have hsplit : g ^ (m + 1) - f ^ (m + 1) = g * (g ^ m - f ^ m) + (g - f) * f ^ m := by ring
    rw [hsplit, hmu, hgf]; ring

/-- Choosing a guard residue `w ∈ [u, 2u]` avoiding roots mod `p` of finitely many `p`-integral
monic polynomials when `p > 2^(4 + ∑ deg)`. -/
lemma exists_guard_residue (p : PNat) (N : ℕ) (F : Fin N → ℚ[X])
    (hmonic : ∀ h, (F h).Monic)
    (hint : ∀ h j, ‖((F h).coeff j : ℚ_[p.1])‖ ≤ 1)
    (hp_big : 2 ^ (4 + ∑ h : Fin N, (F h).natDegree) < p.1) :
    ∃ w : ℕ, Nat.log 2 p.1 ≤ w ∧ w ≤ 2 * Nat.log 2 p.1 ∧ 1 < w ∧ w < p.1 ∧
      ∀ h : Fin N, ‖Polynomial.aeval (w : ℚ_[p.1]) (F h)‖ = 1 := by
  classical
  let u := Nat.log 2 p.1
  have hu_ge : 4 + ∑ h : Fin N, (F h).natDegree ≤ u :=
    Nat.le_log_of_pow_le (by decide) hp_big.le
  have h2u_lt : 2 * u < p.1 := by
    have h2u_le_pow : ∀ m : ℕ, 4 ≤ m → 2 * m < 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk : 4 ≤ k
        · have := ih hk
          rw [pow_succ]; omega
        · have hk3 : k = 3 := by omega
          subst hk3; decide
    exact lt_of_lt_of_le (h2u_le_pow u (by omega)) (Nat.pow_log_le_self 2 p.2.ne_zero)
  let coeffZ : Fin N → ℕ → ℤ_[p.1] := fun h j => ⟨((F h).coeff j : ℚ_[p.1]), hint h j⟩
  let redCoeff : Fin N → ℕ → ZMod p.1 := fun h j => PadicInt.toZMod (coeffZ h j)
  let redPoly : Fin N → Polynomial (ZMod p.1) := fun h =>
    ∑ j ∈ Finset.range ((F h).natDegree + 1), C (redCoeff h j) * X ^ j
  have hred_coeff : ∀ h j, (redPoly h).coeff j = redCoeff h j := by
    intro h j
    have h1 : (redPoly h).coeff j = if j < (F h).natDegree + 1 then redCoeff h j else 0 := by
      simp [redPoly, coeff_C_mul, coeff_X_pow]
    rw [h1]
    split_ifs with hj
    · rfl
    · symm
      have h0 : (F h).coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hz : coeffZ h j = 0 := Subtype.ext (by simp [coeffZ, h0])
      simp [redCoeff, hz]
  have hred_ne : ∀ h, redPoly h ≠ 0 := by
    intro h h0
    have hc := congrArg (fun q => q.coeff (F h).natDegree) h0
    rw [hred_coeff, coeff_zero] at hc
    have h1 : coeffZ h (F h).natDegree = 1 := by
      apply Subtype.ext
      change (((F h).coeff (F h).natDegree : ℚ) : ℚ_[p.1]) = 1
      have hlc : (F h).coeff (F h).natDegree = 1 := (hmonic h).leadingCoeff
      rw [hlc]; simp
    have h1' : redCoeff h (F h).natDegree = 1 := by simp [redCoeff, h1]
    rw [h1'] at hc
    exact one_ne_zero hc
  have hred_deg : ∀ h, (redPoly h).natDegree ≤ (F h).natDegree := by
    intro h
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hred_coeff]
    have h0 : (F h).coeff j = 0 := coeff_eq_zero_of_natDegree_lt hj
    have hz : coeffZ h j = 0 := Subtype.ext (by simp [coeffZ, h0])
    simp [redCoeff, hz]
  let bad : Finset (ZMod p.1) := Finset.univ.biUnion fun h : Fin N => (redPoly h).roots.toFinset
  have hbad_card : bad.card ≤ ∑ h : Fin N, (F h).natDegree := by
    calc bad.card ≤ ∑ h : Fin N, (redPoly h).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ h : Fin N, (redPoly h).roots.card :=
          Finset.sum_le_sum fun h _ => Multiset.toFinset_card_le _
      _ ≤ ∑ h : Fin N, (redPoly h).natDegree :=
          Finset.sum_le_sum fun h _ => Polynomial.card_roots' _
      _ ≤ ∑ h : Fin N, (F h).natDegree := Finset.sum_le_sum fun h _ => hred_deg h
  let cand : Finset ℕ := Finset.Icc u (2 * u)
  let candZ : Finset (ZMod p.1) := cand.image (fun w : ℕ => (w : ZMod p.1))
  have hcand_card : candZ.card = u + 1 := by
    rw [Finset.card_image_of_injOn]
    · simp [cand]; omega
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have ha' : a < p.1 := by omega
      have hb' : b < p.1 := by omega
      have h1 := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at h1
  have hlt_card : bad.card < candZ.card := by omega
  obtain ⟨z, hz_cand, hz_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  obtain ⟨w, hw_mem, rfl⟩ := Finset.mem_image.mp hz_cand
  rw [Finset.mem_Icc] at hw_mem
  refine ⟨w, hw_mem.1, hw_mem.2, by omega, by omega, fun h => ?_⟩
  have hnot_root : (redPoly h).eval (w : ZMod p.1) ≠ 0 := by
    intro hroot
    apply hz_not_bad
    rw [Finset.mem_biUnion]
    refine ⟨h, Finset.mem_univ h, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hred_ne h)]
    exact hroot
  let Fz : ℤ_[p.1][X] :=
    ∑ j ∈ Finset.range ((F h).natDegree + 1), C (coeffZ h j) * X ^ j
  have hFz_eval : ((Fz.eval (w : ℤ_[p.1]) : ℤ_[p.1]) : ℚ_[p.1]) =
      Polynomial.aeval (w : ℚ_[p.1]) (F h) := by
    rw [aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_finsetSum,
        PadicInt.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X,
        PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
    rfl
  have htoZ : PadicInt.toZMod (Fz.eval (w : ℤ_[p.1])) = (redPoly h).eval (w : ZMod p.1) := by
    simp only [Fz, redPoly, Polynomial.eval_finsetSum, map_sum, eval_mul,
      eval_C, eval_pow, eval_X, map_mul, map_pow, map_natCast,
      redCoeff]
  have hnorm_le : ‖Polynomial.aeval (w : ℚ_[p.1]) (F h)‖ ≤ 1 := by
    rw [← hFz_eval]; exact PadicInt.norm_le_one _
  have hnot_lt : ¬ ‖Polynomial.aeval (w : ℚ_[p.1]) (F h)‖ < 1 := by
    intro hlt
    rw [← hFz_eval] at hlt
    obtain ⟨r, hr⟩ := padicInt_p_dvd_of_norm_lt_one p (Fz.eval (w : ℤ_[p.1])) hlt
    have h0 : PadicInt.toZMod (Fz.eval (w : ℤ_[p.1])) = 0 := by
      rw [hr, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [htoZ] at h0
    exact hnot_root h0
  linarith

/-- Constructing `c0 = (-1)^d * ∏_{p ∈ S} p^(-N'_p)` with `N'_p ≥ N_p`, `(ℓ - 1) ∣ N'_p`. -/
lemma exists_c0_powers (S : Finset PNat) (ℓ : PNat) (hℓS : ℓ ∉ S)
    (d : ℕ) (N : PNat → ℕ) :
    ∃ (c0 : ℚ) (N' : PNat → ℕ),
      c0 ≠ 0 ∧
      (∀ p ∈ S, N p ≤ N' p ∧ 1 ≤ N' p) ∧
      (∀ p ∈ S, ((c0 : ℚ_[p.1]).valuation = -(N' p : ℤ))) ∧
      (∀ q : PNat, q ∉ S → ‖(c0 : ℚ_[q.1])‖ = 1) ∧
      ‖(c0 : ℚ_[ℓ.1]) - (-1 : ℚ_[ℓ.1]) ^ d‖ < 1 := by
  classical
  let N' : PNat → ℕ := fun p => (N p / (ℓ.1 - 1) + 1) * (ℓ.1 - 1)
  have hN'_ge : ∀ p, N p ≤ N' p ∧ 1 ≤ N' p := by
    intro p
    have hℓ1 : 1 ≤ ℓ.1 - 1 := by have := ℓ.2.two_le; omega
    have hdiv : N p < (N p / (ℓ.1 - 1) + 1) * (ℓ.1 - 1) := by
      have := Nat.div_add_mod (N p) (ℓ.1 - 1)
      have hmod : N p % (ℓ.1 - 1) < ℓ.1 - 1 := Nat.mod_lt _ (by omega)
      nlinarith
    exact ⟨hdiv.le, by dsimp [N']; nlinarith⟩
  let Pprod : ℕ := ∏ p ∈ S, p.1 ^ N' p
  have hPprod_pos : 0 < Pprod := Finset.prod_pos fun p _ => pow_pos p.2.pos _
  let c0 : ℚ := (-1 : ℚ) ^ d / (Pprod : ℚ)
  have hc0_ne : c0 ≠ 0 := div_ne_zero (pow_ne_zero d (by norm_num)) (Nat.cast_ne_zero.mpr hPprod_pos.ne')
  have hndvd_out : ∀ q : PNat, q ∉ S → ¬ q.1 ∣ Pprod := by
    intro q hq hdvd
    rw [Prime.dvd_finsetProd_iff q.2.prime] at hdvd
    rcases hdvd with ⟨p, hpS, hqp⟩
    have : q = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).mp (q.2.dvd_of_dvd_pow hqp))
    exact hq (this ▸ hpS)
  have hnorm_out : ∀ q : PNat, q ∉ S → ‖(c0 : ℚ_[q.1])‖ = 1 := by
    intro q hq
    dsimp [c0]
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, norm_div,
        norm_pow, norm_neg, norm_one, one_pow, pnorm_nat1 q (hndvd_out q hq),
        div_one]
  have hval_in : ∀ p ∈ S, (c0 : ℚ_[p.1]).valuation = -(N' p : ℤ) := by
    intro p hpS
    have hsplit : Pprod = p.1 ^ N' p * ∏ q ∈ S.erase p, q.1 ^ N' q :=
      (Finset.mul_prod_erase S (fun q => q.1 ^ N' q) hpS).symm
    have hndvd : ¬ p.1 ∣ ∏ q ∈ S.erase p, q.1 ^ N' q := by
      intro hdvd
      rw [Prime.dvd_finsetProd_iff p.2.prime] at hdvd
      rcases hdvd with ⟨q, hq, hpq⟩
      have := (Nat.prime_dvd_prime_iff_eq p.2 q.2).mp (p.2.dvd_of_dvd_pow hpq)
      exact (Finset.mem_erase.mp hq).1 (Subtype.ext this).symm
    have hnorm_p : ‖(c0 : ℚ_[p.1])‖ = (p.1 : ℝ) ^ (-(-(N' p : ℤ))) := by
      dsimp [c0]
      rw [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, norm_div,
          norm_pow, norm_neg, norm_one, one_pow, hsplit, Nat.cast_mul, norm_mul, Nat.cast_pow,
          norm_pow, Padic.norm_p, pnorm_nat1 p hndvd, mul_one,
          inv_pow, div_inv_eq_mul, one_mul, neg_neg, zpow_natCast]
    exact pval_of_norm (Rat.cast_ne_zero.mpr hc0_ne) hnorm_p
  have hc0_mod : ‖(c0 : ℚ_[ℓ.1]) - (-1 : ℚ_[ℓ.1]) ^ d‖ < 1 := by
    have hflt : (Pprod : ZMod ℓ.1) = 1 := by
      dsimp [Pprod]
      rw [Nat.cast_prod]
      refine Finset.prod_eq_one fun p hpS => ?_
      have hpℓ : p ≠ ℓ := fun h => hℓS (h ▸ hpS)
      have hpz : (p.1 : ZMod ℓ.1) ≠ 0 := by
        intro h0
        have hdvd : ℓ.1 ∣ p.1 := (ZMod.natCast_eq_zero_iff p.1 ℓ.1).mp h0
        exact hpℓ (Subtype.ext ((Nat.prime_dvd_prime_iff_eq ℓ.2 p.2).mp hdvd).symm)
      rw [Nat.cast_pow]
      dsimp [N']
      rw [mul_comm, pow_mul, ZMod.pow_card_sub_one_eq_one hpz, one_pow]
    have hdvd : (ℓ.1 : ℤ) ∣ ((Pprod : ℤ) - 1) := by
      have h1 : (((Pprod : ℤ) - 1 : ℤ) : ZMod ℓ.1) = 0 := by
        push_cast; rw [hflt, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
    have hnorm_sub : ‖(Pprod : ℚ_[ℓ.1]) - 1‖ < 1 := by
      have h1 : ‖(((Pprod : ℤ) - 1 : ℤ) : ℚ_[ℓ.1])‖ ≤ (ℓ.1 : ℝ)⁻¹ := by
        have hd1 : ((ℓ.1 : ℤ) ^ 1) ∣ ((Pprod : ℤ) - 1) := by rw [pow_one]; exact hdvd
        simpa [pow_one] using padic_norm_int_le_of_dvd ℓ hd1
      have hp1 : (1 : ℝ) < (ℓ.1 : ℝ) := by exact_mod_cast ℓ.2.one_lt
      simpa using h1.trans_lt (inv_lt_one_of_one_lt₀ hp1)
    have hEq : (c0 : ℚ_[ℓ.1]) - (-1 : ℚ_[ℓ.1]) ^ d =
        (-1 : ℚ_[ℓ.1]) ^ d * (1 - (Pprod : ℚ_[ℓ.1])) / (Pprod : ℚ_[ℓ.1]) := by
      dsimp [c0]
      rw [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
      have hP0 : (Pprod : ℚ_[ℓ.1]) ≠ 0 := Nat.cast_ne_zero.mpr hPprod_pos.ne'
      field_simp [hP0]
    rw [hEq, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        pnorm_nat1 ℓ (hndvd_out ℓ hℓS), div_one, norm_sub_rev]
    exact hnorm_sub
  exact ⟨c0, N', hc0_ne, fun p _ => hN'_ge p, hval_in, hnorm_out, hc0_mod⟩

/-! ### Retained-point nonvanishing multivariate polynomials -/

noncomputable def pValMv (d : ℕ) (c0 : Qbar) (lam : Qbar) :
    MvPolynomial (Fin (d - 1)) (Qbar) :=
  MvPolynomial.C (lam ^ d + c0) +
    ∑ j : Fin (d - 1), MvPolynomial.X j * MvPolynomial.C (lam ^ (j.1 + 1))

noncomputable def polyDerivMv (d : ℕ) (lam : Qbar) :
    MvPolynomial (Fin (d - 1)) (Qbar) :=
  MvPolynomial.C ((d : Qbar) * lam ^ (d - 1)) +
    ∑ j : Fin (d - 1), MvPolynomial.X j * MvPolynomial.C (((j.1 + 1 : ℕ) : Qbar) * lam ^ j.1)

lemma eval_polyValMv {d : ℕ} (c : Fin (d - 1) → ℚ) (c0 : ℚ) (lam : Qbar) :
    MvPolynomial.eval (fun j => algebraMap ℚ (Qbar) (c j))
      (pValMv d (algebraMap ℚ (Qbar) c0) lam) =
    Polynomial.aeval lam (mkMon d c c0) := by
  simp only [pValMv, mkMon, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Polynomial.aeval_X, Polynomial.aeval_C]
  ring

lemma eval_polyDerivMv {d : ℕ} (c : Fin (d - 1) → ℚ) (c0 : ℚ) (lam : Qbar) :
    MvPolynomial.eval (fun j => algebraMap ℚ (Qbar) (c j))
      (polyDerivMv d lam) =
    Polynomial.aeval lam (mkMon d c c0).derivative := by
  have hd_eq : (mkMon d c c0).derivative =
      C (d : ℚ) * X ^ (d - 1) +
        ∑ j : Fin (d - 1), C (c j) * (C ((j.1 + 1 : ℕ) : ℚ) * X ^ j.1) := by
    simp only [mkMon, derivative_add, derivative_X_pow, derivative_C, add_zero,
      derivative_sum, derivative_mul, zero_mul, zero_add, Nat.add_sub_cancel]
  rw [hd_eq]
  simp only [polyDerivMv, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Polynomial.aeval_X, Polynomial.aeval_C, map_natCast]

lemma polyValMv_ne_zero {d : ℕ} (hd : 5 ≤ d) {c0 : Qbar} (hc0 : c0 ≠ 0)
    (lam : Qbar) : pValMv d c0 lam ≠ 0 := by
  by_cases hlam : lam = 0
  · intro h0
    have := congrArg (MvPolynomial.eval (fun _ => (0 : Qbar))) h0
    simp [pValMv, hlam, zero_pow (by omega : d ≠ 0), hc0] at this
  · intro h0
    let j0 : Fin (d - 1) := ⟨0, by omega⟩
    let c : Fin (d - 1) → Qbar :=
      fun j => if j = j0 then (1 - lam ^ d - c0) / lam else 0
    have hev := congrArg (MvPolynomial.eval c) h0
    simp only [pValMv, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      map_zero] at hev
    have hsum : ∑ j : Fin (d - 1), c j * lam ^ (j.1 + 1) = 1 - lam ^ d - c0 := by
      rw [Finset.sum_eq_single j0]
      · simp [c, j0]; field_simp [hlam]
      · intro j _ hj; simp [c, hj]
      · intro h; exact absurd (Finset.mem_univ j0) h
    rw [hsum] at hev
    have : (1 : Qbar) = 0 := by linear_combination hev
    exact one_ne_zero this

lemma sepPoly_ne_zero {d : ℕ} (hd : 5 ≤ d) (c0 : Qbar)
    (lam mu : Qbar) (hne : lam ≠ mu)
    (a : ℕ) (ha : 1 ≤ a) (Hlam Hmu : Qbar)
    (hHlam : Hlam ≠ 0) (hHmu : Hmu ≠ 0) :
    (pValMv d c0 lam) ^ a * MvPolynomial.C Hmu -
      (pValMv d c0 mu) ^ a * MvPolynomial.C Hlam ≠ 0 := by
  let K := Qbar
  suffices h : ∀ (u v Hu Hv : K), u ≠ v → u ≠ 0 → Hu ≠ 0 → Hv ≠ 0 →
      (pValMv d c0 u) ^ a * MvPolynomial.C Hv - (pValMv d c0 v) ^ a * MvPolynomial.C Hu ≠ 0 by
    by_cases hlam0 : lam ≠ 0
    · exact h lam mu Hlam Hmu hne hlam0 hHlam hHmu
    · push Not at hlam0
      have hmu0 : mu ≠ 0 := by intro hm; exact hne (hlam0.trans hm.symm)
      intro h0
      apply h mu lam Hmu Hlam hne.symm hmu0 hHmu hHlam
      linear_combination -h0
  intro u v Hu Hv huv hu0 hHu hHv h0
  let j0 : Fin (d - 1) := ⟨0, by omega⟩
  let j1 : Fin (d - 1) := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
  let Q : K[X] := C Hv * X ^ a - C ((v ^ d + c0) ^ a * Hu)
  have hQ : Q ≠ 0 := by
    intro hQ0
    have := congrArg (fun p => p.coeff a) hQ0
    simp only [Q, coeff_sub, coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one, coeff_C,
      show a ≠ 0 by omega, sub_zero, coeff_zero] at this
    exact hHv this
  have hfin : ({y : K | Q.IsRoot y}).Finite := finite_roots_set hQ
  obtain ⟨y, hynot⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  have hy_ne : Hv * y ^ a - (v ^ d + c0) ^ a * Hu ≠ 0 := by
    intro heq
    apply hynot.2
    simpa [Q, Polynomial.IsRoot] using heq
  let x : K := (y - (u ^ d + c0)) / (u * (u - v))
  let c : Fin (d - 1) → K := fun j => if j = j0 then -(x * v) else if j = j1 then x else 0
  have hev_at : ∀ z : K, MvPolynomial.eval c (pValMv d c0 z) =
      (z ^ d + c0) + x * z * (z - v) := by
    intro z
    simp only [pValMv, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hsum : ∑ j : Fin (d - 1), c j * z ^ (j.1 + 1) = -(x * v) * z + x * z ^ 2 := by
      have hsub : ({j0, j1} : Finset (Fin (d - 1))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hj01]; simp [c, j0, j1, hj01.symm]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [c, hj.1, hj.2]
    rw [hsum]; ring
  have hev_v : MvPolynomial.eval c (pValMv d c0 v) = v ^ d + c0 := by
    rw [hev_at v]; ring
  have hev_u : MvPolynomial.eval c (pValMv d c0 u) = y := by
    rw [hev_at u]
    have hden : u * (u - v) ≠ 0 := mul_ne_zero hu0 (sub_ne_zero.mpr huv)
    calc (u ^ d + c0) + x * u * (u - v)
        = (u ^ d + c0) + x * (u * (u - v)) := by ring
      _ = (u ^ d + c0) + (y - (u ^ d + c0)) := by rw [div_mul_cancel₀ _ hden]
      _ = y := by ring
  have hev0 := congrArg (MvPolynomial.eval c) h0
  simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C, map_zero, hev_u, hev_v] at hev0
  apply hy_ne
  linear_combination hev0

lemma derivPoly_ne_zero {d : ℕ} (hd : 5 ≤ d) {c0 : Qbar} (hc0 : c0 ≠ 0)
    (lam : Qbar) (a : ℕ) (ha : 1 ≤ a)
    (Hlam H'lam : Qbar) (hHlam : Hlam ≠ 0) :
    MvPolynomial.C (a : Qbar) * (pValMv d c0 lam) ^ (a - 1) *
      polyDerivMv d lam * MvPolynomial.C Hlam -
      (pValMv d c0 lam) ^ a * MvPolynomial.C H'lam ≠ 0 := by
  let K := Qbar
  have haK : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let j0 : Fin (d - 1) := ⟨0, by omega⟩
  let j1 : Fin (d - 1) := ⟨1, by omega⟩
  let j2 : Fin (d - 1) := ⟨2, by omega⟩
  have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
  have hj02 : j0 ≠ j2 := by intro h; have := congrArg Fin.val h; simp [j0, j2] at this
  have hj12 : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; simp [j1, j2] at this
  by_cases hlam : lam = 0
  · intro h0
    let c : Fin (d - 1) → K :=
      fun j => if j = j0 then (1 + c0 ^ a * H'lam) / ((a : K) * c0 ^ (a - 1) * Hlam) else 0
    have hv : MvPolynomial.eval c (pValMv d c0 lam) = c0 := by
      simp [pValMv, hlam, zero_pow (by omega : d ≠ 0)]
    have hdv : MvPolynomial.eval c (polyDerivMv d lam) = c j0 := by
      simp only [polyDerivMv, hlam, map_add, map_sum, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, zero_pow (by omega : d - 1 ≠ 0), mul_zero, zero_add]
      rw [Finset.sum_eq_single j0]
      · simp [j0]
      · intro j _ hj
        have hjpos : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        simp [zero_pow hjpos]
      · intro h; exact absurd (Finset.mem_univ j0) h
    have hev := congrArg (MvPolynomial.eval c) h0
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C, map_zero, hv, hdv] at hev
    have hden : (a : K) * c0 ^ (a - 1) * Hlam ≠ 0 :=
      mul_ne_zero (mul_ne_zero haK (pow_ne_zero _ hc0)) hHlam
    have hval1 : (a : K) * c0 ^ (a - 1) * c j0 * Hlam - c0 ^ a * H'lam = 1 := by
      simp only [c, ↓reduceIte]
      calc (a : K) * c0 ^ (a - 1) * ((1 + c0 ^ a * H'lam) / ((a : K) * c0 ^ (a - 1) * Hlam)) * Hlam -
            c0 ^ a * H'lam
          = ((1 + c0 ^ a * H'lam) / ((a : K) * c0 ^ (a - 1) * Hlam)) * ((a : K) * c0 ^ (a - 1) * Hlam) -
            c0 ^ a * H'lam := by ring
        _ = (1 + c0 ^ a * H'lam) - c0 ^ a * H'lam := by rw [div_mul_cancel₀ _ hden]
        _ = 1 := by ring
    rw [hval1] at hev
    exact one_ne_zero hev
  · intro h0
    let c2 : K := (1 - lam ^ d - c0) / lam ^ 3
    let baseDeriv : K := (d : K) * lam ^ (d - 1) + c2 * (3 * lam ^ 2)
    let x : K := ((1 + H'lam) / ((a : K) * Hlam) - baseDeriv) / lam
    let c : Fin (d - 1) → K :=
      fun j => if j = j0 then -(x * lam) else if j = j1 then x else if j = j2 then c2 else 0
    have hsub3 : ({j0, j1, j2} : Finset (Fin (d - 1))) ⊆ Finset.univ := Finset.subset_univ _
    have hv : MvPolynomial.eval c (pValMv d c0 lam) = 1 := by
      simp only [pValMv, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [← Finset.sum_subset hsub3]
      · rw [Finset.sum_insert (by simp [hj01, hj02]), Finset.sum_pair hj12]
        simp only [c, j0, j1, j2, ↓reduceIte, hj01.symm, hj02.symm, hj12.symm]
        have hlam3 : lam ^ 3 ≠ 0 := pow_ne_zero 3 hlam
        calc (lam ^ d + c0) + (-(x * lam) * lam ^ (0 + 1) + (x * lam ^ (1 + 1) + c2 * lam ^ (2 + 1)))
            = (lam ^ d + c0) + c2 * lam ^ 3 := by ring
          _ = (lam ^ d + c0) + (1 - lam ^ d - c0) := by rw [div_mul_cancel₀ _ hlam3]
          _ = 1 := by ring
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [c, hj.1, hj.2.1, hj.2.2]
    have hdv : MvPolynomial.eval c (polyDerivMv d lam) = baseDeriv + x * lam := by
      simp only [polyDerivMv, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [← Finset.sum_subset hsub3]
      · rw [Finset.sum_insert (by simp [hj01, hj02]), Finset.sum_pair hj12]
        simp only [c, j0, j1, j2, ↓reduceIte, hj01.symm, hj02.symm, hj12.symm, Nat.cast_add,
          Nat.cast_one, zero_add, pow_zero, mul_one, pow_one]
        dsimp [baseDeriv]; ring
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [c, hj.1, hj.2.1, hj.2.2]
    have hev := congrArg (MvPolynomial.eval c) h0
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C, map_zero, hv, hdv, one_pow,
      mul_one, one_mul] at hev
    have hden : (a : K) * Hlam ≠ 0 := mul_ne_zero haK hHlam
    have hval1 : (a : K) * (baseDeriv + x * lam) * Hlam - H'lam = 1 := by
      have hx : baseDeriv + x * lam = (1 + H'lam) / ((a : K) * Hlam) := by
        dsimp [x]; rw [div_mul_cancel₀ _ hlam]; ring
      rw [hx]
      calc (a : K) * ((1 + H'lam) / ((a : K) * Hlam)) * Hlam - H'lam
          = ((1 + H'lam) / ((a : K) * Hlam)) * ((a : K) * Hlam) - H'lam := by ring
        _ = (1 + H'lam) - H'lam := by rw [div_mul_cancel₀ _ hden]
        _ = 1 := by ring
    rw [hval1] at hev
    exact one_ne_zero hev

/-! ### Perturbation bounds for p-adic polynomial evaluations and derivatives -/

lemma pnorm_sum_le {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℚ_[p]) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hB
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s')) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma padic_poly_diff_eval_le {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 2 ≤ d)
    {P Q : Polynomial ℚ_[p]}
    (hPm : P.Monic) (hPd : P.natDegree = d)
    (hQm : Q.Monic) (hQd : Q.natDegree = d)
    (h0 : P.coeff 0 = Q.coeff 0)
    {γ : ℚ_[p]} (hγ : ‖γ‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmid : ∀ j : Fin (d - 1), ‖P.coeff (j.1 + 1) - Q.coeff (j.1 + 1)‖ ≤ δ) :
    ‖P.eval γ - Q.eval γ‖ ≤ δ ∧ ‖P.derivative.eval γ - Q.derivative.eval γ‖ ≤ δ := by
  have hcoeff : ∀ i, ‖(P - Q).coeff i‖ ≤ δ := by
    intro i
    rw [coeff_sub]
    by_cases hi0 : i = 0
    · rw [hi0, h0, sub_self, norm_zero]; exact hδ
    · by_cases hid : i < d
      · let j : Fin (d - 1) := ⟨i - 1, by omega⟩
        have heq : i = j.1 + 1 := by dsimp [j]; omega
        rw [heq]; exact hmid j
      · by_cases hieq : i = d
        · have hPc : P.coeff d = 1 := by rw [← hPd]; exact hPm.leadingCoeff
          have hQc : Q.coeff d = 1 := by rw [← hQd]; exact hQm.leadingCoeff
          rw [hieq, hPc, hQc, sub_self, norm_zero]; exact hδ
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
              sub_self, norm_zero]; exact hδ
  have hpow : ∀ n : ℕ, ‖γ ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hγ
  constructor
  · rw [← eval_sub, Polynomial.eval_eq_sum_range]
    refine pnorm_sum_le _ _ hδ fun i _ => ?_
    rw [norm_mul]
    calc ‖(P - Q).coeff i‖ * ‖γ ^ i‖ ≤ δ * 1 := mul_le_mul (hcoeff i) (hpow i) (norm_nonneg _) hδ
      _ = δ := mul_one _
  · rw [← eval_sub, ← derivative_sub, Polynomial.eval_eq_sum_range]
    refine pnorm_sum_le _ _ hδ fun i _ => ?_
    rw [coeff_derivative, norm_mul, norm_mul]
    have hnat : ‖((i : ℚ_[p]) + 1)‖ ≤ 1 := by
      rw [← Nat.cast_succ]
      change ‖(((i + 1 : ℕ) : ℤ_[p]) : ℚ_[p])‖ ≤ 1
      exact PadicInt.norm_le_one _
    calc ‖(P - Q).coeff (i + 1)‖ * ‖((i : ℚ_[p]) + 1)‖ * ‖γ ^ i‖
        ≤ (δ * 1) * 1 := mul_le_mul (mul_le_mul (hcoeff (i + 1)) hnat (norm_nonneg _) hδ)
            (hpow i) (norm_nonneg _) (by positivity)
      _ = δ := by ring

lemma padic_pow_sub_pow_norm_le {p : ℕ} [Fact p.Prime] (x y : ℚ_[p]) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ (max 1 (max ‖x‖ ‖y‖)) ^ n * ‖x - y‖ := by
  let M : ℝ := max 1 (max ‖x‖ ‖y‖)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := by linarith
  have hxM : ‖x‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hyM : ‖y‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : x ^ (k + 1) - y ^ (k + 1) = x * (x ^ k - y ^ k) + (x - y) * y ^ k := by ring
    rw [hsplit]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, pow_succ']
      calc ‖x‖ * ‖x ^ k - y ^ k‖ ≤ M * (M ^ k * ‖x - y‖) :=
            mul_le_mul hxM ih (norm_nonneg _) hM0
        _ = M * M ^ k * ‖x - y‖ := by ring
    · rw [norm_mul, norm_pow]
      have hyk : ‖y‖ ^ k ≤ M ^ k := pow_le_pow_left₀ (norm_nonneg _) hyM k
      have hMk : M ^ k ≤ M ^ (k + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hM0 k) hM1
      calc ‖x - y‖ * ‖y‖ ^ k ≤ ‖x - y‖ * M ^ (k + 1) :=
            mul_le_mul_of_nonneg_left (hyk.trans hMk) (norm_nonneg _)
        _ = M ^ (k + 1) * ‖x - y‖ := mul_comm _ _

lemma exists_padic_prec_for_quot_deriv (p : PNat) {d : ℕ} (hd : 2 ≤ d)
    (Q H : ℚ_[p.1][X]) (hQm : Q.Monic) (hQd : Q.natDegree = d)
    (γ : ℚ_[p.1]) (hγ : ‖γ‖ ≤ 1) (hHγ : H.eval γ ≠ 0)
    (a : ℕ) (ha : 1 ≤ a)
    (hD0 : (a : ℚ_[p.1]) * Q.eval γ ^ (a - 1) * Q.derivative.eval γ * H.eval γ -
      Q.eval γ ^ a * H.derivative.eval γ ≠ 0) :
    ∃ k : ℕ, ∀ P : ℚ_[p.1][X],
      P.Monic → P.natDegree = d → P.coeff 0 = Q.coeff 0 →
      (∀ j : Fin (d - 1), ‖P.coeff (j.1 + 1) - Q.coeff (j.1 + 1)‖ ≤ ((p.1 : ℝ)⁻¹) ^ k) →
      let D := ((a : ℚ_[p.1]) * P.eval γ ^ (a - 1) * P.derivative.eval γ * H.eval γ -
        P.eval γ ^ a * H.derivative.eval γ) / H.eval γ ^ 2
      let D0 := ((a : ℚ_[p.1]) * Q.eval γ ^ (a - 1) * Q.derivative.eval γ * H.eval γ -
        Q.eval γ ^ a * H.derivative.eval γ) / H.eval γ ^ 2
      D ≠ 0 ∧ D.valuation = D0.valuation := by
  let x0 := Q.eval γ
  let y0 := Q.derivative.eval γ
  let N0 := (a : ℚ_[p.1]) * x0 ^ (a - 1) * y0 * H.eval γ - x0 ^ a * H.derivative.eval γ
  have hN0_pos : 0 < ‖N0‖ := norm_pos_iff.mpr hD0
  let M : ℝ := max 1 (max (‖x0‖ + 1) (max (‖y0‖ + 1) (max ‖H.eval γ‖ ‖H.derivative.eval γ‖)))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  let C : ℝ := M ^ (a + 3)
  have hC_pos : 0 < C := pow_pos hM_pos _
  have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
  have htend : Filter.Tendsto (fun k : ℕ => ((p.1 : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have hev := (tendsto_order.mp htend).2 (min 1 (‖N0‖ / (2 * C))) (lt_min one_pos (by positivity))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨k, hk⟩ := hev
  refine ⟨k, fun P hPm hPd hP0 hmid => ?_⟩
  dsimp only
  set δ : ℝ := ((p.1 : ℝ)⁻¹) ^ k
  have hδ0 : 0 ≤ δ := by positivity
  have hδ_lt : δ < min 1 (‖N0‖ / (2 * C)) := hk k le_rfl
  have hδ1 : δ ≤ 1 := (lt_min_iff.mp hδ_lt).1.le
  have hδN : C * δ < ‖N0‖ := by
    have h2 : δ < ‖N0‖ / (2 * C) := (lt_min_iff.mp hδ_lt).2
    have h3 : 2 * C * δ < ‖N0‖ := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mp h2
      linarith
    nlinarith [mul_nonneg hC_pos.le hδ0]
  obtain ⟨hx_diff, hy_diff⟩ := padic_poly_diff_eval_le hd hPm hPd hQm hQd hP0 hγ hδ0 hmid
  let x := P.eval γ
  let y := P.derivative.eval γ
  have hx_le : ‖x‖ ≤ M := by
    have h1 : ‖x‖ ≤ ‖x - x0‖ + ‖x0‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - x0) x0
    have h2 : ‖x0‖ + 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hx0_le : ‖x0‖ ≤ M := by
    have : ‖x0‖ + 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hy_le : ‖y‖ ≤ M := by
    have h1 : ‖y‖ ≤ ‖y - y0‖ + ‖y0‖ := by
      simpa [sub_add_cancel] using norm_add_le (y - y0) y0
    have h2 : ‖y0‖ + 1 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  have hy0_le : ‖y0‖ ≤ M := by
    have : ‖y0‖ + 1 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  have hH_le : ‖H.eval γ‖ ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hH'_le : ‖H.derivative.eval γ‖ ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have ha_le : ‖(a : ℚ_[p.1])‖ ≤ 1 := by
    change ‖((a : ℤ_[p.1]) : ℚ_[p.1])‖ ≤ 1; exact PadicInt.norm_le_one _
  have hM_pow_mono : ∀ m n : ℕ, m ≤ n → M ^ m ≤ M ^ n := fun m n hmn =>
    pow_le_pow_right₀ hM1 hmn
  let N := (a : ℚ_[p.1]) * x ^ (a - 1) * y * H.eval γ - x ^ a * H.derivative.eval γ
  have hN_diff : ‖N - N0‖ ≤ C * δ := by
    have hsplit : N - N0 =
        ((a : ℚ_[p.1]) * (x ^ (a - 1) - x0 ^ (a - 1)) * y * H.eval γ +
         (a : ℚ_[p.1]) * x0 ^ (a - 1) * (y - y0) * H.eval γ) -
        (x ^ a - x0 ^ a) * H.derivative.eval γ := by dsimp [N, N0]; ring
    rw [hsplit, sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le ((Padic.nonarchimedean _ _).trans (max_le ?_ ?_)) ?_)
    · rw [norm_mul, norm_mul, norm_mul]
      have hp1' : ‖x ^ (a - 1) - x0 ^ (a - 1)‖ ≤ M ^ (a - 1) * δ := by
        have h1 := padic_pow_sub_pow_norm_le x x0 (a - 1)
        have hmx : max 1 (max ‖x‖ ‖x0‖) ≤ M := max_le hM1 (max_le hx_le hx0_le)
        calc ‖x ^ (a - 1) - x0 ^ (a - 1)‖
            ≤ (max 1 (max ‖x‖ ‖x0‖)) ^ (a - 1) * ‖x - x0‖ := h1
          _ ≤ M ^ (a - 1) * δ := mul_le_mul (pow_le_pow_left₀ (by positivity) hmx _) hx_diff (norm_nonneg _) (by positivity)
      calc ‖(a : ℚ_[p.1])‖ * ‖x ^ (a - 1) - x0 ^ (a - 1)‖ * ‖y‖ * ‖H.eval γ‖
          ≤ 1 * (M ^ (a - 1) * δ) * M * M := by
            gcongr
        _ = M ^ (a - 1 + 2) * δ := by rw [pow_add, pow_two]; ring
        _ ≤ C * δ := mul_le_mul_of_nonneg_right (hM_pow_mono _ _ (by omega)) hδ0
    · rw [norm_mul, norm_mul, norm_mul, norm_pow]
      calc ‖(a : ℚ_[p.1])‖ * ‖x0‖ ^ (a - 1) * ‖y - y0‖ * ‖H.eval γ‖
          ≤ 1 * M ^ (a - 1) * δ * M := by
            gcongr
        _ = M ^ (a - 1 + 1) * δ := by rw [pow_succ]; ring
        _ ≤ C * δ := mul_le_mul_of_nonneg_right (hM_pow_mono _ _ (by omega)) hδ0
    · rw [norm_neg, norm_mul]
      have hp2 : ‖x ^ a - x0 ^ a‖ ≤ M ^ a * δ := by
        have h1 := padic_pow_sub_pow_norm_le x x0 a
        have hmx : max 1 (max ‖x‖ ‖x0‖) ≤ M := max_le hM1 (max_le hx_le hx0_le)
        calc ‖x ^ a - x0 ^ a‖
            ≤ (max 1 (max ‖x‖ ‖x0‖)) ^ a * ‖x - x0‖ := h1
          _ ≤ M ^ a * δ := mul_le_mul (pow_le_pow_left₀ (by positivity) hmx _) hx_diff (norm_nonneg _) (by positivity)
      calc ‖x ^ a - x0 ^ a‖ * ‖H.derivative.eval γ‖
          ≤ (M ^ a * δ) * M := mul_le_mul hp2 hH'_le (norm_nonneg _) (by positivity)
        _ = M ^ (a + 1) * δ := by rw [pow_succ]; ring
        _ ≤ C * δ := mul_le_mul_of_nonneg_right (hM_pow_mono _ _ (by omega)) hδ0
  have hN_norm : ‖N‖ = ‖N0‖ := by
    have heq : N = N0 + (N - N0) := by ring
    rw [heq, pnorm_add_l (hN_diff.trans_lt hδN)]
  have hN_ne : N ≠ 0 := by intro h; rw [h, norm_zero] at hN_norm; linarith
  have hH2_ne : H.eval γ ^ 2 ≠ 0 := pow_ne_zero 2 hHγ
  refine ⟨div_ne_zero hN_ne hH2_ne, ?_⟩
  have hN_val : N.valuation = N0.valuation := by
    refine pval_of_norm hN_ne ?_
    rw [hN_norm, Padic.norm_eq_zpow_neg_valuation hD0]
  rw [div_eq_mul_inv, div_eq_mul_inv, Padic.valuation_mul hN_ne (inv_ne_zero hH2_ne),
      Padic.valuation_mul hD0 (inv_ne_zero hH2_ne), hN_val]

/-! ### Words `W_i`, `Realiz` interface, and `SData` -/

abbrev ETup (i : ℕ) :=
  { e : ℕ × (Fin i → ℤ) //
    1 ≤ e.1 ∧ e.1 ≤ i + 1 ∧ ∀ h : Fin i, -((i + 1 : ℕ) : ℤ) ≤ e.2 h ∧ e.2 h ≤ ((i + 1 : ℕ) : ℤ) }

lemma finite_expTuple (i : ℕ) : Finite (ETup i) := by
  let enc : ETup i → Fin (i + 2) × (Fin i → Fin (2 * i + 3)) :=
    fun e => (⟨e.1.1, by have := e.2.2.1; omega⟩,
      fun h => ⟨(e.1.2 h + (i + 1 : ℤ)).toNat, by
        have h1 := (e.2.2.2 h).1; have h2 := (e.2.2.2 h).2; omega⟩)
  refine Finite.of_injective enc fun e1 e2 he => ?_
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun x => x.1.1) he
  · ext h
    have hval := congrArg (fun x => (x.2 h).1) he
    dsimp [enc] at hval
    have h1a := (e1.2.2.2 h).1; have h2a := (e2.2.2.2 h).1
    omega

noncomputable def BP (F : ℕ → ℚ[X]) (Kexp : ℕ → ℕ) (i : ℕ) : ℚ[X] :=
  (∏ h ∈ Finset.range i, F h) ^ (Kexp i)

noncomputable def UFK (F : ℕ → ℚ[X]) (Kexp : ℕ → ℕ) (i : ℕ) : RF ℚ :=
  ιQ (F i) /
    ιQ (BP F Kexp i)

noncomputable def aFK (F : ℕ → ℚ[X]) (Kexp : ℕ → ℕ) : ℕ → RF ℚ
  | 0 => RatFunc.X
  | n + 1 => aFK F Kexp n * UFK F Kexp (bIdx (n + 1)) / UFK F Kexp (qIdx n)

noncomputable def wVal (U : ℕ → RF ℚ) (i : ℕ) (e : ETup i) : RF ℚ :=
  (U i) ^ e.1.1 * ∏ h : Fin i, (U h.1) ^ (e.1.2 h)

def prodExp (Kexp : ℕ → ℕ) (i : ℕ) (k : Fin i → ℤ) (h : Fin i) : ℤ :=
  k h - ∑ r ∈ Finset.univ.filter (fun r : Fin i => h < r), k r * (Kexp r.1 : ℤ)

def wExp (Kexp : ℕ → ℕ) (i : ℕ) (e : ETup i) (h : Fin i) : ℤ :=
  (e.1.1 : ℤ) * (Kexp i : ℤ) - prodExp Kexp i e.1.2 h

noncomputable def HP (F : ℕ → ℚ[X]) (Kexp : ℕ → ℕ) (i : ℕ) (e : ETup i) :
    ℚ[X] :=
  ∏ h : Fin i, (F h.1) ^ (wExp Kexp i e h).toNat

lemma wVal_div_HP (F : ℕ → ℚ[X]) (Kexp : ℕ → ℕ) (i : ℕ) (e : ETup i)
    (hFne : ∀ h ≤ i, F h ≠ 0)
    (hpos : ∀ h : Fin i, 1 ≤ wExp Kexp i e h) :
    wVal (UFK F Kexp) i e =
      ιQ (F i ^ e.1.1) /
        ιQ (HP F Kexp i e) := by
  let ι : ℚ[X] →+* RF ℚ := ιQ
  have hιne : ∀ h ≤ i, ι (F h) ≠ 0 := fun h hh => RatFunc.algebraMap_ne_zero (hFne h hh)
  have hB : ∀ r ≤ i, ι (BP F Kexp r) = (∏ h ∈ Finset.range r, ι (F h)) ^ (Kexp r) := by
    intro r _; simp [BP, ι]
  have hU : ∀ r ≤ i, UFK F Kexp r = ι (F r) * (∏ h ∈ Finset.range r, ι (F h) ^ (-(Kexp r : ℤ))) := by
    intro r hr
    rw [UFK, hB r hr, div_eq_mul_inv, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
    congr 1; refine Finset.prod_congr rfl fun h _ => ?_
    rw [zpow_neg, zpow_natCast]
  have hprod_fin : ∀ r : Fin i,
      (UFK F Kexp r.1) ^ (e.1.2 r) =
        ι (F r.1) ^ (e.1.2 r) *
          ∏ h : Fin i, ι (F h.1) ^ (if h < r then -(e.1.2 r * (Kexp r.1 : ℤ)) else 0) := by
    intro r
    rw [hU r.1 r.2.le, mul_zpow, ← Finset.prod_zpow]
    congr 1
    have hsplit : ∏ h : Fin i, ι (F h.1) ^ (if h < r then -(e.1.2 r * (Kexp r.1 : ℤ)) else 0) =
        ∏ h ∈ Finset.univ.filter (fun h : Fin i => h < r),
          ι (F h.1) ^ (-(e.1.2 r * (Kexp r.1 : ℤ))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun h : Fin i => h < r)]
      have h1 : ∏ h ∈ Finset.univ.filter (fun h : Fin i => h < r),
          ι (F h.1) ^ (if h < r then -(e.1.2 r * (Kexp r.1 : ℤ)) else 0) =
          ∏ h ∈ Finset.univ.filter (fun h : Fin i => h < r),
            ι (F h.1) ^ (-(e.1.2 r * (Kexp r.1 : ℤ))) :=
        Finset.prod_congr rfl fun h hh => by rw [if_pos (Finset.mem_filter.mp hh).2]
      have h2 : ∏ h ∈ Finset.univ.filter (fun h : Fin i => ¬ h < r),
          ι (F h.1) ^ (if h < r then -(e.1.2 r * (Kexp r.1 : ℤ)) else 0) = 1 :=
        Finset.prod_eq_one fun h hh => by rw [if_neg (Finset.mem_filter.mp hh).2, zpow_zero]
      rw [h1, h2, mul_one]
    rw [hsplit]
    symm
    refine Finset.prod_bij (M := RF ℚ) (fun (h : Fin i) _ => h.1) ?_ ?_ ?_ ?_
    · intro h hh
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hh).2
    · intro a _ b _ hab; exact Fin.ext hab
    · intro x hx
      refine ⟨⟨x, lt_trans (Finset.mem_range.mp hx) r.2⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩
    · intro h _
      rw [← zpow_mul]; congr 1; ring
  have hzpow_sum : ∀ {x : RF ℚ} (hx : x ≠ 0) (s : Finset (Fin i)) (g : Fin i → ℤ),
      ∏ r ∈ s, x ^ (g r) = x ^ (∑ r ∈ s, g r) := by
    intro x hx s g
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s' ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]
  have hprod_lt : ∏ r : Fin i, (UFK F Kexp r.1) ^ (e.1.2 r) =
      ∏ h : Fin i, ι (F h.1) ^ (prodExp Kexp i e.1.2 h) := by
    simp_rw [hprod_fin]
    rw [Finset.prod_mul_distrib, Finset.prod_comm]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun h _ => ?_
    have hinner : ∏ r : Fin i, ι (F h.1) ^ (if h < r then -(e.1.2 r * (Kexp r.1 : ℤ)) else 0) =
        ι (F h.1) ^ (∑ r : Fin i, if h < r then -(e.1.2 r * (Kexp r.1 : ℤ)) else 0) :=
      hzpow_sum (hιne h.1 h.2.le) Finset.univ _
    rw [hinner, ← zpow_add₀ (hιne h.1 h.2.le)]
    congr 1
    rw [prodExp, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_filter]
  have hUi : (UFK F Kexp i) ^ e.1.1 =
      ι (F i ^ e.1.1) * ∏ h : Fin i, ι (F h.1) ^ (-((e.1.1 : ℤ) * (Kexp i : ℤ))) := by
    rw [hU i le_rfl, mul_pow, map_pow, ← Finset.prod_pow]
    congr 1
    symm
    refine Finset.prod_bij (M := RF ℚ) (fun (h : Fin i) _ => h.1) ?_ ?_ ?_ ?_
    · intro h _; exact Finset.mem_range.mpr h.2
    · intro a _ b _ hab; exact Fin.ext hab
    · intro x hx; exact ⟨⟨x, Finset.mem_range.mp hx⟩, Finset.mem_univ _, rfl⟩
    · intro h _
      rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  rw [wVal, hUi, hprod_lt, mul_assoc, ← Finset.prod_mul_distrib]
  have hH : ι (HP F Kexp i e) =
      ∏ h : Fin i, ι (F h.1) ^ (wExp Kexp i e h) := by
    simp only [HP, map_prod, map_pow]
    refine Finset.prod_congr rfl fun h _ => ?_
    have hnn : 0 ≤ wExp Kexp i e h := by linarith [hpos h]
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
  rw [hH, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun h _ => ?_
  rw [← zpow_add₀ (hιne h.1 h.2.le), ← zpow_neg]
  congr 1
  dsimp [wExp]; ring

/-- Abstract interface of Proposition 4.1 (Simultaneous Realiz). -/
structure Realiz where
  F : ℕ → ℚ[X]
  Kexp : ℕ → ℕ
  α : (p : PNat) → ℚ_[p.1]
  β : (p : PNat) → ℚ_[p.1]
  hF_monic : ∀ i, (F i).Monic
  hF_irr : ∀ i, Irreducible (F i)
  hF_deg_ge : ∀ i, 5 ≤ (F i).natDegree
  hF_deg_strictMono : StrictMono (fun i => (F i).natDegree)
  hF_coeff0_ne : ∀ i, (F i).coeff 0 ≠ 0
  hK_pos : ∀ i, 1 ≤ Kexp i
  hα_trans : ∀ p, ¬ IsAlgebraic ℚ (α p)
  hα_norm : ∀ p, ‖α p‖ ≤ 1
  hα_val : ∀ p, (α p).valuation = if p.1 = 2 then 2 else 1
  hβ_trans : ∀ p, ¬ IsAlgebraic ℚ (β p)
  hβ_norm : ∀ p, ‖β p‖ ≤ 1
  hβ_val : ∀ p, (β p).valuation = 0
  hU_prim : ∀ i j : ℕ,
    (evRF (α (nPr j)) (hα_trans _) (UFK F Kexp i)).valuation = pVal i j
  hU_guard : ∀ i : ℕ, ∀ p : PNat,
    (evRF (β p) (hβ_trans p) (UFK F Kexp i)).valuation = 0
  hevent_prim : ∀ f : RF ℚ, f ≠ 0 → ∃ J : ℕ, ∀ j ≥ J,
    (evRF (α (nPr j)) (hα_trans _) f).valuation = pOrd X f
  hevent_guard : ∀ f : RF ℚ, f ≠ 0 → ∃ J : ℕ, ∀ j ≥ J,
    (evRF (β (nPr j)) (hβ_trans _) f).valuation = 0
  ha_cong : ∀ m : ℕ, 2 ≤ m → ∃ N : ℕ, ∀ n ≥ N, ∀ p : PNat,
    ‖evRF (α p) (hα_trans p) ((aFK F Kexp n - 1) / (m : RF ℚ))‖ ≤ 1 ∧
    ‖evRF (β p) (hβ_trans p) ((aFK F Kexp n - 1) / (m : RF ℚ))‖ ≤ 1
  hword_exp_pos : ∀ i (e : ETup i) (h : Fin i), 1 ≤ wExp Kexp i e h
  hword_deg_lt : ∀ i (e : ETup i), (HP F Kexp i e).natDegree < e.1.1 * (F i).natDegree
  hword_sep : ∀ lam mu : Qbar, lam ≠ mu →
    (∀ j, Polynomial.aeval lam (F j) ≠ 0) → (∀ j, Polynomial.aeval mu (F j) ≠ 0) →
    ∃ I : ℕ, ∀ i ≥ I, ∀ e : ETup i,
      Polynomial.aeval lam (F i ^ e.1.1) * Polynomial.aeval mu (HP F Kexp i e) ≠
      Polynomial.aeval mu (F i ^ e.1.1) * Polynomial.aeval lam (HP F Kexp i e)
  hword_deriv_ret : ∀ lam : Qbar, (∀ j, Polynomial.aeval lam (F j) ≠ 0) →
    ∃ I : ℕ, ∀ i ≥ I, ∀ e : ETup i,
      Polynomial.aeval lam ((F i ^ e.1.1).derivative * HP F Kexp i e -
        F i ^ e.1.1 * (HP F Kexp i e).derivative) ≠ 0
  hword_deriv_padic : ∀ (p : PNat) (isGuard : Bool) (M : ℤ),
    let γ := if isGuard then β p else α p
    ∃ I : ℕ, ∀ i ≥ I, ∀ e : ETup i,
      let P := (F i ^ e.1.1).map (algebraMap ℚ ℚ_[p.1])
      let H := (HP F Kexp i e).map (algebraMap ℚ ℚ_[p.1])
      let D := (P.derivative.eval γ * H.eval γ - P.eval γ * H.derivative.eval γ) / H.eval γ ^ 2
      D ≠ 0 ∧ D.valuation ≤ M
  hword_div_As : ∀ (p : PNat) (s : ℕ),
    let g : ℚ_[p.1][X] := C ((p.1 : ℚ_[p.1]) ^ (2 * s)) * ((X - C (α p)) * (X - C (β p)))
    ∃ I : ℕ, ∀ i ≥ I, ∀ e : ETup i,
      ∃ u v : ℚ_[p.1][X], InAs p s u ∧ InAs p s v ∧
        g ^ e.1.1 * (HP F Kexp i e).map (algebraMap ℚ ℚ_[p.1]) =
        C ((p.1 : ℚ_[p.1]) ^ i) *
          (u * (HP F Kexp i e).map (algebraMap ℚ ℚ_[p.1]) +
            v * ((F i).map (algebraMap ℚ ℚ_[p.1])) ^ e.1.1)

/-! ### Stagewise Inductive Construction (Proof of Proposition 4.1) -/

lemma padic_aeval_norm_eq_one_of_lt_one (p : PNat) (P : ℚ[X])
    (hint : ∀ j, ‖(P.coeff j : ℚ_[p.1])‖ ≤ 1)
    (h0 : ‖(P.coeff 0 : ℚ_[p.1])‖ = 1)
    {α : ℚ_[p.1]} (hα : ‖α‖ < 1) :
    ‖Polynomial.aeval α P‖ = 1 := by
  have hev : Polynomial.aeval α P = (P.coeff 0 : ℚ_[p.1]) +
      ∑ j ∈ Finset.range P.natDegree, (P.coeff (j + 1) : ℚ_[p.1]) * α ^ (j + 1) := by
    rw [aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ']
    simp [add_comm]
  rw [hev]
  have hsum : ‖∑ j ∈ Finset.range P.natDegree, (P.coeff (j + 1) : ℚ_[p.1]) * α ^ (j + 1)‖ ≤ ‖α‖ := by
    refine pnorm_sum_le _ _ (norm_nonneg α) fun j _ => ?_
    rw [norm_mul, norm_pow]
    have hpow : ‖α‖ ^ (j + 1) ≤ ‖α‖ := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hα.le)
    calc ‖(P.coeff (j + 1) : ℚ_[p.1])‖ * ‖α‖ ^ (j + 1) ≤ 1 * ‖α‖ :=
          mul_le_mul (hint _) hpow (by positivity) zero_le_one
      _ = ‖α‖ := one_mul _
  rw [pnorm_add_l (by rw [h0]; exact hsum.trans_lt hα), h0]

lemma padic_aeval_norm_eq_one_of_near (p : PNat) (P : ℚ[X])
    (hint : ∀ j, ‖(P.coeff j : ℚ_[p.1])‖ ≤ 1)
    {β w : ℚ_[p.1]} (hβ : ‖β‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hnear : ‖β - w‖ < 1) (hPw : ‖Polynomial.aeval w P‖ = 1) :
    ‖Polynomial.aeval β P‖ = 1 := by
  have hdiff : Polynomial.aeval β P - Polynomial.aeval w P =
      ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j : ℚ_[p.1]) * (β ^ j - w ^ j) := by
    rw [aeval_def, aeval_def, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (P.coeff j : ℚ_[p.1]) * β ^ j - (P.coeff j : ℚ_[p.1]) * w ^ j = _
    ring
  have hle : ‖Polynomial.aeval β P - Polynomial.aeval w P‖ ≤ ‖β - w‖ := by
    rw [hdiff]
    refine pnorm_sum_le _ _ (norm_nonneg _) fun j _ => ?_
    rw [norm_mul]
    have hpow : ‖β ^ j - w ^ j‖ ≤ ‖β - w‖ := by
      have h1 := padic_pow_sub_pow_norm_le β w j
      have hmx : max 1 (max ‖β‖ ‖w‖) = 1 := max_eq_left (max_le hβ hw)
      rw [hmx, one_pow, one_mul] at h1
      exact h1
    calc ‖(P.coeff j : ℚ_[p.1])‖ * ‖β ^ j - w ^ j‖ ≤ 1 * ‖β - w‖ :=
          mul_le_mul (hint j) hpow (norm_nonneg _) zero_le_one
      _ = ‖β - w‖ := one_mul _
  have heq : Polynomial.aeval β P =
      Polynomial.aeval w P + (Polynomial.aeval β P - Polynomial.aeval w P) := by ring
  rw [heq, pnorm_add_l (by rw [hPw]; exact hle.trans_lt hnear), hPw]

lemma padic_aeval_norm_eq_one_of_comp_add_one (ℓ : PNat) (P : ℚ[X])
    (hmonic : P.Monic) (hlow : ∀ j < P.natDegree, ‖(((P.comp (X + 1)).coeff j : ℚ) : ℚ_[ℓ.1])‖ < 1)
    {γ : ℚ_[ℓ.1]} (hγ : ‖γ - 1‖ = 1) :
    ‖Polynomial.aeval γ P‖ = 1 := by
  let Q := P.comp (X + 1)
  have hX1 : (X + (1 : ℚ[X])).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℚ)
  have hQ_deg : Q.natDegree = P.natDegree := by
    dsimp [Q]; rw [natDegree_comp, hX1, mul_one]
  have hQ_monic : Q.Monic := hmonic.comp (by simpa using monic_X_add_C (1 : ℚ)) (by rw [hX1]; decide)
  have hPQ : Polynomial.aeval γ P = Polynomial.aeval (γ - 1) Q := by
    dsimp [Q]
    rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, map_one, sub_add_cancel]
  rw [hPQ, aeval_def, Polynomial.eval₂_eq_sum_range, hQ_deg, Finset.sum_range_succ]
  have hlead : (algebraMap ℚ ℚ_[ℓ.1]) (Q.coeff P.natDegree) * (γ - 1) ^ P.natDegree =
      (γ - 1) ^ P.natDegree := by
    have hlc : Q.coeff P.natDegree = 1 := by rw [← hQ_deg]; exact hQ_monic.leadingCoeff
    rw [hlc, map_one, one_mul]
  rw [hlead, add_comm]
  have hsum_lt : ‖∑ j ∈ Finset.range P.natDegree,
      (algebraMap ℚ ℚ_[ℓ.1]) (Q.coeff j) * (γ - 1) ^ j‖ < 1 := by
    have hlt_all : ∀ (s : Finset ℕ) (f : ℕ → ℚ_[ℓ.1]), (∀ i ∈ s, ‖f i‖ < 1) → ‖∑ i ∈ s, f i‖ < 1 := by
      intro s f hf
      classical
      induction s using Finset.induction with
      | empty => simp
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha]
        exact (Padic.nonarchimedean _ _).trans_lt
          (max_lt (hf a (Finset.mem_insert_self a s')) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    refine hlt_all _ _ fun j hj => ?_
    rw [norm_mul, norm_pow, hγ, one_pow, mul_one]
    exact hlow j (Finset.mem_range.mp hj)
  have hnorm_lead : ‖(γ - 1) ^ P.natDegree‖ = 1 := by rw [norm_pow, hγ, one_pow]
  rw [pnorm_add_l (by rw [hnorm_lead]; exact hsum_lt), hnorm_lead]

/-- State after completing stages `0, ..., N - 1`. Total functions frozen on `< N` and `assigned`. -/
structure SData (enumAlg : ℕ → Qbar) (N : ℕ) where
  F : ℕ → ℚ[X]
  Kexp : ℕ → ℕ
  M : ℕ → ℕ
  S : ℕ → Finset PNat
  assigned : Finset PNat
  α : (p : PNat) → ℚ_[p.1]
  β : (p : PNat) → ℚ_[p.1]
  wGuard : PNat → ℕ
  hF_monic : ∀ h < N, (F h).Monic
  hF_irr : ∀ h < N, Irreducible (F h)
  hF_deg_ge : ∀ h < N, 5 ≤ (F h).natDegree
  hF_deg_mono : ∀ h1 h2, h1 < h2 → h2 < N → (F h1).natDegree < (F h2).natDegree
  hF_coeff0_ne : ∀ h < N, (F h).coeff 0 ≠ 0
  hF_int_out : ∀ h < N, ∀ q : PNat, q ∉ S h →
    (∀ j, ‖((F h).coeff j : ℚ_[q.1])‖ ≤ 1) ∧ ‖((F h).coeff 0 : ℚ_[q.1])‖ = 1
  hK_pos : ∀ h < N, 1 ≤ Kexp h
  hM_mono : ∀ h1 h2, h1 < h2 → h2 < N → M h1 < M h2
  hM_big : ∀ h < N, 2 ^ (4 + ∑ r ∈ Finset.range (h + 1), (F r).natDegree) < M h
  hS_sub : ∀ h < N, S h ⊆ assigned
  hS_mono : ∀ h1 h2, h1 ≤ h2 → h2 < N → S h1 ⊆ S h2
  hS_M : ∀ h < N, ∀ p : PNat, p.1 ≤ M h → p ∈ S h
  hS_supp : ∀ h < N, ∀ j ≤ h + 2, nPr j ∈ S h
  hα_trans : ∀ p ∈ assigned, ¬ IsAlgebraic ℚ (α p)
  hα_norm : ∀ p ∈ assigned, ‖α p‖ ≤ 1
  hα_val : ∀ p ∈ assigned, (α p).valuation = if p.1 = 2 then 2 else 1
  hβ_trans : ∀ p ∈ assigned, ¬ IsAlgebraic ℚ (β p)
  hβ_norm : ∀ p ∈ assigned, ‖β p‖ ≤ 1
  hβ_val : ∀ p ∈ assigned, (β p).valuation = 0
  hβ_near : ∀ p ∈ assigned, ‖β p - (wGuard p : ℚ_[p.1])‖ < 1
  hw_range : ∀ p ∈ assigned, (0 < N → p ∉ S 0 → Nat.log 2 p.1 ≤ wGuard p ∧ wGuard p ≤ 2 * Nat.log 2 p.1)
  hU_prim : ∀ h < N, ∀ (p : PNat) (hp : p ∈ assigned),
    (evRF (α p) (hα_trans p hp) (UFK F Kexp h)).valuation =
      pVal h (Nat.count Nat.Prime p.1)
  hU_guard : ∀ h < N, ∀ (p : PNat) (hp : p ∈ assigned),
    (evRF (β p) (hβ_trans p hp) (UFK F Kexp h)).valuation = 0
  ha_cong : ∀ (n : ℕ) (hq : qIdx n < N) (p : PNat) (hp : p ∈ S (qIdx n)),
    let hp' : p ∈ assigned := hS_sub (qIdx n) hq hp
    (Nat.count Nat.Prime p.1 < 2 * n →
      ‖evRF (α p) (hα_trans p hp') (aFK F Kexp (n + 1) - 1)‖ ≤
        ((p.1 : ℝ)⁻¹) ^ (max 1 n)) ∧
    ‖evRF (β p) (hβ_trans p hp') (aFK F Kexp (n + 1) - 1)‖ ≤
      ((p.1 : ℝ)⁻¹) ^ (max 1 n)
  hword_exp_pos : ∀ h < N, ∀ (e : ETup h) (r : Fin h), 1 ≤ wExp Kexp h e r
  hword_deg_lt : ∀ h < N, ∀ (e : ETup h), (HP F Kexp h e).natDegree < e.1.1 * (F h).natDegree
  hword_ret_ne : ∀ h < N, ∀ idx < h,
    (∀ r < h, Polynomial.aeval (enumAlg idx) (F r) ≠ 0) →
    Polynomial.aeval (enumAlg idx) (F h) ≠ 0
  hword_sep : ∀ h < N, ∀ idx1 < h, ∀ idx2 < h, enumAlg idx1 ≠ enumAlg idx2 →
    (∀ r < h, Polynomial.aeval (enumAlg idx1) (F r) ≠ 0) →
    (∀ r < h, Polynomial.aeval (enumAlg idx2) (F r) ≠ 0) →
    ∀ e : ETup h,
      Polynomial.aeval (enumAlg idx1) (F h ^ e.1.1) *
        Polynomial.aeval (enumAlg idx2) (HP F Kexp h e) ≠
      Polynomial.aeval (enumAlg idx2) (F h ^ e.1.1) *
        Polynomial.aeval (enumAlg idx1) (HP F Kexp h e)
  hword_deriv_ret : ∀ h < N, ∀ idx < h,
    (∀ r < h, Polynomial.aeval (enumAlg idx) (F r) ≠ 0) →
    ∀ e : ETup h,
      Polynomial.aeval (enumAlg idx) ((F h ^ e.1.1).derivative * HP F Kexp h e -
        F h ^ e.1.1 * (HP F Kexp h e).derivative) ≠ 0
  hword_deriv_padic : ∀ h < N, ∀ p ∈ S h, ∀ isGuard : Bool, ∀ e : ETup h,
    let γ := if isGuard then β p else α p
    let P := (F h ^ e.1.1).map (algebraMap ℚ ℚ_[p.1])
    let H := (HP F Kexp h e).map (algebraMap ℚ ℚ_[p.1])
    let D := (P.derivative.eval γ * H.eval γ - P.eval γ * H.derivative.eval γ) / H.eval γ ^ 2
    D ≠ 0 ∧ D.valuation ≤ -(h : ℤ)
  hword_div_As : ∀ h < N, ∀ p ∈ S h, ∀ s ≤ h, ∀ e : ETup h,
    let g : ℚ_[p.1][X] := C ((p.1 : ℚ_[p.1]) ^ (2 * s)) * ((X - C (α p)) * (X - C (β p)))
    ∃ u v : ℚ_[p.1][X], InAs p s u ∧ InAs p s v ∧
      g ^ e.1.1 * (HP F Kexp h e).map (algebraMap ℚ ℚ_[p.1]) =
      C ((p.1 : ℚ_[p.1]) ^ h) *
        (u * (HP F Kexp h e).map (algebraMap ℚ ℚ_[p.1]) +
          v * ((F h).map (algebraMap ℚ ℚ_[p.1])) ^ e.1.1)

def StageExtends {enumAlg : ℕ → Qbar} (N : ℕ)
    (st : SData enumAlg N) (st' : SData enumAlg (N + 1)) : Prop :=
  (∀ h < N, st'.F h = st.F h ∧ st'.Kexp h = st.Kexp h ∧ st'.M h = st.M h ∧ st'.S h = st.S h) ∧
  st.assigned ⊆ st'.assigned ∧
  (∀ p ∈ st.assigned, st'.α p = st.α p ∧ st'.β p = st.β p ∧ st'.wGuard p = st.wGuard p)

noncomputable def baseStage (enumAlg : ℕ → Qbar) : SData enumAlg 0 where
  F := fun _ => 0
  Kexp := fun _ => 1
  M := fun _ => 0
  S := fun _ => ∅
  assigned := ∅
  α := fun _ => 0
  β := fun _ => 0
  wGuard := fun _ => 1
  hF_monic := fun _ h => absurd h (Nat.not_lt_zero _)
  hF_irr := fun _ h => absurd h (Nat.not_lt_zero _)
  hF_deg_ge := fun _ h => absurd h (Nat.not_lt_zero _)
  hF_deg_mono := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  hF_coeff0_ne := fun _ h => absurd h (Nat.not_lt_zero _)
  hF_int_out := fun _ h => absurd h (Nat.not_lt_zero _)
  hK_pos := fun _ h => absurd h (Nat.not_lt_zero _)
  hM_mono := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  hM_big := fun _ h => absurd h (Nat.not_lt_zero _)
  hS_sub := fun _ h => absurd h (Nat.not_lt_zero _)
  hS_mono := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  hS_M := fun _ h => absurd h (Nat.not_lt_zero _)
  hS_supp := fun _ h => absurd h (Nat.not_lt_zero _)
  hα_trans := fun _ h => absurd h (Finset.notMem_empty _)
  hα_norm := fun _ h => absurd h (Finset.notMem_empty _)
  hα_val := fun _ h => absurd h (Finset.notMem_empty _)
  hβ_trans := fun _ h => absurd h (Finset.notMem_empty _)
  hβ_norm := fun _ h => absurd h (Finset.notMem_empty _)
  hβ_val := fun _ h => absurd h (Finset.notMem_empty _)
  hβ_near := fun _ h => absurd h (Finset.notMem_empty _)
  hw_range := fun _ h => absurd h (Finset.notMem_empty _)
  hU_prim := fun _ h => absurd h (Nat.not_lt_zero _)
  hU_guard := fun _ h => absurd h (Nat.not_lt_zero _)
  ha_cong := fun _ h => absurd h (Nat.not_lt_zero _)
  hword_exp_pos := fun _ h => absurd h (Nat.not_lt_zero _)
  hword_deg_lt := fun _ h => absurd h (Nat.not_lt_zero _)
  hword_ret_ne := fun _ h => absurd h (Nat.not_lt_zero _)
  hword_sep := fun _ h => absurd h (Nat.not_lt_zero _)
  hword_deriv_ret := fun _ h => absurd h (Nat.not_lt_zero _)
  hword_deriv_padic := fun _ h => absurd h (Nat.not_lt_zero _)
  hword_div_As := fun _ h => absurd h (Nat.not_lt_zero _)

/-- Data chosen in the first half of stage `N` before selecting the rational polynomial `F_N`. -/
structure SSetup {enumAlg : ℕ → Qbar} {N : ℕ}
    (st : SData enumAlg N) where
  K_new : ℕ
  d_new : ℕ
  M_new : ℕ
  S_new : Finset PNat
  ℓ_new : PNat
  assigned' : Finset PNat
  α' : (p : PNat) → ℚ_[p.1]
  β' : (p : PNat) → ℚ_[p.1]
  wGuard' : PNat → ℕ
  hK_pos : 1 ≤ K_new
  hword_exp_pos : ∀ (e : ETup N) (r : Fin N),
    1 ≤ wExp (Function.update st.Kexp N K_new) N e r
  hd_ge : 5 ≤ d_new
  hd_gt_prev : ∀ h < N, (st.F h).natDegree < d_new
  hword_deg_lt : ∀ e : ETup N,
    (HP st.F (Function.update st.Kexp N K_new) N e).natDegree < e.1.1 * d_new
  hM_gt_prev : ∀ h < N, st.M h < M_new
  hM_big : 2 ^ (4 + (∑ r ∈ Finset.range N, (st.F r).natDegree) + d_new) < M_new
  hS_assigned : st.assigned ⊆ S_new
  hS_M : ∀ p : PNat, p.1 ≤ M_new → p ∈ S_new
  hS_supp : ∀ j ≤ N + 2, nPr j ∈ S_new
  hℓ_not_S : ℓ_new ∉ S_new
  hℓ_gt_M : M_new < ℓ_new.1
  hassigned'_eq : assigned' = insert ℓ_new S_new
  hext_pts : ∀ p ∈ st.assigned, α' p = st.α p ∧ β' p = st.β p ∧ wGuard' p = st.wGuard p
  hα'_trans : ∀ p ∈ assigned', ¬ IsAlgebraic ℚ (α' p)
  hα'_norm : ∀ p ∈ assigned', ‖α' p‖ ≤ 1
  hα'_val : ∀ p ∈ assigned', (α' p).valuation = if p.1 = 2 then 2 else 1
  hβ'_trans : ∀ p ∈ assigned', ¬ IsAlgebraic ℚ (β' p)
  hβ'_norm : ∀ p ∈ assigned', ‖β' p‖ ≤ 1
  hβ'_val : ∀ p ∈ assigned', (β' p).valuation = 0
  hβ'_near : ∀ p ∈ assigned', ‖β' p - (wGuard' p : ℚ_[p.1])‖ < 1
  hw'_ℓ_gt1 : 1 < wGuard' ℓ_new ∧ wGuard' ℓ_new < ℓ_new.1
  hw'_range : ∀ p ∈ assigned',
    (p ∉ (if N = 0 then S_new else st.S 0) →
      Nat.log 2 p.1 ≤ wGuard' p ∧ wGuard' p ≤ 2 * Nat.log 2 p.1)
  hprev_F_unit : ∀ p ∈ assigned', p ∉ st.assigned → ∀ h < N,
    ‖Polynomial.aeval (α' p) (st.F h)‖ = 1 ∧ ‖Polynomial.aeval (β' p) (st.F h)‖ = 1

lemma ex_stage_setup {enumAlg : ℕ → Qbar} {N : ℕ}
    (st : SData enumAlg N) : Nonempty (SSetup st) := by
  classical
  have : Finite (ETup N) := finite_expTuple N
  let _ : Fintype (ETup N) := Fintype.ofFinite (ETup N)
  let K_new : ℕ := 1 + Finset.univ.sup fun e : ETup N =>
    Finset.univ.sup fun r : Fin N => (prodExp st.Kexp N e.1.2 r).natAbs
  have hK_pos : 1 ≤ K_new := Nat.le_add_right 1 _
  let Kexp' := Function.update st.Kexp N K_new
  have hword_exp_pos : ∀ (e : ETup N) (r : Fin N), 1 ≤ wExp Kexp' N e r := by
    intro e r
    have hK_at_N : Kexp' N = K_new := Function.update_self N K_new st.Kexp
    have hprod_eq : prodExp Kexp' N e.1.2 r = prodExp st.Kexp N e.1.2 r := by
      dsimp [prodExp, Kexp']
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Function.update_of_ne (Nat.ne_of_lt s.2)]
    have hle_abs : (prodExp st.Kexp N e.1.2 r).natAbs ≤ K_new - 1 := by
      have h1 : (prodExp st.Kexp N e.1.2 r).natAbs ≤
          Finset.univ.sup (fun r : Fin N => (prodExp st.Kexp N e.1.2 r).natAbs) :=
        Finset.le_sup (f := fun r : Fin N => (prodExp st.Kexp N e.1.2 r).natAbs) (Finset.mem_univ r)
      have h2 : Finset.univ.sup (fun r : Fin N => (prodExp st.Kexp N e.1.2 r).natAbs) ≤
          Finset.univ.sup (fun e : ETup N =>
            Finset.univ.sup fun r : Fin N => (prodExp st.Kexp N e.1.2 r).natAbs) :=
        Finset.le_sup (f := fun e : ETup N =>
          Finset.univ.sup fun r : Fin N => (prodExp st.Kexp N e.1.2 r).natAbs) (Finset.mem_univ e)
      omega
    have he1 : 1 ≤ e.1.1 := e.2.1
    rw [wExp, hK_at_N, hprod_eq]
    have habs : prodExp st.Kexp N e.1.2 r ≤ ((prodExp st.Kexp N e.1.2 r).natAbs : ℤ) :=
      Int.le_natAbs
    have hmul : (K_new : ℤ) ≤ (e.1.1 : ℤ) * (K_new : ℤ) := by nlinarith
    omega
  let d_prev : ℕ := (Finset.range N).sup fun h => (st.F h).natDegree
  let d_H : ℕ := Finset.univ.sup fun e : ETup N => (HP st.F Kexp' N e).natDegree
  let d_new : ℕ := max 5 (max (d_prev + 1) (d_H + 1))
  have hd_ge : 5 ≤ d_new := le_max_left _ _
  have hd_gt_prev : ∀ h < N, (st.F h).natDegree < d_new := by
    intro h hh
    have h1 : (st.F h).natDegree ≤ d_prev :=
      Finset.le_sup (f := fun h => (st.F h).natDegree) (Finset.mem_range.mpr hh)
    have h2 : d_prev + 1 ≤ d_new := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hword_deg_lt : ∀ e : ETup N, (HP st.F Kexp' N e).natDegree < e.1.1 * d_new := by
    intro e
    have h1 : (HP st.F Kexp' N e).natDegree ≤ d_H :=
      Finset.le_sup (f := fun e => (HP st.F Kexp' N e).natDegree) (Finset.mem_univ e)
    have h2 : d_H + 1 ≤ d_new := (le_max_right _ _).trans (le_max_right _ _)
    have he1 : 1 ≤ e.1.1 := e.2.1
    nlinarith
  let M_prev : ℕ := (Finset.range N).sup st.M
  let M_new : ℕ := max (M_prev + 1) (2 ^ (4 + (∑ r ∈ Finset.range N, (st.F r).natDegree) + d_new) + 1)
  have hM_gt_prev : ∀ h < N, st.M h < M_new := by
    intro h hh
    have h1 : st.M h ≤ M_prev := Finset.le_sup (f := st.M) (Finset.mem_range.mpr hh)
    have h2 : M_prev + 1 ≤ M_new := le_max_left _ _
    omega
  have hM_big : 2 ^ (4 + (∑ r ∈ Finset.range N, (st.F r).natDegree) + d_new) < M_new := by
    have := le_max_right (M_prev + 1) (2 ^ (4 + (∑ r ∈ Finset.range N, (st.F r).natDegree) + d_new) + 1)
    omega
  let primesLeM : Finset PNat :=
    ((Finset.range (M_new + 1)).filter Nat.Prime).attach.image
      fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
  let suppPrimes : Finset PNat := (Finset.range (N + 3)).image nPr
  let S_new : Finset PNat := st.assigned ∪ primesLeM ∪ suppPrimes
  have hS_assigned : st.assigned ⊆ S_new :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hS_M : ∀ p : PNat, p.1 ≤ M_new → p ∈ S_new := by
    intro p hp
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    rw [Finset.mem_image]
    refine ⟨⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), p.2⟩⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩
  have hS_supp : ∀ j ≤ N + 2, nPr j ∈ S_new := by
    intro j hj
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
  let boundL : ℕ := max M_new (S_new.sup (fun p => p.1))
  obtain ⟨ℓ_val, hℓ_ge, hℓ_prime⟩ := Nat.exists_infinite_primes (boundL + 1)
  let ℓ_new : PNat := ⟨ℓ_val, hℓ_prime⟩
  have hℓ_gt_M : M_new < ℓ_new.1 := by
    change M_new < ℓ_val
    have : M_new ≤ boundL := le_max_left _ _
    omega
  have hℓ_not_S : ℓ_new ∉ S_new := by
    intro hmem
    have hle : ℓ_val ≤ S_new.sup (fun p => p.1) :=
      Finset.le_sup (f := fun p : PNat => p.1) hmem
    have : S_new.sup (fun p => p.1) ≤ boundL := le_max_right _ _
    omega
  let assigned' : Finset PNat := insert ℓ_new S_new
  have hex_pt : ∀ p : PNat, ∃ (a b : ℚ_[p.1]) (w : ℕ),
      (p ∈ st.assigned → a = st.α p ∧ b = st.β p ∧ w = st.wGuard p) ∧
      (p ∈ assigned' →
        ¬ IsAlgebraic ℚ a ∧ ‖a‖ ≤ 1 ∧ a.valuation = (if p.1 = 2 then 2 else 1) ∧
        ¬ IsAlgebraic ℚ b ∧ ‖b‖ ≤ 1 ∧ b.valuation = 0 ∧ ‖b - (w : ℚ_[p.1])‖ < 1 ∧
        (p = ℓ_new → 1 < w ∧ w < p.1) ∧
        (p ∉ (if N = 0 then S_new else st.S 0) → Nat.log 2 p.1 ≤ w ∧ w ≤ 2 * Nat.log 2 p.1) ∧
        (p ∉ st.assigned → ∀ h < N, ‖Polynomial.aeval a (st.F h)‖ = 1 ∧ ‖Polynomial.aeval b (st.F h)‖ = 1)) := by
    intro p
    by_cases hpa : p ∈ st.assigned
    · refine ⟨st.α p, st.β p, st.wGuard p, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ?_⟩
      refine ⟨st.hα_trans p hpa, st.hα_norm p hpa, st.hα_val p hpa,
        st.hβ_trans p hpa, st.hβ_norm p hpa, st.hβ_val p hpa, st.hβ_near p hpa,
        fun heq => absurd (heq ▸ hpa) (fun h => hℓ_not_S (hS_assigned h)),
        fun hnot => ?_, fun hnot => absurd hpa hnot⟩
      by_cases hN0 : N = 0
      · simp only [hN0, ↓reduceIte] at hnot
        exact absurd (hS_assigned hpa) hnot
      · simp only [hN0, ↓reduceIte] at hnot
        exact st.hw_range p hpa (Nat.pos_of_ne_zero hN0) hnot
    · by_cases hmem : p ∈ assigned'
      · obtain ⟨a, ha_tr, ha_norm, ha_val⟩ := exists_primary_point p
        have ha_lt1 : ‖a‖ < 1 := by
          have ha0 : a ≠ 0 := fun h0 => ha_tr ⟨X, X_ne_zero, by simp [h0]⟩
          rw [Padic.norm_eq_zpow_neg_valuation ha0, ha_val]
          have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
          split_ifs
          · exact zpow_lt_one_of_neg₀ hp1 (by norm_num)
          · exact zpow_lt_one_of_neg₀ hp1 (by norm_num)
        have hprev_int : ∀ h < N, (∀ j, ‖((st.F h).coeff j : ℚ_[p.1])‖ ≤ 1) ∧
            ‖((st.F h).coeff 0 : ℚ_[p.1])‖ = 1 := by
          intro h hh
          exact st.hF_int_out h hh p fun hpS => hpa (st.hS_sub h hh hpS)
        have hprev_a : ∀ h < N, ‖Polynomial.aeval a (st.F h)‖ = 1 := fun h hh =>
          padic_aeval_norm_eq_one_of_lt_one p (st.F h) (hprev_int h hh).1 (hprev_int h hh).2 ha_lt1
        by_cases huse_log : 0 < N ∨ p = ℓ_new
        · have hp_big : 2 ^ (4 + ∑ h : Fin N, (st.F h.1).natDegree) < p.1 := by
            have hsum_eq : ∑ h : Fin N, (st.F h.1).natDegree =
                ∑ r ∈ Finset.range N, (st.F r).natDegree :=
              Fin.sum_univ_eq_sum_range (fun r => (st.F r).natDegree) N
            rw [hsum_eq]
            rcases huse_log with hNpos | rfl
            · have hM_lt : st.M (N - 1) < p.1 := by
                by_contra hle; push Not at hle
                exact hpa (st.hS_sub (N - 1) (by omega) (st.hS_M (N - 1) (by omega) p hle))
              have hmb := st.hM_big (N - 1) (by omega)
              rw [show N - 1 + 1 = N by omega] at hmb
              exact hmb.trans hM_lt
            · have hpow_le : 2 ^ (4 + ∑ r ∈ Finset.range N, (st.F r).natDegree) ≤
                  2 ^ (4 + (∑ r ∈ Finset.range N, (st.F r).natDegree) + d_new) :=
                Nat.pow_le_pow_right (by decide) (by omega)
              exact (hpow_le.trans_lt hM_big).trans hℓ_gt_M
          obtain ⟨w, hw1, hw2, hw_gt1, hw_ltp, hw_unit⟩ :=
            exists_guard_residue p N (fun h : Fin N => st.F h.1)
              (fun h => st.hF_monic h.1 h.2) (fun h j => (hprev_int h.1 h.2).1 j) hp_big
          obtain ⟨b, hb_tr, hb_norm, hb_near, hb_val⟩ :=
            exists_guard_point p w (by omega) hw_ltp
          refine ⟨a, b, w, fun h => absurd h hpa, fun _ => ?_⟩
          refine ⟨ha_tr, ha_norm, ha_val, hb_tr, hb_norm, hb_val, hb_near,
            fun _ => ⟨hw_gt1, hw_ltp⟩, fun _ => ⟨hw1, hw2⟩, fun _ h hh => ?_⟩
          refine ⟨hprev_a h hh, ?_⟩
          have hw_norm : ‖(w : ℚ_[p.1])‖ ≤ 1 := by
            change ‖((w : ℤ_[p.1]) : ℚ_[p.1])‖ ≤ 1; exact PadicInt.norm_le_one _
          exact padic_aeval_norm_eq_one_of_near p (st.F h) (hprev_int h hh).1
            hb_norm hw_norm hb_near (hw_unit ⟨h, hh⟩)
        · push Not at huse_log
          have hN0 : N = 0 := Nat.eq_zero_of_le_zero huse_log.1
          obtain ⟨b, hb_tr, hb_norm, hb_near, hb_val⟩ :=
            exists_guard_point p 1 (by decide) p.2.one_lt
          refine ⟨a, b, 1, fun h => absurd h hpa, fun _ => ?_⟩
          refine ⟨ha_tr, ha_norm, ha_val, hb_tr, hb_norm, hb_val, hb_near,
            fun heq => absurd heq huse_log.2, fun hnot => ?_, fun _ h hh => by omega⟩
          simp only [hN0, ↓reduceIte] at hnot
          have hpS : p ∈ S_new := by
            rcases Finset.mem_insert.mp hmem with rfl | hS
            · exact absurd rfl huse_log.2
            · exact hS
          exact absurd hpS hnot
      · exact ⟨0, 0, 1, fun h => absurd h hpa, fun h => absurd h hmem⟩
  choose α' β' wGuard' hpt_ext hpt_prop using hex_pt
  exact ⟨{
    K_new := K_new
    d_new := d_new
    M_new := M_new
    S_new := S_new
    ℓ_new := ℓ_new
    assigned' := assigned'
    α' := α'
    β' := β'
    wGuard' := wGuard'
    hK_pos := hK_pos
    hword_exp_pos := hword_exp_pos
    hd_ge := hd_ge
    hd_gt_prev := hd_gt_prev
    hword_deg_lt := hword_deg_lt
    hM_gt_prev := hM_gt_prev
    hM_big := hM_big
    hS_assigned := hS_assigned
    hS_M := hS_M
    hS_supp := hS_supp
    hℓ_not_S := hℓ_not_S
    hℓ_gt_M := hℓ_gt_M
    hassigned'_eq := rfl
    hext_pts := fun p hp => hpt_ext p hp
    hα'_trans := fun p hp => (hpt_prop p hp).1
    hα'_norm := fun p hp => (hpt_prop p hp).2.1
    hα'_val := fun p hp => (hpt_prop p hp).2.2.1
    hβ'_trans := fun p hp => (hpt_prop p hp).2.2.2.1
    hβ'_norm := fun p hp => (hpt_prop p hp).2.2.2.2.1
    hβ'_val := fun p hp => (hpt_prop p hp).2.2.2.2.2.1
    hβ'_near := fun p hp => (hpt_prop p hp).2.2.2.2.2.2.1
    hw'_ℓ_gt1 := (hpt_prop ℓ_new (Finset.mem_insert_self _ _)).2.2.2.2.2.2.2.1 rfl
    hw'_range := fun p hp => (hpt_prop p hp).2.2.2.2.2.2.2.2.1
    hprev_F_unit := fun p hp => (hpt_prop p hp).2.2.2.2.2.2.2.2.2
  }⟩

/-! ### Helper lemmas for stage `N` polynomial verification -/

lemma UOfFK_congr {F1 F2 : ℕ → ℚ[X]} {K1 K2 : ℕ → ℕ} {h : ℕ}
    (hF : ∀ r ≤ h, F1 r = F2 r) (hK : K1 h = K2 h) :
    UFK F1 K1 h = UFK F2 K2 h := by
  simp only [UFK, BP, hF h le_rfl, hK]
  congr 3
  exact Finset.prod_congr rfl fun r hr => hF r (Finset.mem_range.mp hr).le

lemma aOfFK_congr {F1 F2 : ℕ → ℚ[X]} {K1 K2 : ℕ → ℕ} :
    ∀ n : ℕ, (∀ r ≤ 2 * n, F1 r = F2 r ∧ K1 r = K2 r) →
      aFK F1 K1 n = aFK F2 K2 n
  | 0, _ => rfl
  | m + 1, h => by
    simp only [aFK]
    rw [aOfFK_congr m (fun r hr => h r (by omega)),
        UOfFK_congr (fun r hr => (h r (by simp [bIdx] at hr; omega)).1)
          (h (bIdx (m + 1)) (by simp [bIdx])).2,
        UOfFK_congr (fun r hr => (h r (by simp [qIdx] at hr; omega)).1)
          (h (qIdx m) (by simp [qIdx]; omega)).2]

lemma HPoly_congr {F1 F2 : ℕ → ℚ[X]} {K1 K2 : ℕ → ℕ} {i : ℕ} (e : ETup i)
    (hF : ∀ r < i, F1 r = F2 r) (hK : ∀ r ≤ i, K1 r = K2 r) :
    HP F1 K1 i e = HP F2 K2 i e := by
  dsimp [HP]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [hF r.1 r.2]
  congr 2
  dsimp [wExp, prodExp]
  rw [hK i le_rfl]
  congr 2
  exact Finset.sum_congr rfl fun s _ => by rw [hK s.1 s.2.le]

lemma aOfFK_ne_zero {F : ℕ → ℚ[X]} {Kexp : ℕ → ℕ} :
    ∀ n : ℕ, (∀ r ≤ 2 * n, F r ≠ 0) → aFK F Kexp n ≠ 0
  | 0, _ => RatFunc.X_ne_zero
  | m + 1, hF => by
    have hU : ∀ r ≤ 2 * (m + 1), UFK F Kexp r ≠ 0 := by
      intro r hr
      refine div_ne_zero (RatFunc.algebraMap_ne_zero (hF r hr)) ?_
      refine RatFunc.algebraMap_ne_zero (pow_ne_zero _ ?_)
      exact Finset.prod_ne_zero_iff.mpr fun s hs => hF s (le_trans (Finset.mem_range.mp hs).le hr)
    simp only [aFK]
    exact div_ne_zero (mul_ne_zero (aOfFK_ne_zero m (fun r hr => hF r (by omega)))
      (hU (bIdx (m + 1)) (by simp [bIdx]))) (hU (qIdx m) (by simp [qIdx]; omega))

lemma aFK_vprof {F : ℕ → ℚ[X]} {Kexp : ℕ → ℕ}
    (p : PNat) (α β : ℚ_[p.1])
    (hα : ¬ IsAlgebraic ℚ α) (hβ : ¬ IsAlgebraic ℚ β)
    (hα_val : α.valuation = if p.1 = 2 then 2 else 1) (hβ_val : β.valuation = 0) :
    ∀ n : ℕ, (∀ r ≤ 2 * n, F r ≠ 0) →
      (∀ r ≤ 2 * n, (evRF α hα (UFK F Kexp r)).valuation =
        pVal r (Nat.count Nat.Prime p.1)) →
      (∀ r ≤ 2 * n, (evRF β hβ (UFK F Kexp r)).valuation = 0) →
      (evRF α hα (aFK F Kexp n)).valuation =
        (let j := Nat.count Nat.Prime p.1
         if j < 2 * n then 0 else if j = 2 * n then 2 else 1) ∧
      (evRF β hβ (aFK F Kexp n)).valuation = 0
  | 0, _, _, _ => by
    simp only [aFK, evalRatFunc_X, mul_zero, Nat.not_lt_zero, ↓reduceIte, hβ_val, and_true]
    rw [hα_val]
    have hcnt : Nat.count Nat.Prime p.1 = 0 ↔ p.1 = 2 := by
      constructor
      · intro h0
        have := Nat.nth_count p.2
        rw [h0] at this
        simpa [nPr] using this.symm.trans nthPrime_zero
      · intro h2
        have h := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime 0
        have h0 : Nat.nth Nat.Prime 0 = 2 := nthPrime_zero
        rw [h2, ← h0]; exact h
    by_cases hp2 : p.1 = 2
    · rw [if_pos hp2, if_pos (hcnt.mpr hp2)]
    · rw [if_neg hp2, if_neg (fun h => hp2 (hcnt.mp h))]
  | m + 1, hF, hUα, hUβ => by
    obtain ⟨ihα, ihβ⟩ := aFK_vprof p α β hα hβ hα_val hβ_val m
      (fun r hr => hF r (by omega)) (fun r hr => hUα r (by omega)) (fun r hr => hUβ r (by omega))
    have hU_ne : ∀ r ≤ 2 * (m + 1), UFK F Kexp r ≠ 0 := by
      intro r hr
      refine div_ne_zero (RatFunc.algebraMap_ne_zero (hF r hr)) ?_
      exact RatFunc.algebraMap_ne_zero (pow_ne_zero _
        (Finset.prod_ne_zero_iff.mpr fun s hs => hF s (le_trans (Finset.mem_range.mp hs).le hr)))
    have ha_ne : aFK F Kexp m ≠ 0 := aOfFK_ne_zero m (fun r hr => hF r (by omega))
    have hb_ne : UFK F Kexp (bIdx (m + 1)) ≠ 0 := hU_ne (bIdx (m + 1)) (by simp [bIdx])
    have hq_ne : UFK F Kexp (qIdx m) ≠ 0 := hU_ne (qIdx m) (by simp [qIdx]; omega)
    have heval_ne : ∀ (γ : ℚ_[p.1]) (hγ : ¬ IsAlgebraic ℚ γ) {x : RF ℚ},
        x ≠ 0 → evRF γ hγ x ≠ 0 := fun γ hγ x hx => map_ne_zero_of_mem_nonZeroDivisors _
          (evRF γ hγ).injective (mem_nonZeroDivisors_of_ne_zero hx)
    have hstep : ∀ (γ : ℚ_[p.1]) (hγ : ¬ IsAlgebraic ℚ γ),
        (evRF γ hγ (aFK F Kexp (m + 1))).valuation =
          (evRF γ hγ (aFK F Kexp m)).valuation +
          (evRF γ hγ (UFK F Kexp (bIdx (m + 1)))).valuation -
          (evRF γ hγ (UFK F Kexp (qIdx m))).valuation := by
      intro γ hγ
      simp only [aFK, div_eq_mul_inv, map_mul, map_inv₀]
      rw [Padic.valuation_mul (mul_ne_zero (heval_ne γ hγ ha_ne) (heval_ne γ hγ hb_ne))
            (inv_ne_zero (heval_ne γ hγ hq_ne)),
          Padic.valuation_mul (heval_ne γ hγ ha_ne) (heval_ne γ hγ hb_ne),
          Padic.valuation_inv, sub_eq_add_neg]
    constructor
    · rw [hstep α hα, ihα, hUα (bIdx (m + 1)) (by simp [bIdx]),
          hUα (qIdx m) (by simp [qIdx]; omega), prescribedVal_bIdx, prescribedVal_qIdx]
      dsimp only
      set j := Nat.count Nat.Prime p.1
      split_ifs <;> omega
    · rw [hstep β hβ, ihβ, hUβ (bIdx (m + 1)) (by simp [bIdx]),
          hUβ (qIdx m) (by simp [qIdx]; omega)]
      simp

lemma stage_target_ratio_props (p : PNat) {x η : ℚ_[p.1]} (hη : η ≠ 0) {r : ℕ} (hr : 1 ≤ r)
    (hdiff : ‖x - η‖ ≤ ((p.1 : ℝ)⁻¹) ^ r * ‖η‖) :
    x ≠ 0 ∧ x.valuation = η.valuation ∧ ‖η / x - 1‖ ≤ ((p.1 : ℝ)⁻¹) ^ r := by
  have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
  have hpr_lt : ((p.1 : ℝ)⁻¹) ^ r < 1 :=
    pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) (by omega)
  have hlt : ‖x - η‖ < ‖η‖ :=
    hdiff.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hη) hpr_lt)
  have hx_norm : ‖x‖ = ‖η‖ := by
    have : x = η + (x - η) := by ring
    rw [this, pnorm_add_l hlt]
  have hx_ne : x ≠ 0 := by intro h; rw [h, norm_zero] at hx_norm; exact hη (norm_eq_zero.mp hx_norm.symm)
  have hx_val : x.valuation = η.valuation :=
    pval_of_norm hx_ne (by rw [hx_norm, Padic.norm_eq_zpow_neg_valuation hη])
  have hinv_diff : ‖η / x - 1‖ ≤ ((p.1 : ℝ)⁻¹) ^ r := by
    have heq : η / x - 1 = -(x - η) / x := by field_simp [hx_ne]; ring
    rw [heq, norm_div, norm_neg, hx_norm]
    exact (div_le_iff₀ (norm_pos_iff.mpr hη)).mpr hdiff
  exact ⟨hx_ne, hx_val, hinv_diff⟩

lemma stage_div_As_of_approx (p : PNat) (N s a : ℕ) (ha : 1 ≤ a)
    {α β c0 : ℚ_[p.1]} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (hαβ : α * β ≠ 0)
    (hc0 : c0 ≠ 0) (hc0_inv : ‖c0⁻¹‖ ≤ 1)
    {J F H : ℚ_[p.1][X]}
    (hJ : InAs p s (C (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N) * J))
    (hH : InAs p s (C (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N) * H))
    (hFdiff : InAs p s (C (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N) *
      (F - (J + C (c0 / (α * β)) * ((X - C α) * (X - C β)))))) :
    let g : ℚ_[p.1][X] := C ((p.1 : ℚ_[p.1]) ^ (2 * s)) * ((X - C α) * (X - C β))
    ∃ u v : ℚ_[p.1][X], InAs p s u ∧ InAs p s v ∧
      g ^ a * H = C ((p.1 : ℚ_[p.1]) ^ N) * (u * H + v * F ^ a) := by
  dsimp only
  let L : ℚ_[p.1][X] := (X - C α) * (X - C β)
  let g : ℚ_[p.1][X] := C ((p.1 : ℚ_[p.1]) ^ (2 * s)) * L
  let c : ℚ_[p.1] := (p.1 : ℚ_[p.1]) ^ (2 * s) * (α * β)
  have hc_norm : ‖c‖ ≤ 1 := by
    dsimp [c]
    rw [norm_mul, norm_pow, Padic.norm_p, norm_mul]
    have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
    have hps : ((p.1 : ℝ)⁻¹) ^ (2 * s) ≤ 1 := pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1).le
    calc ((p.1 : ℝ)⁻¹) ^ (2 * s) * (‖α‖ * ‖β‖) ≤ 1 * (1 * 1) :=
          mul_le_mul hps (mul_le_mul hα hβ (norm_nonneg _) zero_le_one) (by positivity) zero_le_one
      _ = 1 := by norm_num
  have hpN_ne : (p.1 : ℚ_[p.1]) ^ N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)
  let f : ℚ_[p.1][X] := C (c * c0⁻¹) * F
  let r0 : ℚ_[p.1][X] :=
    C (-c) * (C (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N) * (F - (J + C (c0 / (α * β)) * L)) +
      C (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N) * J)
  have hr0_in : InAs p s r0 :=
    inAs_mul (inAs_C p s (by rw [norm_neg]; exact hc_norm)) (inAs_add hFdiff hJ)
  have hgf : g - f = C ((p.1 : ℚ_[p.1]) ^ N) * r0 := by
    have hcoeff1 : (p.1 : ℚ_[p.1]) ^ N * ((-c) * (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N)) = -(c * c0⁻¹) := by
      field_simp [hpN_ne]
    have hcoeff2 : c * c0⁻¹ * (c0 / (α * β)) = (p.1 : ℚ_[p.1]) ^ (2 * s) := by
      dsimp [c]
      calc (p.1 : ℚ_[p.1]) ^ (2 * s) * (α * β) * c0⁻¹ * (c0 / (α * β))
          = (p.1 : ℚ_[p.1]) ^ (2 * s) * ((α * β) * (c0⁻¹ * c0) / (α * β)) := by ring
        _ = (p.1 : ℚ_[p.1]) ^ (2 * s) * ((α * β) / (α * β)) := by rw [inv_mul_cancel₀ hc0, mul_one]
        _ = (p.1 : ℚ_[p.1]) ^ (2 * s) := by rw [div_self hαβ, mul_one]
    dsimp [g, f, r0]
    have hC1 : C ((p.1 : ℚ_[p.1]) ^ N) * (C (-c) * C (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N)) =
        C (-(c * c0⁻¹)) := by
      rw [← map_mul, ← map_mul, hcoeff1]
    have hC2 : C (c * c0⁻¹) * C (c0 / (α * β)) = C ((p.1 : ℚ_[p.1]) ^ (2 * s)) := by
      rw [← map_mul, hcoeff2]
    calc C ((p.1 : ℚ_[p.1]) ^ (2 * s)) * L - C (c * c0⁻¹) * F
        = C (-(c * c0⁻¹)) * (F - (J + C (c0 / (α * β)) * L) + J) := by
          rw [map_neg]
          linear_combination -hC2 * L
      _ = C ((p.1 : ℚ_[p.1]) ^ N) * (C (-c) * (C (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N) *
            (F - (J + C (c0 / (α * β)) * L)) + C (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N) * J)) := by
          linear_combination -hC1 * (F - (J + C (c0 / (α * β)) * L) + J)
  have hg_in : InAs p s g := inAs_g p s hα hβ
  have hf_in : InAs p s f := by
    have hf_eq : f = g - C ((p.1 : ℚ_[p.1]) ^ N) * r0 := by rw [← hgf]; ring
    rw [hf_eq]
    have hpN_norm : ‖(p.1 : ℚ_[p.1]) ^ N‖ ≤ 1 := by
      rw [norm_pow, Padic.norm_p]
      have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
      exact pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1).le
    exact inAs_sub hg_in (inAs_mul (inAs_C p s hpN_norm) hr0_in)
  obtain ⟨u, hu_in, hu_eq⟩ := inAs_pow_sub_pow hf_in hg_in ⟨r0, hr0_in, hgf⟩ a
  let v : ℚ_[p.1][X] :=
    C (c ^ a * (c0⁻¹) ^ (a - 1)) * (C (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N) * H)
  have hv_in : InAs p s v := by
    refine inAs_mul (inAs_C p s ?_) hH
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖c‖ ^ a * ‖c0⁻¹‖ ^ (a - 1) ≤ 1 ^ a * 1 ^ (a - 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc_norm _)
            (pow_le_pow_left₀ (norm_nonneg _) hc0_inv _) (by positivity) (by positivity)
      _ = 1 := by simp
  refine ⟨u, v, hu_in, hv_in, ?_⟩
  have hfa : f ^ a * H = C ((p.1 : ℚ_[p.1]) ^ N) * (v * F ^ a) := by
    have hcoeff : (p.1 : ℚ_[p.1]) ^ N * (c ^ a * (c0⁻¹) ^ (a - 1) * (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N)) =
        (c * c0⁻¹) ^ a := by
      have hc0a : (c0⁻¹) ^ (a - 1) * c0⁻¹ = (c0⁻¹) ^ a := by
        rw [← pow_succ, Nat.sub_add_cancel ha]
      calc (p.1 : ℚ_[p.1]) ^ N * (c ^ a * (c0⁻¹) ^ (a - 1) * (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N))
          = c ^ a * ((c0⁻¹) ^ (a - 1) * c0⁻¹) * ((p.1 : ℚ_[p.1]) ^ N / (p.1 : ℚ_[p.1]) ^ N) := by ring
        _ = c ^ a * (c0⁻¹) ^ a * 1 := by rw [hc0a, div_self hpN_ne]
        _ = (c * c0⁻¹) ^ a := by rw [mul_one, ← mul_pow]
    dsimp [f, v]
    rw [mul_pow, ← map_pow]
    have hC : C ((p.1 : ℚ_[p.1]) ^ N) * (C (c ^ a * (c0⁻¹) ^ (a - 1)) * C (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N)) =
        C ((c * c0⁻¹) ^ a) := by
      rw [← map_mul, ← map_mul, hcoeff]
    linear_combination -hC * H * F ^ a
  calc g ^ a * H = (g ^ a - f ^ a) * H + f ^ a * H := by ring
    _ = (C ((p.1 : ℚ_[p.1]) ^ N) * u) * H + C ((p.1 : ℚ_[p.1]) ^ N) * (v * F ^ a) := by
        rw [hu_eq, hfa]
    _ = C ((p.1 : ℚ_[p.1]) ^ N) * (u * H + v * F ^ a) := by ring

lemma exists_deriv_c0_threshold (p : PNat) (N a : ℕ) (ha : 1 ≤ a)
    (η J' slope H H' : ℚ_[p.1]) (hη : η ≠ 0) (hslope : slope ≠ 0) (hH : H ≠ 0) :
    ∃ M_exp : ℕ, ∀ c0 : ℚ_[p.1], c0 ≠ 0 → c0.valuation ≤ -(M_exp : ℤ) →
      let num := (a : ℚ_[p.1]) * η ^ (a - 1) * (J' + c0 * slope) * H - η ^ a * H'
      let D0 := num / H ^ 2
      num ≠ 0 ∧ D0 ≠ 0 ∧ D0.valuation ≤ -(N : ℤ) := by
  let A_const : ℚ_[p.1] := (a : ℚ_[p.1]) * η ^ (a - 1) * J' * H - η ^ a * H'
  let B_slope : ℚ_[p.1] := (a : ℚ_[p.1]) * η ^ (a - 1) * slope * H
  have ha0 : (a : ℚ_[p.1]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB : B_slope ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 (pow_ne_zero _ hη)) hslope) hH
  have hH2 : H ^ 2 ≠ 0 := pow_ne_zero 2 hH
  let target : ℤ := min (A_const.valuation - 1) (-(N : ℤ) + (H ^ 2).valuation)
  let M_exp : ℕ := (B_slope.valuation - target).toNat + 1
  refine ⟨M_exp, fun c0 hc0 hc0_val => ?_⟩
  dsimp only
  have hnum_eq : (a : ℚ_[p.1]) * η ^ (a - 1) * (J' + c0 * slope) * H - η ^ a * H' =
      c0 * B_slope + A_const := by dsimp [A_const, B_slope]; ring
  have hcB_ne : c0 * B_slope ≠ 0 := mul_ne_zero hc0 hB
  have hcB_val : (c0 * B_slope).valuation ≤ target := by
    rw [Padic.valuation_mul hc0 hB]
    omega
  have hlt_norm : ‖A_const‖ < ‖c0 * B_slope‖ := by
    by_cases hA0 : A_const = 0
    · rw [hA0, norm_zero]; exact norm_pos_iff.mpr hcB_ne
    · rw [Padic.norm_eq_zpow_neg_valuation hA0, Padic.norm_eq_zpow_neg_valuation hcB_ne]
      have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
      exact zpow_lt_zpow_right₀ hp1 (by have : target ≤ A_const.valuation - 1 := min_le_left _ _; omega)
  have hnum_norm : ‖c0 * B_slope + A_const‖ = ‖c0 * B_slope‖ :=
    pnorm_add_l hlt_norm
  have hnum_ne : c0 * B_slope + A_const ≠ 0 := by
    intro h; rw [h, norm_zero] at hnum_norm; exact hcB_ne (norm_eq_zero.mp hnum_norm.symm)
  have hnum_val : (c0 * B_slope + A_const).valuation = (c0 * B_slope).valuation :=
    pval_of_norm hnum_ne (by rw [hnum_norm, Padic.norm_eq_zpow_neg_valuation hcB_ne])
  rw [hnum_eq]
  refine ⟨hnum_ne, div_ne_zero hnum_ne hH2, ?_⟩
  rw [div_eq_mul_inv, Padic.valuation_mul hnum_ne (inv_ne_zero hH2), Padic.valuation_inv, hnum_val]
  have : target ≤ -(N : ℤ) + (H ^ 2).valuation := min_le_right _ _
  omega

/-- Local + global choice of the stage-`N` polynomial `F_N`. -/
lemma ex_stage_poly {enumAlg : ℕ → Qbar} {N : ℕ}
    (st : SData enumAlg N) (su : SSetup st) :
    let Kexp' := Function.update st.Kexp N su.K_new
    ∃ F_new : ℚ[X],
      F_new.Monic ∧ Irreducible F_new ∧ F_new.natDegree = su.d_new ∧ F_new.coeff 0 ≠ 0 ∧
      (∀ q : PNat, q ∉ su.S_new →
        (∀ j, ‖(F_new.coeff j : ℚ_[q.1])‖ ≤ 1) ∧ ‖(F_new.coeff 0 : ℚ_[q.1])‖ = 1) ∧
      (∀ p ∈ su.assigned', ∀ (hp : p ∈ su.assigned'),
        let F' := Function.update st.F N F_new
        (evRF (su.α' p) (su.hα'_trans p hp) (UFK F' Kexp' N)).valuation =
          pVal N (Nat.count Nat.Prime p.1) ∧
        (evRF (su.β' p) (su.hβ'_trans p hp) (UFK F' Kexp' N)).valuation = 0) ∧
      (∀ (n : ℕ), N = qIdx n → ∀ (p : PNat) (hp : p ∈ su.S_new),
        let F' := Function.update st.F N F_new
        let hp' : p ∈ su.assigned' := su.hassigned'_eq ▸ Finset.mem_insert_of_mem hp
        (Nat.count Nat.Prime p.1 < 2 * n →
          ‖evRF (su.α' p) (su.hα'_trans p hp') (aFK F' Kexp' (n + 1) - 1)‖ ≤
            ((p.1 : ℝ)⁻¹) ^ (max 1 n)) ∧
        ‖evRF (su.β' p) (su.hβ'_trans p hp') (aFK F' Kexp' (n + 1) - 1)‖ ≤
          ((p.1 : ℝ)⁻¹) ^ (max 1 n)) ∧
      (∀ idx < N, (∀ r < N, Polynomial.aeval (enumAlg idx) (st.F r) ≠ 0) →
        Polynomial.aeval (enumAlg idx) F_new ≠ 0) ∧
      (∀ idx1 < N, ∀ idx2 < N, enumAlg idx1 ≠ enumAlg idx2 →
        (∀ r < N, Polynomial.aeval (enumAlg idx1) (st.F r) ≠ 0) →
        (∀ r < N, Polynomial.aeval (enumAlg idx2) (st.F r) ≠ 0) →
        ∀ e : ETup N,
          Polynomial.aeval (enumAlg idx1) (F_new ^ e.1.1) *
            Polynomial.aeval (enumAlg idx2) (HP st.F Kexp' N e) ≠
          Polynomial.aeval (enumAlg idx2) (F_new ^ e.1.1) *
            Polynomial.aeval (enumAlg idx1) (HP st.F Kexp' N e)) ∧
      (∀ idx < N, (∀ r < N, Polynomial.aeval (enumAlg idx) (st.F r) ≠ 0) →
        ∀ e : ETup N,
          Polynomial.aeval (enumAlg idx) ((F_new ^ e.1.1).derivative * HP st.F Kexp' N e -
            F_new ^ e.1.1 * (HP st.F Kexp' N e).derivative) ≠ 0) ∧
      (∀ p ∈ su.S_new, ∀ isGuard : Bool, ∀ e : ETup N,
        let γ := if isGuard then su.β' p else su.α' p
        let P := (F_new ^ e.1.1).map (algebraMap ℚ ℚ_[p.1])
        let H := (HP st.F Kexp' N e).map (algebraMap ℚ ℚ_[p.1])
        let D := (P.derivative.eval γ * H.eval γ - P.eval γ * H.derivative.eval γ) / H.eval γ ^ 2
        D ≠ 0 ∧ D.valuation ≤ -(N : ℤ)) ∧
      (∀ p ∈ su.S_new, ∀ s ≤ N, ∀ e : ETup N,
        let g : ℚ_[p.1][X] := C ((p.1 : ℚ_[p.1]) ^ (2 * s)) * ((X - C (su.α' p)) * (X - C (su.β' p)))
        ∃ u v : ℚ_[p.1][X], InAs p s u ∧ InAs p s v ∧
          g ^ e.1.1 * (HP st.F Kexp' N e).map (algebraMap ℚ ℚ_[p.1]) =
          C ((p.1 : ℚ_[p.1]) ^ N) *
            (u * (HP st.F Kexp' N e).map (algebraMap ℚ ℚ_[p.1]) +
              v * (F_new.map (algebraMap ℚ ℚ_[p.1])) ^ e.1.1)) := by
  classical
  dsimp only
  have : Finite (ETup N) := finite_expTuple N
  let _ : Fintype (ETup N) := Fintype.ofFinite (ETup N)
  let Kexp' := Function.update st.Kexp N su.K_new
  let BN : ℚ[X] := BP st.F Kexp' N
  have hBN_ne : BN ≠ 0 := by
    dsimp [BN, BP]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun r hr =>
      (st.hF_monic r (Finset.mem_range.mp hr)).ne_zero)
  have hH_ne : ∀ e : ETup N, HP st.F Kexp' N e ≠ 0 := fun e =>
    Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (st.hF_monic r.1 r.2).ne_zero
  have hprev_U : ∀ (p : PNat) (hp : p ∈ su.assigned'), ∀ h < N,
      (evRF (su.α' p) (su.hα'_trans p hp) (UFK st.F Kexp' h)).valuation =
        pVal h (Nat.count Nat.Prime p.1) ∧
      (evRF (su.β' p) (su.hβ'_trans p hp) (UFK st.F Kexp' h)).valuation = 0 := by
    intro p hp h hh
    have hUeq : UFK st.F Kexp' h = UFK st.F st.Kexp h :=
      UOfFK_congr (fun _ _ => rfl) (Function.update_of_ne (Nat.ne_of_lt hh) _ _)
    rw [hUeq]
    by_cases hpa : p ∈ st.assigned
    · obtain ⟨hα, hβ, _⟩ := su.hext_pts p hpa
      have heqα : evRF (su.α' p) (su.hα'_trans p hp) = evRF (st.α p) (st.hα_trans p hpa) := by
        congr 1
      have heqβ : evRF (su.β' p) (su.hβ'_trans p hp) = evRF (st.β p) (st.hβ_trans p hpa) := by
        congr 1
      rw [heqα, heqβ]
      exact ⟨st.hU_prim h hh p hpa, st.hU_guard h hh p hpa⟩
    · -- p is newly assigned, so every st.F r (r < N) has norm 1 at α' p and β' p
      have hcnt : h + 2 < Nat.count Nat.Prime p.1 := by
        by_contra hle; push Not at hle
        have hmem : nPr (Nat.count Nat.Prime p.1) ∈ st.S h := st.hS_supp h hh _ hle
        have heqp : nPr (Nat.count Nat.Prime p.1) = p := Subtype.ext (Nat.nth_count p.2)
        rw [heqp] at hmem
        exact hpa (st.hS_sub h hh hmem)
      rw [prescribedVal_support_bound h _ hcnt]
      have hval_zero : ∀ (γ : ℚ_[p.1]) (hγ : ¬ IsAlgebraic ℚ γ),
          (∀ r ≤ h, ‖Polynomial.aeval γ (st.F r)‖ = 1) →
          (evRF γ hγ (UFK st.F st.Kexp h)).valuation = 0 := by
        intro γ hγ h1
        have hF_ne : Polynomial.aeval γ (st.F h) ≠ 0 := fun h0 => by
          have := h1 h le_rfl; rw [h0, norm_zero] at this; norm_num at this
        have hB_norm : ‖Polynomial.aeval γ (BP st.F st.Kexp h)‖ = 1 := by
          simp only [BP, map_pow, map_prod, norm_pow, norm_prod]
          rw [Finset.prod_eq_one fun r hr => h1 r (Finset.mem_range.mp hr).le, one_pow]
        have hB_ne : Polynomial.aeval γ (BP st.F st.Kexp h) ≠ 0 := fun h0 => by
          rw [h0, norm_zero] at hB_norm; norm_num at hB_norm
        have hU_norm : ‖evRF γ hγ (UFK st.F st.Kexp h)‖ = 1 := by
          simp only [UFK, map_div₀, evRF_alg, norm_div, h1 h le_rfl, hB_norm, div_one]
        exact pval_of_norm
          (fun h0 => by rw [h0, norm_zero] at hU_norm; norm_num at hU_norm) (by simpa using hU_norm)
      exact ⟨hval_zero _ _ fun r hr => (su.hprev_F_unit p hp hpa r (lt_of_le_of_lt hr hh)).1,
             hval_zero _ _ fun r hr => (su.hprev_F_unit p hp hpa r (lt_of_le_of_lt hr hh)).2⟩
  let isRefined (p : PNat) (isGuard : Bool) : Prop :=
    N ≥ 2 ∧ N % 2 = 0 ∧ (isGuard = true ∨ Nat.count Nat.Prime p.1 < 2 * ((N - 2) / 2))
  let targetAt (p : PNat) (hp : p ∈ su.S_new) (isGuard : Bool) : ℚ_[p.1] :=
    let hp' : p ∈ su.assigned' := su.hassigned'_eq ▸ Finset.mem_insert_of_mem hp
    let γ := if isGuard then su.β' p else su.α' p
    let hγ : ¬ IsAlgebraic ℚ γ := by cases isGuard <;> [exact su.hα'_trans p hp'; exact su.hβ'_trans p hp']
    if h : isRefined p isGuard then
      let n := (N - 2) / 2
      evRF γ hγ (ιQ BN *
        aFK st.F Kexp' n * UFK st.F Kexp' (bIdx (n + 1)))
    else
      (p.1 : ℚ_[p.1]) ^ (if isGuard then 0 else pVal N (Nat.count Nat.Prime p.1)) *
        Polynomial.aeval γ BN
  have htarget_spec : ∀ (p : PNat) (hp : p ∈ su.S_new) (isGuard : Bool),
      let hp' : p ∈ su.assigned' := su.hassigned'_eq ▸ Finset.mem_insert_of_mem hp
      let γ := if isGuard then su.β' p else su.α' p
      let η := targetAt p hp isGuard
      η ≠ 0 ∧ (η / Polynomial.aeval γ BN).valuation =
        if isGuard then 0 else (pVal N (Nat.count Nat.Prime p.1) : ℤ) := by
    intro p hp isGuard
    dsimp only
    let hp' : p ∈ su.assigned' := su.hassigned'_eq ▸ Finset.mem_insert_of_mem hp
    let γ := if isGuard then su.β' p else su.α' p
    have hγ : ¬ IsAlgebraic ℚ γ := by cases isGuard <;> [exact su.hα'_trans p hp'; exact su.hβ'_trans p hp']
    have hBγ_ne : Polynomial.aeval γ BN ≠ 0 := fun h0 => hγ ⟨BN, hBN_ne, h0⟩
    by_cases href : isRefined p isGuard
    · set n := (N - 2) / 2
      have hNq : N = qIdx n := by dsimp [qIdx, n]; rcases href with ⟨h1, h2, _⟩; omega
      have h2n_lt : ∀ r ≤ 2 * n, r < N := fun r hr => by omega
      have hFne : ∀ r ≤ 2 * n, st.F r ≠ 0 := fun r hr => (st.hF_monic r (h2n_lt r hr)).ne_zero
      have hU_p := aFK_vprof p (su.α' p) (su.β' p)
        (su.hα'_trans p hp') (su.hβ'_trans p hp') (su.hα'_val p hp') (su.hβ'_val p hp')
        n hFne (fun r hr => (hprev_U p hp' r (h2n_lt r hr)).1)
        (fun r hr => (hprev_U p hp' r (h2n_lt r hr)).2)
      have hb_lt : bIdx (n + 1) < N := by simp [bIdx]; omega
      have han_ne : aFK st.F Kexp' n ≠ 0 := aOfFK_ne_zero n hFne
      have hbn_ne : UFK st.F Kexp' (bIdx (n + 1)) ≠ 0 := by
        refine div_ne_zero (RatFunc.algebraMap_ne_zero (st.hF_monic _ hb_lt).ne_zero) ?_
        exact RatFunc.algebraMap_ne_zero (pow_ne_zero _
          (Finset.prod_ne_zero_iff.mpr fun r hr => (st.hF_monic r (lt_trans (Finset.mem_range.mp hr) hb_lt)).ne_zero))
      have heval_ab_ne : evRF γ hγ (aFK st.F Kexp' n * UFK st.F Kexp' (bIdx (n + 1))) ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (evRF γ hγ).injective
          (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero han_ne hbn_ne))
      have hη_eq : targetAt p hp isGuard = Polynomial.aeval γ BN *
          evRF γ hγ (aFK st.F Kexp' n * UFK st.F Kexp' (bIdx (n + 1))) := by
        dsimp [targetAt]; rw [if_pos href, mul_assoc, map_mul, evRF_alg]
      rw [hη_eq]
      refine ⟨mul_ne_zero hBγ_ne heval_ab_ne, ?_⟩
      rw [mul_div_cancel_left₀ _ hBγ_ne, map_mul]
      have ha_ev_ne : evRF γ hγ (aFK st.F Kexp' n) ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (evRF γ hγ).injective (mem_nonZeroDivisors_of_ne_zero han_ne)
      have hb_ev_ne : evRF γ hγ (UFK st.F Kexp' (bIdx (n + 1))) ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (evRF γ hγ).injective (mem_nonZeroDivisors_of_ne_zero hbn_ne)
      rw [Padic.valuation_mul ha_ev_ne hb_ev_ne]
      cases isGuard
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hjlt : Nat.count Nat.Prime p.1 < 2 * n := by
          rcases href.2.2 with h | h
          · simp at h
          · exact h
        have ha_v : (evRF (su.α' p) (su.hα'_trans p hp') (aFK st.F Kexp' n)).valuation = 0 := by
          rw [hU_p.1]; simp [hjlt]
        have hb_v : (evRF (su.α' p) (su.hα'_trans p hp') (UFK st.F Kexp' (bIdx (n + 1)))).valuation = 0 := by
          rw [(hprev_U p hp' (bIdx (n + 1)) hb_lt).1, prescribedVal_bIdx]
          rw [if_neg (by omega)]; rfl
        have hpres : pVal N (Nat.count Nat.Prime p.1) = 0 := by
          rw [hNq, prescribedVal_qIdx]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp [γ, ha_v, hb_v, hpres]
      · simp only [↓reduceIte]
        have ha_v : (evRF (su.β' p) (su.hβ'_trans p hp') (aFK st.F Kexp' n)).valuation = 0 := hU_p.2
        have hb_v : (evRF (su.β' p) (su.hβ'_trans p hp') (UFK st.F Kexp' (bIdx (n + 1)))).valuation = 0 :=
          (hprev_U p hp' (bIdx (n + 1)) hb_lt).2
        simp [γ, ha_v, hb_v]
    · have hη_eq : targetAt p hp isGuard =
          (p.1 : ℚ_[p.1]) ^ (if isGuard then 0 else pVal N (Nat.count Nat.Prime p.1)) *
            Polynomial.aeval γ BN := by
        dsimp [targetAt]; rw [if_neg href]
      rw [hη_eq]
      have hp_ne : (p.1 : ℚ_[p.1]) ^ (if isGuard then 0 else pVal N (Nat.count Nat.Prime p.1)) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)
      refine ⟨mul_ne_zero hp_ne hBγ_ne, ?_⟩
      rw [mul_div_cancel_right₀ _ hBγ_ne, Padic.valuation_pow, Padic.valuation_p, mul_one]
      cases isGuard <;> simp
  have hex_J : ∀ p : PNat, ∃ J : ℚ_[p.1][X],
      ∀ hp : p ∈ su.S_new,
        let α := su.α' p
        let β := su.β' p
        J.Monic ∧ J.natDegree = su.d_new ∧ J.coeff 0 = 0 ∧
        ∀ c0 : ℚ_[p.1],
          let L : ℚ_[p.1][X] := (X - C α) * (X - C β)
          let P : ℚ_[p.1][X] := J + C (c0 / (α * β)) * L
          P.Monic ∧ P.natDegree = su.d_new ∧ P.coeff 0 = c0 ∧
          P.eval α = targetAt p hp false ∧ P.eval β = targetAt p hp true ∧
          P.derivative.eval α = J.derivative.eval α + c0 * ((α - β) / (α * β)) ∧
          P.derivative.eval β = J.derivative.eval β + c0 * ((β - α) / (α * β)) := by
    intro p
    by_cases hp : p ∈ su.S_new
    · have hp' : p ∈ su.assigned' := su.hassigned'_eq ▸ Finset.mem_insert_of_mem hp
      have hα0 : su.α' p ≠ 0 := fun h0 => su.hα'_trans p hp' ⟨X, X_ne_zero, by simp [h0]⟩
      have hβ0 : su.β' p ≠ 0 := fun h0 => su.hβ'_trans p hp' ⟨X, X_ne_zero, by simp [h0]⟩
      have hαβ : su.α' p ≠ su.β' p := by
        intro heq
        have h1 := su.hα'_val p hp'; have h2 := su.hβ'_val p hp'
        rw [heq] at h1; rw [h2] at h1
        split_ifs at h1 <;> omega
      obtain ⟨J, hJm, hJd, hJ0, hJc⟩ := locInterp p.1 (su.α' p) (su.β' p)
        (targetAt p hp false) (targetAt p hp true) hαβ hα0 hβ0 su.d_new (by have := su.hd_ge; omega)
      exact ⟨J, fun _ => ⟨hJm, hJd, hJ0, hJc⟩⟩
    · exact ⟨0, fun hp' => absurd hp' hp⟩
  choose J hJ using hex_J
  have hex_Nreq : ∀ p : PNat, ∃ N_req : ℕ,
      ∀ hp : p ∈ su.S_new,
        ∀ c0 : ℚ_[p.1], c0 ≠ 0 → c0.valuation ≤ -(N_req : ℤ) →
          (∀ s ≤ N, InAs p s (C (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N) * J p) ∧
            ∀ e : ETup N, InAs p s (C (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N) *
              (HP st.F Kexp' N e).map (algebraMap ℚ ℚ_[p.1]))) ∧
          (∀ (isGuard : Bool) (e : ETup N),
            let γ := if isGuard then su.β' p else su.α' p
            let H := (HP st.F Kexp' N e).map (algebraMap ℚ ℚ_[p.1])
            let Fp := J p + C (c0 / (su.α' p * su.β' p)) * ((X - C (su.α' p)) * (X - C (su.β' p)))
            let num := (e.1.1 : ℚ_[p.1]) * Fp.eval γ ^ (e.1.1 - 1) * Fp.derivative.eval γ * H.eval γ -
              Fp.eval γ ^ e.1.1 * H.derivative.eval γ
            num ≠ 0 ∧ (num / H.eval γ ^ 2) ≠ 0 ∧ (num / H.eval γ ^ 2).valuation ≤ -(N : ℤ)) := by
    intro p
    by_cases hp : p ∈ su.S_new
    · have hp' : p ∈ su.assigned' := su.hassigned'_eq ▸ Finset.mem_insert_of_mem hp
      have hα0 : su.α' p ≠ 0 := fun h0 => su.hα'_trans p hp' ⟨X, X_ne_zero, by simp [h0]⟩
      have hβ0 : su.β' p ≠ 0 := fun h0 => su.hβ'_trans p hp' ⟨X, X_ne_zero, by simp [h0]⟩
      have hαβ : su.α' p ≠ su.β' p := by
        intro heq
        have h1 := su.hα'_val p hp'; have h2 := su.hβ'_val p hp'
        rw [heq] at h1; rw [h2] at h1; split_ifs at h1 <;> omega
      have h1_s : ∀ s : Fin (N + 1), ∃ eJ : ℕ, InAs p s.1 (C ((p.1 : ℚ_[p.1]) ^ eJ) * J p) :=
        fun s => exists_pow_mul_inAs p s.1 (J p)
      choose eJ heJ using h1_s
      have h2_se : ∀ (s : Fin (N + 1)) (e : ETup N),
          ∃ eH : ℕ, InAs p s.1 (C ((p.1 : ℚ_[p.1]) ^ eH) * (HP st.F Kexp' N e).map (algebraMap ℚ ℚ_[p.1])) :=
        fun s e => exists_pow_mul_inAs p s.1 ((HP st.F Kexp' N e).map (algebraMap ℚ ℚ_[p.1]))
      choose eH heH using h2_se
      have h3_gd : ∀ (isGuard : Bool) (e : ETup N),
          ∃ M_exp : ℕ, ∀ c0 : ℚ_[p.1], c0 ≠ 0 → c0.valuation ≤ -(M_exp : ℤ) →
            let γ := if isGuard then su.β' p else su.α' p
            let H := (HP st.F Kexp' N e).map (algebraMap ℚ ℚ_[p.1])
            let Fp := J p + C (c0 / (su.α' p * su.β' p)) * ((X - C (su.α' p)) * (X - C (su.β' p)))
            let num := (e.1.1 : ℚ_[p.1]) * Fp.eval γ ^ (e.1.1 - 1) * Fp.derivative.eval γ * H.eval γ -
              Fp.eval γ ^ e.1.1 * H.derivative.eval γ
            num ≠ 0 ∧ (num / H.eval γ ^ 2) ≠ 0 ∧ (num / H.eval γ ^ 2).valuation ≤ -(N : ℤ) := by
        intro isGuard e
        let γ := if isGuard then su.β' p else su.α' p
        have hγ : ¬ IsAlgebraic ℚ γ := by cases isGuard <;> [exact su.hα'_trans p hp'; exact su.hβ'_trans p hp']
        let H := (HP st.F Kexp' N e).map (algebraMap ℚ ℚ_[p.1])
        have hHγ : H.eval γ ≠ 0 := by
          have : H.eval γ = Polynomial.aeval γ (HP st.F Kexp' N e) := by
            simp [H, aeval_def, eval_map]
          rw [this]; exact fun h0 => hγ ⟨HP st.F Kexp' N e, hH_ne e, h0⟩
        let slope : ℚ_[p.1] := if isGuard then (su.β' p - su.α' p) / (su.α' p * su.β' p)
          else (su.α' p - su.β' p) / (su.α' p * su.β' p)
        have hslope : slope ≠ 0 := by
          cases isGuard
          · exact div_ne_zero (sub_ne_zero.mpr hαβ) (mul_ne_zero hα0 hβ0)
          · exact div_ne_zero (sub_ne_zero.mpr hαβ.symm) (mul_ne_zero hα0 hβ0)
        obtain ⟨M_exp, hM⟩ := exists_deriv_c0_threshold p N e.1.1 e.2.1
          (targetAt p hp isGuard) ((J p).derivative.eval γ) slope (H.eval γ) (H.derivative.eval γ)
          (htarget_spec p hp isGuard).1 hslope hHγ
        refine ⟨M_exp, fun c0 hc0 hc0v => ?_⟩
        obtain ⟨_, _, _, hJc⟩ := hJ p hp
        obtain ⟨_, _, _, hFpα, hFpβ, hFp'α, hFp'β⟩ := hJc c0
        have hspec := hM c0 hc0 hc0v
        cases isGuard
        · dsimp only [γ, slope] at hspec ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at hspec ⊢
          rw [hFpα, hFp'α]; exact hspec
        · dsimp only [γ, slope] at hspec ⊢
          simp only [↓reduceIte] at hspec ⊢
          rw [hFpβ, hFp'β]; exact hspec
      choose Mexp hMexp using h3_gd
      let N1 := Finset.univ.sup fun s : Fin (N + 1) => eJ s + N
      let N2 := Finset.univ.sup fun s : Fin (N + 1) => Finset.univ.sup fun e : ETup N => eH s e + N
      let N3 := Finset.univ.sup fun isGuard : Bool => Finset.univ.sup fun e : ETup N => Mexp isGuard e
      refine ⟨max N1 (max N2 N3), fun _ c0 hc0 hc0v => ?_⟩
      have hscale_inAs : ∀ {s : ℕ} {e0 : ℕ} {Q : ℚ_[p.1][X]},
          e0 + N ≤ -c0.valuation → InAs p s (C ((p.1 : ℚ_[p.1]) ^ e0) * Q) →
          InAs p s (C (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N) * Q) := by
        intro s e0 Q hle hQ
        have hpN_ne : (p.1 : ℚ_[p.1]) ^ N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)
        have hpe0_ne : (p.1 : ℚ_[p.1]) ^ e0 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)
        let lam : ℚ_[p.1] := c0⁻¹ / (p.1 : ℚ_[p.1]) ^ (e0 + N)
        have hlam_norm : ‖lam‖ ≤ 1 := by
          rw [Padic.norm_le_one_iff_val_nonneg]
          dsimp [lam]
          rw [div_eq_mul_inv, Padic.valuation_mul (inv_ne_zero hc0)
                (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero))),
              Padic.valuation_inv, Padic.valuation_inv, Padic.valuation_pow, Padic.valuation_p]
          omega
        have heq : C (c0⁻¹ / (p.1 : ℚ_[p.1]) ^ N) * Q = C lam * (C ((p.1 : ℚ_[p.1]) ^ e0) * Q) := by
          rw [← mul_assoc, ← map_mul]
          congr 2; dsimp [lam]; rw [pow_add]; field_simp [hpN_ne, hpe0_ne]
        rw [heq]
        exact inAs_mul (inAs_C p s hlam_norm) hQ
      refine ⟨fun s hs => ⟨?_, fun e => ?_⟩, fun isGuard e => ?_⟩
      · have hle : eJ ⟨s, by omega⟩ + N ≤ N1 :=
          Finset.le_sup (f := fun s : Fin (N + 1) => eJ s + N) (Finset.mem_univ (⟨s, by omega⟩ : Fin (N + 1)))
        have hle' : (N1 : ℤ) ≤ -c0.valuation := by
          have : N1 ≤ max N1 (max N2 N3) := le_max_left _ _; omega
        exact hscale_inAs (by omega) (heJ ⟨s, by omega⟩)
      · have hle1 : eH ⟨s, by omega⟩ e + N ≤ Finset.univ.sup fun e : ETup N => eH ⟨s, by omega⟩ e + N :=
          Finset.le_sup (f := fun e : ETup N => eH ⟨s, by omega⟩ e + N) (Finset.mem_univ e)
        have hle2 : Finset.univ.sup (fun e : ETup N => eH ⟨s, by omega⟩ e + N) ≤ N2 :=
          Finset.le_sup (f := fun s : Fin (N + 1) => Finset.univ.sup fun e : ETup N => eH s e + N)
            (Finset.mem_univ ⟨s, by omega⟩)
        have hle' : (N2 : ℤ) ≤ -c0.valuation := by
          have : N2 ≤ max N1 (max N2 N3) := (le_max_left _ _).trans (le_max_right _ _); omega
        exact hscale_inAs (by omega) (heH ⟨s, by omega⟩ e)
      · have hle1 : Mexp isGuard e ≤ Finset.univ.sup fun e : ETup N => Mexp isGuard e :=
          Finset.le_sup (f := fun e : ETup N => Mexp isGuard e) (Finset.mem_univ e)
        have hle2 : Finset.univ.sup (fun e : ETup N => Mexp isGuard e) ≤ N3 :=
          Finset.le_sup (f := fun b : Bool => Finset.univ.sup fun e : ETup N => Mexp b e)
            (Finset.mem_univ isGuard)
        have hle' : (N3 : ℤ) ≤ -c0.valuation := by
          have : N3 ≤ max N1 (max N2 N3) := (le_max_right _ _).trans (le_max_right _ _); omega
        exact hMexp isGuard e c0 hc0 (by omega)
    · exact ⟨0, fun hp' => absurd hp' hp⟩
  choose N_req hN_req using hex_Nreq
  obtain ⟨c0, N', hc0_ne, hN'_ge, hc0_val_in, hc0_norm_out, hc0_mod_L⟩ :=
    exists_c0_powers su.S_new su.ℓ_new su.hℓ_not_S su.d_new N_req
  let Floc (p : PNat) : ℚ_[p.1][X] :=
    J p + C ((c0 : ℚ_[p.1]) / (su.α' p * su.β' p)) * ((X - C (su.α' p)) * (X - C (su.β' p)))
  let rPrec (p : PNat) (isGuard : Bool) : ℕ :=
    if isRefined p isGuard then max 1 ((N - 2) / 2) else 1
  have hrPrec_pos : ∀ p isGuard, 1 ≤ rPrec p isGuard := by
    intro p isGuard; dsimp [rPrec]; split_ifs <;> omega
  have hex_k : ∀ p : PNat, ∀ hp : p ∈ su.S_new, ∃ kp : ℕ,
      N + N * su.d_new ≤ kp ∧
      (∀ isGuard : Bool, rPrec p isGuard + ((targetAt p hp isGuard).valuation).toNat ≤ kp) ∧
      (∀ (isGuard : Bool) (e : ETup N) (P : ℚ_[p.1][X]),
        P.Monic → P.natDegree = su.d_new → P.coeff 0 = (c0 : ℚ_[p.1]) →
        (∀ j : Fin (su.d_new - 1), ‖P.coeff (j.1 + 1) - (Floc p).coeff (j.1 + 1)‖ ≤ ((p.1 : ℝ)⁻¹) ^ kp) →
        let γ := if isGuard then su.β' p else su.α' p
        let H := (HP st.F Kexp' N e).map (algebraMap ℚ ℚ_[p.1])
        let D := ((e.1.1 : ℚ_[p.1]) * P.eval γ ^ (e.1.1 - 1) * P.derivative.eval γ * H.eval γ -
          P.eval γ ^ e.1.1 * H.derivative.eval γ) / H.eval γ ^ 2
        D ≠ 0 ∧ D.valuation ≤ -(N : ℤ)) := by
    intro p hp
    have hp' : p ∈ su.assigned' := su.hassigned'_eq ▸ Finset.mem_insert_of_mem hp
    have hc0_p_ne : (c0 : ℚ_[p.1]) ≠ 0 := Rat.cast_ne_zero.mpr hc0_ne
    have hc0_p_le : (c0 : ℚ_[p.1]).valuation ≤ -(N_req p : ℤ) := by
      rw [hc0_val_in p hp]; have := (hN'_ge p hp).1; omega
    obtain ⟨_, hderiv_loc⟩ := hN_req p hp (c0 : ℚ_[p.1]) hc0_p_ne hc0_p_le
    obtain ⟨_, _, _, hJc⟩ := hJ p hp
    obtain ⟨hFm, hFd, hF0, _, _, _, _⟩ := hJc (c0 : ℚ_[p.1])
    have hex_kd : ∀ (isGuard : Bool) (e : ETup N), ∃ kd : ℕ,
        ∀ P : ℚ_[p.1][X], P.Monic → P.natDegree = su.d_new → P.coeff 0 = (c0 : ℚ_[p.1]) →
          (∀ j : Fin (su.d_new - 1), ‖P.coeff (j.1 + 1) - (Floc p).coeff (j.1 + 1)‖ ≤ ((p.1 : ℝ)⁻¹) ^ kd) →
          let γ := if isGuard then su.β' p else su.α' p
          let H := (HP st.F Kexp' N e).map (algebraMap ℚ ℚ_[p.1])
          let D := ((e.1.1 : ℚ_[p.1]) * P.eval γ ^ (e.1.1 - 1) * P.derivative.eval γ * H.eval γ -
            P.eval γ ^ e.1.1 * H.derivative.eval γ) / H.eval γ ^ 2
          D ≠ 0 ∧ D.valuation ≤ -(N : ℤ) := by
      intro isGuard e
      let γ := if isGuard then su.β' p else su.α' p
      have hγ_tr : ¬ IsAlgebraic ℚ γ := by cases isGuard <;> [exact su.hα'_trans p hp'; exact su.hβ'_trans p hp']
      have hγ_norm : ‖γ‖ ≤ 1 := by cases isGuard <;> [exact su.hα'_norm p hp'; exact su.hβ'_norm p hp']
      let H := (HP st.F Kexp' N e).map (algebraMap ℚ ℚ_[p.1])
      have hHγ : H.eval γ ≠ 0 := by
        have : H.eval γ = Polynomial.aeval γ (HP st.F Kexp' N e) := by
          simp [H, aeval_def, eval_map]
        rw [this]; exact fun h0 => hγ_tr ⟨HP st.F Kexp' N e, hH_ne e, h0⟩
      obtain ⟨hnum_ne, _, hD0_val⟩ := hderiv_loc isGuard e
      obtain ⟨kd, hkd⟩ := exists_padic_prec_for_quot_deriv p (by have := su.hd_ge; omega)
        (Floc p) H hFm hFd γ hγ_norm hHγ e.1.1 e.2.1 hnum_ne
      refine ⟨kd, fun P hPm hPd hP0 hmid => ?_⟩
      obtain ⟨hDne, hDeq⟩ := hkd P hPm hPd (hP0.trans hF0.symm) hmid
      exact ⟨hDne, hDeq ▸ hD0_val⟩
    choose kd hkd using hex_kd
    let k1 := N + N * su.d_new
    let k2 := Finset.univ.sup fun isGuard : Bool => rPrec p isGuard + ((targetAt p hp isGuard).valuation).toNat
    let k3 := Finset.univ.sup fun isGuard : Bool => Finset.univ.sup fun e : ETup N => kd isGuard e
    refine ⟨max k1 (max k2 k3), le_max_left _ _, fun isGuard => ?_, fun isGuard e P hPm hPd hP0 hmid => ?_⟩
    · have h1 : rPrec p isGuard + ((targetAt p hp isGuard).valuation).toNat ≤ k2 :=
        Finset.le_sup (f := fun b : Bool => rPrec p b + ((targetAt p hp b).valuation).toNat) (Finset.mem_univ isGuard)
      exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h1 : kd isGuard e ≤ k3 :=
        (Finset.le_sup (f := fun e : ETup N => kd isGuard e) (Finset.mem_univ e)).trans
          (Finset.le_sup (f := fun b : Bool => Finset.univ.sup fun e : ETup N => kd b e)
            (Finset.mem_univ isGuard))
      have hle : kd isGuard e ≤ max k1 (max k2 k3) := h1.trans ((le_max_right _ _).trans (le_max_right _ _))
      refine hkd isGuard e P hPm hPd hP0 fun j => (hmid j).trans ?_
      have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
      exact pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hp1).le hle
  let K := Qbar
  let c0K : K := algebraMap ℚ K c0
  have hc0K_ne : c0K ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap ℚ K).injective
    (mem_nonZeroDivisors_of_ne_zero hc0_ne)
  let retIdxs : List ℕ := (List.range N).filter fun idx =>
    decide (∀ r : Fin N, Polynomial.aeval (enumAlg idx) (st.F r.1) ≠ 0)
  let expList : List (ETup N) := (Finset.univ : Finset (ETup N)).toList
  have hH_ret_ne : ∀ idx ∈ retIdxs, ∀ e : ETup N,
      Polynomial.aeval (enumAlg idx) (HP st.F Kexp' N e) ≠ 0 := by
    intro idx hidx e
    have hmem : ∀ r : Fin N, Polynomial.aeval (enumAlg idx) (st.F r.1) ≠ 0 :=
      of_decide_eq_true (List.mem_filter.mp hidx).2
    simp only [HP, map_prod, map_pow]
    exact Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (hmem r)
  let G1 : List (MvPolynomial (Fin (su.d_new - 1)) K) :=
    retIdxs.map fun idx => pValMv su.d_new c0K (enumAlg idx)
  let G2 : List (MvPolynomial (Fin (su.d_new - 1)) K) :=
    retIdxs.flatMap fun idx1 =>
      retIdxs.flatMap fun idx2 =>
        if enumAlg idx1 = enumAlg idx2 then []
        else expList.map fun e =>
          (pValMv su.d_new c0K (enumAlg idx1)) ^ e.1.1 *
            MvPolynomial.C (Polynomial.aeval (enumAlg idx2) (HP st.F Kexp' N e)) -
          (pValMv su.d_new c0K (enumAlg idx2)) ^ e.1.1 *
            MvPolynomial.C (Polynomial.aeval (enumAlg idx1) (HP st.F Kexp' N e))
  let G3 : List (MvPolynomial (Fin (su.d_new - 1)) K) :=
    retIdxs.flatMap fun idx =>
      expList.map fun e =>
        MvPolynomial.C (e.1.1 : K) * (pValMv su.d_new c0K (enumAlg idx)) ^ (e.1.1 - 1) *
          polyDerivMv su.d_new (enumAlg idx) *
          MvPolynomial.C (Polynomial.aeval (enumAlg idx) (HP st.F Kexp' N e)) -
        (pValMv su.d_new c0K (enumAlg idx)) ^ e.1.1 *
          MvPolynomial.C (Polynomial.aeval (enumAlg idx) (HP st.F Kexp' N e).derivative)
  let Gall := G1 ++ G2 ++ G3
  have hGall_ne : ∀ r : Fin Gall.length, Gall[r.1] ≠ 0 := by
    intro r
    have hmem : Gall[r.1] ∈ Gall := List.getElem_mem r.2
    simp only [Gall, List.mem_append] at hmem
    rcases hmem with (h1 | h2) | h3
    · rcases List.mem_map.mp h1 with ⟨idx, _, heq⟩
      rw [← heq]; exact polyValMv_ne_zero su.hd_ge hc0K_ne _
    · rcases List.mem_flatMap.mp h2 with ⟨idx1, hidx1, h2'⟩
      rcases List.mem_flatMap.mp h2' with ⟨idx2, hidx2, h2''⟩
      by_cases heq12 : enumAlg idx1 = enumAlg idx2
      · simp [heq12] at h2''
      · simp only [heq12, ↓reduceIte, List.mem_map] at h2''
        rcases h2'' with ⟨e, _, heq⟩
        rw [← heq]
        exact sepPoly_ne_zero su.hd_ge c0K _ _ heq12 e.1.1 e.2.1 _ _
          (hH_ret_ne idx1 hidx1 e) (hH_ret_ne idx2 hidx2 e)
    · rcases List.mem_flatMap.mp h3 with ⟨idx, hidx, h3'⟩
      rcases List.mem_map.mp h3' with ⟨e, _, heq⟩
      rw [← heq]
      exact derivPoly_ne_zero su.hd_ge hc0K_ne _ e.1.1 e.2.1 _ _ (hH_ret_ne idx hidx e)
  choose kp hkp_As hkp_tgt hkp_deriv using hex_k
  obtain ⟨c, hF_monic, hF_deg, hF_c0, hF_cmid, hF_int_out, hc_approx, hF_low_L, hF_irr, hG_ne⟩ :=
    ratCoeffs su.S_new su.ℓ_new su.hℓ_not_S su.d_new (by have := su.hd_ge; omega) c0
      (fun q hq => (hc0_norm_out q hq).le) hc0_mod_L
      (fun p _ j => (Floc p).coeff (j.1 + 1)) kp
      Gall.length (fun r => Gall[r.1]) hGall_ne
  let F_new := mkMon su.d_new c c0
  refine ⟨F_new, hF_monic, hF_irr, hF_deg, by rw [hF_c0]; exact hc0_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- int_out and coeff 0 norm = 1
    exact fun q hq => ⟨hF_int_out q hq, by rw [hF_c0]; exact hc0_norm_out q hq⟩
  · -- UFK valuation at all p ∈ su.assigned'
    intro p _ hp'
    let F' := Function.update st.F N F_new
    have hB_eq : BP F' Kexp' N = BN := by
      dsimp [BN, BP]
      congr 1; refine Finset.prod_congr rfl fun r hr => ?_
      exact Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.mp hr)) _ _
    have hU_eq : UFK F' Kexp' N =
        ιQ F_new / ιQ BN := by
      dsimp [UFK, F']; rw [hB_eq, Function.update_self]
    rw [su.hassigned'_eq] at hp'
    rcases Finset.mem_insert.mp hp' with rfl | hpS
    · -- p = ℓ_new
      have hpL' : su.ℓ_new ∈ su.assigned' := su.hassigned'_eq ▸ Finset.mem_insert_self _ _
      have hcnt : N + 2 < Nat.count Nat.Prime su.ℓ_new.1 := by
        by_contra hle; push Not at hle
        have hmem := su.hS_supp _ hle
        have heq : nPr (Nat.count Nat.Prime su.ℓ_new.1) = su.ℓ_new := Subtype.ext (Nat.nth_count su.ℓ_new.2)
        rw [heq] at hmem; exact su.hℓ_not_S hmem
      rw [prescribedVal_support_bound N _ hcnt]
      have hL_not_old : su.ℓ_new ∉ st.assigned := fun h => su.hℓ_not_S (su.hS_assigned h)
      have hB_unit : ∀ (γ : ℚ_[su.ℓ_new.1]),
          (∀ r < N, ‖Polynomial.aeval γ (st.F r)‖ = 1) → ‖Polynomial.aeval γ BN‖ = 1 := by
        intro γ h1
        simp only [BN, BP, map_pow, map_prod, norm_pow, norm_prod]
        rw [Finset.prod_eq_one fun r hr => h1 r (Finset.mem_range.mp hr), one_pow]
      have hα_m1 : ‖su.α' su.ℓ_new - 1‖ = 1 := by
        have hα_lt : ‖su.α' su.ℓ_new‖ < 1 := by
          have h0 : su.α' su.ℓ_new ≠ 0 := fun h => su.hα'_trans _ hpL' ⟨X, X_ne_zero, by simp [h]⟩
          rw [Padic.norm_eq_zpow_neg_valuation h0, su.hα'_val _ hpL']
          have hp1 : (1 : ℝ) < (su.ℓ_new.1 : ℝ) := by exact_mod_cast su.ℓ_new.2.one_lt
          split_ifs <;> exact zpow_lt_one_of_neg₀ hp1 (by norm_num)
        have : su.α' su.ℓ_new - 1 = (-1 : ℚ_[su.ℓ_new.1]) + su.α' su.ℓ_new := by ring
        rw [this, pnorm_add_l (by simpa using hα_lt), norm_neg, norm_one]
      have hβ_m1 : ‖su.β' su.ℓ_new - 1‖ = 1 := by
        have hw1 := su.hw'_ℓ_gt1
        have hndvd : ¬ su.ℓ_new.1 ∣ (su.wGuard' su.ℓ_new - 1) :=
          Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        have hwm1 : ‖((su.wGuard' su.ℓ_new : ℚ_[su.ℓ_new.1]) - 1)‖ = 1 := by
          have : (su.wGuard' su.ℓ_new : ℚ_[su.ℓ_new.1]) - 1 = ((su.wGuard' su.ℓ_new - 1 : ℕ) : ℚ_[su.ℓ_new.1]) := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [this]; exact pnorm_nat1 su.ℓ_new hndvd
        have : su.β' su.ℓ_new - 1 = ((su.wGuard' su.ℓ_new : ℚ_[su.ℓ_new.1]) - 1) +
            (su.β' su.ℓ_new - (su.wGuard' su.ℓ_new : ℚ_[su.ℓ_new.1])) := by ring
        rw [this, pnorm_add_l (by rw [hwm1]; exact su.hβ'_near _ hpL'), hwm1]
      have hFα : ‖Polynomial.aeval (su.α' su.ℓ_new) F_new‖ = 1 :=
        padic_aeval_norm_eq_one_of_comp_add_one su.ℓ_new F_new hF_monic (by rwa [hF_deg]) hα_m1
      have hFβ : ‖Polynomial.aeval (su.β' su.ℓ_new) F_new‖ = 1 :=
        padic_aeval_norm_eq_one_of_comp_add_one su.ℓ_new F_new hF_monic (by rwa [hF_deg]) hβ_m1
      have hBα := hB_unit (su.α' su.ℓ_new) fun r hr => (su.hprev_F_unit _ hpL' hL_not_old r hr).1
      have hBβ := hB_unit (su.β' su.ℓ_new) fun r hr => (su.hprev_F_unit _ hpL' hL_not_old r hr).2
      constructor
      · have hU_norm : ‖evRF (su.α' su.ℓ_new) (su.hα'_trans _ hpL') (UFK F' Kexp' N)‖ = 1 := by
          rw [hU_eq, map_div₀, evRF_alg, evRF_alg, norm_div, hFα, hBα, div_one]
        exact pval_of_norm
          (fun h0 => by rw [h0, norm_zero] at hU_norm; norm_num at hU_norm) (by simpa using hU_norm)
      · have hU_norm : ‖evRF (su.β' su.ℓ_new) (su.hβ'_trans _ hpL') (UFK F' Kexp' N)‖ = 1 := by
          rw [hU_eq, map_div₀, evRF_alg, evRF_alg, norm_div, hFβ, hBβ, div_one]
        exact pval_of_norm
          (fun h0 => by rw [h0, norm_zero] at hU_norm; norm_num at hU_norm) (by simpa using hU_norm)
    · -- p ∈ su.S_new
      have hpS' : p ∈ su.assigned' := su.hassigned'_eq ▸ Finset.mem_insert_of_mem hpS
      obtain ⟨_, _, _, hJc⟩ := hJ p hpS
      obtain ⟨hFm, hFd, hF0, hFpα, hFpβ, _, _⟩ := hJc (c0 : ℚ_[p.1])
      have hFmap_m : (F_new.map (algebraMap ℚ ℚ_[p.1])).Monic := hF_monic.map _
      have hFmap_d : (F_new.map (algebraMap ℚ ℚ_[p.1])).natDegree = su.d_new := by
        rw [natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p.1]).injective, hF_deg]
      have hFmap_0 : (F_new.map (algebraMap ℚ ℚ_[p.1])).coeff 0 = (Floc p).coeff 0 := by
        rw [coeff_map, hF_c0, hF0]; rfl
      have hFmap_mid : ∀ j : Fin (su.d_new - 1),
          ‖(F_new.map (algebraMap ℚ ℚ_[p.1])).coeff (j.1 + 1) - (Floc p).coeff (j.1 + 1)‖ ≤
            ((p.1 : ℝ)⁻¹) ^ (kp p hpS) := by
        intro j; rw [coeff_map, hF_cmid j]; exact hc_approx p hpS j
      have hval_side : ∀ isGuard : Bool,
          let γ := if isGuard then su.β' p else su.α' p
          let hγ : ¬ IsAlgebraic ℚ γ := by cases isGuard <;> [exact su.hα'_trans p hpS'; exact su.hβ'_trans p hpS']
          (evRF γ hγ (UFK F' Kexp' N)).valuation =
            if isGuard then 0 else (pVal N (Nat.count Nat.Prime p.1) : ℤ) := by
        intro isGuard
        dsimp only
        let γ := if isGuard then su.β' p else su.α' p
        have hγ_tr : ¬ IsAlgebraic ℚ γ := by cases isGuard <;> [exact su.hα'_trans p hpS'; exact su.hβ'_trans p hpS']
        have hγ_norm : ‖γ‖ ≤ 1 := by cases isGuard <;> [exact su.hα'_norm p hpS'; exact su.hβ'_norm p hpS']
        have hdiff := (padic_poly_diff_eval_le (by have := su.hd_ge; omega) hFmap_m hFmap_d
          hFm hFd hFmap_0 hγ_norm (by positivity) hFmap_mid).1
        have hev_eq : (F_new.map (algebraMap ℚ ℚ_[p.1])).eval γ = Polynomial.aeval γ F_new := by
          simp [aeval_def, eval_map]
        have hloc_eq : (Floc p).eval γ = targetAt p hpS isGuard := by
          cases isGuard <;> [exact hFpα; exact hFpβ]
        rw [hev_eq, hloc_eq] at hdiff
        have hη_ne := (htarget_spec p hpS isGuard).1
        have hη_val := (htarget_spec p hpS isGuard).2
        have hkp_ge := hkp_tgt p hpS isGuard
        have hbound : ((p.1 : ℝ)⁻¹) ^ (kp p hpS) ≤ ((p.1 : ℝ)⁻¹) ^ (rPrec p isGuard) * ‖targetAt p hpS isGuard‖ := by
          rw [Padic.norm_eq_zpow_neg_valuation hη_ne]
          have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
          rw [inv_pow, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_natCast, ← zpow_neg,
              ← zpow_add₀ (by positivity)]
          exact zpow_le_zpow_right₀ hp1.le (by omega)
        obtain ⟨hFγ_ne, hFγ_val, _⟩ := stage_target_ratio_props p hη_ne (hrPrec_pos p isGuard) (hdiff.trans hbound)
        have hBγ_ne : Polynomial.aeval γ BN ≠ 0 := fun h0 => hγ_tr ⟨BN, hBN_ne, h0⟩
        rw [hU_eq, map_div₀, evRF_alg, evRF_alg, div_eq_mul_inv,
            Padic.valuation_mul hFγ_ne (inv_ne_zero hBγ_ne), Padic.valuation_inv, hFγ_val]
        rw [div_eq_mul_inv, Padic.valuation_mul hη_ne (inv_ne_zero hBγ_ne), Padic.valuation_inv] at hη_val
        exact hη_val
      exact ⟨hval_side false, hval_side true⟩
  · -- refined congruence for a_{n+1} when N = qIdx n
    intro n hNq p hpS
    let F' := Function.update st.F N F_new
    have hpS' : p ∈ su.assigned' := su.hassigned'_eq ▸ Finset.mem_insert_of_mem hpS
    have hB_eq : BP F' Kexp' N = BN := by
      dsimp [BN, BP]; congr 1
      exact Finset.prod_congr rfl fun r hr => Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.mp hr)) _ _
    have hU_eq : UFK F' Kexp' N =
        ιQ F_new / ιQ BN := by
      dsimp [UFK, F']; rw [hB_eq, Function.update_self]
    have ha_eq : aFK F' Kexp' n = aFK st.F Kexp' n :=
      aOfFK_congr n fun r hr => ⟨Function.update_of_ne (by simp [qIdx] at hNq; omega) _ _, rfl⟩
    have hb_eq : UFK F' Kexp' (bIdx (n + 1)) = UFK st.F Kexp' (bIdx (n + 1)) :=
      UOfFK_congr (fun r hr => Function.update_of_ne (by simp [qIdx, bIdx] at hNq hr; omega) _ _) rfl
    obtain ⟨_, _, _, hJc⟩ := hJ p hpS
    obtain ⟨hFm, hFd, hF0, hFpα, hFpβ, _, _⟩ := hJc (c0 : ℚ_[p.1])
    have hFmap_m : (F_new.map (algebraMap ℚ ℚ_[p.1])).Monic := hF_monic.map _
    have hFmap_d : (F_new.map (algebraMap ℚ ℚ_[p.1])).natDegree = su.d_new := by
      rw [natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p.1]).injective, hF_deg]
    have hFmap_0 : (F_new.map (algebraMap ℚ ℚ_[p.1])).coeff 0 = (Floc p).coeff 0 := by
      rw [coeff_map, hF_c0, hF0]; rfl
    have hFmap_mid : ∀ j : Fin (su.d_new - 1),
        ‖(F_new.map (algebraMap ℚ ℚ_[p.1])).coeff (j.1 + 1) - (Floc p).coeff (j.1 + 1)‖ ≤
          ((p.1 : ℝ)⁻¹) ^ (kp p hpS) := fun j => by rw [coeff_map, hF_cmid j]; exact hc_approx p hpS j
    have hcong_side : ∀ (isGuard : Bool) (href : isRefined p isGuard),
        let γ := if isGuard then su.β' p else su.α' p
        let hγ : ¬ IsAlgebraic ℚ γ := by cases isGuard <;> [exact su.hα'_trans p hpS'; exact su.hβ'_trans p hpS']
        ‖evRF γ hγ (aFK F' Kexp' (n + 1) - 1)‖ ≤ ((p.1 : ℝ)⁻¹) ^ (max 1 n) := by
      intro isGuard href
      dsimp only
      let γ := if isGuard then su.β' p else su.α' p
      have hγ_tr : ¬ IsAlgebraic ℚ γ := by cases isGuard <;> [exact su.hα'_trans p hpS'; exact su.hβ'_trans p hpS']
      have hγ_norm : ‖γ‖ ≤ 1 := by cases isGuard <;> [exact su.hα'_norm p hpS'; exact su.hβ'_norm p hpS']
      have hdiff := (padic_poly_diff_eval_le (by have := su.hd_ge; omega) hFmap_m hFmap_d
        hFm hFd hFmap_0 hγ_norm (by positivity) hFmap_mid).1
      have hev_eq : (F_new.map (algebraMap ℚ ℚ_[p.1])).eval γ = Polynomial.aeval γ F_new := by
        simp [aeval_def, eval_map]
      have hloc_eq : (Floc p).eval γ = targetAt p hpS isGuard := by
        cases isGuard <;> [exact hFpα; exact hFpβ]
      rw [hev_eq, hloc_eq] at hdiff
      have hη_ne := (htarget_spec p hpS isGuard).1
      have hr_eq : rPrec p isGuard = max 1 n := by
        dsimp [rPrec]; rw [if_pos href]; simp [hNq, qIdx]
      have hkp_ge := hkp_tgt p hpS isGuard
      have hbound : ((p.1 : ℝ)⁻¹) ^ (kp p hpS) ≤ ((p.1 : ℝ)⁻¹) ^ (rPrec p isGuard) * ‖targetAt p hpS isGuard‖ := by
        rw [Padic.norm_eq_zpow_neg_valuation hη_ne]
        have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
        rw [inv_pow, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_natCast, ← zpow_neg,
            ← zpow_add₀ (by positivity)]
        exact zpow_le_zpow_right₀ hp1.le (by omega)
      obtain ⟨hFγ_ne, _, hratio⟩ := stage_target_ratio_props p hη_ne (hrPrec_pos p isGuard) (hdiff.trans hbound)
      rw [hr_eq] at hratio
      have hη_def : targetAt p hpS isGuard =
          evRF γ hγ_tr (ιQ BN *
            aFK st.F Kexp' n * UFK st.F Kexp' (bIdx (n + 1))) := by
        dsimp [targetAt]; rw [if_pos href]
        have hnd : (N - 2) / 2 = n := by simp [hNq, qIdx]
        rw [hnd]
      have ha1_eq : evRF γ hγ_tr (aFK F' Kexp' (n + 1) - 1) =
          targetAt p hpS isGuard / Polynomial.aeval γ F_new - 1 := by
        have hBγ_ne : Polynomial.aeval γ BN ≠ 0 := fun h0 => hγ_tr ⟨BN, hBN_ne, h0⟩
        simp only [aFK, ha_eq, hb_eq, ← hNq, hU_eq, map_sub, map_div₀, map_mul, map_one,
          evRF_alg, hη_def]
        field_simp [hFγ_ne, hBγ_ne]
      rw [ha1_eq]; exact hratio
    refine ⟨fun hj => hcong_side false ⟨by simp [hNq, qIdx], by simp [hNq, qIdx], Or.inr (by simp [hNq, qIdx]; exact hj)⟩,
      hcong_side true ⟨by simp [hNq, qIdx], by simp [hNq, qIdx], Or.inl rfl⟩⟩
  · -- retained point F_new ≠ 0
    intro idx hidx hret
    have hidx_mem : idx ∈ retIdxs := List.mem_filter.mpr
      ⟨List.mem_range.mpr hidx, decide_eq_true (fun r => hret r.1 r.2)⟩
    have hg_mem : pValMv su.d_new c0K (enumAlg idx) ∈ Gall :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨idx, hidx_mem, rfl⟩))
    obtain ⟨r, hr⟩ := List.mem_iff_getElem.mp hg_mem
    have hne := hG_ne ⟨r, hr.1⟩
    rw [hr.2, eval_polyValMv] at hne
    exact hne
  · -- retained point separation
    intro idx1 hidx1 idx2 hidx2 hne12 hret1 hret2 e
    have h1 : idx1 ∈ retIdxs := List.mem_filter.mpr
      ⟨List.mem_range.mpr hidx1, decide_eq_true (fun r => hret1 r.1 r.2)⟩
    have h2 : idx2 ∈ retIdxs := List.mem_filter.mpr
      ⟨List.mem_range.mpr hidx2, decide_eq_true (fun r => hret2 r.1 r.2)⟩
    have he_mem : e ∈ expList := Finset.mem_toList.mpr (Finset.mem_univ e)
    have hg_mem : (pValMv su.d_new c0K (enumAlg idx1)) ^ e.1.1 *
        MvPolynomial.C (Polynomial.aeval (enumAlg idx2) (HP st.F Kexp' N e)) -
        (pValMv su.d_new c0K (enumAlg idx2)) ^ e.1.1 *
        MvPolynomial.C (Polynomial.aeval (enumAlg idx1) (HP st.F Kexp' N e)) ∈ Gall := by
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      refine List.mem_flatMap.mpr ⟨idx1, h1, List.mem_flatMap.mpr ⟨idx2, h2, ?_⟩⟩
      rw [if_neg hne12]
      exact List.mem_map.mpr ⟨e, he_mem, rfl⟩
    obtain ⟨r, hr⟩ := List.mem_iff_getElem.mp hg_mem
    have hne := hG_ne ⟨r, hr.1⟩
    rw [hr.2] at hne
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C] at hne
    dsimp [c0K] at hne
    rw [eval_polyValMv, eval_polyValMv] at hne
    exact sub_ne_zero.mp (by simpa [F_new, Kexp', map_pow] using hne)
  · -- retained point derivative
    intro idx hidx hret e
    have h1 : idx ∈ retIdxs := List.mem_filter.mpr
      ⟨List.mem_range.mpr hidx, decide_eq_true (fun r => hret r.1 r.2)⟩
    have he_mem : e ∈ expList := Finset.mem_toList.mpr (Finset.mem_univ e)
    have hg_mem : MvPolynomial.C (e.1.1 : K) * (pValMv su.d_new c0K (enumAlg idx)) ^ (e.1.1 - 1) *
        polyDerivMv su.d_new (enumAlg idx) *
        MvPolynomial.C (Polynomial.aeval (enumAlg idx) (HP st.F Kexp' N e)) -
        (pValMv su.d_new c0K (enumAlg idx)) ^ e.1.1 *
        MvPolynomial.C (Polynomial.aeval (enumAlg idx) (HP st.F Kexp' N e).derivative) ∈ Gall := by
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨idx, h1, List.mem_map.mpr ⟨e, he_mem, rfl⟩⟩)
    obtain ⟨r, hr⟩ := List.mem_iff_getElem.mp hg_mem
    have hne := hG_ne ⟨r, hr.1⟩
    rw [hr.2] at hne
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C] at hne
    dsimp [c0K] at hne
    rw [eval_polyValMv, eval_polyDerivMv] at hne
    simpa [F_new, Kexp', map_sub, map_mul, map_pow, derivative_pow, map_natCast] using hne
  · -- p-adic derivative bound
    intro p hpS isGuard e
    have hFmap_m : (F_new.map (algebraMap ℚ ℚ_[p.1])).Monic := hF_monic.map _
    have hFmap_d : (F_new.map (algebraMap ℚ ℚ_[p.1])).natDegree = su.d_new := by
      rw [natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p.1]).injective, hF_deg]
    have hFmap_0 : (F_new.map (algebraMap ℚ ℚ_[p.1])).coeff 0 = (c0 : ℚ_[p.1]) := by
      rw [coeff_map, hF_c0]; rfl
    have hFmap_mid : ∀ j : Fin (su.d_new - 1),
        ‖(F_new.map (algebraMap ℚ ℚ_[p.1])).coeff (j.1 + 1) - (Floc p).coeff (j.1 + 1)‖ ≤
          ((p.1 : ℝ)⁻¹) ^ (kp p hpS) := fun j => by rw [coeff_map, hF_cmid j]; exact hc_approx p hpS j
    have hspec := hkp_deriv p hpS isGuard e (F_new.map (algebraMap ℚ ℚ_[p.1]))
      hFmap_m hFmap_d hFmap_0 hFmap_mid
    simpa [Polynomial.map_pow, derivative_pow, mul_assoc, mul_comm, mul_left_comm] using hspec
  · -- InAs divisibility
    intro p hpS s hs e
    have hpS' : p ∈ su.assigned' := su.hassigned'_eq ▸ Finset.mem_insert_of_mem hpS
    have hc0_p_ne : (c0 : ℚ_[p.1]) ≠ 0 := Rat.cast_ne_zero.mpr hc0_ne
    have hc0_p_val : (c0 : ℚ_[p.1]).valuation ≤ -(N_req p : ℤ) := by
      rw [hc0_val_in p hpS]; have := (hN'_ge p hpS).1; omega
    have hc0_inv_norm : ‖(c0 : ℚ_[p.1])⁻¹‖ ≤ 1 := by
      rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_inv, hc0_val_in p hpS]; omega
    have hα0 : su.α' p ≠ 0 := fun h0 => su.hα'_trans p hpS' ⟨X, X_ne_zero, by simp [h0]⟩
    have hβ0 : su.β' p ≠ 0 := fun h0 => su.hβ'_trans p hpS' ⟨X, X_ne_zero, by simp [h0]⟩
    obtain ⟨hInAs_JH, _⟩ := hN_req p hpS (c0 : ℚ_[p.1]) hc0_p_ne hc0_p_val
    obtain ⟨hJ_in, hH_in⟩ := hInAs_JH s hs
    have hFdiff_in : InAs p s (C ((c0 : ℚ_[p.1])⁻¹ / (p.1 : ℚ_[p.1]) ^ N) *
        (F_new.map (algebraMap ℚ ℚ_[p.1]) - Floc p)) := by
      obtain ⟨_, _, _, hJc⟩ := hJ p hpS
      obtain ⟨hFm, hFd, hF0, _, _, _, _⟩ := hJc (c0 : ℚ_[p.1])
      have hFmap_m : (F_new.map (algebraMap ℚ ℚ_[p.1])).Monic := hF_monic.map _
      have hFmap_d : (F_new.map (algebraMap ℚ ℚ_[p.1])).natDegree = su.d_new := by
        rw [natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p.1]).injective, hF_deg]
      intro j
      rw [coeff_C_mul, coeff_sub, norm_mul, norm_div, norm_pow, Padic.norm_p]
      by_cases hj0 : j = 0
      · rw [hj0, coeff_map, hF_c0, hF0]; simp
      · by_cases hjd : j < su.d_new
        · let idx : Fin (su.d_new - 1) := ⟨j - 1, by omega⟩
          have heq : j = idx.1 + 1 := by dsimp [idx]; omega
          rw [heq, coeff_map, hF_cmid idx]
          have h1 := hc_approx p hpS idx
          have hkp_ge : N + N * su.d_new ≤ kp p hpS := hkp_As p hpS
          have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
          have hpinv : (0 : ℝ) < (p.1 : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast p.2.pos)
          have hle_exp : s * (idx.1 + 1) + N ≤ kp p hpS := by
            have : s * (idx.1 + 1) ≤ N * su.d_new := Nat.mul_le_mul hs (by omega)
            omega
          calc ‖(c0 : ℚ_[p.1])⁻¹‖ / ((p.1 : ℝ)⁻¹) ^ N * ‖(c idx : ℚ_[p.1]) - (Floc p).coeff (idx.1 + 1)‖
              ≤ 1 / ((p.1 : ℝ)⁻¹) ^ N * ((p.1 : ℝ)⁻¹) ^ (kp p hpS) := by
                gcongr
            _ ≤ 1 / ((p.1 : ℝ)⁻¹) ^ N * ((p.1 : ℝ)⁻¹) ^ (s * (idx.1 + 1) + N) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one hpinv.le (inv_lt_one_of_one_lt₀ hp1).le hle_exp) (by positivity)
            _ = ((p.1 : ℝ)⁻¹) ^ (s * (idx.1 + 1)) := by
                rw [pow_add]; field_simp [pow_ne_zero N hpinv.ne']
        · by_cases hjeq : j = su.d_new
          · have h1 : (F_new.map (algebraMap ℚ ℚ_[p.1])).coeff su.d_new = 1 := by
              rw [← hFmap_d]; exact hFmap_m.leadingCoeff
            have h2 : (Floc p).coeff su.d_new = 1 := by rw [← hFd]; exact hFm.leadingCoeff
            rw [hjeq, h1, h2, sub_self, norm_zero, mul_zero]; positivity
          · rw [coeff_eq_zero_of_natDegree_lt (show (F_new.map (algebraMap ℚ ℚ_[p.1])).natDegree < j by rw [hFmap_d]; omega),
                coeff_eq_zero_of_natDegree_lt (show (Floc p).natDegree < j by rw [hFd]; omega),
                sub_self, norm_zero, mul_zero]; positivity
    exact stage_div_As_of_approx p N s e.1.1 e.2.1
      (su.hα'_norm p hpS') (su.hβ'_norm p hpS') (mul_ne_zero hα0 hβ0) hc0_p_ne hc0_inv_norm
      hJ_in (hH_in e) hFdiff_in

lemma ex_next_stage {enumAlg : ℕ → Qbar} {N : ℕ}
    (st : SData enumAlg N) :
    Nonempty { st' : SData enumAlg (N + 1) // StageExtends N st st' } := by
  classical
  obtain ⟨su⟩ := ex_stage_setup st
  obtain ⟨F_new, hF_m, hF_irr, hF_deg, hF_c0, hF_out, hU_new, ha_new, hret_ne,
      hsep_new, hderiv_ret_new, hderiv_p_new, hdiv_As_new⟩ := ex_stage_poly st su
  let F' := Function.update st.F N F_new
  let Kexp' := Function.update st.Kexp N su.K_new
  let M' := Function.update st.M N su.M_new
  let S' := Function.update st.S N su.S_new
  have hF'_lt : ∀ h < N, F' h = st.F h := fun h hh => Function.update_of_ne (Nat.ne_of_lt hh) _ _
  have hK'_lt : ∀ h < N, Kexp' h = st.Kexp h := fun h hh => Function.update_of_ne (Nat.ne_of_lt hh) _ _
  have hM'_lt : ∀ h < N, M' h = st.M h := fun h hh => Function.update_of_ne (Nat.ne_of_lt hh) _ _
  have hS'_lt : ∀ h < N, S' h = st.S h := fun h hh => Function.update_of_ne (Nat.ne_of_lt hh) _ _
  have hF'_N : F' N = F_new := Function.update_self N F_new st.F
  have hK'_N : Kexp' N = su.K_new := Function.update_self N su.K_new st.Kexp
  have hM'_N : M' N = su.M_new := Function.update_self N su.M_new st.M
  have hS'_N : S' N = su.S_new := Function.update_self N su.S_new st.S
  have hS'_sub : ∀ h < N + 1, S' h ⊆ su.assigned' := by
    intro h hh
    rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
    · rw [hS'_lt h hlt]
      exact (st.hS_sub h hlt).trans (su.hS_assigned.trans (su.hassigned'_eq ▸ Finset.subset_insert _ _))
    · rw [hS'_N]; exact su.hassigned'_eq ▸ Finset.subset_insert _ _
  have hU_prev : ∀ h < N, ∀ (p : PNat) (hp : p ∈ su.assigned'),
      (evRF (su.α' p) (su.hα'_trans p hp) (UFK F' Kexp' h)).valuation =
        pVal h (Nat.count Nat.Prime p.1) ∧
      (evRF (su.β' p) (su.hβ'_trans p hp) (UFK F' Kexp' h)).valuation = 0 := by
    intro h hh p hp
    have hUeq : UFK F' Kexp' h = UFK st.F st.Kexp h :=
      UOfFK_congr (fun r hr => hF'_lt r (lt_of_le_of_lt hr hh)) (hK'_lt h hh)
    rw [hUeq]
    by_cases hpa : p ∈ st.assigned
    · obtain ⟨hαe, hβe, _⟩ := su.hext_pts p hpa
      have h1 := st.hU_prim h hh p hpa
      have h2 := st.hU_guard h hh p hpa
      have hα_eq : evRF (su.α' p) (su.hα'_trans p hp) (UFK st.F st.Kexp h) =
          evRF (st.α p) (st.hα_trans p hpa) (UFK st.F st.Kexp h) := by
        simp only [evRF, hαe]
      have hβ_eq : evRF (su.β' p) (su.hβ'_trans p hp) (UFK st.F st.Kexp h) =
          evRF (st.β p) (st.hβ_trans p hpa) (UFK st.F st.Kexp h) := by
        simp only [evRF, hβe]
      rw [hα_eq, hβ_eq]; exact ⟨h1, h2⟩
    · have hnorm_U : ∀ (γ : ℚ_[p.1]) (hγ : ¬ IsAlgebraic ℚ γ),
          (∀ r ≤ h, ‖Polynomial.aeval γ (st.F r)‖ = 1) →
          (evRF γ hγ (UFK st.F st.Kexp h)).valuation = 0 := by
        intro γ hγ h1
        have hBn : ‖Polynomial.aeval γ (BP st.F st.Kexp h)‖ = 1 := by
          simp only [BP, map_pow, map_prod, norm_pow, norm_prod]
          rw [Finset.prod_eq_one (fun r hr => h1 r (Finset.mem_range.mp hr).le), one_pow]
        have hUn : ‖evRF γ hγ (UFK st.F st.Kexp h)‖ = 1 := by
          rw [UFK, map_div₀, evRF_alg, evRF_alg, norm_div,
              h1 h le_rfl, hBn, div_one]
        have hUne : evRF γ hγ (UFK st.F st.Kexp h) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hUn; norm_num at hUn
        exact pval_of_norm hUne (by simpa using hUn)
      have hpres0 : pVal h (Nat.count Nat.Prime p.1) = 0 := by
        apply prescribedVal_support_bound
        by_contra hle; push Not at hle
        have hmem := st.hS_sub h hh (st.hS_supp h hh (Nat.count Nat.Prime p.1) hle)
        have hpeq : nPr (Nat.count Nat.Prime p.1) = p := Subtype.ext (Nat.nth_count p.2)
        rw [hpeq] at hmem; exact hpa hmem
      rw [hpres0]
      exact ⟨hnorm_U _ _ fun r hr => (su.hprev_F_unit p hp hpa r (lt_of_le_of_lt hr hh)).1,
             hnorm_U _ _ fun r hr => (su.hprev_F_unit p hp hpa r (lt_of_le_of_lt hr hh)).2⟩
  refine ⟨⟨{
    F := F'
    Kexp := Kexp'
    M := M'
    S := S'
    assigned := su.assigned'
    α := su.α'
    β := su.β'
    wGuard := su.wGuard'
    hF_monic := fun h hh => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hF'_lt h hlt]; exact st.hF_monic h hlt
      · rw [hF'_N]; exact hF_m
    hF_irr := fun h hh => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hF'_lt h hlt]; exact st.hF_irr h hlt
      · rw [hF'_N]; exact hF_irr
    hF_deg_ge := fun h hh => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hF'_lt h hlt]; exact st.hF_deg_ge h hlt
      · rw [hF'_N, hF_deg]; exact su.hd_ge
    hF_deg_mono := fun h1 h2 h12 h2lt => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2lt with hlt | rfl
      · rw [hF'_lt h1 (lt_trans h12 hlt), hF'_lt h2 hlt]; exact st.hF_deg_mono h1 h2 h12 hlt
      · rw [hF'_lt h1 h12, hF'_N, hF_deg]; exact su.hd_gt_prev h1 h12
    hF_coeff0_ne := fun h hh => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hF'_lt h hlt]; exact st.hF_coeff0_ne h hlt
      · rw [hF'_N]; exact hF_c0
    hF_int_out := fun h hh q hq => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hS'_lt h hlt] at hq; rw [hF'_lt h hlt]; exact st.hF_int_out h hlt q hq
      · rw [hS'_N] at hq; rw [hF'_N]; exact hF_out q hq
    hK_pos := fun h hh => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hK'_lt h hlt]; exact st.hK_pos h hlt
      · rw [hK'_N]; exact su.hK_pos
    hM_mono := fun h1 h2 h12 h2lt => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2lt with hlt | rfl
      · rw [hM'_lt h1 (lt_trans h12 hlt), hM'_lt h2 hlt]; exact st.hM_mono h1 h2 h12 hlt
      · rw [hM'_lt h1 h12, hM'_N]; exact su.hM_gt_prev h1 h12
    hM_big := fun h hh => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hM'_lt h hlt]
        have hsum : ∑ r ∈ Finset.range (h + 1), (F' r).natDegree =
            ∑ r ∈ Finset.range (h + 1), (st.F r).natDegree :=
          Finset.sum_congr rfl fun r hr => by rw [hF'_lt r (lt_of_lt_of_le (Finset.mem_range.mp hr) hlt)]
        rw [hsum]; exact st.hM_big h hlt
      · rw [hM'_N, Finset.sum_range_succ, hF'_N, hF_deg]
        have hsum : ∑ r ∈ Finset.range h, (F' r).natDegree =
            ∑ r ∈ Finset.range h, (st.F r).natDegree :=
          Finset.sum_congr rfl fun r hr => by rw [hF'_lt r (Finset.mem_range.mp hr)]
        rw [hsum, ← add_assoc]; exact su.hM_big
    hS_sub := hS'_sub
    hS_mono := fun h1 h2 h12 h2lt => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2lt with hlt | rfl
      · rw [hS'_lt h1 (lt_of_le_of_lt h12 hlt), hS'_lt h2 hlt]; exact st.hS_mono h1 h2 h12 hlt
      · rcases eq_or_lt_of_le h12 with rfl | hlt
        · exact Finset.Subset.refl _
        · rw [hS'_lt h1 hlt, hS'_N]; exact (st.hS_sub h1 hlt).trans su.hS_assigned
    hS_M := fun h hh p hp => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hM'_lt h hlt] at hp; rw [hS'_lt h hlt]; exact st.hS_M h hlt p hp
      · rw [hM'_N] at hp; rw [hS'_N]; exact su.hS_M p hp
    hS_supp := fun h hh j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hS'_lt h hlt]; exact st.hS_supp h hlt j hj
      · rw [hS'_N]; exact su.hS_supp j hj
    hα_trans := su.hα'_trans
    hα_norm := su.hα'_norm
    hα_val := su.hα'_val
    hβ_trans := su.hβ'_trans
    hβ_norm := su.hβ'_norm
    hβ_val := su.hβ'_val
    hβ_near := su.hβ'_near
    hw_range := fun p hp _ hp0 => by
      refine su.hw'_range p hp ?_
      by_cases hN0 : N = 0
      · subst hN0; simpa [S', hS'_N] using hp0
      · simpa [hN0, hS'_lt 0 (Nat.pos_of_ne_zero hN0)] using hp0
    hU_prim := fun h hh p hp => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · exact (hU_prev h hlt p hp).1
      · exact (hU_new p hp hp).1
    hU_guard := fun h hh p hp => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · exact (hU_prev h hlt p hp).2
      · exact (hU_new p hp hp).2
    ha_cong := fun n hq p hp => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | heq
      · have hpS : p ∈ st.S (qIdx n) := by rwa [hS'_lt (qIdx n) hlt] at hp
        have hpa : p ∈ st.assigned := st.hS_sub (qIdx n) hlt hpS
        have haeq : aFK F' Kexp' (n + 1) = aFK st.F st.Kexp (n + 1) :=
          aOfFK_congr (n + 1) fun r hr => by
            have hrl : r < N := by simp [qIdx] at hlt; omega
            exact ⟨hF'_lt r hrl, hK'_lt r hrl⟩
        obtain ⟨hαe, hβe, _⟩ := su.hext_pts p hpa
        have h1 := st.ha_cong n hlt p hpS
        dsimp only at h1 ⊢
        rw [haeq]
        have hα_eq : evRF (su.α' p) (su.hα'_trans p (hS'_sub (qIdx n) hq hp))
            (aFK st.F st.Kexp (n + 1) - 1) =
            evRF (st.α p) (st.hα_trans p hpa) (aFK st.F st.Kexp (n + 1) - 1) := by
          simp only [evRF, hαe]
        have hβ_eq : evRF (su.β' p) (su.hβ'_trans p (hS'_sub (qIdx n) hq hp))
            (aFK st.F st.Kexp (n + 1) - 1) =
            evRF (st.β p) (st.hβ_trans p hpa) (aFK st.F st.Kexp (n + 1) - 1) := by
          simp only [evRF, hβe]
        rw [hα_eq, hβ_eq]; exact h1
      · have hpS : p ∈ su.S_new := by rw [heq, hS'_N] at hp; exact hp
        exact ha_new n heq.symm p hpS
    hword_exp_pos := fun h hh e r => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · have heq : wExp Kexp' h e r = wExp st.Kexp h e r := by
          dsimp [wExp, prodExp]
          rw [hK'_lt h hlt]
          congr 2; exact Finset.sum_congr rfl fun s _ => by rw [hK'_lt s.1 (lt_trans s.2 hlt)]
        rw [heq]; exact st.hword_exp_pos h hlt e r
      · exact su.hword_exp_pos e r
    hword_deg_lt := fun h hh e => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [HPoly_congr e (fun r hr => hF'_lt r (lt_trans hr hlt))
              (fun r hr => hK'_lt r (lt_of_le_of_lt hr hlt)), hF'_lt h hlt]
        exact st.hword_deg_lt h hlt e
      · rw [HPoly_congr e (fun r hr => hF'_lt r hr) (fun _ _ => rfl), hF'_N, hF_deg]
        exact su.hword_deg_lt e
    hword_ret_ne := fun h hh idx hidx hprev => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hF'_lt h hlt]
        exact st.hword_ret_ne h hlt idx hidx fun r hr => by
          simpa [hF'_lt r (lt_trans hr hlt)] using hprev r hr
      · rw [hF'_N]
        exact hret_ne idx hidx fun r hr => by simpa [hF'_lt r hr] using hprev r hr
    hword_sep := fun h hh idx1 h1 idx2 h2 hne hp1 hp2 e => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [HPoly_congr e (fun r hr => hF'_lt r (lt_trans hr hlt))
              (fun r hr => hK'_lt r (lt_of_le_of_lt hr hlt)), hF'_lt h hlt]
        exact st.hword_sep h hlt idx1 h1 idx2 h2 hne
          (fun r hr => by simpa [hF'_lt r (lt_trans hr hlt)] using hp1 r hr)
          (fun r hr => by simpa [hF'_lt r (lt_trans hr hlt)] using hp2 r hr) e
      · rw [HPoly_congr e (fun r hr => hF'_lt r hr) (fun _ _ => rfl), hF'_N]
        exact hsep_new idx1 h1 idx2 h2 hne
          (fun r hr => by simpa [hF'_lt r hr] using hp1 r hr)
          (fun r hr => by simpa [hF'_lt r hr] using hp2 r hr) e
    hword_deriv_ret := fun h hh idx hidx hp e => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [HPoly_congr e (fun r hr => hF'_lt r (lt_trans hr hlt))
              (fun r hr => hK'_lt r (lt_of_le_of_lt hr hlt)), hF'_lt h hlt]
        exact st.hword_deriv_ret h hlt idx hidx
          (fun r hr => by simpa [hF'_lt r (lt_trans hr hlt)] using hp r hr) e
      · rw [HPoly_congr e (fun r hr => hF'_lt r hr) (fun _ _ => rfl), hF'_N]
        exact hderiv_ret_new idx hidx (fun r hr => by simpa [hF'_lt r hr] using hp r hr) e
    hword_deriv_padic := fun h hh p hp isGuard e => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hS'_lt h hlt] at hp
        have hpa : p ∈ st.assigned := st.hS_sub h hlt hp
        obtain ⟨hαe, hβe, _⟩ := su.hext_pts p hpa
        have hγe : (if isGuard then su.β' p else su.α' p) = (if isGuard then st.β p else st.α p) := by
          cases isGuard <;> simp [hαe, hβe]
        dsimp only
        rw [hγe, HPoly_congr e (fun r hr => hF'_lt r (lt_trans hr hlt))
              (fun r hr => hK'_lt r (lt_of_le_of_lt hr hlt)), hF'_lt h hlt]
        exact st.hword_deriv_padic h hlt p hp isGuard e
      · rw [hS'_N] at hp
        dsimp only
        rw [HPoly_congr e (fun r hr => hF'_lt r hr) (fun _ _ => rfl), hF'_N]
        exact hderiv_p_new p hp isGuard e
    hword_div_As := fun h hh p hp s hs e => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hS'_lt h hlt] at hp
        have hpa : p ∈ st.assigned := st.hS_sub h hlt hp
        obtain ⟨hαe, hβe, _⟩ := su.hext_pts p hpa
        dsimp only
        rw [hαe, hβe, HPoly_congr e (fun r hr => hF'_lt r (lt_trans hr hlt))
              (fun r hr => hK'_lt r (lt_of_le_of_lt hr hlt)), hF'_lt h hlt]
        exact st.hword_div_As h hlt p hp s hs e
      · rw [hS'_N] at hp
        dsimp only
        rw [HPoly_congr e (fun r hr => hF'_lt r hr) (fun _ _ => rfl), hF'_N]
        exact hdiv_As_new p hp s hs e
  }, ?_⟩⟩
  refine ⟨fun h hh => ⟨hF'_lt h hh, hK'_lt h hh, hM'_lt h hh, hS'_lt h hh⟩, ?_, su.hext_pts⟩
  change st.assigned ⊆ su.assigned'
  exact su.hS_assigned.trans (by rw [su.hassigned'_eq]; exact Finset.subset_insert _ _)

/-! ### Passing from the inductive tower to `Realiz` -/

lemma nat_pow_log_lt_self (C d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, C * (2 * Nat.log 2 n) ^ d < n := by
  let M : ℕ := C * (4 * (d + 2)) ^ d + 1
  let K : ℕ := (d + 2) * M
  refine ⟨2 ^ K, fun n hn => ?_⟩
  have hk_ge : K ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by
    have : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by decide); omega)).mpr hn
  set k := Nat.log 2 n
  have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by
    have : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by decide); omega)
  let q := k / (d + 2)
  have hq_ge : M ≤ q := by
    dsimp [q]; rw [Nat.le_div_iff_mul_le (by omega)]; rw [mul_comm]; exact hk_ge
  have hq_pos : 1 ≤ q := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hq_ge
  have hk_le : k ≤ 2 * (d + 2) * q := by
    have hdiv := Nat.div_add_mod k (d + 2)
    have hmod : k % (d + 2) < d + 2 := Nat.mod_lt k (by omega)
    have h1 : (d + 2) * q + k % (d + 2) = k := by simpa [q] using hdiv
    nlinarith
  have hq_lt_pow : q < 2 ^ q := Nat.lt_two_pow_self
  have hpow_le : q ^ (d + 2) ≤ 2 ^ k := by
    calc q ^ (d + 2) ≤ (2 ^ q) ^ (d + 2) := Nat.pow_le_pow_left hq_lt_pow.le _
      _ = 2 ^ (q * (d + 2)) := (pow_mul 2 q (d + 2)).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self k (d + 2))
  have h1 : C * (2 * k) ^ d ≤ C * (4 * (d + 2)) ^ d * q ^ d := by
    calc C * (2 * k) ^ d
        ≤ C * (2 * (2 * (d + 2) * q)) ^ d :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hk_le) d)
      _ = C * ((4 * (d + 2)) * q) ^ d := by ring_nf
      _ = C * (4 * (d + 2)) ^ d * q ^ d := by rw [mul_pow, mul_assoc]
  have h2 : C * (4 * (d + 2)) ^ d * q ^ d < q ^ (d + 2) := by
    have hlt1 : C * (4 * (d + 2)) ^ d < q := by omega
    have hqd_pos : 0 < q ^ d := pow_pos hq_pos d
    have hlt2 : C * (4 * (d + 2)) ^ d * q ^ d < q * q ^ d := Nat.mul_lt_mul_of_pos_right hlt1 hqd_pos
    have hle3 : q * q ^ d ≤ q ^ (d + 2) := by
      rw [← pow_succ', show d + 2 = (d + 1) + 1 by omega, pow_succ]
      exact Nat.le_mul_of_pos_right _ hq_pos
    exact lt_of_lt_of_le hlt2 hle3
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (le_trans hpow_le h2k_le))

lemma poly_clear_denom (P : ℚ[X]) (hP : P ≠ 0) :
    ∃ (D : ℕ) (Q : ℤ[X]), 0 < D ∧ Q ≠ 0 ∧
      P = C ((D : ℚ)⁻¹) * Q.map (algebraMap ℤ ℚ) := by
  let D : ℕ := ∏ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (P.coeff i).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hdvd : ∀ i, ((P.coeff i).den : ℕ) ∣ D := fun i => by
    by_cases hi : i < P.natDegree + 1
    · exact Finset.dvd_prod_of_mem (fun j => (P.coeff j).den) (Finset.mem_range.mpr hi)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact one_dvd D
  have hint : ∀ i, ∃ z : ℤ, (D : ℚ) * P.coeff i = (z : ℚ) := fun i => by
    obtain ⟨k, hk⟩ := hdvd i
    refine ⟨(P.coeff i).num * (k : ℤ), ?_⟩
    have hq := (Rat.num_div_den (P.coeff i)).symm
    have hden_ne : ((P.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff i).pos.ne'
    calc (D : ℚ) * P.coeff i = ((P.coeff i).den * k : ℕ) * ((P.coeff i).num / (P.coeff i).den) := by
          rw [hk, ← hq]
      _ = ((P.coeff i).num : ℚ) * (k : ℚ) := by push_cast; field_simp [hden_ne]
      _ = (((P.coeff i).num * (k : ℤ) : ℤ) : ℚ) := by push_cast; rfl
  choose z hz using hint
  let Q : ℤ[X] := ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (z i)
  have hQ_coeff : ∀ i, (Q.coeff i : ℚ) = (D : ℚ) * P.coeff i := fun i => by
    dsimp [Q]
    rw [finsetSum_coeff]
    by_cases hi : i < P.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · rw [coeff_monomial, if_pos rfl, hz i]
      · intro j _ hji; rw [coeff_monomial, if_neg hji]
      · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
    · rw [Finset.sum_eq_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, Int.cast_zero]
      · intro j hj; rw [coeff_monomial, if_neg (by have := Finset.mem_range.mp hj; omega)]
  have hPQ : C (D : ℚ) * P = Q.map (algebraMap ℤ ℚ) := by
    ext i
    rw [coeff_C_mul, coeff_map]
    exact (hQ_coeff i).symm
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hPQ
    have : P = 0 := by
      have := congrArg (fun R => C ((D : ℚ)⁻¹) * R) hPQ
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hD_ne, map_one, one_mul, mul_zero] at this
      exact this
    exact hP this
  refine ⟨D, Q, hD_pos, hQ_ne, ?_⟩
  have := congrArg (fun R => C ((D : ℚ)⁻¹) * R) hPQ
  simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hD_ne, map_one, one_mul] at this
  exact this

lemma poly_factor_X_pow (P : ℚ[X]) (hP : P ≠ 0) :
    ∃ R : ℚ[X], P = X ^ (pfOrd X P) * R ∧ R.coeff 0 ≠ 0 := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | h d ih =>
    by_cases h0 : P.coeff 0 = 0
    · obtain ⟨Q, rfl⟩ : X ∣ P := Polynomial.X_dvd_iff.mpr h0
      have hQ_ne : Q ≠ 0 := fun hQ0 => hP (by rw [hQ0, mul_zero])
      have hQ_deg : Q.natDegree < d := by
        rw [← hn, Polynomial.natDegree_X_mul hQ_ne]; exact Nat.lt_succ_self _
      obtain ⟨R, hQR, hR0⟩ := ih Q.natDegree hQ_deg Q hQ_ne rfl
      have hX_ord : pfOrd X X = 1 := by
        dsimp [pfOrd]
        have hnorm : normalize (X : ℚ[X]) = X :=
          (Polynomial.monic_X (R := ℚ)).normalize_eq_self
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible Polynomial.irreducible_X, hnorm]
        simp
      refine ⟨R, ?_, hR0⟩
      rw [pfOrd_mul X_ne_zero hQ_ne, hX_ord, add_comm, pow_succ', mul_assoc, ← hQR]
    · have hord0 : pfOrd X P = 0 := by
        dsimp [pfOrd]
        rw [Multiset.count_eq_zero]
        intro hmem
        have hdvd : X ∣ P := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
        exact h0 (Polynomial.X_dvd_iff.mp hdvd)
      exact ⟨P, by rw [hord0, pow_zero, one_mul], h0⟩

lemma poly_event_prim (P : ℚ[X]) (hP : P ≠ 0)
    (α : (p : PNat) → ℚ_[p.1])
    (hα_val : ∀ p, (α p).valuation = if p.1 = 2 then 2 else 1) :
    ∃ J : ℕ, ∀ j ≥ J,
      (Polynomial.aeval (α (nPr j)) P).valuation = (pfOrd X P : ℤ) := by
  let k := pfOrd X P
  obtain ⟨R, hPR, hR0⟩ := poly_factor_X_pow P hP
  have hR_ne : R ≠ 0 := fun h0 => hP (by rw [hPR, h0, mul_zero])
  obtain ⟨D, Q, hD_pos, _, hRQ⟩ := poly_clear_denom R hR_ne
  have hQ0 : Q.coeff 0 ≠ 0 := by
    intro h0
    have := congrArg (fun f => f.coeff 0) hRQ
    simp [coeff_map, h0] at this
    exact hR0 this
  let B : ℕ := max 3 (max D (Q.coeff 0).natAbs + 1)
  refine ⟨B, fun j hj => ?_⟩
  let p := nPr j
  have hp_gt : B ≤ p.1 := le_trans hj (StrictMono.id_le nthPrime_strictMono j)
  have hp_ne2 : p.1 ≠ 2 := by omega
  have hp_gtD : D < p.1 := by omega
  have hp_gtQ0 : (Q.coeff 0).natAbs < p.1 := by omega
  have hD_norm : ‖(D : ℚ_[p.1])‖ = 1 :=
    pnorm_nat1 p (Nat.not_dvd_of_pos_of_lt hD_pos hp_gtD)
  have hQ0_norm : ‖((Q.coeff 0 : ℤ) : ℚ_[p.1])‖ = 1 := by
    have hnd : ¬ ((p.1 : ℤ) ∣ Q.coeff 0) := by
      intro hd
      have h1 : p.1 ∣ (Q.coeff 0).natAbs := Int.natCast_dvd.mp hd
      exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hQ0) hp_gtQ0 h1
    have hna : ‖((Q.coeff 0).natAbs : ℚ_[p.1])‖ = 1 :=
      pnorm_nat1 p (fun hd => hnd (Int.natCast_dvd.mpr hd))
    rcases Int.natAbs_eq (Q.coeff 0) with h | h
    · rw [h]; simpa using hna
    · rw [h]; simpa [norm_neg] using hna
  have hR_int : ∀ i, ‖(R.coeff i : ℚ_[p.1])‖ ≤ 1 := fun i => by
    simp only [hRQ, coeff_C_mul, coeff_map, eq_intCast, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_natCast, Rat.cast_intCast, norm_mul, norm_inv, hD_norm, inv_one, one_mul]
    change ‖((Q.coeff i : ℤ_[p.1]) : ℚ_[p.1])‖ ≤ 1
    exact PadicInt.norm_le_one _
  have hR0_norm : ‖(R.coeff 0 : ℚ_[p.1])‖ = 1 := by
    simp only [hRQ, coeff_C_mul, coeff_map, eq_intCast, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_natCast, Rat.cast_intCast, norm_mul, norm_inv, hD_norm, inv_one, one_mul, hQ0_norm]
  have hαv : (α p).valuation = 1 := by rw [hα_val p, if_neg hp_ne2]
  have hα_ne : α p ≠ 0 := by intro h0; rw [h0, Padic.valuation_zero] at hαv; omega
  have hα_lt : ‖α p‖ < 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation hα_ne, hαv]
    have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
    simpa [zpow_neg_one] using inv_lt_one_of_one_lt₀ hp1
  have hR_ev_norm : ‖Polynomial.aeval (α p) R‖ = 1 :=
    padic_aeval_norm_eq_one_of_lt_one p R hR_int hR0_norm hα_lt
  have hR_ev_ne : Polynomial.aeval (α p) R ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hR_ev_norm; norm_num at hR_ev_norm
  have hR_ev_val : (Polynomial.aeval (α p) R).valuation = 0 :=
    pval_of_norm hR_ev_ne (by simpa using hR_ev_norm)
  conv_lhs => rw [hPR]
  rw [map_mul, map_pow, Polynomial.aeval_X,
      Padic.valuation_mul (pow_ne_zero k hα_ne) hR_ev_ne,
      Padic.valuation_pow, hαv, hR_ev_val]
  ring

lemma poly_event_guard (P : ℚ[X]) (hP : P ≠ 0)
    (S0 : Finset PNat) (β : (p : PNat) → ℚ_[p.1]) (wGuard : PNat → ℕ)
    (hβ_norm : ∀ p, ‖β p‖ ≤ 1)
    (hβ_near : ∀ p, ‖β p - (wGuard p : ℚ_[p.1])‖ < 1)
    (hw_range : ∀ p, p ∉ S0 → Nat.log 2 p.1 ≤ wGuard p ∧ wGuard p ≤ 2 * Nat.log 2 p.1) :
    ∃ J : ℕ, ∀ j ≥ J,
      (Polynomial.aeval (β (nPr j)) P).valuation = 0 := by
  obtain ⟨D, Q, hD_pos, hQ_ne, hPQ⟩ := poly_clear_denom P hP
  let d := Q.natDegree
  let Csum : ℕ := ∑ i ∈ Finset.range (d + 1), (Q.coeff i).natAbs
  have hCsum_pos : 0 < Csum := by
    have hlc : 0 < (Q.coeff d).natAbs := Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
    exact lt_of_lt_of_le hlc
      (Finset.single_le_sum (f := fun i => (Q.coeff i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self d)))
  have hQ_eval_ne : ∀ w : ℕ, Csum + 1 ≤ w → Q.eval (w : ℤ) ≠ 0 := by
    intro w hw h0
    by_cases hd0 : d = 0
    · have hQ_eq : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hlc : Q.coeff 0 ≠ 0 := by
        have h1 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
        rw [Polynomial.leadingCoeff, show Q.natDegree = 0 from hd0] at h1
        exact h1
      rw [hQ_eq, eval_C] at h0; exact hlc h0
    · rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at h0
      have hlead : (Q.coeff d) * (w : ℤ) ^ d = -(∑ i ∈ Finset.range d, Q.coeff i * (w : ℤ) ^ i) :=
        eq_neg_of_add_eq_zero_right h0
      have habs := congrArg Int.natAbs hlead
      rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
      have hlc_ge1 : 1 ≤ (Q.coeff d).natAbs :=
        Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
      have hsum_le : (∑ i ∈ Finset.range d, Q.coeff i * (w : ℤ) ^ i).natAbs ≤ Csum * w ^ (d - 1) := by
        have htri : ∀ (s : Finset ℕ) (f : ℕ → ℤ), (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
          intro s f; classical
          induction s using Finset.induction with
          | empty => simp
          | @insert a s' ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
        calc (∑ i ∈ Finset.range d, Q.coeff i * (w : ℤ) ^ i).natAbs
            ≤ ∑ i ∈ Finset.range d, (Q.coeff i * (w : ℤ) ^ i).natAbs := htri _ _
          _ ≤ ∑ i ∈ Finset.range d, (Q.coeff i).natAbs * w ^ (d - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hi; omega))
          _ = (∑ i ∈ Finset.range d, (Q.coeff i).natAbs) * w ^ (d - 1) := (Finset.sum_mul _ _ _).symm
          _ ≤ Csum * w ^ (d - 1) := Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset
              (Finset.range_mono (Nat.le_succ d)))
      have hge : w ^ d ≤ Csum * w ^ (d - 1) := by
        calc w ^ d = 1 * w ^ d := (one_mul _).symm
          _ ≤ (Q.coeff d).natAbs * w ^ d := Nat.mul_le_mul_right _ hlc_ge1
          _ = (∑ i ∈ Finset.range d, Q.coeff i * (w : ℤ) ^ i).natAbs := habs
          _ ≤ Csum * w ^ (d - 1) := hsum_le
      have hwd : w ^ d = w * w ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      rw [hwd] at hge
      have hlt : Csum * w ^ (d - 1) < w * w ^ (d - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
      omega
  have hQ_eval_le : ∀ w : ℕ, 1 ≤ w → (Q.eval (w : ℤ)).natAbs ≤ Csum * w ^ d := by
    intro w hw
    rw [Polynomial.eval_eq_sum_range]
    have htri : ∀ (s : Finset ℕ) (f : ℕ → ℤ), (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
      intro s f; classical
      induction s using Finset.induction with
      | empty => simp
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
    calc (∑ i ∈ Finset.range (d + 1), Q.coeff i * (w : ℤ) ^ i).natAbs
        ≤ ∑ i ∈ Finset.range (d + 1), (Q.coeff i * (w : ℤ) ^ i).natAbs := htri _ _
      _ ≤ ∑ i ∈ Finset.range (d + 1), (Q.coeff i).natAbs * w ^ d := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hw (by have := Finset.mem_range.mp hi; omega))
      _ = Csum * w ^ d := (Finset.sum_mul _ _ _).symm
  obtain ⟨N1, hN1⟩ := nat_pow_log_lt_self Csum d
  let MS0 : ℕ := S0.sup (fun p => p.1)
  let B : ℕ := max (max (MS0 + 1) (D + 1)) (max N1 (2 ^ (Csum + 1)))
  refine ⟨B, fun j hj => ?_⟩
  let p := nPr j
  have hp_ge : B ≤ p.1 := le_trans hj (StrictMono.id_le nthPrime_strictMono j)
  have hp_not_S0 : p ∉ S0 := by
    intro hmem
    have hle : p.1 ≤ MS0 := Finset.le_sup (f := fun p : PNat => p.1) hmem
    omega
  obtain ⟨hw_lo, hw_hi⟩ := hw_range p hp_not_S0
  have hlog_ge : Csum + 1 ≤ Nat.log 2 p.1 :=
    (Nat.le_log_iff_pow_le (by decide) p.2.ne_zero).mpr (by
      have : 2 ^ (Csum + 1) ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
      omega)
  have hw_ge : Csum + 1 ≤ wGuard p := le_trans hlog_ge hw_lo
  have hQw_ne : Q.eval (wGuard p : ℤ) ≠ 0 := hQ_eval_ne (wGuard p) hw_ge
  have hQw_lt : (Q.eval (wGuard p : ℤ)).natAbs < p.1 := by
    calc (Q.eval (wGuard p : ℤ)).natAbs
        ≤ Csum * (wGuard p) ^ d := hQ_eval_le (wGuard p) (by omega)
      _ ≤ Csum * (2 * Nat.log 2 p.1) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw_hi d)
      _ < p.1 := hN1 p.1 (by
          have : N1 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
          omega)
  have hp_gtD : D < p.1 := by
    have : D + 1 ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  have hD_norm : ‖(D : ℚ_[p.1])‖ = 1 :=
    pnorm_nat1 p (Nat.not_dvd_of_pos_of_lt hD_pos hp_gtD)
  have hP_int : ∀ i, ‖(P.coeff i : ℚ_[p.1])‖ ≤ 1 := fun i => by
    simp only [hPQ, coeff_C_mul, coeff_map, eq_intCast, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_natCast, Rat.cast_intCast, norm_mul, norm_inv, hD_norm, inv_one, one_mul]
    change ‖((Q.coeff i : ℤ_[p.1]) : ℚ_[p.1])‖ ≤ 1
    exact PadicInt.norm_le_one _
  have hQw_norm : ‖((Q.eval (wGuard p : ℤ) : ℤ) : ℚ_[p.1])‖ = 1 := by
    have hnd : ¬ ((p.1 : ℤ) ∣ Q.eval (wGuard p : ℤ)) := fun hd =>
      Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hQw_ne) hQw_lt (Int.natCast_dvd.mp hd)
    have hna : ‖((Q.eval (wGuard p : ℤ)).natAbs : ℚ_[p.1])‖ = 1 :=
      pnorm_nat1 p (fun hd => hnd (Int.natCast_dvd.mpr hd))
    rcases Int.natAbs_eq (Q.eval (wGuard p : ℤ)) with h | h
    · rw [h]; simpa using hna
    · rw [h]; simpa [norm_neg] using hna
  have hPw_norm : ‖Polynomial.aeval (wGuard p : ℚ_[p.1]) P‖ = 1 := by
    rw [hPQ, map_mul, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap]
    have hevQ : Polynomial.aeval (wGuard p : ℚ_[p.1]) Q = ((Q.eval (wGuard p : ℤ) : ℤ) : ℚ_[p.1]) := by
      have : (wGuard p : ℚ_[p.1]) = algebraMap ℤ ℚ_[p.1] (wGuard p : ℤ) := by simp
      rw [this, Polynomial.aeval_algebraMap_apply]
      rfl
    rw [hevQ, norm_mul, map_inv₀, map_natCast, norm_inv, hD_norm, inv_one, one_mul, hQw_norm]
  have hw_le1 : ‖(wGuard p : ℚ_[p.1])‖ ≤ 1 := by
    change ‖((wGuard p : ℤ_[p.1]) : ℚ_[p.1])‖ ≤ 1
    exact PadicInt.norm_le_one _
  have hPβ_norm : ‖Polynomial.aeval (β p) P‖ = 1 :=
    padic_aeval_norm_eq_one_of_near p P hP_int (hβ_norm p) hw_le1 (hβ_near p) hPw_norm
  have hPβ_ne : Polynomial.aeval (β p) P ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hPβ_norm; norm_num at hPβ_norm
  exact pval_of_norm hPβ_ne (by simpa using hPβ_norm)

noncomputable def stageTower (enumAlg : ℕ → Qbar) : (N : ℕ) → SData enumAlg N
  | 0 => baseStage enumAlg
  | N + 1 => (Classical.choice (ex_next_stage (stageTower enumAlg N))).1

lemma stageTower_ext (enumAlg : ℕ → Qbar) (N : ℕ) :
    StageExtends N (stageTower enumAlg N) (stageTower enumAlg (N + 1)) :=
  (Classical.choice (ex_next_stage (stageTower enumAlg N))).2

/-- Proposition 4.1 (Simultaneous Realiz) holds. -/
theorem ex_realiz : Nonempty Realiz := by
  classical
  have hcnt : Countable (Qbar) := count_qbar
  obtain ⟨enumAlg, henum_surj⟩ := exists_surjective_nat (Qbar)
  let tower := stageTower enumAlg
  have htower_ext : ∀ N : ℕ, StageExtends N (tower N) (tower (N + 1)) := stageTower_ext enumAlg
  have htower_mono : ∀ {N1 N2 : ℕ}, N1 ≤ N2 →
      (∀ h < N1, (tower N2).F h = (tower N1).F h ∧ (tower N2).Kexp h = (tower N1).Kexp h ∧
        (tower N2).M h = (tower N1).M h ∧ (tower N2).S h = (tower N1).S h) ∧
      (tower N1).assigned ⊆ (tower N2).assigned ∧
      (∀ p ∈ (tower N1).assigned, (tower N2).α p = (tower N1).α p ∧
        (tower N2).β p = (tower N1).β p ∧ (tower N2).wGuard p = (tower N1).wGuard p) := by
    intro N1 N2 hle
    induction hle with
    | refl => exact ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, Finset.Subset.refl _, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    | @step k hle ih =>
      obtain ⟨hFKMS, hass, hpts⟩ := ih
      obtain ⟨hFKMS', hass', hpts'⟩ := htower_ext k
      refine ⟨fun h hh => ?_, hass.trans hass', fun p hp => ?_⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hFKMS h hh
        obtain ⟨h1', h2', h3', h4'⟩ := hFKMS' h (lt_of_lt_of_le hh hle)
        exact ⟨h1'.trans h1, h2'.trans h2, h3'.trans h3, h4'.trans h4⟩
      · obtain ⟨h1, h2, h3⟩ := hpts p hp
        obtain ⟨h1', h2', h3'⟩ := hpts' p (hass hp)
        exact ⟨h1'.trans h1, h2'.trans h2, h3'.trans h3⟩
  have hM_ge_id : ∀ h : ℕ, h ≤ (tower (h + 1)).M h := by
    intro h
    induction h with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 : (tower (k + 2)).M k < (tower (k + 2)).M (k + 1) :=
        (tower (k + 2)).hM_mono k (k + 1) (Nat.lt_succ_self k) (Nat.lt_succ_self _)
      have h2 : (tower (k + 2)).M k = (tower (k + 1)).M k :=
        ((htower_ext (k + 1)).1 k (Nat.lt_succ_self k)).2.2.1
      have h3 : k < (tower (k + 2)).M (k + 1) := lt_of_le_of_lt ih (h2 ▸ h1)
      exact Nat.succ_le_of_lt h3
  have hp_in_S : ∀ p : PNat, p ∈ (tower (p.1 + 1)).S p.1 := fun p =>
    (tower (p.1 + 1)).hS_M p.1 (Nat.lt_succ_self p.1) p (hM_ge_id p.1)
  have hp_in_assigned : ∀ p : PNat, p ∈ (tower (p.1 + 1)).assigned := fun p =>
    (tower (p.1 + 1)).hS_sub p.1 (Nat.lt_succ_self p.1) (hp_in_S p)
  let F : ℕ → ℚ[X] := fun i => (tower (i + 1)).F i
  let Kexp : ℕ → ℕ := fun i => (tower (i + 1)).Kexp i
  let α : (p : PNat) → ℚ_[p.1] := fun p => (tower (p.1 + 1)).α p
  let β : (p : PNat) → ℚ_[p.1] := fun p => (tower (p.1 + 1)).β p
  let wGuard : PNat → ℕ := fun p => (tower (p.1 + 1)).wGuard p
  have hF_eq : ∀ {N i : ℕ}, i < N → (tower N).F i = F i := fun {N i} hi =>
    ((htower_mono hi).1 i (Nat.lt_succ_self i)).1
  have hK_eq : ∀ {N i : ℕ}, i < N → (tower N).Kexp i = Kexp i := fun {N i} hi =>
    ((htower_mono hi).1 i (Nat.lt_succ_self i)).2.1
  have hα_eq : ∀ {N : ℕ} {p : PNat}, p ∈ (tower N).assigned → (tower N).α p = α p := by
    intro N p hp
    rcases le_total N (p.1 + 1) with hle | hle
    · exact ((htower_mono hle).2.2 p hp).1.symm
    · exact ((htower_mono hle).2.2 p (hp_in_assigned p)).1
  have hβ_eq : ∀ {N : ℕ} {p : PNat}, p ∈ (tower N).assigned → (tower N).β p = β p := by
    intro N p hp
    rcases le_total N (p.1 + 1) with hle | hle
    · exact ((htower_mono hle).2.2 p hp).2.1.symm
    · exact ((htower_mono hle).2.2 p (hp_in_assigned p)).2.1
  have hw_eq : ∀ {N : ℕ} {p : PNat}, p ∈ (tower N).assigned → (tower N).wGuard p = wGuard p := by
    intro N p hp
    rcases le_total N (p.1 + 1) with hle | hle
    · exact ((htower_mono hle).2.2 p hp).2.2.symm
    · exact ((htower_mono hle).2.2 p (hp_in_assigned p)).2.2
  have hα_trans : ∀ p, ¬ IsAlgebraic ℚ (α p) := fun p =>
    (tower (p.1 + 1)).hα_trans p (hp_in_assigned p)
  have hβ_trans : ∀ p, ¬ IsAlgebraic ℚ (β p) := fun p =>
    (tower (p.1 + 1)).hβ_trans p (hp_in_assigned p)
  have hα_norm : ∀ p, ‖α p‖ ≤ 1 := fun p => (tower (p.1 + 1)).hα_norm p (hp_in_assigned p)
  have hα_val : ∀ p, (α p).valuation = if p.1 = 2 then 2 else 1 := fun p =>
    (tower (p.1 + 1)).hα_val p (hp_in_assigned p)
  have hβ_norm : ∀ p, ‖β p‖ ≤ 1 := fun p => (tower (p.1 + 1)).hβ_norm p (hp_in_assigned p)
  have hβ_val : ∀ p, (β p).valuation = 0 := fun p => (tower (p.1 + 1)).hβ_val p (hp_in_assigned p)
  have hβ_near : ∀ p, ‖β p - (wGuard p : ℚ_[p.1])‖ < 1 := fun p =>
    (tower (p.1 + 1)).hβ_near p (hp_in_assigned p)
  have hw_range : ∀ p, p ∉ (tower 1).S 0 → Nat.log 2 p.1 ≤ wGuard p ∧ wGuard p ≤ 2 * Nat.log 2 p.1 := by
    intro p hp0
    have hS0_eq : (tower (p.1 + 1)).S 0 = (tower 1).S 0 :=
      ((htower_mono (by omega : 1 ≤ p.1 + 1)).1 0 Nat.zero_lt_one).2.2.2
    refine (tower (p.1 + 1)).hw_range p (hp_in_assigned p) (by omega) ?_
    rwa [hS0_eq]
  have hF_monic : ∀ i, (F i).Monic := fun i => (tower (i + 1)).hF_monic i (Nat.lt_succ_self i)
  have hU_prim : ∀ i j : ℕ,
      (evRF (α (nPr j)) (hα_trans _) (UFK F Kexp i)).valuation = pVal i j := by
    intro i j
    let p := nPr j
    let N := max (i + 1) (p.1 + 1)
    have hiN : i < N := lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)
    have hpN : p ∈ (tower N).assigned := (htower_mono (le_max_right _ _)).2.1 (hp_in_assigned p)
    have hUeq : UFK (tower N).F (tower N).Kexp i = UFK F Kexp i :=
      UOfFK_congr (fun r hr => hF_eq (lt_of_le_of_lt hr hiN)) (hK_eq hiN)
    have h1 := (tower N).hU_prim i hiN p hpN
    have hαe : evRF ((tower N).α p) ((tower N).hα_trans p hpN) (UFK (tower N).F (tower N).Kexp i) =
        evRF (α p) (hα_trans p) (UFK F Kexp i) := by
      simp only [evRF, hα_eq hpN, hUeq]
    have hcnt : Nat.count Nat.Prime p.1 = j := by
      dsimp [p, nPr]; exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime j
    rw [hαe, hcnt] at h1
    exact h1
  have hU_guard : ∀ i : ℕ, ∀ p : PNat,
      (evRF (β p) (hβ_trans p) (UFK F Kexp i)).valuation = 0 := by
    intro i p
    let N := max (i + 1) (p.1 + 1)
    have hiN : i < N := lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)
    have hpN : p ∈ (tower N).assigned := (htower_mono (le_max_right _ _)).2.1 (hp_in_assigned p)
    have hUeq : UFK (tower N).F (tower N).Kexp i = UFK F Kexp i :=
      UOfFK_congr (fun r hr => hF_eq (lt_of_le_of_lt hr hiN)) (hK_eq hiN)
    have h1 := (tower N).hU_guard i hiN p hpN
    have hβe : evRF ((tower N).β p) ((tower N).hβ_trans p hpN) (UFK (tower N).F (tower N).Kexp i) =
        evRF (β p) (hβ_trans p) (UFK F Kexp i) := by
      simp only [evRF, hβ_eq hpN, hUeq]
    rwa [hβe] at h1
  refine ⟨{
    F := F
    Kexp := Kexp
    α := α
    β := β
    hF_monic := hF_monic
    hF_irr := fun i => (tower (i + 1)).hF_irr i (Nat.lt_succ_self i)
    hF_deg_ge := fun i => (tower (i + 1)).hF_deg_ge i (Nat.lt_succ_self i)
    hF_deg_strictMono := fun i j hij => by
      have h1 := (tower (j + 1)).hF_deg_mono i j hij (Nat.lt_succ_self j)
      rwa [hF_eq (lt_trans hij (Nat.lt_succ_self j)), hF_eq (Nat.lt_succ_self j)] at h1
    hF_coeff0_ne := fun i => (tower (i + 1)).hF_coeff0_ne i (Nat.lt_succ_self i)
    hK_pos := fun i => (tower (i + 1)).hK_pos i (Nat.lt_succ_self i)
    hα_trans := hα_trans
    hα_norm := hα_norm
    hα_val := hα_val
    hβ_trans := hβ_trans
    hβ_norm := hβ_norm
    hβ_val := hβ_val
    hU_prim := hU_prim
    hU_guard := hU_guard
    hevent_prim := fun f hf => by
      have hf_eq := (RatFunc.num_div_denom f).symm
      have hnum_ne : f.num ≠ 0 := by
        intro h0; apply hf; rw [hf_eq, h0, map_zero, zero_div]
      have hden_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
      obtain ⟨J1, hJ1⟩ := poly_event_prim f.num hnum_ne α hα_val
      obtain ⟨J2, hJ2⟩ := poly_event_prim f.denom hden_ne α hα_val
      refine ⟨max J1 J2, fun j hj => ?_⟩
      have hev : evRF (α (nPr j)) (hα_trans _) f =
          Polynomial.aeval (α (nPr j)) f.num / Polynomial.aeval (α (nPr j)) f.denom := by
        conv_lhs => rw [hf_eq]
        rw [map_div₀, evRF_alg, evRF_alg]
      have ha1 : Polynomial.aeval (α (nPr j)) f.num ≠ 0 := fun h0 =>
        hα_trans (nPr j) ⟨f.num, hnum_ne, h0⟩
      have ha2 : Polynomial.aeval (α (nPr j)) f.denom ≠ 0 := fun h0 =>
        hα_trans (nPr j) ⟨f.denom, hden_ne, h0⟩
      rw [hev, div_eq_mul_inv, Padic.valuation_mul ha1 (inv_ne_zero ha2), Padic.valuation_inv,
          hJ1 j (le_trans (le_max_left _ _) hj), hJ2 j (le_trans (le_max_right _ _) hj),
          ← sub_eq_add_neg, polyOrd_eq_sub hnum_ne hden_ne hf_eq]
    hevent_guard := fun f hf => by
      have hf_eq := (RatFunc.num_div_denom f).symm
      have hnum_ne : f.num ≠ 0 := by
        intro h0; apply hf; rw [hf_eq, h0, map_zero, zero_div]
      have hden_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
      obtain ⟨J1, hJ1⟩ := poly_event_guard f.num hnum_ne ((tower 1).S 0) β wGuard hβ_norm hβ_near hw_range
      obtain ⟨J2, hJ2⟩ := poly_event_guard f.denom hden_ne ((tower 1).S 0) β wGuard hβ_norm hβ_near hw_range
      refine ⟨max J1 J2, fun j hj => ?_⟩
      have hev : evRF (β (nPr j)) (hβ_trans _) f =
          Polynomial.aeval (β (nPr j)) f.num / Polynomial.aeval (β (nPr j)) f.denom := by
        conv_lhs => rw [hf_eq]
        rw [map_div₀, evRF_alg, evRF_alg]
      have hb1 : Polynomial.aeval (β (nPr j)) f.num ≠ 0 := fun h0 =>
        hβ_trans (nPr j) ⟨f.num, hnum_ne, h0⟩
      have hb2 : Polynomial.aeval (β (nPr j)) f.denom ≠ 0 := fun h0 =>
        hβ_trans (nPr j) ⟨f.denom, hden_ne, h0⟩
      rw [hev, div_eq_mul_inv, Padic.valuation_mul hb1 (inv_ne_zero hb2), Padic.valuation_inv,
          hJ1 j (le_trans (le_max_left _ _) hj), hJ2 j (le_trans (le_max_right _ _) hj)]
      norm_num
    ha_cong := fun m hm => by
      refine ⟨m + 1, fun n hn p => ?_⟩
      have hm_pos : 0 < m := by omega
      have hm_ne : (m : ℚ_[p.1]) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hsplit_ev : ∀ (γ : ℚ_[p.1]) (hγ : ¬ IsAlgebraic ℚ γ),
          evRF γ hγ ((aFK F Kexp n - 1) / (m : RF ℚ)) =
            evRF γ hγ (aFK F Kexp n - 1) / (m : ℚ_[p.1]) := by
        intro γ hγ
        rw [map_div₀, map_natCast]
      rw [hsplit_ev, hsplit_ev, norm_div, norm_div]
      by_cases hdvd : p.1 ∣ m
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have hk_ge : m ≤ k := by omega
        have hp_le_m : p.1 ≤ m := Nat.le_of_dvd hm_pos hdvd
        have hcnt_lt : Nat.count Nat.Prime p.1 < 2 * k := by
          have h1 : Nat.count Nat.Prime p.1 ≤ p.1 := Nat.count_le Nat.Prime
          omega
        let qk := qIdx k
        have hM_ge : p.1 ≤ (tower (qk + 1)).M qk := le_trans (by simp [qk, qIdx]; omega) (hM_ge_id qk)
        have hpS : p ∈ (tower (qk + 1)).S qk := (tower (qk + 1)).hS_M qk (Nat.lt_succ_self qk) p hM_ge
        have hpA : p ∈ (tower (qk + 1)).assigned := (tower (qk + 1)).hS_sub qk (Nat.lt_succ_self qk) hpS
        have haeq : aFK (tower (qk + 1)).F (tower (qk + 1)).Kexp (k + 1) = aFK F Kexp (k + 1) :=
          aOfFK_congr (k + 1) fun r hr =>
            ⟨hF_eq (by simp [qk, qIdx]; omega), hK_eq (by simp [qk, qIdx]; omega)⟩
        have hcong := (tower (qk + 1)).ha_cong k (Nat.lt_succ_self qk) p hpS
        dsimp only at hcong
        have hα_c : ‖evRF (α p) (hα_trans p) (aFK F Kexp (k + 1) - 1)‖ ≤
            ((p.1 : ℝ)⁻¹) ^ (max 1 k) := by
          have h1 := hcong.1 hcnt_lt
          have hαe : evRF ((tower (qk + 1)).α p) ((tower (qk + 1)).hα_trans p hpA)
              (aFK (tower (qk + 1)).F (tower (qk + 1)).Kexp (k + 1) - 1) =
              evRF (α p) (hα_trans p) (aFK F Kexp (k + 1) - 1) := by
            simp only [evRF, hα_eq hpA, haeq]
          rwa [hαe] at h1
        have hβ_c : ‖evRF (β p) (hβ_trans p) (aFK F Kexp (k + 1) - 1)‖ ≤
            ((p.1 : ℝ)⁻¹) ^ (max 1 k) := by
          have h1 := hcong.2
          have hβe : evRF ((tower (qk + 1)).β p) ((tower (qk + 1)).hβ_trans p hpA)
              (aFK (tower (qk + 1)).F (tower (qk + 1)).Kexp (k + 1) - 1) =
              evRF (β p) (hβ_trans p) (aFK F Kexp (k + 1) - 1) := by
            simp only [evRF, hβ_eq hpA, haeq]
          rwa [hβe] at h1
        have hm_norm_ge : ((p.1 : ℝ)⁻¹) ^ (max 1 k) ≤ ‖(m : ℚ_[p.1])‖ := by
          set v : ℕ := padicValNat p.1 m
          have hval : (m : ℚ_[p.1]).valuation = (v : ℤ) := Padic.valuation_natCast m
          have hpow_dvd : p.1 ^ v ∣ m := pow_padicValNat_dvd
          have hv_le : v ≤ max 1 k := by
            have h1 : 2 ^ v ≤ m := le_trans (Nat.pow_le_pow_left p.2.two_le v) (Nat.le_of_dvd hm_pos hpow_dvd)
            have h2 : v < 2 ^ v := Nat.lt_two_pow_self
            omega
          rw [Padic.norm_eq_zpow_neg_valuation hm_ne, hval, inv_pow, ← zpow_natCast, ← zpow_neg]
          have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
          exact zpow_le_zpow_right₀ hp1.le (by omega)
        have hm_pos_norm : 0 < ‖(m : ℚ_[p.1])‖ := norm_pos_iff.mpr hm_ne
        exact ⟨(div_le_one hm_pos_norm).mpr (hα_c.trans hm_norm_ge),
               (div_le_one hm_pos_norm).mpr (hβ_c.trans hm_norm_ge)⟩
      · have hm_norm : ‖(m : ℚ_[p.1])‖ = 1 := pnorm_nat1 p hdvd
        rw [hm_norm, div_one, div_one]
        have hprof := aFK_vprof p (α p) (β p) (hα_trans p) (hβ_trans p) (hα_val p) (hβ_val p)
          n (fun r _ => (hF_monic r).ne_zero)
          (fun r _ => by
            have h1 := hU_prim r (Nat.count Nat.Prime p.1)
            have hpeq : nPr (Nat.count Nat.Prime p.1) = p := Subtype.ext (Nat.nth_count p.2)
            let fv : PNat → ℤ := fun q => (evRF (α q) (hα_trans q) (UFK F Kexp r)).valuation
            exact (congrArg fv hpeq).symm.trans h1)
          (fun r _ => hU_guard r p)
        have hα_le1 : ‖evRF (α p) (hα_trans p) (aFK F Kexp n)‖ ≤ 1 := by
          rw [Padic.norm_le_one_iff_val_nonneg, hprof.1]
          dsimp only; split_ifs <;> omega
        have hβ_le1 : ‖evRF (β p) (hβ_trans p) (aFK F Kexp n)‖ ≤ 1 := by
          rw [Padic.norm_le_one_iff_val_nonneg, hprof.2]
        constructor
        · rw [map_sub, map_one, sub_eq_add_neg]
          exact (Padic.nonarchimedean _ _).trans (max_le hα_le1 (by simp))
        · rw [map_sub, map_one, sub_eq_add_neg]
          exact (Padic.nonarchimedean _ _).trans (max_le hβ_le1 (by simp))
    hword_exp_pos := fun i e h => by
      have h1 := (tower (i + 1)).hword_exp_pos i (Nat.lt_succ_self i) e h
      have heq : wExp (tower (i + 1)).Kexp i e h = wExp Kexp i e h := by
        dsimp [wExp, prodExp]
        rw [hK_eq (Nat.lt_succ_self i)]
        congr 2; exact Finset.sum_congr rfl fun s _ => by rw [hK_eq (lt_trans s.2 (Nat.lt_succ_self i))]
      rwa [← heq]
    hword_deg_lt := fun i e => by
      have h1 := (tower (i + 1)).hword_deg_lt i (Nat.lt_succ_self i) e
      rwa [HPoly_congr e (fun r hr => hF_eq (lt_trans hr (Nat.lt_succ_self i)))
            (fun r hr => hK_eq (Nat.lt_succ_of_le hr)),
           hF_eq (Nat.lt_succ_self i)] at h1
    hword_sep := fun lam mu hne hlam hmu => by
      obtain ⟨idx1, h1⟩ := henum_surj lam
      obtain ⟨idx2, h2⟩ := henum_surj mu
      refine ⟨max idx1 idx2 + 1, fun i hi e => ?_⟩
      have hsep := (tower (i + 1)).hword_sep i (Nat.lt_succ_self i) idx1 (by omega) idx2 (by omega)
        (by rwa [h1, h2])
        (fun r hr => by rw [h1, hF_eq (lt_trans hr (Nat.lt_succ_self i))]; exact hlam r)
        (fun r hr => by rw [h2, hF_eq (lt_trans hr (Nat.lt_succ_self i))]; exact hmu r) e
      rwa [h1, h2, HPoly_congr e (fun r hr => hF_eq (lt_trans hr (Nat.lt_succ_self i)))
            (fun r hr => hK_eq (Nat.lt_succ_of_le hr)),
           hF_eq (Nat.lt_succ_self i)] at hsep
    hword_deriv_ret := fun lam hlam => by
      obtain ⟨idx, h1⟩ := henum_surj lam
      refine ⟨idx + 1, fun i hi e => ?_⟩
      have hd := (tower (i + 1)).hword_deriv_ret i (Nat.lt_succ_self i) idx (by omega)
        (fun r hr => by rw [h1, hF_eq (lt_trans hr (Nat.lt_succ_self i))]; exact hlam r) e
      rwa [h1, HPoly_congr e (fun r hr => hF_eq (lt_trans hr (Nat.lt_succ_self i)))
            (fun r hr => hK_eq (Nat.lt_succ_of_le hr)),
           hF_eq (Nat.lt_succ_self i)] at hd
    hword_deriv_padic := fun p isGuard M => by
      refine ⟨max p.1 (-M).toNat, fun i hi e => ?_⟩
      have hpS : p ∈ (tower (i + 1)).S i := by
        have hle : p.1 ≤ i := le_trans (le_max_left _ _) hi
        have h1 : (tower (i + 1)).S p.1 = (tower (p.1 + 1)).S p.1 :=
          ((htower_mono (by omega : p.1 + 1 ≤ i + 1)).1 p.1 (Nat.lt_succ_self p.1)).2.2.2
        exact (tower (i + 1)).hS_mono p.1 i hle (Nat.lt_succ_self i) (h1 ▸ hp_in_S p)
      have hpA : p ∈ (tower (i + 1)).assigned := (tower (i + 1)).hS_sub i (Nat.lt_succ_self i) hpS
      have hd := (tower (i + 1)).hword_deriv_padic i (Nat.lt_succ_self i) p hpS isGuard e
      have hγe : (if isGuard then (tower (i + 1)).β p else (tower (i + 1)).α p) =
          (if isGuard then β p else α p) := by
        cases isGuard <;> simp [hα_eq hpA, hβ_eq hpA]
      dsimp only at hd ⊢
      rw [hγe, HPoly_congr e (fun r hr => hF_eq (lt_trans hr (Nat.lt_succ_self i)))
            (fun r hr => hK_eq (Nat.lt_succ_of_le hr)),
          hF_eq (Nat.lt_succ_self i)] at hd
      exact ⟨hd.1, le_trans hd.2 (by have : (-M).toNat ≤ i := le_trans (le_max_right _ _) hi; omega)⟩
    hword_div_As := fun p s => by
      refine ⟨max p.1 s, fun i hi e => ?_⟩
      have hpS : p ∈ (tower (i + 1)).S i := by
        have hle : p.1 ≤ i := le_trans (le_max_left _ _) hi
        have h1 : (tower (i + 1)).S p.1 = (tower (p.1 + 1)).S p.1 :=
          ((htower_mono (by omega : p.1 + 1 ≤ i + 1)).1 p.1 (Nat.lt_succ_self p.1)).2.2.2
        exact (tower (i + 1)).hS_mono p.1 i hle (Nat.lt_succ_self i) (h1 ▸ hp_in_S p)
      have hpA : p ∈ (tower (i + 1)).assigned := (tower (i + 1)).hS_sub i (Nat.lt_succ_self i) hpS
      have hdiv := (tower (i + 1)).hword_div_As i (Nat.lt_succ_self i) p hpS s
        (le_trans (le_max_right _ _) hi) e
      dsimp only at hdiv ⊢
      rwa [hα_eq hpA, hβ_eq hpA,
           HPoly_congr e (fun r hr => hF_eq (lt_trans hr (Nat.lt_succ_self i)))
             (fun r hr => hK_eq (Nat.lt_succ_of_le hr)),
           hF_eq (Nat.lt_succ_self i)] at hdiv
  }⟩

/-! ### Part 4: The rings `B` and `D`, non-ACCP, units, atoms `a_n`, and low-order divisors -/

lemma polyFactorOrd_self {h : ℚ[X]} (hm : h.Monic) (hi : Irreducible h) :
    pfOrd h h = 1 := by
  dsimp [pfOrd]
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hi, hm.normalize_eq_self]
  simp

lemma polyFactorOrd_pow_dvd {h P : ℚ[X]} (hm : h.Monic) (hi : Irreducible h) (hP : P ≠ 0) :
    ∀ m : ℕ, m ≤ pfOrd h P ↔ h ^ m ∣ P := by
  intro m
  induction m generalizing P with
  | zero => simp
  | succ k ih =>
    constructor
    · intro hle
      have hpos : 0 < pfOrd h P := by omega
      have hmem : h ∈ UniqueFactorizationMonoid.normalizedFactors P :=
        Multiset.count_pos.mp hpos
      have hdvd : h ∣ P := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
      obtain ⟨Q, rfl⟩ := hdvd
      have hQ : Q ≠ 0 := fun h0 => hP (by rw [h0, mul_zero])
      have hord : pfOrd h (h * Q) = 1 + pfOrd h Q := by
        rw [pfOrd_mul hm.ne_zero hQ, polyFactorOrd_self hm hi]
      have hk : h ^ k ∣ Q := (ih hQ).mp (by omega)
      obtain ⟨R, rfl⟩ := hk
      exact ⟨R, by rw [pow_succ', mul_assoc]⟩
    · intro hdvd
      obtain ⟨R, rfl⟩ := hdvd
      have hR : R ≠ 0 := fun h0 => hP (by rw [h0, mul_zero])
      have hpow_ne : h ^ (k + 1) ≠ 0 := pow_ne_zero _ hm.ne_zero
      have hord_pow : ∀ n : ℕ, pfOrd h (h ^ n) = n := fun n => by
        induction n with
        | zero =>
          dsimp [pfOrd]
          simp [UniqueFactorizationMonoid.normalizedFactors_one]
        | succ r ihr =>
          rw [pow_succ, pfOrd_mul (pow_ne_zero _ hm.ne_zero) hm.ne_zero, ihr,
              polyFactorOrd_self hm hi]
      rw [pfOrd_mul hpow_ne hR, hord_pow (k + 1)]
      omega

lemma polyFactorOrd_add_ge_min {h A B : ℚ[X]} (hm : h.Monic) (hi : Irreducible h)
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0) :
    min (pfOrd h A) (pfOrd h B) ≤ pfOrd h (A + B) := by
  rw [polyFactorOrd_pow_dvd hm hi hAB]
  have h1 : h ^ min (pfOrd h A) (pfOrd h B) ∣ A :=
    (polyFactorOrd_pow_dvd hm hi hA _).mp (min_le_left _ _)
  have h2 : h ^ min (pfOrd h A) (pfOrd h B) ∣ B :=
    (polyFactorOrd_pow_dvd hm hi hB _).mp (min_le_right _ _)
  exact dvd_add h1 h2

lemma polyOrd_add_ge_min {h : ℚ[X]} (hm : h.Monic) (hi : Irreducible h)
    {f g : RF ℚ} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (pOrd h f) (pOrd h g) ≤ pOrd h (f + g) := by
  have hnf : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hdf : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hng : g.num ≠ 0 := RatFunc.num_ne_zero hg
  have hdg : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hA : f.num * g.denom ≠ 0 := mul_ne_zero hnf hdg
  have hB : g.num * f.denom ≠ 0 := mul_ne_zero hng hdf
  have hD : f.denom * g.denom ≠ 0 := mul_ne_zero hdf hdg
  have hsum : f + g = ιQ (f.num * g.denom + g.num * f.denom) /
      ιQ (f.denom * g.denom) := by
    have hdf' : ιQ f.denom ≠ 0 := RatFunc.algebraMap_ne_zero hdf
    have hdg' : ιQ g.denom ≠ 0 := RatFunc.algebraMap_ne_zero hdg
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp [hdf', hdg']
  have hAB : f.num * g.denom + g.num * f.denom ≠ 0 := by
    intro h0; apply hfg; rw [hsum, h0, map_zero, zero_div]
  rw [polyOrd_eq_sub hAB hD hsum, pfOrd_mul hdf hdg]
  have hmin := polyFactorOrd_add_ge_min hm hi hA hB hAB
  rw [pfOrd_mul hnf hdg, pfOrd_mul hng hdf] at hmin
  dsimp [pOrd]
  omega

lemma pOrd_neg (h : ℚ[X]) (f : RF ℚ) : pOrd h (-f) = pOrd h f := by
  by_cases hf : f = 0
  · simp [hf]
  · have hnf : f.num ≠ 0 := RatFunc.num_ne_zero hf
    have hdf : f.denom ≠ 0 := RatFunc.denom_ne_zero f
    have heq : -f = ιQ (-f.num) /
        ιQ f.denom := by
      rw [map_neg, neg_div, RatFunc.num_div_denom]
    rw [polyOrd_eq_sub (neg_ne_zero.mpr hnf) hdf heq]
    have hneg_ord : pfOrd h (-f.num) = pfOrd h f.num := by
      have h1 : -f.num = C (-1 : ℚ) * f.num := by simp
      rw [h1, pfOrd_mul (Polynomial.C_ne_zero.mpr (by norm_num)) hnf]
      have h0 : pfOrd h (C (-1 : ℚ)) = 0 := by
        dsimp [pfOrd]
        have hu : IsUnit (C (-1 : ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
        rw [UniqueFactorizationMonoid.normalizedFactors_of_isUnit hu]; simp
      rw [h0, zero_add]
    rw [hneg_ord]; rfl

lemma pOrd_one (h : ℚ[X]) : pOrd h 1 = 0 := by
  have heq : (1 : RF ℚ) = ιQ 1 /
      ιQ 1 := by simp
  rw [polyOrd_eq_sub one_ne_zero one_ne_zero heq, sub_self]

lemma pOrd_div {h : ℚ[X]} {f g : RF ℚ} (hf : f ≠ 0) (hg : g ≠ 0) :
    pOrd h (f / g) = pOrd h f - pOrd h g := by
  rw [div_eq_mul_inv, pOrd_mul hf (inv_ne_zero hg), pOrd_inv hg]; ring

lemma pOrd_pow {h : ℚ[X]} {f : RF ℚ} (hf : f ≠ 0) (n : ℕ) :
    pOrd h (f ^ n) = (n : ℤ) * pOrd h f := by
  induction n with
  | zero => simp [pOrd_one]
  | succ k ih =>
    rw [pow_succ, pOrd_mul (pow_ne_zero k hf) hf, ih]; push_cast; ring

lemma polyOrd_finset_prod {h : ℚ[X]} {ι : Type*} (s : Finset ι) (f : ι → RF ℚ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    pOrd h (∏ i ∈ s, f i) = ∑ i ∈ s, pOrd h (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [pOrd_one]
  | @insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
        pOrd_mul (hf a (Finset.mem_insert_self a s'))
          (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma polyFactorOrd_C {h : ℚ[X]} {c : ℚ} (hc : c ≠ 0) :
    pfOrd h (C c) = 0 := by
  dsimp [pfOrd]
  have hu : IsUnit (C c) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  rw [UniqueFactorizationMonoid.normalizedFactors_of_isUnit hu]
  simp

lemma poly_eq_C_mul_prod_normalizedFactors (P : ℚ[X]) (hP : P ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ P = C c * (UniqueFactorizationMonoid.normalizedFactors P).prod := by
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hP
  obtain ⟨u, hu⟩ := hassoc
  obtain ⟨c, hc_unit, huc⟩ : ∃ c : ℚ, IsUnit c ∧ (u : ℚ[X]) = C c := by
    have hiu : IsUnit (u : ℚ[X]) := u.isUnit
    rw [isUnit_iff] at hiu
    obtain ⟨c, hc, hce⟩ := hiu
    exact ⟨c, hc, hce.symm⟩
  refine ⟨c, hc_unit.ne_zero, ?_⟩
  conv_lhs => rw [← hu]
  rw [huc, mul_comm]

section RingProperties

variable (R : Realiz)

noncomputable def UR (i : ℕ) : RF ℚ := UFK R.F R.Kexp i
noncomputable def bR (n : ℕ) : RF ℚ := UR R (bIdx n)
noncomputable def qR (n : ℕ) : RF ℚ := UR R (qIdx n)
noncomputable def aR (n : ℕ) : RF ℚ := aFK R.F R.Kexp n

def isRet (h : ℚ[X]) : Prop :=
  h.Monic ∧ Irreducible h ∧ ∀ i : ℕ, h ≠ R.F i

lemma isRet_X : isRet R X := by
  refine ⟨Polynomial.monic_X, Polynomial.irreducible_X, fun i h => ?_⟩
  have hd := congrArg Polynomial.natDegree h
  have h5 := R.hF_deg_ge i
  simp at hd; omega

lemma UR_ne_zero (i : ℕ) : UR R i ≠ 0 := by
  refine div_ne_zero (RatFunc.algebraMap_ne_zero (R.hF_monic i).ne_zero) ?_
  refine RatFunc.algebraMap_ne_zero (pow_ne_zero _ ?_)
  exact Finset.prod_ne_zero_iff.mpr fun r _ => (R.hF_monic r).ne_zero

lemma bR_ne_zero (n : ℕ) : bR R n ≠ 0 := UR_ne_zero R _
lemma qR_ne_zero (n : ℕ) : qR R n ≠ 0 := UR_ne_zero R _
lemma aR_ne_zero (n : ℕ) : aR R n ≠ 0 := aOfFK_ne_zero n fun r _ => (R.hF_monic r).ne_zero

lemma polyFactorOrd_F_eq_zero {h : ℚ[X]} (hh : isRet R h) (i : ℕ) :
    pfOrd h (R.F i) = 0 := by
  dsimp [pfOrd]
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible (R.hF_irr i),
      (R.hF_monic i).normalize_eq_self]
  simp [hh.2.2 i]

lemma polyOrd_UR_eq_zero {h : ℚ[X]} (hh : isRet R h) (i : ℕ) :
    pOrd h (UR R i) = 0 := by
  have hBne : BP R.F R.Kexp i ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun r _ => (R.hF_monic r).ne_zero)
  rw [UR, UFK, polyOrd_eq_sub (R.hF_monic i).ne_zero hBne rfl, polyFactorOrd_F_eq_zero R hh i]
  have hBord : pfOrd h (BP R.F R.Kexp i) = 0 := by
    have hprod : pOrd h (ιQ (BP R.F R.Kexp i)) = 0 := by
      rw [BP, map_pow, map_prod,
          pOrd_pow (Finset.prod_ne_zero_iff.mpr fun r _ => RatFunc.algebraMap_ne_zero (R.hF_monic r).ne_zero),
          polyOrd_finset_prod _ _ (fun r _ => RatFunc.algebraMap_ne_zero (R.hF_monic r).ne_zero)]
      have : ∀ r ∈ Finset.range i, pOrd h (ιQ (R.F r)) = 0 := fun r _ => by
        rw [pOrd_alg (R.hF_monic r).ne_zero, polyFactorOrd_F_eq_zero R hh r]; rfl
      rw [Finset.sum_eq_zero this, mul_zero]
    rw [pOrd_alg hBne] at hprod
    exact Int.ofNat.inj hprod
  rw [hBord]; rfl

lemma polyOrd_aR {h : ℚ[X]} (hh : isRet R h) :
    ∀ n : ℕ, pOrd h (aR R n) = if h = X then 1 else 0
  | 0 => by
    rw [aR, aFK, RatFunc.X, pOrd_alg X_ne_zero]
    split_ifs with hX
    · subst hX; rw [polyFactorOrd_self Polynomial.monic_X Polynomial.irreducible_X]; rfl
    · dsimp [pfOrd]
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible Polynomial.irreducible_X,
          (Polynomial.monic_X (R := ℚ)).normalize_eq_self]
      simp [hX]
  | n + 1 => by
    change pOrd h (aR R n * bR R (n + 1) / qR R n) = if h = X then 1 else 0
    rw [pOrd_div (mul_ne_zero (aR_ne_zero R n) (bR_ne_zero R (n + 1))) (qR_ne_zero R n),
        pOrd_mul (aR_ne_zero R n) (bR_ne_zero R (n + 1)),
        bR, qR, polyOrd_UR_eq_zero R hh _, polyOrd_UR_eq_zero R hh _, add_zero, sub_zero]
    exact polyOrd_aR hh n

/-- The ring `B = ℚ[t, {F_i⁻¹}] ⊆ ℚ(t)`. -/
noncomputable def BR : Subring (RF ℚ) where
  carrier := { f | f = 0 ∨ ∀ h, isRet R h → 0 ≤ pOrd h f }
  zero_mem' := Or.inl rfl
  one_mem' := Or.inr fun h _ => by rw [pOrd_one]
  add_mem' := fun {f g} hf hg => by
    by_cases hfg : f + g = 0
    · exact Or.inl hfg
    · rcases hf with rfl | hf
      · simpa using hg
      · rcases hg with rfl | hg
        · simpa using Or.inr hf
        · by_cases hf0 : f = 0
          · subst hf0; simpa using Or.inr hg
          · by_cases hg0 : g = 0
            · subst hg0; simpa using Or.inr hf
            · exact Or.inr fun h hh =>
                le_trans (le_min (hf h hh) (hg h hh)) (polyOrd_add_ge_min hh.1 hh.2.1 hf0 hg0 hfg)
  neg_mem' := fun {f} hf => by
    rcases hf with rfl | hf
    · exact Or.inl (by simp)
    · exact Or.inr fun h hh => by rw [pOrd_neg]; exact hf h hh
  mul_mem' := fun {f g} hf hg => by
    by_cases hfg : f * g = 0
    · exact Or.inl hfg
    · have hf0 : f ≠ 0 := left_ne_zero_of_mul hfg
      have hg0 : g ≠ 0 := right_ne_zero_of_mul hfg
      rcases hf with rfl | hf
      · exact absurd rfl hf0
      · rcases hg with rfl | hg
        · exact absurd rfl hg0
        · exact Or.inr fun h hh => by rw [pOrd_mul hf0 hg0]; linarith [hf h hh, hg h hh]

lemma algebraMap_poly_mem_BRing (P : ℚ[X]) :
    ιQ P ∈ BR R := by
  by_cases hP : P = 0
  · subst hP; simp
  · exact Or.inr fun h _ => by rw [pOrd_alg hP]; exact Int.natCast_nonneg _

lemma rat_mem_BR (c : ℚ) : (c : RF ℚ) ∈ BR R := by
  have : (c : RF ℚ) = ιQ (C c) := by
    change algebraMap ℚ (RF ℚ) c = ιQ (algebraMap ℚ ℚ[X] c)
    rw [← IsScalarTower.algebraMap_apply]
  rw [this]; exact algebraMap_poly_mem_BRing R (C c)

lemma X_mem_BR : RatFunc.X ∈ BR R := algebraMap_poly_mem_BRing R X

lemma aR_mem_BR (n : ℕ) : aR R n ∈ BR R :=
  Or.inr fun h hh => by rw [polyOrd_aR R hh n]; split_ifs <;> norm_num

/-- The domain `D ⊆ B ⊆ ℚ(t)`. -/
noncomputable def DR : Subring (RF ℚ) where
  carrier := { f | f ∈ BR R ∧
    (∀ p : PNat, ‖evRF (R.α p) (R.hα_trans p) f‖ ≤ 1) ∧
    (∀ p : PNat, ‖evRF (R.β p) (R.hβ_trans p) f‖ ≤ 1) }
  zero_mem' := ⟨(BR R).zero_mem, fun _ => by simp, fun _ => by simp⟩
  one_mem' := ⟨(BR R).one_mem, fun _ => by simp, fun _ => by simp⟩
  add_mem' := fun {f g} hf hg =>
    ⟨(BR R).add_mem hf.1 hg.1,
     fun p => by rw [map_add]; exact (Padic.nonarchimedean _ _).trans (max_le (hf.2.1 p) (hg.2.1 p)),
     fun p => by rw [map_add]; exact (Padic.nonarchimedean _ _).trans (max_le (hf.2.2 p) (hg.2.2 p))⟩
  neg_mem' := fun {f} hf =>
    ⟨(BR R).neg_mem hf.1,
     fun p => by rw [map_neg, norm_neg]; exact hf.2.1 p,
     fun p => by rw [map_neg, norm_neg]; exact hf.2.2 p⟩
  mul_mem' := fun {f g} hf hg =>
    ⟨(BR R).mul_mem hf.1 hg.1,
     fun p => by
       rw [map_mul, norm_mul]
       exact mul_le_one₀ (hf.2.1 p) (norm_nonneg _) (hg.2.1 p),
     fun p => by
       rw [map_mul, norm_mul]
       exact mul_le_one₀ (hf.2.2 p) (norm_nonneg _) (hg.2.2 p)⟩

lemma DR_mem_val {f : RF ℚ} (hf : f ≠ 0) :
    f ∈ DR R ↔
      (∀ h, isRet R h → 0 ≤ pOrd h f) ∧
      (∀ p : PNat, 0 ≤ (evRF (R.α p) (R.hα_trans p) f).valuation) ∧
      (∀ p : PNat, 0 ≤ (evRF (R.β p) (R.hβ_trans p) f).valuation) := by
  change (f ∈ BR R ∧ _ ∧ _) ↔ _
  have hB : f ∈ BR R ↔ ∀ h, isRet R h → 0 ≤ pOrd h f :=
    ⟨fun h => h.resolve_left hf, Or.inr⟩
  simp only [hB, Padic.norm_le_one_iff_val_nonneg]

lemma DR_dvd_iff {x y : DR R} (hx : x ≠ 0) (hy : y ≠ 0) :
    y ∣ x ↔
      (∀ h, isRet R h → pOrd h y.1 ≤ pOrd h x.1) ∧
      (∀ p : PNat,
        (evRF (R.α p) (R.hα_trans p) y.1).valuation ≤
          (evRF (R.α p) (R.hα_trans p) x.1).valuation) ∧
      (∀ p : PNat,
        (evRF (R.β p) (R.hβ_trans p) y.1).valuation ≤
          (evRF (R.β p) (R.hβ_trans p) x.1).valuation) := by
  have hx0 : x.1 ≠ 0 := Subtype.coe_ne_coe.mpr hx
  have hy0 : y.1 ≠ 0 := Subtype.coe_ne_coe.mpr hy
  have hdiv0 : x.1 / y.1 ≠ 0 := div_ne_zero hx0 hy0
  have hdvd_mem : y ∣ x ↔ x.1 / y.1 ∈ DR R := by
    constructor
    · rintro ⟨z, hz⟩
      have h1 : x.1 = y.1 * z.1 := congrArg Subtype.val hz
      have h2 : x.1 / y.1 = z.1 := by rw [h1, mul_div_cancel_left₀ _ hy0]
      rw [h2]; exact z.2
    · intro hmem
      refine ⟨⟨x.1 / y.1, hmem⟩, Subtype.ext ?_⟩
      change x.1 = y.1 * (x.1 / y.1)
      rw [mul_div_cancel₀ _ hy0]
  rw [hdvd_mem, DR_mem_val R hdiv0]
  have hpoly : ∀ h, pOrd h (x.1 / y.1) = pOrd h x.1 - pOrd h y.1 := fun h => pOrd_div hx0 hy0
  have hα : ∀ p : PNat,
      (evRF (R.α p) (R.hα_trans p) (x.1 / y.1)).valuation =
        (evRF (R.α p) (R.hα_trans p) x.1).valuation -
        (evRF (R.α p) (R.hα_trans p) y.1).valuation := fun p => by
    have h1 : evRF (R.α p) (R.hα_trans p) x.1 ≠ 0 :=
      (map_ne_zero_iff _ (evRF _ _).injective).mpr hx0
    have h2 : evRF (R.α p) (R.hα_trans p) y.1 ≠ 0 :=
      (map_ne_zero_iff _ (evRF _ _).injective).mpr hy0
    rw [map_div₀, div_eq_mul_inv, Padic.valuation_mul h1 (inv_ne_zero h2), Padic.valuation_inv, sub_eq_add_neg]
  have hβ : ∀ p : PNat,
      (evRF (R.β p) (R.hβ_trans p) (x.1 / y.1)).valuation =
        (evRF (R.β p) (R.hβ_trans p) x.1).valuation -
        (evRF (R.β p) (R.hβ_trans p) y.1).valuation := fun p => by
    have h1 : evRF (R.β p) (R.hβ_trans p) x.1 ≠ 0 :=
      (map_ne_zero_iff _ (evRF _ _).injective).mpr hx0
    have h2 : evRF (R.β p) (R.hβ_trans p) y.1 ≠ 0 :=
      (map_ne_zero_iff _ (evRF _ _).injective).mpr hy0
    rw [map_div₀, div_eq_mul_inv, Padic.valuation_mul h1 (inv_ne_zero h2), Padic.valuation_inv, sub_eq_add_neg]
  simp only [hpoly, hα, hβ, sub_nonneg]

lemma intPoly_mem_DRing (Q : ℤ[X]) :
    ιQ (Q.map (algebraMap ℤ ℚ)) ∈ DR R := by
  refine ⟨algebraMap_poly_mem_BRing R _, fun p => ?_, fun p => ?_⟩
  · rw [evRF_alg, Polynomial.aeval_map_algebraMap, aeval_def,
        Polynomial.eval₂_eq_sum_range]
    refine pnorm_sum_le _ _ zero_le_one fun i _ => ?_
    rw [norm_mul, norm_pow]
    have hc : ‖((Q.coeff i : ℤ) : ℚ_[p.1])‖ ≤ 1 := by
      change ‖((Q.coeff i : ℤ_[p.1]) : ℚ_[p.1])‖ ≤ 1; exact PadicInt.norm_le_one _
    exact mul_le_one₀ hc (by positivity) (pow_le_one₀ (norm_nonneg _) (R.hα_norm p))
  · rw [evRF_alg, Polynomial.aeval_map_algebraMap, aeval_def,
        Polynomial.eval₂_eq_sum_range]
    refine pnorm_sum_le _ _ zero_le_one fun i _ => ?_
    rw [norm_mul, norm_pow]
    have hc : ‖((Q.coeff i : ℤ) : ℚ_[p.1])‖ ≤ 1 := by
      change ‖((Q.coeff i : ℤ_[p.1]) : ℚ_[p.1])‖ ≤ 1; exact PadicInt.norm_le_one _
    exact mul_le_one₀ hc (by positivity) (pow_le_one₀ (norm_nonneg _) (R.hβ_norm p))

lemma UR_mem_DRing (i : ℕ) : UR R i ∈ DR R := by
  rw [DR_mem_val R (UR_ne_zero R i)]
  refine ⟨fun h hh => by rw [polyOrd_UR_eq_zero R hh i], fun p => ?_, fun p => by rw [UR, R.hU_guard i p]⟩
  have hpeq : nPr (Nat.count Nat.Prime p.1) = p := Subtype.ext (Nat.nth_count p.2)
  let fv : PNat → ℤ := fun q => (evRF (R.α q) (R.hα_trans q) (UR R i)).valuation
  have h1 : fv p = pVal i (Nat.count Nat.Prime p.1) :=
    (congrArg fv hpeq).symm.trans (R.hU_prim i (Nat.count Nat.Prime p.1))
  change 0 ≤ fv p; rw [h1]; exact Int.natCast_nonneg _

lemma aR_mem_DR (n : ℕ) : aR R n ∈ DR R := by
  rw [DR_mem_val R (aR_ne_zero R n)]
  refine ⟨fun h hh => by rw [polyOrd_aR R hh n]; split_ifs <;> norm_num, fun p => ?_, fun p => ?_⟩
  · have hprof := aFK_vprof p (R.α p) (R.β p) (R.hα_trans p) (R.hβ_trans p) (R.hα_val p) (R.hβ_val p)
      n (fun r _ => (R.hF_monic r).ne_zero)
      (fun r _ => by
        have hpeq : nPr (Nat.count Nat.Prime p.1) = p := Subtype.ext (Nat.nth_count p.2)
        let fv : PNat → ℤ := fun q => (evRF (R.α q) (R.hα_trans q) (UR R r)).valuation
        exact (congrArg fv hpeq).symm.trans (R.hU_prim r (Nat.count Nat.Prime p.1)))
      (fun r _ => R.hU_guard r p)
    rw [aR, hprof.1]; dsimp only; split_ifs <;> omega
  · have hprof := aFK_vprof p (R.α p) (R.β p) (R.hα_trans p) (R.hβ_trans p) (R.hα_val p) (R.hβ_val p)
      n (fun r _ => (R.hF_monic r).ne_zero)
      (fun r _ => by
        have hpeq : nPr (Nat.count Nat.Prime p.1) = p := Subtype.ext (Nat.nth_count p.2)
        let fv : PNat → ℤ := fun q => (evRF (R.α q) (R.hα_trans q) (UR R r)).valuation
        exact (congrArg fv hpeq).symm.trans (R.hU_prim r (Nat.count Nat.Prime p.1)))
      (fun r _ => R.hU_guard r p)
    rw [aR, hprof.2]

/-- `DR R` has fraction field `RF ℚ`. -/
lemma isFrac_DR : IsFractionRing (DR R) (RF ℚ) where
  map_units := fun ⟨y, hy⟩ => by
    have hy0 : (y : RF ℚ) ≠ 0 := by
      intro h0
      have hy0' : y = 0 := Subtype.ext h0
      exact nonZeroDivisors.ne_zero hy hy0'
    exact isUnit_iff_ne_zero.mpr hy0
  surj := fun f => by
    by_cases hf : f = 0
    · exact ⟨(0, 1), by simp [hf]⟩
    · have hnf : f.num ≠ 0 := RatFunc.num_ne_zero hf
      have hdf : f.denom ≠ 0 := RatFunc.denom_ne_zero f
      obtain ⟨D1, Q1, hD1, _, h1⟩ := poly_clear_denom f.num hnf
      obtain ⟨D2, Q2, hD2, hQ2, h2⟩ := poly_clear_denom f.denom hdf
      let numD : DR R := ⟨ιQ ((C (D2 : ℤ) * Q1).map (algebraMap ℤ ℚ)),
        intPoly_mem_DRing R _⟩
      let denD : DR R := ⟨ιQ ((C (D1 : ℤ) * Q2).map (algebraMap ℤ ℚ)),
        intPoly_mem_DRing R _⟩
      have hden_ne : denD ≠ 0 := by
        intro h0
        have hpoly : (C (D1 : ℤ) * Q2).map (algebraMap ℤ ℚ) = 0 :=
          RatFunc.algebraMap_injective ℚ (by simpa [denD] using congrArg Subtype.val h0)
        have hmap_inj : Function.Injective (Polynomial.map (algebraMap ℤ ℚ)) :=
          Polynomial.map_injective _ Int.cast_injective
        have hmul0 : C (D1 : ℤ) * Q2 = 0 := hmap_inj (by simpa using hpoly)
        have hc0 : C (D1 : ℤ) ≠ 0 := Polynomial.C_ne_zero.mpr (by omega)
        exact hQ2 ((mul_eq_zero.mp hmul0).resolve_left hc0)
      refine ⟨(numD, ⟨denD, mem_nonZeroDivisors_of_ne_zero hden_ne⟩), ?_⟩
      change f * denD.1 = numD.1
      have hD1_ne : (D1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD1.ne'
      have hD2_ne : (D2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD2.ne'
      have hden_f : ιQ f.denom ≠ 0 := RatFunc.algebraMap_ne_zero hdf
      rw [← RatFunc.num_div_denom f, div_mul_eq_mul_div, div_eq_iff hden_f]
      dsimp [numD, denD]
      rw [← map_mul, ← map_mul]
      congr 1
      have hmapC : ∀ n : ℕ, (C (n : ℤ)).map (Int.castRingHom ℚ) = C (n : ℚ) := fun n => by
        rw [Polynomial.map_C]; simp
      rw [h1, h2, Polynomial.map_mul, Polynomial.map_mul, hmapC, hmapC]
      have hc1 : C ((D1 : ℚ)⁻¹) * C (D1 : ℚ) = 1 := by rw [← map_mul, inv_mul_cancel₀ hD1_ne, map_one]
      have hc2 : C ((D2 : ℚ)⁻¹) * C (D2 : ℚ) = 1 := by rw [← map_mul, inv_mul_cancel₀ hD2_ne, map_one]
      calc (C (D1 : ℚ)⁻¹ * Q1.map (algebraMap ℤ ℚ)) * (C (D1 : ℚ) * Q2.map (algebraMap ℤ ℚ))
          = (C (D1 : ℚ)⁻¹ * C (D1 : ℚ)) * (Q1.map (algebraMap ℤ ℚ) * Q2.map (algebraMap ℤ ℚ)) := by ring
        _ = Q1.map (algebraMap ℤ ℚ) * Q2.map (algebraMap ℤ ℚ) := by rw [hc1, one_mul]
        _ = (C (D2 : ℚ)⁻¹ * C (D2 : ℚ)) * (Q1.map (algebraMap ℤ ℚ) * Q2.map (algebraMap ℤ ℚ)) := by rw [hc2, one_mul]
        _ = (C (D2 : ℚ) * Q1.map (algebraMap ℤ ℚ)) * (C (D2 : ℚ)⁻¹ * Q2.map (algebraMap ℤ ℚ)) := by ring
  exists_of_eq := fun {x y} h => ⟨1, by simp [Subtype.ext h]⟩

/-- The strictly ascending chain of principal ideals in `DR R` proving failure of ACCP. -/
noncomputable def xChain (n : ℕ) : RF ℚ :=
  RatFunc.X ^ 2 / ∏ k ∈ Finset.range n, qR R (2 * k)

lemma xChain_ne_zero (n : ℕ) : xChain R n ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 RatFunc.X_ne_zero)
    (Finset.prod_ne_zero_iff.mpr fun k _ => qR_ne_zero R (2 * k))

lemma xChain_mem_DRing (n : ℕ) : xChain R n ∈ DR R := by
  rw [DR_mem_val R (xChain_ne_zero R n)]
  have hprod_ne : ∏ k ∈ Finset.range n, qR R (2 * k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => qR_ne_zero R (2 * k)
  refine ⟨fun h hh => ?_, fun p => ?_, fun p => ?_⟩
  · rw [xChain, pOrd_div (pow_ne_zero 2 RatFunc.X_ne_zero) hprod_ne,
        pOrd_pow RatFunc.X_ne_zero 2,
        polyOrd_finset_prod _ _ (fun k _ => qR_ne_zero R (2 * k))]
    have hsum0 : ∑ k ∈ Finset.range n, pOrd h (qR R (2 * k)) = 0 :=
      Finset.sum_eq_zero fun k _ => polyOrd_UR_eq_zero R hh _
    rw [hsum0, sub_zero]
    have hXord : 0 ≤ pOrd h RatFunc.X := by
      rw [RatFunc.X, pOrd_alg X_ne_zero]; exact Int.natCast_nonneg _
    omega
  · have hev_prod : ∀ (γ : ℚ_[p.1]) (hγ : ¬ IsAlgebraic ℚ γ),
        (evRF γ hγ (∏ k ∈ Finset.range n, qR R (2 * k))).valuation =
          ∑ k ∈ Finset.range n, (evRF γ hγ (qR R (2 * k))).valuation := by
      intro γ hγ
      rw [map_prod]
      induction Finset.range n using Finset.induction with
      | empty => simp [Padic.valuation_one]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
            Padic.valuation_mul ((map_ne_zero_iff _ (evRF _ _).injective).mpr (qR_ne_zero R (2 * a)))
              (Finset.prod_ne_zero_iff.mpr fun k _ =>
                (map_ne_zero_iff _ (evRF _ _).injective).mpr (qR_ne_zero R (2 * k))),
            ih]
    have hX2_ne : evRF (R.α p) (R.hα_trans p) (RatFunc.X ^ 2) ≠ 0 :=
      (map_ne_zero_iff _ (evRF _ _).injective).mpr (pow_ne_zero 2 RatFunc.X_ne_zero)
    have hp_ne : evRF (R.α p) (R.hα_trans p) (∏ k ∈ Finset.range n, qR R (2 * k)) ≠ 0 :=
      (map_ne_zero_iff _ (evRF _ _).injective).mpr hprod_ne
    rw [xChain, map_div₀, div_eq_mul_inv, Padic.valuation_mul hX2_ne (inv_ne_zero hp_ne),
        Padic.valuation_inv, hev_prod, map_pow, evalRatFunc_X, Padic.valuation_pow, R.hα_val p]
    set j := Nat.count Nat.Prime p.1
    have hq_val : ∀ k, (evRF (R.α p) (R.hα_trans p) (qR R (2 * k))).valuation =
        (pVal (qIdx (2 * k)) j : ℤ) := fun k => by
      have hpeq : nPr j = p := Subtype.ext (Nat.nth_count p.2)
      let fv : PNat → ℤ := fun q => (evRF (R.α q) (R.hα_trans q) (qR R (2 * k))).valuation
      exact (congrArg fv hpeq).symm.trans (R.hU_prim (qIdx (2 * k)) j)
    simp_rw [hq_val]
    have hsum_le2 : ∑ k ∈ Finset.range n, (pVal (qIdx (2 * k)) j : ℤ) ≤ 2 := by
      have hdisj : ∀ k, pVal (qIdx (2 * k)) j ≠ 0 → k = j / 4 := by
        intro k hk
        rw [prescribedVal_qIdx] at hk
        split_ifs at hk <;> omega
      have hsub : ∑ k ∈ Finset.range n, (pVal (qIdx (2 * k)) j : ℤ) ≤
          (pVal (qIdx (2 * (j / 4))) j : ℤ) := by
        by_cases hmem : j / 4 ∈ Finset.range n
        · rw [Finset.sum_eq_single (j / 4)]
          · intro k _ hkne
            have h0 : pVal (qIdx (2 * k)) j = 0 := by
              by_contra hnz; exact hkne (hdisj k hnz)
            simp [h0]
          · intro h; exact absurd hmem h
        · rw [Finset.sum_eq_zero]
          · exact Int.natCast_nonneg _
          · intro k hk
            have h0 : pVal (qIdx (2 * k)) j = 0 := by
              by_contra hnz; exact hmem (hdisj k hnz ▸ hk)
            simp [h0]
      have hle2 : pVal (qIdx (2 * (j / 4))) j ≤ 2 := by
        rw [prescribedVal_qIdx]; split_ifs <;> omega
      omega
    split_ifs <;> omega
  · have hX2_ne : evRF (R.β p) (R.hβ_trans p) (RatFunc.X ^ 2) ≠ 0 :=
      (map_ne_zero_iff _ (evRF _ _).injective).mpr (pow_ne_zero 2 RatFunc.X_ne_zero)
    have hp_ne : evRF (R.β p) (R.hβ_trans p) (∏ k ∈ Finset.range n, qR R (2 * k)) ≠ 0 :=
      (map_ne_zero_iff _ (evRF _ _).injective).mpr hprod_ne
    have hprod_v : (evRF (R.β p) (R.hβ_trans p) (∏ k ∈ Finset.range n, qR R (2 * k))).valuation = 0 := by
      rw [map_prod]
      induction Finset.range n using Finset.induction with
      | empty => simp [Padic.valuation_one]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha,
            Padic.valuation_mul ((map_ne_zero_iff _ (evRF _ _).injective).mpr (qR_ne_zero R (2 * a)))
              (Finset.prod_ne_zero_iff.mpr fun k _ =>
                (map_ne_zero_iff _ (evRF _ _).injective).mpr (qR_ne_zero R (2 * k))),
            qR, UR, R.hU_guard (qIdx (2 * a)) p, ih, add_zero]
    rw [xChain, map_div₀, div_eq_mul_inv, Padic.valuation_mul hX2_ne (inv_ne_zero hp_ne),
        Padic.valuation_inv, hprod_v, map_pow, evalRatFunc_X, Padic.valuation_pow, R.hβ_val p]
    norm_num

lemma DR_not_ACCP :
    ∃ a : ℕ → DR R, StrictMono (fun n => Ideal.span ({a n} : Set (DR R))) := by
  refine ⟨fun n => ⟨xChain R n, xChain_mem_DRing R n⟩, strictMono_nat_of_lt_succ fun n => ?_⟩
  let an : DR R := ⟨xChain R n, xChain_mem_DRing R n⟩
  let an1 : DR R := ⟨xChain R (n + 1), xChain_mem_DRing R (n + 1)⟩
  let qn : DR R := ⟨qR R (2 * n), UR_mem_DRing R (qIdx (2 * n))⟩
  have hrel : an = an1 * qn := by
    apply Subtype.ext
    change xChain R n = xChain R (n + 1) * qR R (2 * n)
    dsimp [xChain]
    rw [Finset.prod_range_succ, div_mul_eq_mul_div, mul_div_mul_right _ _ (qR_ne_zero R (2 * n))]
  have hle : Ideal.span ({an} : Set (DR R)) ≤ Ideal.span ({an1} : Set (DR R)) := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨qn, hrel⟩
  refine lt_of_le_of_ne hle fun heq => ?_
  have hdvd : an ∣ an1 := by
    rw [← Ideal.span_singleton_le_span_singleton, heq]
  obtain ⟨u, hu⟩ := hdvd
  have huq : qn * u = 1 := by
    have h1 : an1 * (qn * u) = an1 * 1 := by rw [← mul_assoc, ← hrel, ← hu, mul_one]
    have han1 : an1 ≠ 0 := Subtype.coe_ne_coe.mp (xChain_ne_zero R (n + 1))
    exact mul_left_cancel₀ han1 h1
  have hu_mem : (qR R (2 * n))⁻¹ ∈ DR R := by
    have h1 : qR R (2 * n) * u.1 = 1 := congrArg Subtype.val huq
    have h2 : (qR R (2 * n))⁻¹ = u.1 := eq_inv_of_mul_eq_one_right h1 |>.symm
    rw [h2]; exact u.2
  have hval_nonneg := ((DR_mem_val R (inv_ne_zero (qR_ne_zero R (2 * n)))).mp hu_mem).2.1
    (nPr (4 * n))
  rw [map_inv₀, Padic.valuation_inv, qR, UR, R.hU_prim (qIdx (2 * n)) (4 * n), prescribedVal_qIdx,
      if_pos (by ring)] at hval_nonneg
  norm_num at hval_nonneg

/-! ### Primary-supported products, `D^\times = {1, -1}`, mod-3 triples, atoms `a_n`, low-order divisors -/

lemma rat_eq_one_or_neg_one_of_padic_val_zero {c : ℚ} (hc : c ≠ 0)
    (hval : ∀ p : PNat, (c : ℚ_[p.1]).valuation = 0) :
    c = 1 ∨ c = -1 := by
  have hden1 : c.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact p.Prime := ⟨hp⟩
    let pN : PNat := ⟨p, hp⟩
    have hcop : Nat.Coprime c.num.natAbs c.den := c.reduced
    have hndvd_num : ¬ p ∣ c.num.natAbs := fun h =>
      hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h hdvd)
    have hc_eq : (c : ℚ_[pN.1]) = ((c.num : ℤ) : ℚ_[pN.1]) / (c.den : ℚ_[pN.1]) := by
      conv_lhs => rw [← Rat.num_div_den c]
      push_cast; rfl
    have hnum_ne : ((c.num : ℤ) : ℚ_[pN.1]) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hc)
    have hden_ne : (c.den : ℚ_[pN.1]) ≠ 0 := Nat.cast_ne_zero.mpr c.pos.ne'
    have hnum_val : ((c.num : ℤ) : ℚ_[pN.1]).valuation = 0 := by
      have hna : ‖((c.num.natAbs : ℕ) : ℚ_[pN.1])‖ = 1 := pnorm_nat1 pN hndvd_num
      have hnorm : ‖((c.num : ℤ) : ℚ_[pN.1])‖ = 1 := by
        rcases Int.natAbs_eq c.num with h | h
        · rw [h]; simpa using hna
        · rw [h]; simpa [norm_neg] using hna
      exact pval_of_norm hnum_ne (by simpa using hnorm)
    have hden_val : 1 ≤ (c.den : ℚ_[pN.1]).valuation := by
      rw [Padic.valuation_natCast c.den]
      have hpos : 1 ≤ padicValNat p c.den := by
        by_contra hlt
        have h0 : padicValNat p c.den = 0 := by omega
        rw [padicValNat.eq_zero_iff] at h0
        rcases h0 with h1 | h1 | h1
        · exact hp.ne_one h1
        · exact c.pos.ne' h1
        · exact h1 hdvd
      exact Int.ofNat_le.mpr hpos
    have hv := hval pN
    rw [hc_eq, div_eq_mul_inv, Padic.valuation_mul hnum_ne (inv_ne_zero hden_ne),
        Padic.valuation_inv, hnum_val] at hv
    omega
  have hnum1 : c.num.natAbs = 1 := by
    by_contra hne
    have hnum_ne0 : c.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hc)
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact p.Prime := ⟨hp⟩
    let pN : PNat := ⟨p, hp⟩
    have hc_eq : (c : ℚ_[pN.1]) = ((c.num : ℤ) : ℚ_[pN.1]) := by
      conv_lhs => rw [← Rat.num_div_den c]
      rw [hden1]; simp
    have hv := hval pN
    have hval_ge : 1 ≤ ((c.num : ℤ) : ℚ_[pN.1]).valuation := by
      have hnorm : ‖((c.num : ℤ) : ℚ_[pN.1])‖ = ‖((c.num.natAbs : ℕ) : ℚ_[pN.1])‖ := by
        rcases Int.natAbs_eq c.num with h | h
        · rw [h]; simp
        · rw [h]; simp [norm_neg]
      have hna_ne : ((c.num.natAbs : ℕ) : ℚ_[pN.1]) ≠ 0 := Nat.cast_ne_zero.mpr hnum_ne0
      have hval_na : ((c.num.natAbs : ℕ) : ℚ_[pN.1]).valuation = (padicValNat pN.1 c.num.natAbs : ℤ) :=
        Padic.valuation_natCast _
      have hpos : 1 ≤ padicValNat pN.1 c.num.natAbs := by
        by_contra hlt
        have h0 : padicValNat p c.num.natAbs = 0 := by dsimp [pN] at hlt; omega
        rw [padicValNat.eq_zero_iff] at h0
        rcases h0 with h1 | h1 | h1
        · exact hp.ne_one h1
        · exact hnum_ne0 h1
        · exact h1 hdvd
      have hnum_ne : ((c.num : ℤ) : ℚ_[pN.1]) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hc)
      have hveq : ((c.num : ℤ) : ℚ_[pN.1]).valuation = ((c.num.natAbs : ℕ) : ℚ_[pN.1]).valuation :=
        pval_of_norm hnum_ne (by rw [hnorm, Padic.norm_eq_zpow_neg_valuation hna_ne])
      rw [hveq, hval_na]
      exact Int.ofNat_le.mpr hpos
    rw [hc_eq] at hv; omega
  have h1 := Rat.num_div_den c
  rw [hden1] at h1
  rcases Int.natAbs_eq c.num with h | h
  · left; rw [← h1, h, hnum1]; norm_num
  · right; rw [← h1, h, hnum1]; norm_num

lemma rf_prodF_ord0 {f : RF ℚ} (hf : f ≠ 0)
    (hpoly : ∀ h, isRet R h → pOrd h f = 0) :
    ∃ (c : ℚ) (M : ℕ) (e : ℕ → ℤ), c ≠ 0 ∧
      f = (c : RF ℚ) * ∏ i ∈ Finset.range M, (ιQ (R.F i)) ^ (e i) := by
  classical
  have hnf : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hdf : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  obtain ⟨c1, hc1, hnum_eq⟩ := poly_eq_C_mul_prod_normalizedFactors f.num hnf
  obtain ⟨c2, hc2, hden_eq⟩ := poly_eq_C_mul_prod_normalizedFactors f.denom hdf
  let S_fac : Finset ℚ[X] :=
    (UniqueFactorizationMonoid.normalizedFactors f.num).toFinset ∪
    (UniqueFactorizationMonoid.normalizedFactors f.denom).toFinset
  have hS_monic_irr : ∀ h ∈ S_fac, h.Monic ∧ Irreducible h := by
    intro h hh
    have hor : h ∈ UniqueFactorizationMonoid.normalizedFactors f.num ∨
        h ∈ UniqueFactorizationMonoid.normalizedFactors f.denom := by
      rcases Finset.mem_union.mp hh with h1 | h1
      · exact Or.inl (Multiset.mem_toFinset.mp h1)
      · exact Or.inr (Multiset.mem_toFinset.mp h1)
    rcases hor with hmem | hmem
    · have hi := UniqueFactorizationMonoid.irreducible_of_normalized_factor h hmem
      have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor h hmem
      have hm : h.Monic := by
        rw [← hnorm]; exact Polynomial.monic_normalize hi.ne_zero
      exact ⟨hm, hi⟩
    · have hi := UniqueFactorizationMonoid.irreducible_of_normalized_factor h hmem
      have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor h hmem
      have hm : h.Monic := by
        rw [← hnorm]; exact Polynomial.monic_normalize hi.ne_zero
      exact ⟨hm, hi⟩
  have hprod_ms : ∀ (m : Multiset ℚ[X]), m.toFinset ⊆ S_fac →
      m.prod = ∏ h ∈ S_fac, h ^ (m.count h) := fun m hm => by
    induction m using Multiset.induction with
    | empty => simp
    | @cons a m' ih =>
      have haS : a ∈ S_fac := hm (Multiset.mem_toFinset.mpr (Multiset.mem_cons_self a m'))
      have hm' : m'.toFinset ⊆ S_fac := fun x hx =>
        hm (Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem (Multiset.mem_toFinset.mp hx)))
      rw [Multiset.prod_cons, ih hm']
      rw [← Finset.mul_prod_erase _ _ haS, ← Finset.mul_prod_erase _ _ haS, ← mul_assoc]
      have hcount_a : (a ::ₘ m').count a = m'.count a + 1 := by simp [Multiset.count_cons_self]
      rw [hcount_a, pow_succ']
      congr 1
      refine Finset.prod_congr rfl fun h hh => ?_
      have hne : h ≠ a := (Finset.mem_erase.mp hh).1
      rw [Multiset.count_cons_of_ne hne]
  have hf_prod : f = ((c1 / c2 : ℚ) : RF ℚ) *
      ∏ h ∈ S_fac, (ιQ h) ^ (pOrd h f) := by
    conv_lhs =>
      rw [← RatFunc.num_div_denom f, hnum_eq, hden_eq,
          hprod_ms _ Finset.subset_union_left, hprod_ms _ Finset.subset_union_right]
    simp only [map_mul, map_prod, map_pow]
    have hc_eq : ∀ r : ℚ, ιQ (C r) = (r : RF ℚ) := fun r => by
      change ιQ (algebraMap ℚ ℚ[X] r) = algebraMap ℚ (RF ℚ) r
      rw [← IsScalarTower.algebraMap_apply]
    rw [hc_eq c1, hc_eq c2, Rat.cast_div, ← div_mul_div_comm]
    congr 1
    rw [div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun h hh => ?_
    have hne : ιQ h ≠ 0 :=
      RatFunc.algebraMap_ne_zero (hS_monic_irr h hh).1.ne_zero
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hne]
    congr 1
  let S_nz := S_fac.filter (fun h => pOrd h f ≠ 0)
  have hS_nz_F : ∀ h ∈ S_nz, ∃ i : ℕ, h = R.F i := by
    intro h hh
    have hmem : h ∈ S_fac := (Finset.mem_filter.mp hh).1
    have hnz : pOrd h f ≠ 0 := (Finset.mem_filter.mp hh).2
    have hmi := hS_monic_irr h hmem
    by_contra hno; push Not at hno
    exact hnz (hpoly h ⟨hmi.1, hmi.2, hno⟩)
  choose idx hidx using fun h : { h // h ∈ S_nz } => hS_nz_F h.1 h.2
  let M : ℕ := 1 + S_nz.attach.sup idx
  let e : ℕ → ℤ := fun i => if R.F i ∈ S_nz then pOrd (R.F i) f else 0
  have hF_inj : Function.Injective R.F := fun i j hij =>
    R.hF_deg_strictMono.injective (congrArg Polynomial.natDegree hij)
  refine ⟨c1 / c2, M, e, div_ne_zero hc1 hc2, ?_⟩
  rw [hf_prod]
  congr 1
  have hfilter : ∏ h ∈ S_fac, (ιQ h) ^ (pOrd h f) =
      ∏ h ∈ S_nz, (ιQ h) ^ (pOrd h f) := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun h _ hnot => ?_
    have h0 : pOrd h f = 0 := by
      by_contra hnz; exact hnot (Finset.mem_filter.mpr ⟨‹h ∈ S_fac›, hnz⟩)
    rw [h0, zpow_zero]
  rw [hfilter]
  have hrange_eq : ∏ i ∈ Finset.range M, (ιQ (R.F i)) ^ (e i) =
      ∏ i ∈ (Finset.range M).filter (fun i => R.F i ∈ S_nz),
        (ιQ (R.F i)) ^ (pOrd (R.F i) f) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range M) (fun i => R.F i ∈ S_nz)]
    have h1 : ∏ i ∈ (Finset.range M).filter (fun i => R.F i ∈ S_nz),
        (ιQ (R.F i)) ^ (e i) =
        ∏ i ∈ (Finset.range M).filter (fun i => R.F i ∈ S_nz),
          (ιQ (R.F i)) ^ (pOrd (R.F i) f) :=
      Finset.prod_congr rfl fun i hi => by simp [e, (Finset.mem_filter.mp hi).2]
    have h2 : ∏ i ∈ (Finset.range M).filter (fun i => R.F i ∉ S_nz),
        (ιQ (R.F i)) ^ (e i) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [e, (Finset.mem_filter.mp hi).2]
    rw [h1, h2, mul_one]
  rw [hrange_eq]
  symm
  refine Finset.prod_bij (M := RF ℚ) (fun i _ => R.F i) ?_ ?_ ?_ ?_
  · intro i hi; exact (Finset.mem_filter.mp hi).2
  · intro i _ j _ hij; exact hF_inj hij
  · intro h hh
    refine ⟨idx ⟨h, hh⟩, ?_, (hidx ⟨h, hh⟩).symm⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have hle : idx ⟨h, hh⟩ ≤ S_nz.attach.sup idx :=
        Finset.le_sup (f := idx) (Finset.mem_attach _ _)
      omega
    · rw [← hidx ⟨h, hh⟩]; exact hh
  · intro _ _; rfl

lemma prodF_eq_UR (M : ℕ) (e : ℕ → ℤ) :
    ∃ d : ℕ → ℤ,
      ∏ i ∈ Finset.range M, (ιQ (R.F i)) ^ (e i) =
        ∏ i ∈ Finset.range M, (UR R i) ^ (d i) := by
  induction M generalizing e with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ k ih =>
    have hFk : ιQ (R.F k) =
        UR R k * ∏ h ∈ Finset.range k, (ιQ (R.F h)) ^ (R.Kexp k) := by
      rw [UR, UFK, BP, map_pow, map_prod, ← Finset.prod_pow, div_mul_cancel₀]
      exact Finset.prod_ne_zero_iff.mpr fun h _ =>
        pow_ne_zero _ (RatFunc.algebraMap_ne_zero (R.hF_monic h).ne_zero)
    let e' : ℕ → ℤ := fun h => e h + e k * (R.Kexp k : ℤ)
    obtain ⟨d', hd'⟩ := ih e'
    refine ⟨fun i => if i = k then e k else d' i, ?_⟩
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    dsimp only
    rw [if_pos rfl]
    have hleft : ∏ i ∈ Finset.range k, (UR R i) ^ (if i = k then e k else d' i) =
        ∏ i ∈ Finset.range k, (UR R i) ^ (d' i) :=
      Finset.prod_congr rfl fun i hi => by rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hi))]
    rw [hleft, ← hd', hFk, mul_zpow, ← Finset.prod_zpow]
    calc (∏ i ∈ Finset.range k, ιQ (R.F i) ^ e i) *
          (UR R k ^ e k * ∏ h ∈ Finset.range k, (ιQ (R.F h) ^ R.Kexp k) ^ e k)
        = ((∏ i ∈ Finset.range k, ιQ (R.F i) ^ e i) *
           (∏ h ∈ Finset.range k, (ιQ (R.F h) ^ R.Kexp k) ^ e k)) *
          UR R k ^ e k := by ring
      _ = (∏ i ∈ Finset.range k, ιQ (R.F i) ^ e' i) * UR R k ^ e k := by
          congr 1
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun h _ => ?_
          have hne : ιQ (R.F h) ≠ 0 :=
            RatFunc.algebraMap_ne_zero (R.hF_monic h).ne_zero
          rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hne]
          congr 1; dsimp [e']; ring

lemma prim_supp_prod {f : RF ℚ} (hf : f ≠ 0)
    (hpoly : ∀ h, isRet R h → pOrd h f = 0)
    (hguard : ∀ p : PNat, (evRF (R.β p) (R.hβ_trans p) f).valuation = 0) :
    ∃ (sgn : ℚ) (N : ℕ) (s u : ℕ → ℤ), (sgn = 1 ∨ sgn = -1) ∧
      (∀ k ≥ N, s k = 0 ∧ u k = 0) ∧
      f = (sgn : RF ℚ) * ∏ k ∈ Finset.range N, (bR R k ^ (s k) * qR R k ^ (u k)) ∧
      (∀ k : ℕ, (evRF (R.α (nPr (2 * k + 1))) (R.hα_trans _) f).valuation = u k ∧
        (evRF (R.α (nPr (2 * k))) (R.hα_trans _) f).valuation =
          3 * s k + (if k = 0 then 0 else 2 * u (k - 1)) + 2 * u k) := by
  obtain ⟨c, M, e, hc, hfe⟩ := rf_prodF_ord0 R hf hpoly
  obtain ⟨d, hd⟩ := prodF_eq_UR R M e
  rw [hd] at hfe
  have hc_val : ∀ p : PNat, (c : ℚ_[p.1]).valuation = 0 := fun p => by
    have hprod_ne : ∏ i ∈ Finset.range M, (UR R i) ^ (d i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (UR_ne_zero R i)
    have hprod_val : (evRF (R.β p) (R.hβ_trans p) (∏ i ∈ Finset.range M, (UR R i) ^ (d i))).valuation = 0 := by
      rw [map_prod]
      induction Finset.range M using Finset.induction with
      | empty => simp [Padic.valuation_one]
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha,
            Padic.valuation_mul ((map_ne_zero_iff _ (evRF _ _).injective).mpr (zpow_ne_zero _ (UR_ne_zero R a)))
              (Finset.prod_ne_zero_iff.mpr fun i _ =>
                (map_ne_zero_iff _ (evRF _ _).injective).mpr (zpow_ne_zero _ (UR_ne_zero R i))),
            ih, add_zero, map_zpow₀, Padic.valuation_zpow, UR, R.hU_guard a p, mul_zero]
    have h1 := hguard p
    rw [hfe, map_mul, map_ratCast,
        Padic.valuation_mul (Rat.cast_ne_zero.mpr hc)
          ((map_ne_zero_iff _ (evRF _ _).injective).mpr hprod_ne),
        hprod_val, add_zero] at h1
    exact h1
  have hsgn : c = 1 ∨ c = -1 := rat_eq_one_or_neg_one_of_padic_val_zero hc hc_val
  let N := M + 2
  let d0 : ℕ → ℤ := fun i => if i < M then d i else 0
  let s : ℕ → ℤ := fun k => d0 (bIdx k)
  let u : ℕ → ℤ := fun k => d0 (qIdx k)
  have hsu_zero : ∀ k ≥ N, s k = 0 ∧ u k = 0 := fun k hk => by
    constructor
    · dsimp [s, d0]
      rcases k with _ | k'
      · omega
      · rw [if_neg (by simp [bIdx]; omega)]
    · dsimp [u, d0, qIdx]; rw [if_neg (by omega)]
  have hpair_prod : ∀ (G : ℕ → RF ℚ) (L : ℕ),
      ∏ k ∈ Finset.range L, (G (bIdx (k + 1)) * G (qIdx k)) =
        ∏ i ∈ Finset.range (2 * L), G (i + 1) := by
    intro G L
    induction L with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
          Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc]
      simp [bIdx, qIdx]
  have hprod_eq : ∏ i ∈ Finset.range M, (UR R i) ^ (d i) =
      ∏ k ∈ Finset.range N, (bR R k ^ (s k) * qR R k ^ (u k)) := by
    let G : ℕ → RF ℚ := fun i => (UR R i) ^ (d0 i)
    have hpad : ∏ i ∈ Finset.range M, (UR R i) ^ (d i) = ∏ i ∈ Finset.range (2 * N + 1), G i := by
      have h1 : ∏ i ∈ Finset.range M, (UR R i) ^ (d i) = ∏ i ∈ Finset.range M, G i :=
        Finset.prod_congr rfl fun i hi => by simp [G, d0, Finset.mem_range.mp hi]
      rw [h1]
      refine Finset.prod_subset (Finset.range_mono (by dsimp [N]; omega)) fun i _ hnot => ?_
      have hge : M ≤ i := by simpa [Finset.mem_range] using hnot
      simp [G, d0, not_lt.mpr hge]
    rw [hpad, Finset.prod_range_succ', ← hpair_prod G N, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib]
    have hGbN : G (bIdx N) = 1 := by
      have : s N = 0 := (hsu_zero N le_rfl).1
      simpa [G, s] using congrArg (fun z : ℤ => (UR R (bIdx N)) ^ z) this
    have hb_shift : (∏ k ∈ Finset.range N, G (bIdx (k + 1))) * G 0 =
        ∏ k ∈ Finset.range N, G (bIdx k) := by
      have h1 : ∏ k ∈ Finset.range (N + 1), G (bIdx k) =
          (∏ k ∈ Finset.range N, G (bIdx (k + 1))) * G (bIdx 0) :=
        Finset.prod_range_succ' (fun k => G (bIdx k)) N
      have h2 : ∏ k ∈ Finset.range (N + 1), G (bIdx k) =
          (∏ k ∈ Finset.range N, G (bIdx k)) * G (bIdx N) :=
        Finset.prod_range_succ (fun k => G (bIdx k)) N
      rw [hGbN, mul_one] at h2
      simpa [bIdx] using h1.symm.trans h2
    calc (∏ k ∈ Finset.range N, G (bIdx (k + 1))) * (∏ k ∈ Finset.range N, G (qIdx k)) * G 0
        = ((∏ k ∈ Finset.range N, G (bIdx (k + 1))) * G 0) * (∏ k ∈ Finset.range N, G (qIdx k)) := by ring
      _ = (∏ k ∈ Finset.range N, G (bIdx k)) * (∏ k ∈ Finset.range N, G (qIdx k)) := by rw [hb_shift]
      _ = (∏ k ∈ Finset.range N, bR R k ^ (s k)) * (∏ k ∈ Finset.range N, qR R k ^ (u k)) := rfl
  rw [hprod_eq] at hfe
  refine ⟨c, N, s, u, hsgn, hsu_zero, hfe, fun k => ?_⟩
  have hval_eval : ∀ j : ℕ,
      (evRF (R.α (nPr j)) (R.hα_trans _) f).valuation =
        ∑ r ∈ Finset.range N, (s r * (pVal (bIdx r) j : ℤ) + u r * (pVal (qIdx r) j : ℤ)) := by
    intro j
    have hprod_ne : ∏ r ∈ Finset.range N, (bR R r ^ (s r) * qR R r ^ (u r)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ =>
        mul_ne_zero (zpow_ne_zero _ (bR_ne_zero R r)) (zpow_ne_zero _ (qR_ne_zero R r))
    have hc_val_j : (c : ℚ_[(nPr j).1]).valuation = 0 := hc_val (nPr j)
    rw [hfe, map_mul, map_ratCast,
        Padic.valuation_mul (Rat.cast_ne_zero.mpr hc)
          ((map_ne_zero_iff _ (evRF _ _).injective).mpr hprod_ne),
        hc_val_j, zero_add, map_prod]
    induction Finset.range N using Finset.induction with
    | empty => simp [Padic.valuation_one]
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
          Padic.valuation_mul
            ((map_ne_zero_iff _ (evRF _ _).injective).mpr
              (mul_ne_zero (zpow_ne_zero _ (bR_ne_zero R a)) (zpow_ne_zero _ (qR_ne_zero R a))))
            (Finset.prod_ne_zero_iff.mpr fun r _ =>
              (map_ne_zero_iff _ (evRF _ _).injective).mpr
                (mul_ne_zero (zpow_ne_zero _ (bR_ne_zero R r)) (zpow_ne_zero _ (qR_ne_zero R r)))),
          ih]
      congr 1
      rw [map_mul, map_zpow₀, map_zpow₀,
          Padic.valuation_mul
            (zpow_ne_zero _ ((map_ne_zero_iff _ (evRF _ _).injective).mpr (bR_ne_zero R a)))
            (zpow_ne_zero _ ((map_ne_zero_iff _ (evRF _ _).injective).mpr (qR_ne_zero R a))),
          Padic.valuation_zpow, Padic.valuation_zpow, bR, qR, UR, UR, R.hU_prim, R.hU_prim]
  constructor
  · rw [hval_eval (2 * k + 1)]
    have hterm : ∀ r : ℕ, s r * (pVal (bIdx r) (2 * k + 1) : ℤ) +
        u r * (pVal (qIdx r) (2 * k + 1) : ℤ) = if r = k then u k else 0 := fun r => by
      rw [prescribedVal_bIdx, prescribedVal_qIdx]
      split_ifs <;> try omega
      · subst ‹r = k›; ring
    simp_rw [hterm]
    by_cases hkN : k < N
    · simp [Finset.mem_range.mpr hkN]
    · have hk0 : u k = 0 := (hsu_zero k (by omega)).2
      simp [hk0]
  · rw [hval_eval (2 * k)]
    rw [Finset.sum_add_distrib]
    have hb_sum : ∑ r ∈ Finset.range N, s r * (pVal (bIdx r) (2 * k) : ℤ) = 3 * s k := by
      have hterm : ∀ r : ℕ, s r * (pVal (bIdx r) (2 * k) : ℤ) = if r = k then 3 * s k else 0 := fun r => by
        rw [prescribedVal_bIdx]; split_ifs <;> try omega
        · subst ‹r = k›; ring
      simp_rw [hterm]
      by_cases hkN : k < N
      · simp [Finset.mem_range.mpr hkN]
      · have hk0 : s k = 0 := (hsu_zero k (by omega)).1
        simp [hk0]
    have hq_sum : ∑ r ∈ Finset.range N, u r * (pVal (qIdx r) (2 * k) : ℤ) =
        (if k = 0 then 0 else 2 * u (k - 1)) + 2 * u k := by
      have hterm : ∀ r : ℕ, u r * (pVal (qIdx r) (2 * k) : ℤ) =
          (if r = k then 2 * u k else 0) + (if k ≠ 0 ∧ r = k - 1 then 2 * u (k - 1) else 0) := fun r => by
        rw [prescribedVal_qIdx]
        split_ifs <;> try omega
        · subst ‹r = k›; ring
        · have : r = k - 1 := by omega
          subst this; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : ∑ r ∈ Finset.range N, (if r = k then 2 * u k else 0) = 2 * u k := by
        by_cases hkN : k < N
        · simp [Finset.mem_range.mpr hkN]
        · have hk0 : u k = 0 := (hsu_zero k (by omega)).2
          simp [hk0]
      have h2 : ∑ r ∈ Finset.range N, (if k ≠ 0 ∧ r = k - 1 then 2 * u (k - 1) else 0) =
          if k = 0 then 0 else 2 * u (k - 1) := by
        by_cases hk0 : k = 0
        · simp [hk0]
        · simp only [hk0, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
          by_cases hkN : k - 1 < N
          · simp [Finset.mem_range.mpr hkN]
          · have hu0 : u (k - 1) = 0 := (hsu_zero (k - 1) (by omega)).2
            simp [hu0]
      rw [h1, h2, add_comm]
    rw [hb_sum, hq_sum]; ring

lemma DR_unit_iff (x : DR R) : IsUnit x ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro hu
    obtain ⟨y, hxy⟩ := hu.exists_right_inv
    have hx0 : x.1 ≠ 0 := fun h0 => by
      have := congrArg Subtype.val hxy
      change x.1 * y.1 = 1 at this
      rw [h0, zero_mul] at this; exact zero_ne_one this
    have hy0 : y.1 ≠ 0 := fun h0 => by
      have := congrArg Subtype.val hxy
      change x.1 * y.1 = 1 at this
      rw [h0, mul_zero] at this; exact zero_ne_one this
    have hxy_val : x.1 * y.1 = 1 := congrArg Subtype.val hxy
    have hx_v := (DR_mem_val R hx0).mp x.2
    have hy_v := (DR_mem_val R hy0).mp y.2
    have hpoly : ∀ h, isRet R h → pOrd h x.1 = 0 := fun h hh => by
      have hsum : pOrd h x.1 + pOrd h y.1 = 0 := by
        rw [← pOrd_mul hx0 hy0, hxy_val, pOrd_one]
      linarith [hx_v.1 h hh, hy_v.1 h hh]
    have hguard : ∀ p : PNat, (evRF (R.β p) (R.hβ_trans p) x.1).valuation = 0 := fun p => by
      have h1 : evRF (R.β p) (R.hβ_trans p) x.1 ≠ 0 :=
        (map_ne_zero_iff _ (evRF _ _).injective).mpr hx0
      have h2 : evRF (R.β p) (R.hβ_trans p) y.1 ≠ 0 :=
        (map_ne_zero_iff _ (evRF _ _).injective).mpr hy0
      have hsum : (evRF (R.β p) (R.hβ_trans p) x.1).valuation +
          (evRF (R.β p) (R.hβ_trans p) y.1).valuation = 0 := by
        rw [← Padic.valuation_mul h1 h2, ← map_mul, hxy_val, map_one, Padic.valuation_one]
      linarith [hx_v.2.2 p, hy_v.2.2 p]
    have hprim : ∀ p : PNat, (evRF (R.α p) (R.hα_trans p) x.1).valuation = 0 := fun p => by
      have h1 : evRF (R.α p) (R.hα_trans p) x.1 ≠ 0 :=
        (map_ne_zero_iff _ (evRF _ _).injective).mpr hx0
      have h2 : evRF (R.α p) (R.hα_trans p) y.1 ≠ 0 :=
        (map_ne_zero_iff _ (evRF _ _).injective).mpr hy0
      have hsum : (evRF (R.α p) (R.hα_trans p) x.1).valuation +
          (evRF (R.α p) (R.hα_trans p) y.1).valuation = 0 := by
        rw [← Padic.valuation_mul h1 h2, ← map_mul, hxy_val, map_one, Padic.valuation_one]
      linarith [hx_v.2.1 p, hy_v.2.1 p]
    obtain ⟨sgn, N, s, u, hsgn, _, hfe, hvals⟩ := prim_supp_prod R hx0 hpoly hguard
    have hu0 : ∀ k, u k = 0 := fun k => by
      have := (hvals k).1
      rw [hprim (nPr (2 * k + 1))] at this; exact this.symm
    have hs0 : ∀ k, s k = 0 := fun k => by
      have h1 := (hvals k).2
      rw [hprim (nPr (2 * k)), hu0 k] at h1
      have h2 : (if k = 0 then 0 else 2 * u (k - 1)) = 0 := by split_ifs <;> simp [hu0]
      rw [h2] at h1; omega
    have hprod1 : ∏ k ∈ Finset.range N, (bR R k ^ (s k) * qR R k ^ (u k)) = 1 :=
      Finset.prod_eq_one fun k _ => by simp [hs0 k, hu0 k]
    rw [hprod1, mul_one] at hfe
    rcases hsgn with rfl | rfl
    · left; exact Subtype.ext (by simpa using hfe)
    · right; exact Subtype.ext (by simpa using hfe)
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

lemma DR_eq_pm_prof {x y : DR R} (hx : x ≠ 0) (hy : y ≠ 0)
    (hpoly : ∀ h, isRet R h → pOrd h x.1 = pOrd h y.1)
    (hα : ∀ p : PNat, (evRF (R.α p) (R.hα_trans p) x.1).valuation =
        (evRF (R.α p) (R.hα_trans p) y.1).valuation)
    (hβ : ∀ p : PNat, (evRF (R.β p) (R.hβ_trans p) x.1).valuation =
        (evRF (R.β p) (R.hβ_trans p) y.1).valuation) :
    x = y ∨ x = -y := by
  have hdvd1 : y ∣ x := (DR_dvd_iff R hx hy).mpr
    ⟨fun h hh => (hpoly h hh).ge, fun p => (hα p).ge, fun p => (hβ p).ge⟩
  have hdvd2 : x ∣ y := (DR_dvd_iff R hy hx).mpr
    ⟨fun h hh => (hpoly h hh).le, fun p => (hα p).le, fun p => (hβ p).le⟩
  obtain ⟨u, hu⟩ := hdvd1
  obtain ⟨v, hv⟩ := hdvd2
  have huv : u * v = 1 := by
    have h1 : y * (u * v) = y * 1 := by rw [← mul_assoc, ← hu, ← hv, mul_one]
    exact mul_left_cancel₀ hy h1
  have hu_unit : IsUnit u := isUnit_iff_exists_inv.mpr ⟨v, huv⟩
  rcases (DR_unit_iff R u).mp hu_unit with rfl | rfl
  · left; simpa using hu
  · right; simpa using hu

lemma prim_mod3 {f : RF ℚ} (hf : f ≠ 0)
    (hpoly : ∀ h, isRet R h → pOrd h f = 0)
    (hguard : ∀ p : PNat, (evRF (R.β p) (R.hβ_trans p) f).valuation = 0) :
    (∀ k : ℕ, 3 ∣ (if k = 0 then 0 else (evRF (R.α (nPr (2 * k - 1))) (R.hα_trans _) f).valuation) +
        (evRF (R.α (nPr (2 * k))) (R.hα_trans _) f).valuation +
        (evRF (R.α (nPr (2 * k + 1))) (R.hα_trans _) f).valuation) ∧
    (∃ J : ℕ, ∀ j ≥ J, (evRF (R.α (nPr j)) (R.hα_trans _) f).valuation = 0) := by
  obtain ⟨sgn, N, s, u, _, hsu0, _, hvals⟩ := prim_supp_prod R hf hpoly hguard
  constructor
  · intro k
    have hodd := (hvals k).1
    have heven := (hvals k).2
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, zero_add] at heven ⊢
      rw [heven, hodd]
      exact ⟨s 0 + u 0, by ring⟩
    · simp only [hk0, ↓reduceIte] at heven ⊢
      have hprev := (hvals (k - 1)).1
      have hidx : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
      rw [hidx] at hprev
      rw [hprev, heven, hodd]
      exact ⟨s k + u (k - 1) + u k, by ring⟩
  · refine ⟨2 * N + 2, fun j hj => ?_⟩
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, (hvals k).2]
      have h1 := hsu0 k (by omega)
      have h2 := hsu0 (k - 1) (by omega)
      simp [h1.1, h1.2, h2.2]
    · rw [(hvals k).1]
      exact (hsu0 k (by omega)).2

lemma prim_tail0 {f : RF ℚ} (hf : f ≠ 0)
    (hpoly : ∀ h, isRet R h → pOrd h f = 0)
    (hguard : ∀ p : PNat, (evRF (R.β p) (R.hβ_trans p) f).valuation = 0)
    {N : ℕ} (hN : 1 ≤ N)
    (h01 : ∀ j ≥ 2 * N - 1,
      (evRF (R.α (nPr j)) (R.hα_trans _) f).valuation = 0 ∨
      (evRF (R.α (nPr j)) (R.hα_trans _) f).valuation = 1) :
    ∀ j ≥ 2 * N - 1, (evRF (R.α (nPr j)) (R.hα_trans _) f).valuation = 0 := by
  obtain ⟨hmod3, J, hJ⟩ := prim_mod3 R hf hpoly hguard
  let g : ℕ → ℤ := fun j => (evRF (R.α (nPr j)) (R.hα_trans _) f).valuation
  have htriple_eq : ∀ k ≥ N, g (2 * k - 1) = g (2 * k) ∧ g (2 * k) = g (2 * k + 1) := by
    intro k hk
    have hdvd := hmod3 k
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte] at hdvd
    have h1 := h01 (2 * k - 1) (by omega)
    have h2 := h01 (2 * k) (by omega)
    have h3 := h01 (2 * k + 1) (by omega)
    change g (2 * k - 1) = 0 ∨ g (2 * k - 1) = 1 at h1
    change g (2 * k) = 0 ∨ g (2 * k) = 1 at h2
    change g (2 * k + 1) = 0 ∨ g (2 * k + 1) = 1 at h3
    change 3 ∣ g (2 * k - 1) + g (2 * k) + g (2 * k + 1) at hdvd
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      simp [h1, h2, h3] at hdvd ⊢
  have hconst : ∀ m : ℕ, g (2 * N - 1 + m) = g (2 * N - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have h1 := (htriple_eq (N + t) (by omega)).1
        have he1 : 2 * (N + t) - 1 = 2 * N - 1 + (t + t) := by omega
        have he2 : 2 * (N + t) = 2 * N - 1 + (t + t + 1) := by omega
        rw [he1, he2] at h1; rw [← h1, ih]
      · have h2 := (htriple_eq (N + t) (by omega)).2
        have he1 : 2 * (N + t) = 2 * N - 1 + (2 * t + 1) := by omega
        have he2 : 2 * (N + t) + 1 = 2 * N - 1 + (2 * t + 1 + 1) := by omega
        rw [he2] at h2; rw [he1] at h2; rw [← h2, ih]
  have hbase : g (2 * N - 1) = 0 := by
    have h1 := hconst J
    have h2 : g (2 * N - 1 + J) = 0 := hJ (2 * N - 1 + J) (by omega)
    omega
  intro j hj
  have h1 := hconst (j - (2 * N - 1))
  have heq : 2 * N - 1 + (j - (2 * N - 1)) = j := by omega
  rw [heq] at h1
  change g j = 0; omega

/-- Lemma 5.1: every `a_n` is an atom (irreducible) in `DR R`. -/
lemma atoms_an (n : ℕ) : Irreducible (⟨aR R n, aR_mem_DR R n⟩ : DR R) := by
  set an : DR R := ⟨aR R n, aR_mem_DR R n⟩
  have han0 : an ≠ 0 := Subtype.coe_ne_coe.mp (aR_ne_zero R n)
  have hprof : ∀ p : PNat,
      (evRF (R.α p) (R.hα_trans p) (aR R n)).valuation =
        (let j := Nat.count Nat.Prime p.1; if j < 2 * n then 0 else if j = 2 * n then 2 else 1) ∧
      (evRF (R.β p) (R.hβ_trans p) (aR R n)).valuation = 0 := fun p =>
    aFK_vprof p (R.α p) (R.β p) (R.hα_trans p) (R.hβ_trans p) (R.hα_val p) (R.hβ_val p)
      n (fun r _ => (R.hF_monic r).ne_zero)
      (fun r _ => by
        have hpeq : nPr (Nat.count Nat.Prime p.1) = p := Subtype.ext (Nat.nth_count p.2)
        let fv : PNat → ℤ := fun q => (evRF (R.α q) (R.hα_trans q) (UR R r)).valuation
        exact (congrArg fv hpeq).symm.trans (R.hU_prim r (Nat.count Nat.Prime p.1)))
      (fun r _ => R.hU_guard r p)
  have han_not_unit : ¬ IsUnit an := by
    intro hu
    rcases (DR_unit_iff R an).mp hu with h1 | h1
    · have hord := polyOrd_aR R (isRet_X R) n
      have : an.1 = 1 := congrArg Subtype.val h1
      change aR R n = 1 at this
      rw [this, pOrd_one] at hord; simp at hord
    · have hord := polyOrd_aR R (isRet_X R) n
      have : an.1 = -1 := congrArg Subtype.val h1
      change aR R n = -1 at this
      rw [this, pOrd_neg, pOrd_one] at hord; simp at hord
  refine ⟨han_not_unit, fun y z hyz => ?_⟩
  have hy0 : y ≠ 0 := fun h0 => han0 (by rw [hyz, h0, zero_mul])
  have hz0 : z ≠ 0 := fun h0 => han0 (by rw [hyz, h0, mul_zero])
  have hy_dvd : y ∣ an := ⟨z, hyz⟩
  have hz_dvd : z ∣ an := ⟨y, by rw [hyz, mul_comm]⟩
  have hy_ord_nn : 0 ≤ pOrd X y.1 := ((DR_mem_val R (Subtype.coe_ne_coe.mpr hy0)).mp y.2).1 X (isRet_X R)
  have hz_ord_nn : 0 ≤ pOrd X z.1 := ((DR_mem_val R (Subtype.coe_ne_coe.mpr hz0)).mp z.2).1 X (isRet_X R)
  have hord_sum : pOrd X y.1 + pOrd X z.1 = 1 := by
    rw [← pOrd_mul (Subtype.coe_ne_coe.mpr hy0) (Subtype.coe_ne_coe.mpr hz0)]
    have hmul : y.1 * z.1 = aR R n := (congrArg Subtype.val hyz).symm
    rw [hmul, polyOrd_aR R (isRet_X R) n]; simp
  have hunit_of_ord0 : ∀ w : DR R, w ≠ 0 → w ∣ an → pOrd X w.1 = 0 → IsUnit w := by
    intro w hw0 hwd hword0
    have hw_val := (DR_mem_val R (Subtype.coe_ne_coe.mpr hw0)).mp w.2
    have hw_le := (DR_dvd_iff R han0 hw0).mp hwd
    have hpoly : ∀ h, isRet R h → pOrd h w.1 = 0 := fun h hh => by
      have h1 := hw_val.1 h hh
      have h2 := hw_le.1 h hh
      change pOrd h w.1 ≤ pOrd h (aR R n) at h2
      rw [polyOrd_aR R hh n] at h2
      by_cases hX : h = X
      · subst hX; exact hword0
      · simp [hX] at h2; omega
    have hguard : ∀ p : PNat, (evRF (R.β p) (R.hβ_trans p) w.1).valuation = 0 := fun p => by
      have h1 := hw_val.2.2 p
      have h2 := hw_le.2.2 p
      change (evRF (R.β p) (R.hβ_trans p) w.1).valuation ≤
        (evRF (R.β p) (R.hβ_trans p) (aR R n)).valuation at h2
      rw [(hprof p).2] at h2; omega
    have hα_le : ∀ j : ℕ, 0 ≤ (evRF (R.α (nPr j)) (R.hα_trans _) w.1).valuation ∧
        (evRF (R.α (nPr j)) (R.hα_trans _) w.1).valuation ≤
          (if j < 2 * n then 0 else if j = 2 * n then 2 else 1) := fun j => by
      have h1 := hw_val.2.1 (nPr j)
      have h2 := hw_le.2.1 (nPr j)
      change (evRF (R.α (nPr j)) (R.hα_trans _) w.1).valuation ≤
        (evRF (R.α (nPr j)) (R.hα_trans _) (aR R n)).valuation at h2
      rw [(hprof (nPr j)).1] at h2
      have hcnt : Nat.count Nat.Prime (nPr j).1 = j :=
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime j
      dsimp only at h2; rw [hcnt] at h2; exact ⟨h1, h2⟩
    have htail : ∀ j ≥ 2 * (n + 1) - 1, (evRF (R.α (nPr j)) (R.hα_trans _) w.1).valuation = 0 :=
      prim_tail0 R (Subtype.coe_ne_coe.mpr hw0) hpoly hguard (by omega) fun j hj => by
        obtain ⟨h1, h2⟩ := hα_le j
        have hgt : ¬ j < 2 * n ∧ j ≠ 2 * n := by omega
        simp [hgt.1, hgt.2] at h2
        omega
    have hlt2n : ∀ j < 2 * n, (evRF (R.α (nPr j)) (R.hα_trans _) w.1).valuation = 0 := fun j hj => by
      obtain ⟨h1, h2⟩ := hα_le j
      simp [hj] at h2; omega
    have hat2n : (evRF (R.α (nPr (2 * n))) (R.hα_trans _) w.1).valuation = 0 := by
      have hmod := (prim_mod3 R (Subtype.coe_ne_coe.mpr hw0) hpoly hguard).1 n
      have hnext : (evRF (R.α (nPr (2 * n + 1))) (R.hα_trans _) w.1).valuation = 0 :=
        htail (2 * n + 1) (by omega)
      have hprev : (if n = 0 then 0 else
          (evRF (R.α (nPr (2 * n - 1))) (R.hα_trans _) w.1).valuation) = 0 := by
        split_ifs with hn0
        · rfl
        · exact hlt2n (2 * n - 1) (by omega)
      rw [hprev, hnext, zero_add, add_zero] at hmod
      obtain ⟨h1, h2⟩ := hα_le (2 * n)
      simp at h2
      omega
    have hα0 : ∀ p : PNat, (evRF (R.α p) (R.hα_trans p) w.1).valuation = 0 := fun p => by
      let j := Nat.count Nat.Prime p.1
      have hpeq : nPr j = p := Subtype.ext (Nat.nth_count p.2)
      let fv : PNat → ℤ := fun q => (evRF (R.α q) (R.hα_trans q) w.1).valuation
      have hj0 : fv (nPr j) = 0 := by
        rcases lt_trichotomy j (2 * n) with hlt | heq | hgt
        · exact hlt2n j hlt
        · dsimp [fv]; rw [heq]; exact hat2n
        · exact htail j (by omega)
      exact (congrArg fv hpeq).symm.trans hj0
    have heq1 : w = 1 ∨ w = -1 := DR_eq_pm_prof R hw0 one_ne_zero
      (fun h hh => by rw [hpoly h hh]; exact (pOrd_one h).symm)
      (fun p => by rw [hα0 p]; simp [Padic.valuation_one])
      (fun p => by rw [hguard p]; simp [Padic.valuation_one])
    exact (DR_unit_iff R w).mpr heq1
  by_cases hy_ord : pOrd X y.1 = 0
  · exact Or.inl (hunit_of_ord0 y hy0 hy_dvd hy_ord)
  · exact Or.inr (hunit_of_ord0 z hz0 hz_dvd (by omega))

/-- Lemma 5.2: every nonzero `x ∈ DR R` with `ord_t(x) ≤ 1` has only finitely many divisors in `DR R`. -/
lemma low_ord_dvd {x : DR R} (hx : x ≠ 0) (hord : pOrd X x.1 ≤ 1) :
    Set.Finite { y : DR R | y ∣ x } := by
  classical
  have hx0 : x.1 ≠ 0 := Subtype.coe_ne_coe.mpr hx
  have hx_val := (DR_mem_val R hx0).mp x.2
  have hx_ord_nn : 0 ≤ pOrd X x.1 := hx_val.1 X (isRet_X R)
  let S_poly : Finset ℚ[X] :=
    (UniqueFactorizationMonoid.normalizedFactors x.1.num).toFinset.filter (fun h => isRet R h)
  have hpoly_zero_out : ∀ h, isRet R h → h ∉ S_poly → pOrd h x.1 = 0 := by
    intro h hh hnot
    have hnn := hx_val.1 h hh
    have hnot_mem : h ∉ UniqueFactorizationMonoid.normalizedFactors x.1.num := by
      intro hmem; exact hnot (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem, hh⟩)
    have hnum0 : pfOrd h x.1.num = 0 := Multiset.count_eq_zero.mpr hnot_mem
    dsimp [pOrd] at hnn ⊢; rw [hnum0] at hnn ⊢; omega
  obtain ⟨Jg, hJg⟩ := R.hevent_guard x.1 hx0
  let S_guard : Finset ℕ := Finset.range Jg
  obtain ⟨Jp, hJp⟩ := R.hevent_prim x.1 hx0
  have hfin_bdd : ∀ (K : ℕ) (Pset : Set (DR R)),
      (∀ y ∈ Pset, y ∣ x ∧ ∀ j ≥ K, (evRF (R.α (nPr j)) (R.hα_trans _) y.1).valuation = 0) →
      Pset.Finite := by
    intro K Pset hPset
    let Mval : ℕ :=
      1 + S_poly.sup (fun h => (pOrd h x.1).toNat) +
      S_guard.sup (fun j => (evRF (R.β (nPr j)) (R.hβ_trans _) x.1).valuation.toNat) +
      (Finset.range K).sup (fun j => (evRF (R.α (nPr j)) (R.hα_trans _) x.1).valuation.toNat)
    let ProfType := (S_poly → Fin Mval) × (S_guard → Fin Mval) × (Fin K → Fin Mval)
    let prof : Pset → ProfType := fun y =>
      (fun h => ⟨(pOrd h.1 y.1.1).toNat, by
        have hy0 : y.1 ≠ 0 := fun h0 => hx (zero_dvd_iff.mp (h0 ▸ (hPset y.1 y.2).1))
        have hle := ((DR_dvd_iff R hx hy0).mp (hPset y.1 y.2).1).1 h.1 (Finset.mem_filter.mp h.2).2
        have h1 : (pOrd h.1 x.1).toNat ≤ S_poly.sup (fun h => (pOrd h x.1).toNat) :=
          Finset.le_sup (f := fun h => (pOrd h x.1).toNat) h.2
        omega⟩,
       fun j => ⟨(evRF (R.β (nPr j.1)) (R.hβ_trans _) y.1.1).valuation.toNat, by
        have hy0 : y.1 ≠ 0 := fun h0 => hx (zero_dvd_iff.mp (h0 ▸ (hPset y.1 y.2).1))
        have hle := ((DR_dvd_iff R hx hy0).mp (hPset y.1 y.2).1).2.2 (nPr j.1)
        have h1 : (evRF (R.β (nPr j.1)) (R.hβ_trans _) x.1).valuation.toNat ≤
            S_guard.sup (fun j => (evRF (R.β (nPr j)) (R.hβ_trans _) x.1).valuation.toNat) :=
          Finset.le_sup (f := fun j => (evRF (R.β (nPr j)) (R.hβ_trans _) x.1).valuation.toNat) j.2
        omega⟩,
       fun j => ⟨(evRF (R.α (nPr j.1)) (R.hα_trans _) y.1.1).valuation.toNat, by
        have hy0 : y.1 ≠ 0 := fun h0 => hx (zero_dvd_iff.mp (h0 ▸ (hPset y.1 y.2).1))
        have hle := ((DR_dvd_iff R hx hy0).mp (hPset y.1 y.2).1).2.1 (nPr j.1)
        have h1 : (evRF (R.α (nPr j.1)) (R.hα_trans _) x.1).valuation.toNat ≤
            (Finset.range K).sup (fun j => (evRF (R.α (nPr j)) (R.hα_trans _) x.1).valuation.toNat) :=
          Finset.le_sup (f := fun j => (evRF (R.α (nPr j)) (R.hα_trans _) x.1).valuation.toNat)
            (Finset.mem_range.mpr j.2)
        omega⟩)
    have hfiber : ∀ v : ProfType, (prof ⁻¹' {v}).Finite := by
      intro v
      by_cases hne : (prof ⁻¹' {v}).Nonempty
      · obtain ⟨y0, hy0⟩ := hne
        have hsub : prof ⁻¹' {v} ⊆ { z : Pset | z.1 = y0.1 ∨ z.1 = -y0.1 } := by
          intro z hz
          have hpeq : prof z = prof y0 := by
            rw [Set.mem_preimage, Set.mem_singleton_iff] at hz hy0; exact hz.trans hy0.symm
          have hz0 : z.1 ≠ 0 := fun h0 => hx (zero_dvd_iff.mp (h0 ▸ (hPset z.1 z.2).1))
          have hy0_ne : y0.1 ≠ 0 := fun h0 => hx (zero_dvd_iff.mp (h0 ▸ (hPset y0.1 y0.2).1))
          have hz_v := (DR_mem_val R (Subtype.coe_ne_coe.mpr hz0)).mp z.1.2
          have hy_v := (DR_mem_val R (Subtype.coe_ne_coe.mpr hy0_ne)).mp y0.1.2
          have hz_d := (DR_dvd_iff R hx hz0).mp (hPset z.1 z.2).1
          have hy_d := (DR_dvd_iff R hx hy0_ne).mp (hPset y0.1 y0.2).1
          refine DR_eq_pm_prof R hz0 hy0_ne ?_ ?_ ?_
          · intro h hh
            by_cases hmem : h ∈ S_poly
            · have h1 := congrArg (fun t : ProfType => (t.1 ⟨h, hmem⟩).1) hpeq
              dsimp [prof] at h1
              have hnn1 := hz_v.1 h hh; have hnn2 := hy_v.1 h hh
              omega
            · have h0 := hpoly_zero_out h hh hmem
              have h1 := hz_v.1 h hh; have h2 := hz_d.1 h hh
              have h3 := hy_v.1 h hh; have h4 := hy_d.1 h hh
              omega
          · intro p
            let j := Nat.count Nat.Prime p.1
            have hpeq' : nPr j = p := Subtype.ext (Nat.nth_count p.2)
            let fz : PNat → ℤ := fun q => (evRF (R.α q) (R.hα_trans q) z.1.1).valuation
            let fy : PNat → ℤ := fun q => (evRF (R.α q) (R.hα_trans q) y0.1.1).valuation
            suffices fz (nPr j) = fy (nPr j) by
              exact (congrArg fz hpeq').symm.trans (this.trans (congrArg fy hpeq'))
            by_cases hj : j < K
            · have h1 := congrArg (fun t : ProfType => (t.2.2 ⟨j, hj⟩).1) hpeq
              dsimp [prof] at h1
              have hnn1 := hz_v.2.1 (nPr j); have hnn2 := hy_v.2.1 (nPr j)
              dsimp [fz, fy]; omega
            · dsimp [fz, fy]
              rw [(hPset z.1 z.2).2 j (by omega), (hPset y0.1 y0.2).2 j (by omega)]
          · intro p
            let j := Nat.count Nat.Prime p.1
            have hpeq' : nPr j = p := Subtype.ext (Nat.nth_count p.2)
            let fz : PNat → ℤ := fun q => (evRF (R.β q) (R.hβ_trans q) z.1.1).valuation
            let fy : PNat → ℤ := fun q => (evRF (R.β q) (R.hβ_trans q) y0.1.1).valuation
            suffices fz (nPr j) = fy (nPr j) by
              exact (congrArg fz hpeq').symm.trans (this.trans (congrArg fy hpeq'))
            by_cases hj : j < Jg
            · have hmem : j ∈ S_guard := Finset.mem_range.mpr hj
              have h1 := congrArg (fun t : ProfType => (t.2.1 ⟨j, hmem⟩).1) hpeq
              dsimp [prof] at h1
              have hnn1 := hz_v.2.2 (nPr j); have hnn2 := hy_v.2.2 (nPr j)
              dsimp [fz, fy]; omega
            · have h0 := hJg j (by omega)
              have h1 := hz_v.2.2 (nPr j); have h2 := hz_d.2.2 (nPr j)
              have h3 := hy_v.2.2 (nPr j); have h4 := hy_d.2.2 (nPr j)
              dsimp [fz, fy]; omega
        have hfin2 : ({ z : Pset | z.1 = y0.1 ∨ z.1 = -y0.1 }).Finite := by
          refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
          refine ((Set.finite_singleton y0.1).union (Set.finite_singleton (-y0.1))).subset ?_
          rintro _ ⟨z, hz, rfl⟩; exact hz
        exact hfin2.subset hsub
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
    have hfin_sub : (Set.univ : Set Pset).Finite := by
      have hunion : (Set.univ : Set Pset) = ⋃ v : ProfType, prof ⁻¹' {v} := by
        ext z; simp
      rw [hunion]
      exact Set.finite_iUnion hfiber
    exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp hfin_sub)
  by_cases hord0 : pOrd X x.1 = 0
  · refine hfin_bdd Jp { y : DR R | y ∣ x } fun y hy => ⟨hy, fun j hj => ?_⟩
    have hy0 : y ≠ 0 := fun h0 => hx (zero_dvd_iff.mp (h0 ▸ hy))
    have h1 := ((DR_mem_val R (Subtype.coe_ne_coe.mpr hy0)).mp y.2).2.1 (nPr j)
    have h2 := ((DR_dvd_iff R hx hy0).mp hy).2.1 (nPr j)
    have h3 := hJp j hj; rw [hord0] at h3; omega
  · have hord1 : pOrd X x.1 = 1 := by omega
    let D0 : Set (DR R) := { y : DR R | y ∣ x ∧ pOrd X y.1 = 0 }
    let D1 : Set (DR R) := { y : DR R | y ∣ x ∧ pOrd X y.1 = 1 }
    have hcover : { y : DR R | y ∣ x } ⊆ D0 ∪ D1 := by
      intro y hy
      have hy0 : y ≠ 0 := fun h0 => hx (zero_dvd_iff.mp (h0 ▸ hy))
      have h1 := ((DR_mem_val R (Subtype.coe_ne_coe.mpr hy0)).mp y.2).1 X (isRet_X R)
      have h2 := ((DR_dvd_iff R hx hy0).mp hy).1 X (isRet_X R)
      by_cases hyX : pOrd X y.1 = 0
      · exact Or.inl ⟨hy, hyX⟩
      · exact Or.inr ⟨hy, by omega⟩
    have hD0_fin : D0.Finite := by
      let Mval : ℕ :=
        1 + S_poly.sup (fun h => (pOrd h x.1).toNat) +
        S_guard.sup (fun j => (evRF (R.β (nPr j)) (R.hβ_trans _) x.1).valuation.toNat)
      let GType := (S_poly → Fin Mval) × (S_guard → Fin Mval)
      let grp : D0 → GType := fun y =>
        (fun h => ⟨(pOrd h.1 y.1.1).toNat, by
          have hy0 : y.1 ≠ 0 := fun h0 => hx (zero_dvd_iff.mp (h0 ▸ y.2.1))
          have hle := ((DR_dvd_iff R hx hy0).mp y.2.1).1 h.1 (Finset.mem_filter.mp h.2).2
          have h1 : (pOrd h.1 x.1).toNat ≤ S_poly.sup (fun h => (pOrd h x.1).toNat) :=
            Finset.le_sup (f := fun h => (pOrd h x.1).toNat) h.2
          omega⟩,
         fun j => ⟨(evRF (R.β (nPr j.1)) (R.hβ_trans _) y.1.1).valuation.toNat, by
          have hy0 : y.1 ≠ 0 := fun h0 => hx (zero_dvd_iff.mp (h0 ▸ y.2.1))
          have hle := ((DR_dvd_iff R hx hy0).mp y.2.1).2.2 (nPr j.1)
          have h1 : (evRF (R.β (nPr j.1)) (R.hβ_trans _) x.1).valuation.toNat ≤
              S_guard.sup (fun j => (evRF (R.β (nPr j)) (R.hβ_trans _) x.1).valuation.toNat) :=
            Finset.le_sup (f := fun j => (evRF (R.β (nPr j)) (R.hβ_trans _) x.1).valuation.toNat) j.2
          omega⟩)
      have hgrp_fin : ∀ g : GType, (Subtype.val '' (grp ⁻¹' {g})).Finite := by
        intro g
        by_cases hne : (grp ⁻¹' {g}).Nonempty
        · obtain ⟨u, hu⟩ := hne
          have hu0 : u.1 ≠ 0 := fun h0 => hx (zero_dvd_iff.mp (h0 ▸ u.2.1))
          obtain ⟨Ju, hJu⟩ := R.hevent_prim u.1.1 (Subtype.coe_ne_coe.mpr hu0)
          let N := max 1 (max Jp Ju + 1)
          refine hfin_bdd (2 * N - 1) (Subtype.val '' (grp ⁻¹' {g})) ?_
          rintro _ ⟨z, hz, rfl⟩
          refine ⟨z.2.1, fun j hj => ?_⟩
          have hz0 : z.1 ≠ 0 := fun h0 => hx (zero_dvd_iff.mp (h0 ▸ z.2.1))
          have hgeq : grp z = grp u := by
            rw [Set.mem_preimage, Set.mem_singleton_iff] at hz hu; exact hz.trans hu.symm
          let f : RF ℚ := z.1.1 / u.1.1
          have hf0 : f ≠ 0 := div_ne_zero (Subtype.coe_ne_coe.mpr hz0) (Subtype.coe_ne_coe.mpr hu0)
          have hz_v := (DR_mem_val R (Subtype.coe_ne_coe.mpr hz0)).mp z.1.2
          have hu_v := (DR_mem_val R (Subtype.coe_ne_coe.mpr hu0)).mp u.1.2
          have hz_d := (DR_dvd_iff R hx hz0).mp z.2.1
          have hu_d := (DR_dvd_iff R hx hu0).mp u.2.1
          have hf_poly : ∀ h, isRet R h → pOrd h f = 0 := fun h hh => by
            rw [pOrd_div (Subtype.coe_ne_coe.mpr hz0) (Subtype.coe_ne_coe.mpr hu0)]
            by_cases hmem : h ∈ S_poly
            · have h1 := congrArg (fun t : GType => (t.1 ⟨h, hmem⟩).1) hgeq
              dsimp [grp] at h1
              have hnn1 := hz_v.1 h hh; have hnn2 := hu_v.1 h hh
              omega
            · have h0 := hpoly_zero_out h hh hmem
              have h1 := hz_v.1 h hh; have h2 := hz_d.1 h hh
              have h3 := hu_v.1 h hh; have h4 := hu_d.1 h hh
              omega
          have hf_guard : ∀ p : PNat, (evRF (R.β p) (R.hβ_trans p) f).valuation = 0 := fun p => by
            have h1 : evRF (R.β p) (R.hβ_trans p) z.1.1 ≠ 0 :=
              (map_ne_zero_iff _ (evRF _ _).injective).mpr (Subtype.coe_ne_coe.mpr hz0)
            have h2 : evRF (R.β p) (R.hβ_trans p) u.1.1 ≠ 0 :=
              (map_ne_zero_iff _ (evRF _ _).injective).mpr (Subtype.coe_ne_coe.mpr hu0)
            rw [map_div₀, div_eq_mul_inv, Padic.valuation_mul h1 (inv_ne_zero h2), Padic.valuation_inv]
            let j' := Nat.count Nat.Prime p.1
            have hpeq' : nPr j' = p := Subtype.ext (Nat.nth_count p.2)
            let fz : PNat → ℤ := fun q => (evRF (R.β q) (R.hβ_trans q) z.1.1).valuation
            let fu : PNat → ℤ := fun q => (evRF (R.β q) (R.hβ_trans q) u.1.1).valuation
            suffices fz (nPr j') = fu (nPr j') by
              have heq := (congrArg fz hpeq').symm.trans (this.trans (congrArg fu hpeq'))
              dsimp [fz, fu] at heq; omega
            by_cases hj' : j' < Jg
            · have hmem : j' ∈ S_guard := Finset.mem_range.mpr hj'
              have h1' := congrArg (fun t : GType => (t.2 ⟨j', hmem⟩).1) hgeq
              dsimp [grp] at h1'
              have hnn1 := hz_v.2.2 (nPr j'); have hnn2 := hu_v.2.2 (nPr j')
              dsimp [fz, fu]; omega
            · have h0 := hJg j' (by omega)
              have h1' := hz_v.2.2 (nPr j'); have h2' := hz_d.2.2 (nPr j')
              have h3' := hu_v.2.2 (nPr j'); have h4' := hu_d.2.2 (nPr j')
              dsimp [fz, fu]; omega
          have hf_val_eq : ∀ j' ≥ 2 * N - 1,
              (evRF (R.α (nPr j')) (R.hα_trans _) f).valuation =
                (evRF (R.α (nPr j')) (R.hα_trans _) z.1.1).valuation := fun j' hj' => by
            have h1 : evRF (R.α (nPr j')) (R.hα_trans _) z.1.1 ≠ 0 :=
              (map_ne_zero_iff _ (evRF _ _).injective).mpr (Subtype.coe_ne_coe.mpr hz0)
            have h2 : evRF (R.α (nPr j')) (R.hα_trans _) u.1.1 ≠ 0 :=
              (map_ne_zero_iff _ (evRF _ _).injective).mpr (Subtype.coe_ne_coe.mpr hu0)
            have hu0_j : (evRF (R.α (nPr j')) (R.hα_trans _) u.1.1).valuation = 0 := by
              rw [hJu j' (by omega), u.2.2]
            rw [map_div₀, div_eq_mul_inv, Padic.valuation_mul h1 (inv_ne_zero h2),
                Padic.valuation_inv, hu0_j, neg_zero, add_zero]
          have htail := prim_tail0 R hf0 hf_poly hf_guard (le_max_left _ _) fun j' hj' => by
            rw [hf_val_eq j' hj']
            have h1 := hz_v.2.1 (nPr j')
            have h2 := hz_d.2.1 (nPr j')
            have h3 := hJp j' (by omega); rw [hord1] at h3
            omega
          have hfj := htail j hj
          rw [hf_val_eq j hj] at hfj
          exact hfj
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]; exact Set.finite_empty
      have hD0_eq : D0 = ⋃ g : GType, Subtype.val '' (grp ⁻¹' {g}) := by
        ext y; constructor
        · intro hy; exact Set.mem_iUnion.mpr ⟨grp ⟨y, hy⟩, ⟨y, hy⟩, rfl, rfl⟩
        · intro hy; obtain ⟨_, z, _, rfl⟩ := Set.mem_iUnion.mp hy; exact z.2
      rw [hD0_eq]
      exact Set.finite_iUnion hgrp_fin
    have hD1_fin : D1.Finite := by
      have hinv : ∀ y ∈ D1, ∃ w ∈ D0, y * w = x := by
        intro y hy
        obtain ⟨w, hw⟩ := hy.1
        have hy0 : y ≠ 0 := fun h0 => hx (by rw [hw, h0, zero_mul])
        have hw0 : w ≠ 0 := fun h0 => hx (by rw [hw, h0, mul_zero])
        refine ⟨w, ⟨⟨y, by rw [hw, mul_comm]⟩, ?_⟩, hw.symm⟩
        have hsum : pOrd X y.1 + pOrd X w.1 = 1 := by
          rw [← pOrd_mul (Subtype.coe_ne_coe.mpr hy0) (Subtype.coe_ne_coe.mpr hw0)]
          have hmul : y.1 * w.1 = x.1 := (congrArg Subtype.val hw).symm
          rw [hmul, hord1]
        linarith [hy.2]
      let f : DR R → DR R := fun w =>
        if hw : w.1 ≠ 0 ∧ x.1 / w.1 ∈ DR R then ⟨x.1 / w.1, hw.2⟩ else 0
      refine (hD0_fin.image f).subset fun y hy => ?_
      obtain ⟨w, hwD0, hyw⟩ := hinv y hy
      have hw0 : w ≠ 0 := fun h0 => hx (by rw [← hyw, h0, mul_zero])
      have hw0' : w.1 ≠ 0 := Subtype.coe_ne_coe.mpr hw0
      have hdiv : x.1 / w.1 = y.1 := by
        have hmul : y.1 * w.1 = x.1 := congrArg Subtype.val hyw
        rw [← hmul, mul_div_cancel_right₀ _ hw0']
      refine ⟨w, hwD0, ?_⟩
      dsimp [f]
      rw [dif_pos ⟨hw0', hdiv ▸ y.2⟩]
      exact Subtype.ext hdiv
    exact (hD0_fin.union hD1_fin).subset hcover

end RingProperties

/-! ### Part 5: Every subring of `DR R` is atomic -/

section SubringAtomicity

variable (R : Realiz)

lemma sub_unit_iff (T : Subring (DR R)) (x : T) : IsUnit x ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro hu
    have huD : IsUnit (x.1 : DR R) := hu.map T.subtype
    rcases (DR_unit_iff R x.1).mp huD with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

lemma subring_isUnit_iff_DRing (T : Subring (DR R)) (x : T) :
    IsUnit x ↔ IsUnit (x.1 : DR R) := by
  rw [sub_unit_iff R T x, DR_unit_iff R x.1]
  constructor
  · rintro (rfl | rfl) <;> simp
  · rintro (h | h)
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h

lemma sub_irr_DR (T : Subring (DR R)) {x : T}
    (hirr : Irreducible (x.1 : DR R)) : Irreducible x := by
  refine ⟨fun hu => hirr.1 ((subring_isUnit_iff_DRing R T x).mp hu), fun a b hab => ?_⟩
  have h1 : x.1 = a.1 * b.1 := congrArg Subtype.val hab
  rcases hirr.2 h1 with ha | hb
  · exact Or.inl ((subring_isUnit_iff_DRing R T a).mpr ha)
  · exact Or.inr ((subring_isUnit_iff_DRing R T b).mpr hb)

def HasDLen (T : Subring (DR R)) (x : T) (L : ℕ) : Prop :=
  ∃ l : List T, l.length = L ∧ (∀ y ∈ l, ¬ IsUnit y) ∧ l.prod = x

lemma atom_of_bdd (T : Subring (DR R)) {x : T} (_hx : x ≠ 0) (hnu : ¬ IsUnit x)
    (hbdd : ∃ B : ℕ, ∀ L, HasDLen R T x L → L ≤ B) :
    ∃ (u : Tˣ) (p : List T), (∀ a ∈ p, Irreducible a) ∧ x = (u : T) * p.prod := by
  classical
  obtain ⟨B, hB⟩ := hbdd
  have hex : ∃ L, HasDLen R T x L := ⟨1, [x], rfl, by simpa using hnu, by simp⟩
  have haux : ∀ k : ℕ, ∀ l : List T, (∀ y ∈ l, ¬ IsUnit y) → l.prod = x → B - l.length ≤ k →
      ∃ p : List T, (∀ a ∈ p, Irreducible a) ∧ p.prod = x := by
    intro k
    induction k with
    | zero =>
      intro l hl hprod hle
      refine ⟨l, fun a ha => ⟨hl a ha, fun y z hyz => ?_⟩, hprod⟩
      by_contra hboth
      push Not at hboth
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
      let l' := l1 ++ y :: z :: l2
      have hl'_nu : ∀ w ∈ l', ¬ IsUnit w := by
        intro w hw
        simp only [l', List.mem_append, List.mem_cons] at hw
        rcases hw with hw1 | rfl | rfl | hw2
        · exact hl w (by simp [hw1])
        · exact hboth.1
        · exact hboth.2
        · exact hl w (by simp [hw2])
      have hl'_prod : l'.prod = x := by
        rw [← hprod]; simp [l', List.prod_append, List.prod_cons, hyz, mul_assoc]
      have hlen_le : l'.length ≤ B := hB l'.length ⟨l', rfl, hl'_nu, hl'_prod⟩
      have hlen_eq : l'.length = (l1 ++ a :: l2).length + 1 := by simp [l']; omega
      omega
    | succ k ih =>
      intro l hl hprod hle
      by_cases hall : ∀ a ∈ l, Irreducible a
      · exact ⟨l, hall, hprod⟩
      · push Not at hall
        obtain ⟨a, ha, hnotirr⟩ := hall
        have hnot_all : ¬ ∀ y z : T, a = y * z → IsUnit y ∨ IsUnit z := fun h =>
          hnotirr ⟨hl a ha, fun y z hyz => h y z hyz⟩
        push Not at hnot_all
        obtain ⟨y, z, hyz, hny, hnz⟩ := hnot_all
        obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
        let l' := l1 ++ y :: z :: l2
        have hl'_nu : ∀ w ∈ l', ¬ IsUnit w := by
          intro w hw
          simp only [l', List.mem_append, List.mem_cons] at hw
          rcases hw with hw1 | rfl | rfl | hw2
          · exact hl w (by simp [hw1])
          · exact hny
          · exact hnz
          · exact hl w (by simp [hw2])
        have hl'_prod : l'.prod = x := by
          rw [← hprod]; simp [l', List.prod_append, List.prod_cons, hyz, mul_assoc]
        have hlen_eq : l'.length = (l1 ++ a :: l2).length + 1 := by simp [l']; omega
        have hlen_le : l'.length ≤ B := hB l'.length ⟨l', rfl, hl'_nu, hl'_prod⟩
        exact ih l' hl'_nu hl'_prod (by omega)
  obtain ⟨p, hp, hprod⟩ := haux B [x] (by simpa using hnu) (by simp) (by simp)
  exact ⟨1, p, hp, by simp [hprod]⟩

lemma bdd_of_fin_dvd (T : Subring (DR R)) {x : T} (hx : x ≠ 0)
    (hfin : Set.Finite { y : DR R | y ∣ x.1 }) :
    ∃ B : ℕ, ∀ L, HasDLen R T x L → L ≤ B := by
  classical
  let _ : Fintype { y : DR R | y ∣ x.1 } := hfin.fintype
  refine ⟨Fintype.card { y : DR R | y ∣ x.1 }, fun L ⟨l, hlen, hnu, hprod⟩ => ?_⟩
  let f : Fin (L + 1) → { y : DR R | y ∣ x.1 } := fun k =>
    ⟨((l.take k.1).prod : T).1, by
      refine ⟨((l.drop k.1).prod : T).1, ?_⟩
      have h1 : (l.take k.1).prod * (l.drop k.1).prod = x := by
        rw [← List.prod_append, List.take_append_drop, hprod]
      exact (congrArg Subtype.val h1).symm⟩
  have hf_ne_of_lt : ∀ i j : Fin (L + 1), i.1 < j.1 → f i ≠ f j := by
    intro i j hlt hij
    have hval : ((l.take i.1).prod : T) = (l.take j.1).prod :=
      Subtype.ext (congrArg (fun z : { y : DR R | y ∣ x.1 } => z.1) hij)
    have hsplit : l.take j.1 = l.take i.1 ++ (l.drop i.1).take (j.1 - i.1) := by
      have h1 : l.take i.1 ++ l.drop i.1 = l := List.take_append_drop i.1 l
      conv_lhs => rw [← h1]
      rw [List.take_append, List.take_take, Nat.min_eq_right hlt.le]
      have hlen_ti : (l.take i.1).length = i.1 := List.length_take_of_le (by omega)
      rw [hlen_ti]
    rw [hsplit, List.prod_append] at hval
    have hti_ne : (l.take i.1).prod ≠ 0 := by
      intro h0
      have : x = 0 := by rw [← hprod, ← List.take_append_drop i.1 l, List.prod_append, h0, zero_mul]
      exact hx this
    have hmid1 : ((l.drop i.1).take (j.1 - i.1)).prod = 1 :=
      mul_left_cancel₀ hti_ne (by rw [mul_one]; exact hval.symm)
    have hlen_mid : 0 < ((l.drop i.1).take (j.1 - i.1)).length := by
      rw [List.length_take, List.length_drop]; omega
    rcases List.exists_cons_of_length_pos hlen_mid with ⟨a, rest, hmid_eq⟩
    have ha_mem : a ∈ l := by
      have h1 : a ∈ (l.drop i.1).take (j.1 - i.1) := by rw [hmid_eq]; simp
      exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    rw [hmid_eq, List.prod_cons] at hmid1
    exact hnu a ha_mem (isUnit_iff_exists_inv.mpr ⟨rest.prod, hmid1⟩)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hf_ne_of_lt i j hlt hij
    · exact hf_ne_of_lt j i hlt hij.symm
  have hcard := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_fin] at hcard
  omega

lemma atom_low_ord (T : Subring (DR R)) {z : T} (hz : z ≠ 0) (hnu : ¬ IsUnit z)
    (hord : pOrd X z.1.1 ≤ 1) :
    ∃ (u : Tˣ) (p : List T), (∀ a ∈ p, Irreducible a) ∧ z = (u : T) * p.prod :=
  atom_of_bdd R T hz hnu
    (bdd_of_fin_dvd R T hz (low_ord_dvd R (Subtype.coe_ne_coe.mpr hz) hord))

noncomputable def TR (T : Subring (DR R)) : Subring (RF ℚ) :=
  T.map (DR R).subtype

lemma mem_TR_iff (T : Subring (DR R)) (f : RF ℚ) :
    f ∈ TR R T ↔ ∃ h : f ∈ DR R, (⟨f, h⟩ : DR R) ∈ T := by
  simp only [TR, Subring.mem_map, Subring.coe_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
  · rintro ⟨h, hx⟩; exact ⟨⟨f, h⟩, hx, rfl⟩

/-- Lemma 6.1: An element with arbitrarily long decompositions in `T` produces words `w_i ∈ W_i ∩ T`
    at arbitrarily late stages `i` with bounded top exponent `≤ Rexp`. -/
lemma sub_dvds (T : Subring (DR R)) {x : T} (hx : x ≠ 0)
    (hunb : ∀ B : ℕ, ∃ L > B, HasDLen R T x L) :
    ∃ Rexp : ℕ, 1 ≤ Rexp ∧ ∀ I : ℕ, ∃ i > I, ∃ e : ETup i,
      e.1.1 ≤ Rexp ∧ wVal (UR R) i e ∈ TR R T := by
  classical
  have hxD : x.1 ≠ 0 := Subtype.coe_ne_coe.mpr hx
  have hx0 : x.1.1 ≠ 0 := Subtype.coe_ne_coe.mpr hxD
  have hx_val := (DR_mem_val R hx0).mp x.1.2
  obtain ⟨Jp, hJp⟩ := R.hevent_prim x.1.1 hx0
  obtain ⟨Jg, hJg⟩ := R.hevent_guard x.1.1 hx0
  let r_max : ℕ := max (pOrd X x.1.1).toNat
    ((Finset.range Jp).sup fun j => (evRF (R.α (nPr j)) (R.hα_trans _) x.1.1).valuation.toNat)
  have hr_bound : ∀ j : ℕ, (evRF (R.α (nPr j)) (R.hα_trans _) x.1.1).valuation ≤ (r_max : ℤ) := by
    intro j
    by_cases hj : j < Jp
    · have h1 := Finset.le_sup (f := fun j => (evRF (R.α (nPr j)) (R.hα_trans _) x.1.1).valuation.toNat)
        (Finset.mem_range.mpr hj)
      have hnn := hx_val.2.1 (nPr j)
      have hle : (evRF (R.α (nPr j)) (R.hα_trans _) x.1.1).valuation.toNat ≤ r_max :=
        le_trans h1 (le_max_right _ _)
      omega
    · rw [hJp j (by omega)]
      have hnn := hx_val.1 X (isRet_X R)
      have hle : (pOrd X x.1.1).toNat ≤ r_max := le_max_left _ _
      omega
  let Rexp : ℕ := max 1 (2 * r_max)
  refine ⟨Rexp, le_max_left _ _, fun I => ?_⟩
  let M0 : ℕ := max I Rexp
  let J0 : ℕ := M0 + 3
  let S_poly : Finset ℚ[X] :=
    (UniqueFactorizationMonoid.normalizedFactors x.1.1.num).toFinset.filter (fun h => isRet R h)
  have hpoly_zero_out : ∀ h, isRet R h → h ∉ S_poly → pOrd h x.1.1 = 0 := by
    intro h hh hnot
    have hnn := hx_val.1 h hh
    have hnot_mem : h ∉ UniqueFactorizationMonoid.normalizedFactors x.1.1.num := fun hmem =>
      hnot (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem, hh⟩)
    have hnum0 : pfOrd h x.1.1.num = 0 := Multiset.count_eq_zero.mpr hnot_mem
    dsimp [pOrd] at hnn ⊢; rw [hnum0] at hnn ⊢; omega
  let wt : RF ℚ → ℕ := fun f =>
    (∑ h ∈ S_poly, (pOrd h f).toNat) +
    (∑ j ∈ Finset.range Jg, (evRF (R.β (nPr j)) (R.hβ_trans _) f).valuation.toNat) +
    (∑ j ∈ Finset.range J0, (evRF (R.α (nPr j)) (R.hα_trans _) f).valuation.toNat)
  have hwt_mul : ∀ y z : DR R, y ≠ 0 → z ≠ 0 → wt (y.1 * z.1) = wt y.1 + wt z.1 := by
    intro y z hy hz
    have hy0 : y.1 ≠ 0 := Subtype.coe_ne_coe.mpr hy
    have hz0 : z.1 ≠ 0 := Subtype.coe_ne_coe.mpr hz
    have hyv := (DR_mem_val R hy0).mp y.2
    have hzv := (DR_mem_val R hz0).mp z.2
    have h1 : ∑ h ∈ S_poly, (pOrd h (y.1 * z.1)).toNat =
        (∑ h ∈ S_poly, (pOrd h y.1).toNat) + (∑ h ∈ S_poly, (pOrd h z.1).toNat) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [pOrd_mul hy0 hz0]
      have ha := hyv.1 h (Finset.mem_filter.mp hh).2
      have hb := hzv.1 h (Finset.mem_filter.mp hh).2
      omega
    have h2 : ∑ j ∈ Finset.range Jg, (evRF (R.β (nPr j)) (R.hβ_trans _) (y.1 * z.1)).valuation.toNat =
        (∑ j ∈ Finset.range Jg, (evRF (R.β (nPr j)) (R.hβ_trans _) y.1).valuation.toNat) +
        (∑ j ∈ Finset.range Jg, (evRF (R.β (nPr j)) (R.hβ_trans _) z.1).valuation.toNat) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Padic.valuation_mul
        ((map_ne_zero_iff _ (evRF _ _).injective).mpr hy0)
        ((map_ne_zero_iff _ (evRF _ _).injective).mpr hz0)]
      have ha := hyv.2.2 (nPr j); have hb := hzv.2.2 (nPr j)
      omega
    have h3 : ∑ j ∈ Finset.range J0, (evRF (R.α (nPr j)) (R.hα_trans _) (y.1 * z.1)).valuation.toNat =
        (∑ j ∈ Finset.range J0, (evRF (R.α (nPr j)) (R.hα_trans _) y.1).valuation.toNat) +
        (∑ j ∈ Finset.range J0, (evRF (R.α (nPr j)) (R.hα_trans _) z.1).valuation.toNat) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Padic.valuation_mul
        ((map_ne_zero_iff _ (evRF _ _).injective).mpr hy0)
        ((map_ne_zero_iff _ (evRF _ _).injective).mpr hz0)]
      have ha := hyv.2.1 (nPr j); have hb := hzv.2.1 (nPr j)
      omega
    dsimp [wt]; omega
  have hwt_list : ∀ l : List T, l.prod ≠ 0 → wt (l.prod : T).1.1 = (l.map fun y => wt y.1.1).sum := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.prod_nil, List.map_nil, List.sum_nil]
      dsimp [wt]
      have h1 : ∑ h ∈ S_poly, (pOrd h 1).toNat = 0 :=
        Finset.sum_eq_zero fun h _ => by rw [pOrd_one]; rfl
      have h2 : ∑ j ∈ Finset.range Jg, (evRF (R.β (nPr j)) (R.hβ_trans _) 1).valuation.toNat = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [Padic.valuation_one]
      have h3 : ∑ j ∈ Finset.range J0, (evRF (R.α (nPr j)) (R.hα_trans _) 1).valuation.toNat = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [Padic.valuation_one]
      change (∑ h ∈ S_poly, (pOrd h 1).toNat) + _ + _ = 0
      omega
    | cons a rest ih =>
      intro hne
      rw [List.prod_cons] at hne ⊢
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hne
      have hr0 : rest.prod ≠ 0 := right_ne_zero_of_mul hne
      change wt (a.1.1 * (rest.prod : T).1.1) = _
      rw [hwt_mul a.1 (rest.prod : T).1 (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr hr0),
          ih hr0, List.map_cons, List.sum_cons]
  obtain ⟨L, hL_gt, l, hlen, hnu, hprod⟩ := hunb (wt x.1.1)
  have hex_y : ∃ y ∈ l, wt y.1.1 = 0 := by
    by_contra hall; push Not at hall
    have hge1 : ∀ y ∈ l, 1 ≤ wt y.1.1 := fun y hy => Nat.pos_of_ne_zero (hall y hy)
    have hsum_ge : l.length ≤ (l.map fun y => wt y.1.1).sum := by
      clear hlen hnu hprod hall
      induction l with
      | nil => simp
      | cons a rest ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h1 := hge1 a (by simp)
        have h2 := ih fun y hy => hge1 y (by simp [hy])
        omega
    have hwt_eq := hwt_list l (hprod ▸ hx)
    rw [hprod] at hwt_eq
    omega
  obtain ⟨y, hy_mem, hy_wt0⟩ := hex_y
  have hy_dvd_T : y ∣ x := by
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hy_mem
    refine ⟨l1.prod * l2.prod, ?_⟩
    rw [← hprod, List.prod_append, List.prod_cons]; ring
  have hy_dvd_D : y.1 ∣ x.1 := by
    obtain ⟨c, hc⟩ := hy_dvd_T
    exact ⟨c.1, congrArg Subtype.val hc⟩
  have hy0 : y ≠ 0 := fun h0 => hx (zero_dvd_iff.mp (h0 ▸ hy_dvd_T))
  have hyD0 : y.1 ≠ 0 := Subtype.coe_ne_coe.mpr hy0
  have hyR0 : y.1.1 ≠ 0 := Subtype.coe_ne_coe.mpr hyD0
  have hy_val := (DR_mem_val R hyR0).mp y.1.2
  have hy_le := (DR_dvd_iff R hxD hyD0).mp hy_dvd_D
  have hy_wt_parts : (∑ h ∈ S_poly, (pOrd h y.1.1).toNat = 0) ∧
      (∑ j ∈ Finset.range Jg, (evRF (R.β (nPr j)) (R.hβ_trans _) y.1.1).valuation.toNat = 0) ∧
      (∑ j ∈ Finset.range J0, (evRF (R.α (nPr j)) (R.hα_trans _) y.1.1).valuation.toNat = 0) := by
    dsimp [wt] at hy_wt0; omega
  have hy_poly : ∀ h, isRet R h → pOrd h y.1.1 = 0 := fun h hh => by
    by_cases hmem : h ∈ S_poly
    · have h0 := Finset.sum_eq_zero_iff.mp hy_wt_parts.1 h hmem
      have hnn := hy_val.1 h hh; omega
    · have h0 := hpoly_zero_out h hh hmem
      have hnn := hy_val.1 h hh; have hle := hy_le.1 h hh; omega
  have hy_guard : ∀ p : PNat, (evRF (R.β p) (R.hβ_trans p) y.1.1).valuation = 0 := fun p => by
    let j := Nat.count Nat.Prime p.1
    have hpeq : nPr j = p := Subtype.ext (Nat.nth_count p.2)
    let fv : PNat → ℤ := fun q => (evRF (R.β q) (R.hβ_trans q) y.1.1).valuation
    suffices fv (nPr j) = 0 by exact (congrArg fv hpeq).symm.trans this
    by_cases hj : j < Jg
    · have h0 := Finset.sum_eq_zero_iff.mp hy_wt_parts.2.1 j (Finset.mem_range.mpr hj)
      have hnn := hy_val.2.2 (nPr j); dsimp [fv]; omega
    · have h0 := hJg j (by omega)
      have hnn := hy_val.2.2 (nPr j); have hle := hy_le.2.2 (nPr j); dsimp [fv]; omega
  have hy_prim_init : ∀ j < J0, (evRF (R.α (nPr j)) (R.hα_trans _) y.1.1).valuation = 0 := fun j hj => by
    have h0 := Finset.sum_eq_zero_iff.mp hy_wt_parts.2.2 j (Finset.mem_range.mpr hj)
    have hnn := hy_val.2.1 (nPr j); omega
  obtain ⟨sgn, N, s, u, hsgn, hsu0, hyeq, hvals⟩ := prim_supp_prod R hyR0 hy_poly hy_guard
  have hu_bnd : ∀ k : ℕ, 0 ≤ u k ∧ u k ≤ (r_max : ℤ) := fun k => by
    have h1 := (hvals k).1
    have hnn := hy_val.2.1 (nPr (2 * k + 1))
    have hle := hy_le.2.1 (nPr (2 * k + 1))
    have hrm := hr_bound (2 * k + 1)
    omega
  have hs_bnd : ∀ k : ℕ, -(Rexp : ℤ) ≤ s k ∧ s k ≤ (Rexp : ℤ) := fun k => by
    have h1 := (hvals k).2
    have hnn := hy_val.2.1 (nPr (2 * k))
    have hle := hy_le.2.1 (nPr (2 * k))
    have hrm := hr_bound (2 * k)
    have huk := hu_bnd k
    have hup := hu_bnd (k - 1)
    have hR2 : 2 * (r_max : ℤ) ≤ (Rexp : ℤ) := by dsimp [Rexp]; omega
    by_cases hk0 : k = 0
    · subst hk0; simp at h1 hnn hle hrm; omega
    · simp [hk0] at h1; omega
  let d : ℕ → ℤ := fun i =>
    if i = 0 then s 0
    else if i % 2 = 1 then s ((i + 1) / 2)
    else u ((i - 2) / 2)
  have hd_bIdx : ∀ k : ℕ, d (bIdx k) = s k := fun k => by
    rcases k with _ | k'
    · simp [d, bIdx]
    · simp only [d, bIdx]
      have hmod : (2 * k' + 1) % 2 = 1 := by omega
      have hdiv : (2 * k' + 1 + 1) / 2 = k' + 1 := by omega
      simp [hmod, hdiv]
  have hd_qIdx : ∀ k : ℕ, d (qIdx k) = u k := fun k => by
    simp [d, qIdx]
  have hd_bnd : ∀ i : ℕ, -(Rexp : ℤ) ≤ d i ∧ d i ≤ (Rexp : ℤ) := fun i => by
    dsimp [d]
    split_ifs
    · exact hs_bnd 0
    · exact hs_bnd _
    · have := hu_bnd ((i - 2) / 2); have : (r_max : ℤ) ≤ (Rexp : ℤ) := by dsimp [Rexp]; omega
      omega
  have hd_zero_ge : ∀ i ≥ 2 * N + 2, d i = 0 := fun i hi => by
    dsimp [d]; split_ifs
    · omega
    · exact (hsu0 _ (by omega)).1
    · exact (hsu0 _ (by omega)).2
  have hprod_d : ∏ k ∈ Finset.range N, (bR R k ^ (s k) * qR R k ^ (u k)) =
      ∏ i ∈ Finset.range (2 * N + 2), (UR R i) ^ (d i) := by
    let G : ℕ → RF ℚ := fun i => (UR R i) ^ (d i)
    have hpair : ∀ L : ℕ, ∏ k ∈ Finset.range L, (G (bIdx (k + 1)) * G (qIdx k)) =
        ∏ i ∈ Finset.range (2 * L), G (i + 1) := by
      intro L; induction L with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
            Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc]
        simp [bIdx, qIdx]
    have hGbN : G (bIdx N) = 1 := by
      have : d (bIdx N) = 0 := by rw [hd_bIdx]; exact (hsu0 N le_rfl).1
      simp [G, this]
    have hG2N1 : G (2 * N + 1) = 1 := by
      have : 2 * N + 1 = bIdx (N + 1) := by simp [bIdx]
      rw [this]; simp [G, hd_bIdx, (hsu0 (N + 1) (by omega)).1]
    have hprod_lhs : ∏ k ∈ Finset.range N, (bR R k ^ (s k) * qR R k ^ (u k)) =
        (∏ k ∈ Finset.range N, G (bIdx k)) * (∏ k ∈ Finset.range N, G (qIdx k)) := by
      rw [Finset.prod_mul_distrib]
      congr 1 <;> refine Finset.prod_congr rfl fun k _ => by simp [G, bR, qR, hd_bIdx, hd_qIdx]
    have hb_shift : ∏ k ∈ Finset.range N, G (bIdx k) =
        (∏ k ∈ Finset.range N, G (bIdx (k + 1))) * G 0 := by
      have h1 := Finset.prod_range_succ' (fun k => G (bIdx k)) N
      have h2 := Finset.prod_range_succ (fun k => G (bIdx k)) N
      rw [hGbN, mul_one] at h2
      simpa [bIdx] using h2.symm.trans h1
    change _ = ∏ i ∈ Finset.range (2 * N + 2), G i
    rw [hprod_lhs, hb_shift, show 2 * N + 2 = (2 * N + 1) + 1 by omega,
        Finset.prod_range_succ, hG2N1, mul_one, Finset.prod_range_succ', ← hpair N,
        Finset.prod_mul_distrib]
    ring
  rw [hprod_d] at hyeq
  let Snz : Finset ℕ := (Finset.range (2 * N + 2)).filter (fun i => d i ≠ 0)
  have hSnz_ne : Snz.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hd0 : ∀ i < 2 * N + 2, d i = 0 := fun i hi => by
      by_contra hnz
      have hmem : i ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hnz⟩
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    have hprod1 : ∏ i ∈ Finset.range (2 * N + 2), (UR R i) ^ (d i) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [hd0 i (Finset.mem_range.mp hi)]
    rw [hprod1, mul_one] at hyeq
    have hy_unit : IsUnit y := by
      rw [sub_unit_iff R T y]
      rcases hsgn with rfl | rfl
      · left; exact Subtype.ext (Subtype.ext (by simpa using hyeq))
      · right; exact Subtype.ext (Subtype.ext (by simpa using hyeq))
    exact hnu y hy_mem hy_unit
  let imax : ℕ := Snz.max' hSnz_ne
  have himax_mem : imax ∈ Snz := Finset.max'_mem Snz hSnz_ne
  have himax_nz : d imax ≠ 0 := (Finset.mem_filter.mp himax_mem).2
  have himax_lt : imax < 2 * N + 2 := Finset.mem_range.mp (Finset.mem_filter.mp himax_mem).1
  have hd_gt_imax : ∀ i > imax, d i = 0 := fun i hi => by
    by_cases hlt : i < 2 * N + 2
    · by_contra hnz
      have hmem : i ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hnz⟩
      have hle : i ≤ imax := Finset.le_max' Snz i hmem
      omega
    · exact hd_zero_ge i (by omega)
  have hdimax_pos : 1 ≤ d imax := by
    by_cases h0 : imax = 0
    · have hu0 : u 0 = 0 := by rw [← hd_qIdx 0]; exact hd_gt_imax (qIdx 0) (by simp [qIdx]; omega)
      have h1 := (hvals 0).2
      have hnn := hy_val.2.1 (nPr 0)
      have hs0 : d imax = s 0 := by rw [h0]; exact hd_bIdx 0
      simp [hu0] at h1; omega
    · by_cases hodd : imax % 2 = 1
      · let k := (imax + 1) / 2
        have hik : imax = bIdx k := by
          have hk1 : 1 ≤ k := by omega
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', hk'⟩
          rw [hk']; simp [bIdx]; omega
        have huk : u k = 0 := by rw [← hd_qIdx k]; exact hd_gt_imax (qIdx k) (by simp [qIdx]; omega)
        have hup : u (k - 1) = 0 := by rw [← hd_qIdx (k - 1)]; exact hd_gt_imax (qIdx (k - 1)) (by simp [qIdx]; omega)
        have h1 := (hvals k).2
        have hnn := hy_val.2.1 (nPr (2 * k))
        have hsk : d imax = s k := by rw [hik, hd_bIdx]
        simp [huk, hup] at h1; omega
      · let k := (imax - 2) / 2
        have hik : imax = qIdx k := by simp [qIdx]; omega
        have huk : d imax = u k := by rw [hik, hd_qIdx]
        have := (hu_bnd k).1
        omega
  have himax_gt : M0 < imax := by
    by_contra hle; push Not at hle
    have hval_all : ∀ j : ℕ, (evRF (R.α (nPr j)) (R.hα_trans _) y.1.1).valuation = 0 := by
      intro j
      by_cases hj : j < J0
      · exact hy_prim_init j hj
      · -- For j ≥ J0 = M0 + 3 ≥ imax + 3, every h ≤ imax has pVal h j = 0
        have hprod_tr : ∏ i ∈ Finset.range (2 * N + 2), (UR R i) ^ (d i) =
            ∏ i ∈ Finset.range (imax + 1), (UR R i) ^ (d i) := by
          symm
          refine Finset.prod_subset (Finset.range_mono (by omega)) fun i _ hnot => ?_
          have hgt : imax < i := by simpa [Finset.mem_range] using hnot
          simp [hd_gt_imax i hgt]
        have hsgn_val : (sgn : ℚ_[(nPr j).1]).valuation = 0 := by
          rcases hsgn with rfl | rfl
          · simp [Padic.valuation_one]
          · exact pval_of_norm (by norm_num : ((-1 : ℚ) : ℚ_[(nPr j).1]) ≠ 0) (by simp)
        have hsgn_ne : (sgn : ℚ_[(nPr j).1]) ≠ 0 := by
          rcases hsgn with rfl | rfl <;> norm_num
        have hpr_ne : ∏ i ∈ Finset.range (imax + 1), (UR R i) ^ (d i) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (UR_ne_zero R i)
        rw [hyeq, hprod_tr, map_mul, map_ratCast,
            Padic.valuation_mul hsgn_ne ((map_ne_zero_iff _ (evRF _ _).injective).mpr hpr_ne),
            hsgn_val, zero_add, map_prod]
        have hsum0 : ∀ s' : Finset ℕ, (∀ i ∈ s', i ≤ imax) →
            (∏ i ∈ s', (evRF (R.α (nPr j)) (R.hα_trans _) (UR R i ^ d i))).valuation = 0 := by
          intro s' hs'
          induction s' using Finset.induction with
          | empty => simp [Padic.valuation_one]
          | @insert a t ha ih =>
            rw [Finset.prod_insert ha,
                Padic.valuation_mul
                  ((map_ne_zero_iff _ (evRF _ _).injective).mpr (zpow_ne_zero _ (UR_ne_zero R a)))
                  (Finset.prod_ne_zero_iff.mpr fun i _ =>
                    (map_ne_zero_iff _ (evRF _ _).injective).mpr (zpow_ne_zero _ (UR_ne_zero R i))),
                ih fun i hi => hs' i (Finset.mem_insert_of_mem hi), add_zero,
                map_zpow₀, Padic.valuation_zpow, UR, R.hU_prim,
                prescribedVal_support_bound a j (by have := hs' a (Finset.mem_insert_self a t); omega)]
            simp
        exact hsum0 (Finset.range (imax + 1)) fun i hi => by have := Finset.mem_range.mp hi; omega
    have hα0 : ∀ p : PNat, (evRF (R.α p) (R.hα_trans p) y.1.1).valuation = 0 := fun p => by
      let j := Nat.count Nat.Prime p.1
      have hpeq : nPr j = p := Subtype.ext (Nat.nth_count p.2)
      let fv : PNat → ℤ := fun q => (evRF (R.α q) (R.hα_trans q) y.1.1).valuation
      exact (congrArg fv hpeq).symm.trans (hval_all j)
    have hy1 : y.1 = 1 ∨ y.1 = -1 := DR_eq_pm_prof R hyD0 one_ne_zero
      (fun h hh => by rw [hy_poly h hh]; exact (pOrd_one h).symm)
      (fun p => by rw [hα0 p]; simp [Padic.valuation_one])
      (fun p => by rw [hy_guard p]; simp [Padic.valuation_one])
    exact hnu y hy_mem ((subring_isUnit_iff_DRing R T y).mpr ((DR_unit_iff R y.1).mpr hy1))
  let e : ETup imax := ⟨((d imax).toNat, fun r : Fin imax => d r.1), by
    have hdm := hd_bnd imax
    refine ⟨by omega, by omega, fun r => ?_⟩
    have hdr := hd_bnd r.1
    dsimp only; omega⟩
  refine ⟨imax, by omega, e, by dsimp [e]; have := (hd_bnd imax).2; omega, ?_⟩
  have hweq : wVal (UR R) imax e = (sgn : RF ℚ) * y.1.1 := by
    have hprod_tr : ∏ i ∈ Finset.range (2 * N + 2), (UR R i) ^ (d i) =
        ∏ i ∈ Finset.range (imax + 1), (UR R i) ^ (d i) := by
      symm
      refine Finset.prod_subset (Finset.range_mono (by omega)) fun i _ hnot => ?_
      have hgt : imax < i := by simpa [Finset.mem_range] using hnot
      simp [hd_gt_imax i hgt]
    have hfin_eq : ∏ r : Fin imax, (UR R r.1) ^ (d r.1) = ∏ i ∈ Finset.range imax, (UR R i) ^ (d i) := by
      refine Finset.prod_bij (M := RF ℚ) (fun (r : Fin imax) _ => r.1) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_range.mpr r.2
      · intro a _ b _ hab; exact Fin.ext hab
      · intro x hx; exact ⟨⟨x, Finset.mem_range.mp hx⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have hword_eq : wVal (UR R) imax e = ∏ i ∈ Finset.range (imax + 1), (UR R i) ^ (d i) := by
      rw [wVal, Finset.prod_range_succ, ← hfin_eq, mul_comm]
      dsimp [e]
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [hword_eq, hyeq, hprod_tr, ← mul_assoc]
    rcases hsgn with rfl | rfl <;> simp
  rw [hweq]
  have hy_in : y.1.1 ∈ TR R T := (mem_TR_iff R T y.1.1).mpr ⟨y.1.2, y.2⟩
  rcases hsgn with rfl | rfl
  · simpa using hy_in
  · simpa using (TR R T).neg_mem hy_in

/-! ### Field embeddings `RF ℚ →+* RF K` and linear independence -/

noncomputable def embRF (K : Type*) [Field K] [Algebra ℚ K] : RF ℚ →+* RF K :=
  IsLocalization.lift (M := nonZeroDivisors ℚ[X])
    (g := (ιP K).comp (Polynomial.mapRingHom (algebraMap ℚ K)))
    fun ⟨P, hP⟩ => by
      have hP0 : P ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hP
      have hmap0 : P.map (algebraMap ℚ K) ≠ 0 :=
        Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective |>.mpr hP0
      exact isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero hmap0)

lemma embRF_alg (K : Type*) [Field K] [Algebra ℚ K] (P : ℚ[X]) :
    embRF K (ιQ P) =
      ιP K (P.map (algebraMap ℚ K)) := by
  simp [embRF]

lemma embRF_X (K : Type*) [Field K] [Algebra ℚ K] :
    embRF K RatFunc.X = RatFunc.X := by
  rw [RatFunc.X, embRF_alg, Polynomial.map_X, RatFunc.algebraMap_X]

lemma embRF_rat (K : Type*) [Field K] [Algebra ℚ K] (q : ℚ) :
    embRF K (algebraMap ℚ (RF ℚ) q) = ιC K (algebraMap ℚ K q) := by
  have h1 : algebraMap ℚ (RF ℚ) q = ιQ (C q) :=
    IsScalarTower.algebraMap_apply ℚ ℚ[X] (RF ℚ) q
  have h2 : ιC K (algebraMap ℚ K q) =
      ιP K (C (algebraMap ℚ K q)) :=
    IsScalarTower.algebraMap_apply K K[X] (RF K) (algebraMap ℚ K q)
  rw [h1, h2, embRF_alg, Polynomial.map_C]

/-- Given `ℚ`-linearly independent elements in `RF ℚ`, their images under `embRF K`
    are `K`-linearly independent in `RF K` (proved via a `ℚ`-linear functional `K →ₗ[ℚ] ℚ`). -/
lemma embRF_linIndep (K : Type*) [Field K] [Algebra ℚ K]
    {ι : Type*} [Fintype ι] (v : ι → RF ℚ)
    (hv : ∀ a : ι → ℚ, (∑ i : ι, algebraMap ℚ (RF ℚ) (a i) * v i = 0) → ∀ i, a i = 0)
    (c : ι → K)
    (hsum : ∑ i : ι, ιC K (c i) * embRF K (v i) = 0) :
    ∀ i : ι, c i = 0 := by
  classical
  let D : ℚ[X] := ∏ i : ι, (v i).denom
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero (v i)
  let P : ι → ℚ[X] := fun i =>
    (v i).num * ∏ j ∈ Finset.univ.erase i, (v j).denom
  have hDv : ∀ i : ι, ιQ D * v i =
      ιQ (P i) := fun i => by
    have hDsplit : D = (v i).denom * ∏ j ∈ Finset.univ.erase i, (v j).denom :=
      (Finset.mul_prod_erase Finset.univ (fun j => (v j).denom) (Finset.mem_univ i)).symm
    have hdi : ιQ (v i).denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (v i))
    have hPi : ιQ (P i) =
        ιQ (v i).num *
        ιQ (∏ j ∈ Finset.univ.erase i, (v j).denom) := by
      dsimp [P]; rw [map_mul]
    conv_lhs => rw [hDsplit]; arg 2; rw [← RatFunc.num_div_denom (v i)]
    rw [map_mul, hPi]
    field_simp [hdi]
  have hpoly_sum : ∑ i : ι, C (c i) * (P i).map (algebraMap ℚ K) = 0 := by
    apply RatFunc.algebraMap_injective K
    rw [map_zero, map_sum]
    have hmul := congrArg (fun x => embRF K (ιQ D) * x) hsum
    rw [mul_zero, Finset.mul_sum] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc_eq : ιP K (C (c i)) = ιC K (c i) :=
      (IsScalarTower.algebraMap_apply K K[X] (RF K) (c i)).symm
    rw [map_mul, hc_eq, ← embRF_alg K (P i), ← hDv i, map_mul]
    ring
  have hφ_zero : ∀ φ : K →ₗ[ℚ] ℚ, ∀ i : ι, φ (c i) = 0 := by
    intro φ
    have hP_comb : ∑ i : ι, C (φ (c i)) * P i = 0 := by
      ext n
      rw [finsetSum_coeff, coeff_zero]
      have hn := congrArg (fun Q : K[X] => φ (Q.coeff n)) hpoly_sum
      rw [coeff_zero, map_zero, finsetSum_coeff, map_sum] at hn
      rw [← hn]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_C_mul, coeff_C_mul, coeff_map]
      have hsmul : c i * algebraMap ℚ K ((P i).coeff n) = ((P i).coeff n) • c i := by
        rw [Algebra.smul_def, mul_comm]
      rw [hsmul, map_smul, smul_eq_mul, mul_comm]
    have hv_comb : ∑ i : ι, algebraMap ℚ (RF ℚ) (φ (c i)) * v i = 0 := by
      have hD_ne' : ιQ D ≠ 0 := RatFunc.algebraMap_ne_zero hD_ne
      apply mul_left_cancel₀ hD_ne'
      rw [mul_zero, Finset.mul_sum]
      have h1 : ∑ i : ι, ιQ D * (algebraMap ℚ (RF ℚ) (φ (c i)) * v i) =
          ιQ (∑ i : ι, C (φ (c i)) * P i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, ← hDv i]
        have hc_eq : ιQ (C (φ (c i))) = algebraMap ℚ (RF ℚ) (φ (c i)) :=
          (IsScalarTower.algebraMap_apply ℚ ℚ[X] (RF ℚ) (φ (c i))).symm
        rw [hc_eq]; ring
      rw [h1, hP_comb, map_zero]
    exact hv (fun i => φ (c i)) hv_comb
  intro i
  by_contra hci
  let S : Submodule ℚ K := Submodule.span ℚ {c i}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
  let f0 : S →ₗ[ℚ] ℚ :=
    (LinearEquiv.toSpanNonzeroSingleton ℚ K (c i) hci).symm.toLinearMap
  let φ : K →ₗ[ℚ] ℚ := f0.comp (Submodule.projectionOnto S W hW)
  have h1 : φ (c i) = 1 := by
    have hmem : c i ∈ S := Submodule.subset_span (Set.mem_singleton _)
    have hproj : Submodule.projectionOnto S W hW (c i) = ⟨c i, hmem⟩ :=
      Submodule.projectionOnto_apply_left hW ⟨c i, hmem⟩
    dsimp [φ]
    rw [hproj]
    exact (LinearEquiv.toSpanNonzeroSingleton ℚ K (c i) hci).symm_apply_eq.mpr (by ext; simp)
  have h0 := hφ_zero φ i
  rw [h1] at h0
  exact one_ne_zero h0

/-! ### Proposition 6.2: `ℚT = B`, hence `∃ m > 0, m * t ∈ T` -/

lemma BR_eq_div_F {f : RF ℚ} (hf : f ∈ BR R) :
    ∃ (P : ℚ[X]) (M : ℕ) (e : ℕ → ℕ),
      f = ιQ P /
        ιQ (∏ i ∈ Finset.range M, (R.F i) ^ (e i)) := by
  classical
  by_cases hf0 : f = 0
  · exact ⟨0, 0, fun _ => 0, by simp [hf0]⟩
  · have hpoly : ∀ h, isRet R h → 0 ≤ pOrd h f := hf.resolve_left hf0
    have hnf : f.num ≠ 0 := RatFunc.num_ne_zero hf0
    have hdf : f.denom ≠ 0 := RatFunc.denom_ne_zero f
    set g := EuclideanDomain.gcd f.num f.denom
    have hg_ne : g ≠ 0 := fun h0 => hdf (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right f.num f.denom))
    obtain ⟨P0, hP0⟩ := EuclideanDomain.gcd_dvd_left f.num f.denom
    obtain ⟨Q0, hQ0⟩ := EuclideanDomain.gcd_dvd_right f.num f.denom
    have hP0_ne : P0 ≠ 0 := fun h0 => hnf (by rw [hP0, h0, mul_zero])
    have hQ0_ne : Q0 ≠ 0 := fun h0 => hdf (by rw [hQ0, h0, mul_zero])
    have hf_eq : f = ιQ P0 /
        ιQ Q0 := by
      have hg' : ιQ g ≠ 0 := RatFunc.algebraMap_ne_zero hg_ne
      have hP0' : f.num = g * P0 := hP0
      have hQ0' : f.denom = g * Q0 := hQ0
      conv_lhs => rw [← RatFunc.num_div_denom f]
      rw [hP0', hQ0', map_mul, map_mul, mul_div_mul_left _ _ hg']
    have hcop_fac : ∀ h ∈ UniqueFactorizationMonoid.normalizedFactors Q0, ¬ h ∣ P0 := by
      intro h hh hdvdP
      have hdvdQ : h ∣ Q0 := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hh
      have hirr : Irreducible h := UniqueFactorizationMonoid.irreducible_of_normalized_factor h hh
      have hdvd1 : g * h ∣ f.num := by rw [hP0]; exact mul_dvd_mul_left g hdvdP
      have hdvd2 : g * h ∣ f.denom := by rw [hQ0]; exact mul_dvd_mul_left g hdvdQ
      have hgh : g * h ∣ g := EuclideanDomain.dvd_gcd hdvd1 hdvd2
      obtain ⟨r, hr⟩ := hgh
      have hhr : h * r = 1 := mul_left_cancel₀ hg_ne (by rw [mul_one, ← mul_assoc]; exact hr.symm)
      exact hirr.1 (isUnit_iff_exists_inv.mpr ⟨r, hhr⟩)
    let S_Q := (UniqueFactorizationMonoid.normalizedFactors Q0).toFinset
    have hSQ_F : ∀ h ∈ S_Q, ∃ i : ℕ, h = R.F i := by
      intro h hh
      have hmem : h ∈ UniqueFactorizationMonoid.normalizedFactors Q0 := Multiset.mem_toFinset.mp hh
      have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor h hmem
      have hm : h.Monic := by
        rw [← UniqueFactorizationMonoid.normalize_normalized_factor h hmem]
        exact Polynomial.monic_normalize hirr.ne_zero
      by_contra hno; push Not at hno
      have hnn := hpoly h ⟨hm, hirr, hno⟩
      rw [polyOrd_eq_sub hP0_ne hQ0_ne hf_eq] at hnn
      have hPord0 : pfOrd h P0 = 0 := by
        dsimp [pfOrd]; rw [Multiset.count_eq_zero]
        intro hmp; exact hcop_fac h hmem (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmp)
      have hQord_pos : 0 < pfOrd h Q0 := Multiset.count_pos.mpr hmem
      omega
    choose idx hidx using fun h : { h // h ∈ S_Q } => hSQ_F h.1 h.2
    let M : ℕ := 1 + S_Q.attach.sup idx
    let e : ℕ → ℕ := fun i => if R.F i ∈ S_Q then pfOrd (R.F i) Q0 else 0
    obtain ⟨c, hc, hQ0_prod⟩ := poly_eq_C_mul_prod_normalizedFactors Q0 hQ0_ne
    have hms_prod : (UniqueFactorizationMonoid.normalizedFactors Q0).prod =
        ∏ h ∈ S_Q, h ^ pfOrd h Q0 := by
      have haux : ∀ m : Multiset ℚ[X], m.toFinset ⊆ S_Q →
          m.prod = ∏ h ∈ S_Q, h ^ m.count h := fun m hm => by
        induction m using Multiset.induction with
        | empty => simp
        | @cons a m' ih =>
          have haS : a ∈ S_Q := hm (Multiset.mem_toFinset.mpr (Multiset.mem_cons_self a m'))
          have hm' : m'.toFinset ⊆ S_Q := fun x hx =>
            hm (Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem (Multiset.mem_toFinset.mp hx)))
          rw [Multiset.prod_cons, ih hm', ← Finset.mul_prod_erase _ _ haS,
              ← Finset.mul_prod_erase _ _ haS, ← mul_assoc]
          have hca : (a ::ₘ m').count a = m'.count a + 1 := by simp [Multiset.count_cons_self]
          rw [hca, pow_succ']
          congr 1
          exact Finset.prod_congr rfl fun h hh => by rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hh).1]
      exact haux _ (Finset.Subset.refl _)
    have hF_inj : Function.Injective R.F := fun i j hij =>
      R.hF_deg_strictMono.injective (congrArg Polynomial.natDegree hij)
    have hQ_eq : (UniqueFactorizationMonoid.normalizedFactors Q0).prod =
        ∏ i ∈ Finset.range M, (R.F i) ^ (e i) := by
      rw [hms_prod]
      have hrange : ∏ i ∈ Finset.range M, (R.F i) ^ (e i) =
          ∏ i ∈ (Finset.range M).filter (fun i => R.F i ∈ S_Q), (R.F i) ^ pfOrd (R.F i) Q0 := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range M) (fun i => R.F i ∈ S_Q)]
        have h1 : ∏ i ∈ (Finset.range M).filter (fun i => R.F i ∈ S_Q), (R.F i) ^ (e i) =
            ∏ i ∈ (Finset.range M).filter (fun i => R.F i ∈ S_Q), (R.F i) ^ pfOrd (R.F i) Q0 :=
          Finset.prod_congr rfl fun i hi => by simp [e, (Finset.mem_filter.mp hi).2]
        have h2 : ∏ i ∈ (Finset.range M).filter (fun i => R.F i ∉ S_Q), (R.F i) ^ (e i) = 1 :=
          Finset.prod_eq_one fun i hi => by simp [e, (Finset.mem_filter.mp hi).2]
        rw [h1, h2, mul_one]
      rw [hrange]
      symm
      refine Finset.prod_bij (M := ℚ[X]) (fun i _ => R.F i) ?_ ?_ ?_ ?_
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i _ j _ hij; exact hF_inj hij
      · intro h hh
        refine ⟨idx ⟨h, hh⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, (hidx ⟨h, hh⟩).symm⟩
        · have hle : idx ⟨h, hh⟩ ≤ S_Q.attach.sup idx := Finset.le_sup (f := idx) (Finset.mem_attach _ _)
          omega
        · rw [← hidx ⟨h, hh⟩]; exact hh
      · intro _ _; rfl
    refine ⟨C c⁻¹ * P0, M, e, ?_⟩
    rw [hf_eq, hQ0_prod, hQ_eq, map_mul, map_mul]
    have hc' : ιQ (C c) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)
    have hcinv : ιQ (C c⁻¹) *
        ιQ (C c) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
    have hprod_ne : ιQ (∏ i ∈ Finset.range M, R.F i ^ e i) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (R.hF_monic i).ne_zero)
    rw [div_eq_div_iff (mul_ne_zero hc' hprod_ne) hprod_ne]
    calc ιQ P0 *
          ιQ (∏ i ∈ Finset.range M, R.F i ^ e i)
        = (ιQ (C c⁻¹) * ιQ (C c)) *
          ιQ P0 *
          ιQ (∏ i ∈ Finset.range M, R.F i ^ e i) := by rw [hcinv, one_mul]
      _ = ιQ (C c⁻¹) * ιQ P0 *
          (ιQ (C c) *
            ιQ (∏ i ∈ Finset.range M, R.F i ^ e i)) := by ring

/-- The `ℚ`-subalgebra `ℚT = { f ∈ RF ℚ | ∃ m > 0, m * f ∈ TR R T }`. -/
noncomputable def TQR (T : Subring (DR R)) : Subring (RF ℚ) where
  carrier := { f | ∃ m : ℕ, 0 < m ∧ (m : RF ℚ) * f ∈ TR R T }
  zero_mem' := ⟨1, one_pos, by simp⟩
  one_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := fun {f g} ⟨m1, hm1, hf⟩ ⟨m2, hm2, hg⟩ =>
    ⟨m1 * m2, Nat.mul_pos hm1 hm2, by
      have heq : ((m1 * m2 : ℕ) : RF ℚ) * (f + g) =
          (m2 : RF ℚ) * ((m1 : RF ℚ) * f) + (m1 : RF ℚ) * ((m2 : RF ℚ) * g) := by
        push_cast; ring
      rw [heq]
      exact (TR R T).add_mem ((TR R T).mul_mem (natCast_mem _ m2) hf)
        ((TR R T).mul_mem (natCast_mem _ m1) hg)⟩
  neg_mem' := fun {f} ⟨m, hm, hf⟩ =>
    ⟨m, hm, by rw [mul_neg]; exact (TR R T).neg_mem hf⟩
  mul_mem' := fun {f g} ⟨m1, hm1, hf⟩ ⟨m2, hm2, hg⟩ =>
    ⟨m1 * m2, Nat.mul_pos hm1 hm2, by
      have heq : ((m1 * m2 : ℕ) : RF ℚ) * (f * g) =
          ((m1 : RF ℚ) * f) * ((m2 : RF ℚ) * g) := by
        push_cast; ring
      rw [heq]
      exact (TR R T).mul_mem hf hg⟩

lemma ratCast_mem_TQSubring (T : Subring (DR R)) (q : ℚ) :
    algebraMap ℚ (RF ℚ) q ∈ TQR R T := by
  refine ⟨q.den, q.pos, ?_⟩
  have hq : (q.den : ℚ) * q = (q.num : ℚ) := by
    have h := Rat.num_div_den q
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    conv_lhs => arg 2; rw [← h]
    exact mul_div_cancel₀ _ hd
  have h1 : (q.den : RF ℚ) * algebraMap ℚ (RF ℚ) q = (q.num : RF ℚ) := by
    have := congrArg (algebraMap ℚ (RF ℚ)) hq
    simpa only [map_mul, map_natCast, map_intCast] using this
  rw [h1]
  exact intCast_mem (TR R T) q.num

lemma TR_le_TQR (T : Subring (DR R)) : TR R T ≤ TQR R T :=
  fun f hf => ⟨1, one_pos, by simpa using hf⟩

lemma TQSubring_le_BRing (T : Subring (DR R)) : TQR R T ≤ BR R := by
  rintro f ⟨m, hm, hmf⟩
  obtain ⟨hfD, _⟩ := (mem_TR_iff R T _).mp hmf
  have hm_ne : (m : RF ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hminv : ((((m : ℚ)⁻¹ : ℚ) : RF ℚ)) * (m : RF ℚ) = 1 := by
    rw [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel₀ hm_ne]
  have heq : f = (((m : ℚ)⁻¹ : ℚ) : RF ℚ) * ((m : RF ℚ) * f) := by
    rw [← mul_assoc, hminv, one_mul]
  rw [heq]
  exact (BR R).mul_mem (rat_mem_BR R (m : ℚ)⁻¹) hfD.1

/-- For any field `K` over `ℚ`, `BKR R K` is `K[t, {F_i⁻¹}] ⊆ RF K`. -/
noncomputable def BKR (K : Type*) [Field K] [Algebra ℚ K] : Subring (RF K) where
  carrier := { f | ∃ (P : K[X]) (M : ℕ) (e : ℕ → ℕ),
    f = ιP K P /
      ιP K (∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (e i)) }
  zero_mem' := ⟨0, 0, fun _ => 0, by simp⟩
  one_mem' := ⟨1, 0, fun _ => 0, by simp⟩
  add_mem' := fun {f g} ⟨P1, M1, e1, hf⟩ ⟨P2, M2, e2, hg⟩ => by
    let M := max M1 M2
    let e : ℕ → ℕ := fun i => (if i < M1 then e1 i else 0) + (if i < M2 then e2 i else 0)
    set Q1 := ∏ i ∈ Finset.range M1, ((R.F i).map (algebraMap ℚ K)) ^ (e1 i)
    set Q2 := ∏ i ∈ Finset.range M2, ((R.F i).map (algebraMap ℚ K)) ^ (e2 i)
    have hprod_eq : Q1 * Q2 = ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (e i) := by
      have h1 : Q1 = ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (if i < M1 then e1 i else 0) := by
        dsimp [Q1]
        rw [← Finset.prod_subset (Finset.range_mono (le_max_left M1 M2))]
        · exact Finset.prod_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.mp hi)]
        · intro i _ hnot; rw [if_neg (by simpa [Finset.mem_range] using hnot), pow_zero]
      have h2 : Q2 = ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (if i < M2 then e2 i else 0) := by
        dsimp [Q2]
        rw [← Finset.prod_subset (Finset.range_mono (le_max_right M1 M2))]
        · exact Finset.prod_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.mp hi)]
        · intro i _ hnot; rw [if_neg (by simpa [Finset.mem_range] using hnot), pow_zero]
      rw [h1, h2, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm
    have hQ1_ne : ιP K Q1 ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ ((R.hF_monic i).map (algebraMap ℚ K)).ne_zero)
    have hQ2_ne : ιP K Q2 ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ ((R.hF_monic i).map (algebraMap ℚ K)).ne_zero)
    refine ⟨P1 * Q2 + P2 * Q1, M, e, ?_⟩
    rw [hf, hg, ← hprod_eq, map_add, map_mul, map_mul, map_mul]
    field_simp [hQ1_ne, hQ2_ne]
  neg_mem' := fun {f} ⟨P, M, e, hf⟩ =>
    ⟨-P, M, e, by rw [hf, map_neg, neg_div]⟩
  mul_mem' := fun {f g} ⟨P1, M1, e1, hf⟩ ⟨P2, M2, e2, hg⟩ => by
    let M := max M1 M2
    let e : ℕ → ℕ := fun i => (if i < M1 then e1 i else 0) + (if i < M2 then e2 i else 0)
    let Q1 := ∏ i ∈ Finset.range M1, ((R.F i).map (algebraMap ℚ K)) ^ (e1 i)
    let Q2 := ∏ i ∈ Finset.range M2, ((R.F i).map (algebraMap ℚ K)) ^ (e2 i)
    have hprod_eq : Q1 * Q2 = ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (e i) := by
      have h1 : Q1 = ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (if i < M1 then e1 i else 0) := by
        dsimp [Q1]
        rw [← Finset.prod_subset (Finset.range_mono (le_max_left M1 M2))]
        · exact Finset.prod_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.mp hi)]
        · intro i _ hnot; rw [if_neg (by simpa [Finset.mem_range] using hnot), pow_zero]
      have h2 : Q2 = ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (if i < M2 then e2 i else 0) := by
        dsimp [Q2]
        rw [← Finset.prod_subset (Finset.range_mono (le_max_right M1 M2))]
        · exact Finset.prod_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.mp hi)]
        · intro i _ hnot; rw [if_neg (by simpa [Finset.mem_range] using hnot), pow_zero]
      rw [h1, h2, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm
    refine ⟨P1 * P2, M, e, ?_⟩
    rw [hf, hg, ← hprod_eq, map_mul, map_mul, div_mul_div_comm]

lemma poly_mem_BKR (K : Type*) [Field K] [Algebra ℚ K] (P : K[X]) :
    ιP K P ∈ BKR R K :=
  ⟨P, 0, fun _ => 0, by simp⟩

lemma const_mem_BKR (K : Type*) [Field K] [Algebra ℚ K] (c : K) :
    ιC K c ∈ BKR R K := by
  rw [IsScalarTower.algebraMap_apply K K[X] (RF K) c]
  exact poly_mem_BKR R K (C c)

lemma invF_mem_BKR (K : Type*) [Field K] [Algebra ℚ K] (i : ℕ) :
    (ιP K ((R.F i).map (algebraMap ℚ K)))⁻¹ ∈ BKR R K := by
  refine ⟨1, i + 1, fun j => if j = i then 1 else 0, ?_⟩
  have hprod : ∏ j ∈ Finset.range (i + 1), ((R.F j).map (algebraMap ℚ K)) ^ (if j = i then 1 else 0) =
      (R.F i).map (algebraMap ℚ K) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) h
  rw [hprod, map_one, one_div]

lemma emb_mem_BKR (K : Type*) [Field K] [Algebra ℚ K] {f : RF ℚ} (hf : f ∈ BR R) :
    embRF K f ∈ BKR R K := by
  obtain ⟨P, M, e, hfeq⟩ := BR_eq_div_F R hf
  refine ⟨P.map (algebraMap ℚ K), M, e, ?_⟩
  rw [hfeq, map_div₀, embRF_alg, embRF_alg, Polynomial.map_prod]
  congr 2
  exact Finset.prod_congr rfl fun i _ => Polynomial.map_pow _ _

lemma BKR_eval_hom (K : Type*) [Field K] [Algebra ℚ K] (γ : K)
    (hγ : ∀ i : ℕ, Polynomial.aeval γ (R.F i) ≠ 0) :
    ∃ ev : BKR R K →+* K,
      (∀ P : K[X], ev ⟨ιP K P, poly_mem_BKR R K P⟩ = P.eval γ) ∧
      (∀ c : K, ev ⟨ιC K c, const_mem_BKR R K c⟩ = c) ∧
      (∀ (P : K[X]) (M : ℕ) (e : ℕ → ℕ) (hmem : _),
        ev ⟨ιP K P /
            ιP K (∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (e i)),
            hmem⟩ =
          P.eval γ / (∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)).eval γ ^ (e i))) := by
  classical
  have hQ_ne : ∀ (M : ℕ) (e : ℕ → ℕ),
      (∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (e i)).eval γ ≠ 0 := fun M e => by
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [eval_pow, eval_map, ← aeval_def]
    exact pow_ne_zero _ (hγ i)
  have hwelldef : ∀ {P1 P2 : K[X]} {M1 M2 : ℕ} {e1 e2 : ℕ → ℕ},
      ιP K P1 /
        ιP K (∏ i ∈ Finset.range M1, ((R.F i).map (algebraMap ℚ K)) ^ (e1 i)) =
      ιP K P2 /
        ιP K (∏ i ∈ Finset.range M2, ((R.F i).map (algebraMap ℚ K)) ^ (e2 i)) →
      P1.eval γ / (∏ i ∈ Finset.range M1, ((R.F i).map (algebraMap ℚ K)) ^ (e1 i)).eval γ =
      P2.eval γ / (∏ i ∈ Finset.range M2, ((R.F i).map (algebraMap ℚ K)) ^ (e2 i)).eval γ := by
    intro P1 P2 M1 M2 e1 e2 heq
    set Q1 := ∏ i ∈ Finset.range M1, ((R.F i).map (algebraMap ℚ K)) ^ (e1 i)
    set Q2 := ∏ i ∈ Finset.range M2, ((R.F i).map (algebraMap ℚ K)) ^ (e2 i)
    have hQ1' : ιP K Q1 ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ ((R.hF_monic i).map (algebraMap ℚ K)).ne_zero)
    have hQ2' : ιP K Q2 ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ ((R.hF_monic i).map (algebraMap ℚ K)).ne_zero)
    have hcross : P1 * Q2 = P2 * Q1 := by
      apply RatFunc.algebraMap_injective K
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hQ1' hQ2').mp heq
    have hev := congrArg (Polynomial.eval γ) hcross
    rw [eval_mul, eval_mul] at hev
    exact (div_eq_div_iff (hQ_ne M1 e1) (hQ_ne M2 e2)).mpr hev
  let evFun : BKR R K → K := fun x =>
    let P := Classical.choose x.2
    let M := Classical.choose (Classical.choose_spec x.2)
    let e := Classical.choose (Classical.choose_spec (Classical.choose_spec x.2))
    P.eval γ / (∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (e i)).eval γ
  have hev_eq : ∀ (x : BKR R K) (P : K[X]) (M : ℕ) (e : ℕ → ℕ),
      x.1 = ιP K P /
        ιP K (∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (e i)) →
      evFun x = P.eval γ / (∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (e i)).eval γ := by
    intro x P M e hxeq
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec x.2))
    exact hwelldef (hspec.symm.trans hxeq)
  let ev : BKR R K →+* K := {
    toFun := evFun
    map_one' := by
      have h := hev_eq 1 1 0 (fun _ => 0) (by simp)
      simpa using h
    map_zero' := by
      have h := hev_eq 0 0 0 (fun _ => 0) (by simp)
      simpa using h
    map_mul' := fun x y => by
      obtain ⟨P1, M1, e1, hx⟩ := x.2
      obtain ⟨P2, M2, e2, hy⟩ := y.2
      let M := max M1 M2
      let e : ℕ → ℕ := fun i => (if i < M1 then e1 i else 0) + (if i < M2 then e2 i else 0)
      set Q1 := ∏ i ∈ Finset.range M1, ((R.F i).map (algebraMap ℚ K)) ^ (e1 i)
      set Q2 := ∏ i ∈ Finset.range M2, ((R.F i).map (algebraMap ℚ K)) ^ (e2 i)
      have hprod_eq : Q1 * Q2 = ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (e i) := by
        have h1 : Q1 = ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (if i < M1 then e1 i else 0) := by
          dsimp [Q1]
          rw [← Finset.prod_subset (Finset.range_mono (le_max_left M1 M2))]
          · exact Finset.prod_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.mp hi)]
          · intro i _ hnot; rw [if_neg (by simpa [Finset.mem_range] using hnot), pow_zero]
        have h2 : Q2 = ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (if i < M2 then e2 i else 0) := by
          dsimp [Q2]
          rw [← Finset.prod_subset (Finset.range_mono (le_max_right M1 M2))]
          · exact Finset.prod_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.mp hi)]
          · intro i _ hnot; rw [if_neg (by simpa [Finset.mem_range] using hnot), pow_zero]
        rw [h1, h2, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm
      rw [hev_eq x P1 M1 e1 hx, hev_eq y P2 M2 e2 hy,
          hev_eq (x * y) (P1 * P2) M e (by change x.1 * y.1 = _; rw [hx, hy, ← hprod_eq, map_mul, map_mul, div_mul_div_comm]),
          ← hprod_eq, eval_mul, eval_mul, div_mul_div_comm]
    map_add' := fun x y => by
      obtain ⟨P1, M1, e1, hx⟩ := x.2
      obtain ⟨P2, M2, e2, hy⟩ := y.2
      let M := max M1 M2
      let e : ℕ → ℕ := fun i => (if i < M1 then e1 i else 0) + (if i < M2 then e2 i else 0)
      set Q1 := ∏ i ∈ Finset.range M1, ((R.F i).map (algebraMap ℚ K)) ^ (e1 i)
      set Q2 := ∏ i ∈ Finset.range M2, ((R.F i).map (algebraMap ℚ K)) ^ (e2 i)
      have hprod_eq : Q1 * Q2 = ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (e i) := by
        have h1 : Q1 = ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (if i < M1 then e1 i else 0) := by
          dsimp [Q1]
          rw [← Finset.prod_subset (Finset.range_mono (le_max_left M1 M2))]
          · exact Finset.prod_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.mp hi)]
          · intro i _ hnot; rw [if_neg (by simpa [Finset.mem_range] using hnot), pow_zero]
        have h2 : Q2 = ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ K)) ^ (if i < M2 then e2 i else 0) := by
          dsimp [Q2]
          rw [← Finset.prod_subset (Finset.range_mono (le_max_right M1 M2))]
          · exact Finset.prod_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.mp hi)]
          · intro i _ hnot; rw [if_neg (by simpa [Finset.mem_range] using hnot), pow_zero]
        rw [h1, h2, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm
      have hQ1' : ιP K Q1 ≠ 0 :=
        RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
          pow_ne_zero _ ((R.hF_monic i).map (algebraMap ℚ K)).ne_zero)
      have hQ2' : ιP K Q2 ≠ 0 :=
        RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
          pow_ne_zero _ ((R.hF_monic i).map (algebraMap ℚ K)).ne_zero)
      rw [hev_eq x P1 M1 e1 hx, hev_eq y P2 M2 e2 hy,
          hev_eq (x + y) (P1 * Q2 + P2 * Q1) M e (by
            change x.1 + y.1 = _; rw [hx, hy, ← hprod_eq, map_add, map_mul, map_mul, map_mul]
            field_simp [hQ1', hQ2']),
          ← hprod_eq, eval_add, eval_mul, eval_mul, eval_mul]
      have h1 : Q1.eval γ ≠ 0 := hQ_ne M1 e1
      have h2 : Q2.eval γ ≠ 0 := hQ_ne M2 e2
      change (P1.eval γ * Q2.eval γ + P2.eval γ * Q1.eval γ) / (Q1.eval γ * Q2.eval γ) =
        P1.eval γ / Q1.eval γ + P2.eval γ / Q2.eval γ
      field_simp [h1, h2]
  }
  refine ⟨ev, fun P => ?_, fun c => ?_, fun P M e hmem => ?_⟩
  · have h := hev_eq ⟨ιP K P, poly_mem_BKR R K P⟩ P 0 (fun _ => 0) (by simp)
    simpa [ev] using h
  · have h := hev_eq ⟨ιC K c, const_mem_BKR R K c⟩ (C c) 0 (fun _ => 0) (by simp)
    simpa [ev] using h
  · have h := hev_eq ⟨_, hmem⟩ P M e rfl
    simpa [ev, eval_prod, eval_pow] using h

lemma invF_of_word (S : Subring (RF ℚ)) (hX : RatFunc.X ∈ S)
    (hQ : ∀ q : ℚ, algebraMap ℚ (RF ℚ) q ∈ S)
    {h i : ℕ} (hhi : h < i) (e : ETup i) (hw : wVal (UR R) i e ∈ S) :
    (ιQ (R.F h))⁻¹ ∈ S := by
  have hpoly_mem : ∀ P : ℚ[X], ιQ P ∈ S := fun P => by
    rw [as_sum_range_C_mul_X_pow P, map_sum]
    refine S.sum_mem fun n _ => ?_
    rw [map_mul, map_pow, ← RatFunc.X]
    have hc : ιQ (C (P.coeff n)) = algebraMap ℚ (RF ℚ) (P.coeff n) :=
      (IsScalarTower.algebraMap_apply ℚ ℚ[X] (RF ℚ) (P.coeff n)).symm
    rw [hc]
    exact S.mul_mem (hQ _) (S.pow_mem hX n)
  let H := HP R.F R.Kexp i e
  have hweq : wVal (UR R) i e =
      ιQ (R.F i ^ e.1.1) / ιQ H :=
    wVal_div_HP R.F R.Kexp i e (fun r _ => (R.hF_monic r).ne_zero) (R.hword_exp_pos i e)
  have hcop : IsCoprime (R.F i ^ e.1.1) H := by
    refine IsCoprime.pow_left (IsCoprime.prod_right fun r _ => IsCoprime.pow_right ?_)
    exact (R.hF_irr i).coprime_iff_not_dvd.mpr fun hdvd => by
      have hle := natDegree_le_of_dvd hdvd (R.hF_monic r.1).ne_zero
      have hlt := R.hF_deg_strictMono r.2
      dsimp only at hlt; omega
  obtain ⟨U, V, hUV⟩ := hcop
  have hH_ne : ιQ H ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (R.hF_monic r.1).ne_zero)
  have hinvH : (ιQ H)⁻¹ =
      ιQ U * wVal (UR R) i e +
      ιQ V := by
    have hUV_rat := congrArg (ιQ) hUV
    simp only [map_add, map_mul, map_one] at hUV_rat
    rw [hweq, mul_div_assoc']
    field_simp [hH_ne]
    rw [← hUV_rat]; ring
  have hinvH_mem : (ιQ H)⁻¹ ∈ S := by
    rw [hinvH]
    exact S.add_mem (S.mul_mem (hpoly_mem U) hw) (hpoly_mem V)
  have hFh_dvd_H : R.F h ∣ H := by
    let rh : Fin i := ⟨h, hhi⟩
    have hpos : 1 ≤ (wExp R.Kexp i e rh).toNat := by
      have := R.hword_exp_pos i e rh; omega
    have hd1 : R.F h ∣ (R.F rh.1) ^ (wExp R.Kexp i e rh).toNat :=
      dvd_pow_self (R.F h) (by omega)
    exact dvd_trans hd1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ rh))
  obtain ⟨Q', hQ'⟩ := hFh_dvd_H
  have hinvF : (ιQ (R.F h))⁻¹ =
      ιQ Q' * (ιQ H)⁻¹ := by
    have hFh_ne : ιQ (R.F h) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (R.hF_monic h).ne_zero
    rw [hQ', map_mul] at hH_ne ⊢
    have hQ'_ne : ιQ Q' ≠ 0 := right_ne_zero_of_mul hH_ne
    field_simp [hFh_ne, hQ'_ne]
  rw [hinvF]
  exact S.mul_mem (hpoly_mem Q') hinvH_mem

lemma BKR_algClosed_max (M_B : Ideal (BKR R (Qbar)))
    (hM : M_B.IsMaximal) :
    ∃ (lam : Qbar), (∀ i : ℕ, Polynomial.aeval lam (R.F i) ≠ 0) ∧
      ∀ ev : BKR R (Qbar) →+* Qbar,
        (∀ P : Polynomial (Qbar),
          ev ⟨ιP Qbar P,
              poly_mem_BKR R (Qbar) P⟩ = P.eval lam) →
        ∀ x ∈ M_B, ev x = 0 := by
  classical
  let k := Qbar
  let jPoly : k[X] →+* BKR R k := {
    toFun := fun P => ⟨ιP k P, poly_mem_BKR R k P⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
  }
  have hM_ne_bot : M_B ≠ ⊥ := by
    intro hbot
    have hXne : jPoly X ≠ 0 := by
      intro h0
      have h1 : ιP k X = 0 := congrArg Subtype.val h0
      exact X_ne_zero (RatFunc.algebraMap_injective k (by simpa using h1))
    have htop : Ideal.span {jPoly X} = ⊤ := by
      by_contra hne
      have h1 := hM.eq_of_le hne (by rw [hbot]; exact bot_le)
      have : jPoly X ∈ (⊥ : Ideal (BKR R k)) := by
        rw [← hbot, h1]; exact Ideal.subset_span (Set.mem_singleton _)
      exact hXne (Ideal.mem_bot.mp this)
    have h1mem : (1 : BKR R k) ∈ Ideal.span {jPoly X} := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1mem
    obtain ⟨y, hy⟩ := h1mem
    obtain ⟨P, M, e, hy_eq⟩ := y.2
    have hcross : X * P = ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ k)) ^ (e i) := by
      apply RatFunc.algebraMap_injective k
      have h1 : (1 : RF k) = ιP k X * y.1 := congrArg Subtype.val hy
      rw [hy_eq, mul_div_assoc', ← map_mul] at h1
      have hQ_ne : ιP k
          (∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ k)) ^ (e i)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
          pow_ne_zero _ ((R.hF_monic i).map (algebraMap ℚ k)).ne_zero)
      have h2 := (eq_div_iff hQ_ne).mp h1
      simpa using h2.symm
    have hev0 := congrArg (Polynomial.eval 0) hcross
    simp only [eval_mul, eval_X, zero_mul, eval_prod, eval_pow] at hev0
    have hprod_ne0 : ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ k)).eval 0 ^ (e i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by
        rw [← coeff_zero_eq_eval_zero, coeff_map]
        exact (map_ne_zero_iff (algebraMap ℚ k) (algebraMap ℚ k).injective).mpr (R.hF_coeff0_ne i))
    exact hprod_ne0 hev0.symm
  let Pk : Ideal k[X] := M_B.comap jPoly
  have hPk_prime : Pk.IsPrime := hM.isPrime.comap jPoly
  have hPk_ne_bot : Pk ≠ ⊥ := by
    intro hbot
    apply hM_ne_bot
    rw [eq_bot_iff]
    intro f hf
    rw [Ideal.mem_bot]
    obtain ⟨P, M, e, hfeq⟩ := f.2
    set Q := ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ k)) ^ (e i)
    have hQ_ne : ιP k Q ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ ((R.hF_monic i).map (algebraMap ℚ k)).ne_zero)
    have hP_in : P ∈ Pk := by
      change jPoly P ∈ M_B
      have heq : jPoly P = jPoly Q * f := by
        apply Subtype.ext; change ιP k P = ιP k Q * f.1
        rw [hfeq, mul_div_cancel₀ _ hQ_ne]
      rw [heq]; exact M_B.mul_mem_left _ hf
    rw [hbot, Ideal.mem_bot] at hP_in
    apply Subtype.ext; change f.1 = 0; rw [hfeq, hP_in, map_zero, zero_div]
  obtain ⟨G, hG_span⟩ := IsPrincipalIdealRing.principal Pk
  have hG_ne0 : G ≠ 0 := fun h0 => hPk_ne_bot (by rw [hG_span, h0]; simp)
  have hG_prime : Prime G := by
    have hsp : (Ideal.span ({G} : Set k[X])).IsPrime := by
      have h : Ideal.span ({G} : Set k[X]) = Pk := hG_span.symm
      rw [h]; exact hPk_prime
    exact (Ideal.span_singleton_prime hG_ne0).mp hsp
  have hG_deg : G.degree ≠ 0 := by
    intro hd0
    have hG_eq := eq_C_of_degree_eq_zero hd0
    have hc0 : G.coeff 0 ≠ 0 := fun h0 => hG_ne0 (by rw [hG_eq, h0, map_zero])
    exact hG_prime.not_isUnit (by rw [hG_eq]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root G hG_deg
  have hXdvd : X - C lam ∣ G := dvd_iff_isRoot.mpr hlam
  obtain ⟨U, hGU⟩ := hXdvd
  have hU_unit : IsUnit U := by
    rcases hG_prime.irreducible.2 hGU with hX | hU
    · exfalso
      have hdeg := natDegree_eq_zero_of_isUnit hX
      simp at hdeg
    · exact hU
  have hPk_eq : Pk = Ideal.span {X - C lam} := by
    rw [hG_span, hGU]
    exact Ideal.span_singleton_mul_right_unit hU_unit (X - C lam)
  have hlam_ret : ∀ i : ℕ, Polynomial.aeval lam (R.F i) ≠ 0 := by
    intro i h0
    have hroot : ((R.F i).map (algebraMap ℚ k)).IsRoot lam := by
      simpa [Polynomial.IsRoot, aeval_def, eval_map] using h0
    have hdvd : X - C lam ∣ (R.F i).map (algebraMap ℚ k) := dvd_iff_isRoot.mpr hroot
    have hmem : (R.F i).map (algebraMap ℚ k) ∈ Pk := by
      rw [hPk_eq, Ideal.mem_span_singleton]; exact hdvd
    have h1mem : (1 : BKR R k) ∈ M_B := by
      have heq : (1 : BKR R k) =
          ⟨(ιP k ((R.F i).map (algebraMap ℚ k)))⁻¹,
            invF_mem_BKR R k i⟩ * jPoly ((R.F i).map (algebraMap ℚ k)) := by
        apply Subtype.ext
        change (1 : RF k) = (ιP k ((R.F i).map (algebraMap ℚ k)))⁻¹ *
          ιP k ((R.F i).map (algebraMap ℚ k))
        rw [inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero ((R.hF_monic i).map (algebraMap ℚ k)).ne_zero)]
      rw [heq]; exact M_B.mul_mem_left _ hmem
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M_B h1mem isUnit_one)
  refine ⟨lam, hlam_ret, fun ev hev x hx => ?_⟩
  obtain ⟨P, M, e, hxeq⟩ := x.2
  set Q := ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ k)) ^ (e i)
  have hQ_ne : ιP k Q ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ ((R.hF_monic i).map (algebraMap ℚ k)).ne_zero)
  have hP_in : P ∈ Pk := by
    change jPoly P ∈ M_B
    have heq : jPoly P = jPoly Q * x := by
      apply Subtype.ext; change ιP k P = ιP k Q * x.1
      rw [hxeq, mul_div_cancel₀ _ hQ_ne]
    rw [heq]; exact M_B.mul_mem_left _ hx
  rw [hPk_eq, Ideal.mem_span_singleton] at hP_in
  have hP_zero : P.eval lam = 0 := dvd_iff_isRoot.mp hP_in
  have hQx : jPoly Q * x = jPoly P := by
    apply Subtype.ext; change ιP k Q * x.1 = ιP k P
    rw [hxeq, mul_div_cancel₀ _ hQ_ne]
  have hev_Qx := congrArg ev hQx
  rw [map_mul] at hev_Qx
  change ev ⟨ιP k Q, poly_mem_BKR R k Q⟩ * ev x =
    ev ⟨ιP k P, poly_mem_BKR R k P⟩ at hev_Qx
  rw [hev Q, hev P, hP_zero] at hev_Qx
  have hQ_ev_ne : Q.eval lam ≠ 0 := by
    dsimp [Q]; rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [eval_pow, eval_map, ← aeval_def]
    exact pow_ne_zero _ (hlam_ret i)
  exact (mul_eq_zero.mp hev_Qx).resolve_left hQ_ev_ne

lemma BKR_ideal_uniq (I : Ideal (BKR R (Qbar)))
    (lam : Qbar) (hlam : ∀ i : ℕ, Polynomial.aeval lam (R.F i) ≠ 0)
    (ev_lam : BKR R (Qbar) →+* Qbar)
    (hev_lam : ∀ P : Polynomial (Qbar),
      ev_lam ⟨ιP Qbar P,
        poly_mem_BKR R (Qbar) P⟩ = P.eval lam)
    (hI_ne_bot : I ≠ ⊥)
    (huniq : ∀ (mu : Qbar), (∀ i : ℕ, Polynomial.aeval mu (R.F i) ≠ 0) →
      ∀ (ev_mu : BKR R (Qbar) →+* Qbar),
      (∀ P : Polynomial (Qbar),
        ev_mu ⟨ιP Qbar P,
          poly_mem_BKR R (Qbar) P⟩ = P.eval mu) →
      (∀ b ∈ I, ev_mu b = 0) → mu = lam)
    (hsimple : ∃ P : Polynomial (Qbar),
      ⟨ιP Qbar P,
        poly_mem_BKR R (Qbar) P⟩ ∈ I ∧
      P.eval lam = 0 ∧ P.derivative.eval lam ≠ 0) :
    ∀ x : BKR R (Qbar), ev_lam x = 0 → x ∈ I := by
  classical
  let k := Qbar
  let jPoly : k[X] →+* BKR R k := {
    toFun := fun P => ⟨ιP k P, poly_mem_BKR R k P⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
  }
  let Ik : Ideal k[X] := I.comap jPoly
  obtain ⟨G, hG_span⟩ := IsPrincipalIdealRing.principal Ik
  have hG_ne0 : G ≠ 0 := by
    intro h0
    apply hI_ne_bot
    rw [eq_bot_iff]
    intro f hf
    rw [Ideal.mem_bot]
    obtain ⟨P, M, e, hfeq⟩ := f.2
    set Q := ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ k)) ^ (e i)
    have hQ_ne : ιP k Q ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ ((R.hF_monic i).map (algebraMap ℚ k)).ne_zero)
    have hP_in : P ∈ Ik := by
      change jPoly P ∈ I
      have heq : jPoly P = jPoly Q * f := by
        apply Subtype.ext; change ιP k P = ιP k Q * f.1
        rw [hfeq, mul_div_cancel₀ _ hQ_ne]
      rw [heq]; exact I.mul_mem_left _ hf
    rw [hG_span, h0] at hP_in
    have hP0 : P = 0 := by simpa using hP_in
    apply Subtype.ext; change f.1 = 0; rw [hfeq, hP0, map_zero, zero_div]
  have hfactor : ∀ F : k[X], F ≠ 0 → ∃ (c : k) (s : Multiset k),
      c ≠ 0 ∧ F = C c * (s.map fun r => X - C r).prod := by
    intro F
    induction hd : F.natDegree using Nat.strong_induction_on generalizing F with
    | h d ih =>
      intro hF0
      by_cases hd0 : d = 0
      · have hC := Polynomial.eq_C_of_natDegree_eq_zero (hd.trans hd0)
        refine ⟨F.coeff 0, 0, fun hc => hF0 (by rw [hC, hc, map_zero]), ?_⟩
        simpa using hC
      · have hdeg : F.degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree hF0, hd]; exact_mod_cast hd0
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_root F hdeg
        obtain ⟨Q, hFQ⟩ := dvd_iff_isRoot.mpr hr
        have hQ0 : Q ≠ 0 := fun h0 => hF0 (by rw [hFQ, h0, mul_zero])
        have hQdeg : Q.natDegree < d := by
          have h1 := natDegree_mul (X_sub_C_ne_zero r) hQ0
          rw [← hFQ, natDegree_X_sub_C, hd] at h1; omega
        obtain ⟨c, s, hc0, hQeq⟩ := ih Q.natDegree hQdeg Q rfl hQ0
        refine ⟨c, r ::ₘ s, hc0, ?_⟩
        rw [hFQ, hQeq, Multiset.map_cons, Multiset.prod_cons]; ring
  obtain ⟨cG, sG, hlc_ne, hG_eq⟩ := hfactor G hG_ne0
  have hroot_unit : ∀ r ∈ sG, r ≠ lam → IsUnit (jPoly (X - C r)) := by
    intro r hr hrne
    have hnot_ret : ¬ ∀ i : ℕ, Polynomial.aeval r (R.F i) ≠ 0 := by
      intro hret
      obtain ⟨ev_r, hev_r, _, _⟩ := BKR_eval_hom R k r hret
      apply hrne
      refine huniq r hret ev_r hev_r fun b hb => ?_
      obtain ⟨P, M, e, hbeq⟩ := b.2
      set Q := ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ k)) ^ (e i)
      have hQ_ne : ιP k Q ≠ 0 :=
        RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
          pow_ne_zero _ ((R.hF_monic i).map (algebraMap ℚ k)).ne_zero)
      have hQb : jPoly Q * b = jPoly P := by
        apply Subtype.ext; change ιP k Q * b.1 = ιP k P
        rw [hbeq, mul_div_cancel₀ _ hQ_ne]
      have hP_in : P ∈ Ik := by change jPoly P ∈ I; rw [← hQb]; exact I.mul_mem_left _ hb
      rw [hG_span, Ideal.mem_span_singleton] at hP_in
      obtain ⟨W, hPW⟩ := hP_in
      have hGr0 : G.eval r = 0 := by
        rw [hG_eq]
        obtain ⟨s', hs'⟩ := Multiset.exists_cons_of_mem hr
        rw [hs', Multiset.map_cons, Multiset.prod_cons]
        simp [eval_mul, eval_sub, eval_X, eval_C]
      have hPr0 : P.eval r = 0 := by rw [hPW, eval_mul, hGr0, zero_mul]
      have hevQb := congrArg ev_r hQb
      rw [map_mul] at hevQb
      change ev_r ⟨ιP k Q, poly_mem_BKR R k Q⟩ * ev_r b =
        ev_r ⟨ιP k P, poly_mem_BKR R k P⟩ at hevQb
      rw [hev_r Q, hev_r P, hPr0] at hevQb
      have hQr_ne : Q.eval r ≠ 0 := by
        dsimp [Q]; rw [eval_prod]
        refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
        rw [eval_pow, eval_map, ← aeval_def]
        exact pow_ne_zero _ (hret i)
      exact (mul_eq_zero.mp hevQb).resolve_left hQr_ne
    push Not at hnot_ret
    obtain ⟨i, hi⟩ := hnot_ret
    have hdvd : X - C r ∣ (R.F i).map (algebraMap ℚ k) :=
      dvd_iff_isRoot.mpr (by simpa [Polynomial.IsRoot, aeval_def, eval_map] using hi)
    obtain ⟨V, hFV⟩ := hdvd
    refine isUnit_iff_exists_inv.mpr ⟨jPoly V * ⟨(ιP k ((R.F i).map (algebraMap ℚ k)))⁻¹,
        invF_mem_BKR R k i⟩, ?_⟩
    apply Subtype.ext
    change ιP k (X - C r) *
      (ιP k V * (ιP k ((R.F i).map (algebraMap ℚ k)))⁻¹) = 1
    rw [← mul_assoc, ← map_mul, ← hFV,
        mul_inv_cancel₀ (RatFunc.algebraMap_ne_zero ((R.hF_monic i).map (algebraMap ℚ k)).ne_zero)]
  let m := sG.count lam
  have hm_le1 : m ≤ 1 := by
    obtain ⟨P, hPI, hP0, hP'ne⟩ := hsimple
    have hP_in : P ∈ Ik := hPI
    rw [hG_span, Ideal.mem_span_singleton] at hP_in
    obtain ⟨W, hPW⟩ := hP_in
    have hpow_dvd_prod : ∀ s : Multiset k, (X - C lam) ^ (s.count lam) ∣ (s.map fun r => X - C r).prod := by
      intro s
      induction s using Multiset.induction with
      | empty => simp
      | @cons a s' ih =>
        rw [Multiset.map_cons, Multiset.prod_cons]
        by_cases ha : a = lam
        · subst ha; rw [Multiset.count_cons_self, pow_succ']; exact mul_dvd_mul_left _ ih
        · rw [Multiset.count_cons_of_ne (Ne.symm ha)]; exact dvd_mul_of_dvd_right ih _
    have hpow_dvd_G : (X - C lam) ^ m ∣ G := by
      rw [hG_eq]; exact dvd_mul_of_dvd_right (hpow_dvd_prod sG) _
    by_contra hgt; push Not at hgt
    have hdvd2 : (X - C lam) ^ 2 ∣ P :=
      dvd_trans (pow_dvd_pow (X - C lam) (by omega)) (dvd_trans hpow_dvd_G ⟨W, hPW⟩)
    obtain ⟨Q', hPQ'⟩ := hdvd2
    have hd0 : P.derivative.eval lam = 0 := by
      rw [hPQ', derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]
      simp
    exact hP'ne hd0
  have hXlam_in : jPoly (X - C lam) ∈ I := by
    have hG_in : jPoly G ∈ I := by
      change G ∈ Ik; rw [hG_span]; exact Ideal.subset_span (Set.mem_singleton _)
    have hprod_unit : ∀ s : Multiset k, (∀ r ∈ s, r ≠ lam → IsUnit (jPoly (X - C r))) →
        ∃ u : (BKR R k)ˣ, jPoly (s.map fun r => X - C r).prod =
          (u : BKR R k) * jPoly (X - C lam) ^ (s.count lam) := by
      intro s
      induction s using Multiset.induction with
      | empty => intro _; exact ⟨1, by simp⟩
      | @cons a s' ih =>
        intro hru
        obtain ⟨u, hu⟩ := ih fun r hr => hru r (Multiset.mem_cons_of_mem hr)
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hu]
        by_cases ha : a = lam
        · subst ha
          rw [Multiset.count_cons_self, pow_succ]
          exact ⟨u, by ring⟩
        · rw [Multiset.count_cons_of_ne (Ne.symm ha)]
          obtain ⟨ua, hua⟩ := hru a (Multiset.mem_cons_self a s') ha
          refine ⟨ua * u, ?_⟩
          rw [Units.val_mul, hua]; ring
    obtain ⟨u, hu⟩ := hprod_unit sG hroot_unit
    have hlc_unit : IsUnit (jPoly (C cG)) := by
      refine isUnit_iff_exists_inv.mpr ⟨jPoly (C cG⁻¹), ?_⟩
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hlc_ne, map_one, map_one]
    obtain ⟨ulc, hulc⟩ := hlc_unit
    have hG_j : jPoly G = ((ulc * u : (BKR R k)ˣ) : BKR R k) * jPoly (X - C lam) ^ m := by
      conv_lhs => rw [hG_eq]
      rw [map_mul, ← hulc, hu, Units.val_mul, mul_assoc]
    have hpow_in : jPoly (X - C lam) ^ m ∈ I := by
      have heq : jPoly (X - C lam) ^ m = ((ulc * u)⁻¹ : (BKR R k)ˣ) * jPoly G := by
        rw [hG_j, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rw [heq]; exact I.mul_mem_left _ hG_in
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le1 with hm0 | hm1
    · rw [hm0, pow_zero] at hpow_in
      have hmul1 : jPoly (X - C lam) * 1 = jPoly (X - C lam) := mul_one _
      rw [← hmul1]; exact I.mul_mem_left (jPoly (X - C lam)) hpow_in
    · rw [hm1, pow_one] at hpow_in; exact hpow_in
  intro x hx0
  obtain ⟨P, M, e, hxeq⟩ := x.2
  set Q := ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ k)) ^ (e i)
  have hQ_ne : ιP k Q ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ ((R.hF_monic i).map (algebraMap ℚ k)).ne_zero)
  have hQx : jPoly Q * x = jPoly P := by
    apply Subtype.ext; change ιP k Q * x.1 = ιP k P
    rw [hxeq, mul_div_cancel₀ _ hQ_ne]
  have hP0 : P.eval lam = 0 := by
    have h1 := congrArg ev_lam hQx
    rw [map_mul, hx0, mul_zero] at h1
    change 0 = ev_lam ⟨ιP k P, poly_mem_BKR R k P⟩ at h1
    rw [hev_lam P] at h1
    exact h1.symm
  obtain ⟨W, hPW⟩ := dvd_iff_isRoot.mpr hP0
  have hP_in : jPoly P ∈ I := by
    rw [hPW, map_mul]; exact I.mul_mem_right (jPoly W) hXlam_in
  have hQinv : (ιP k Q)⁻¹ ∈ BKR R k := by
    refine ⟨1, M, e, by rw [map_one, one_div]⟩
  have hx_eq' : x = ⟨(ιP k Q)⁻¹, hQinv⟩ * jPoly P := by
    apply Subtype.ext
    change x.1 = (ιP k Q)⁻¹ * ιP k P
    rw [hxeq, div_eq_inv_mul]
  rw [hx_eq']
  exact I.mul_mem_left _ hP_in

/-- Proposition 6.2: If `T` contains arbitrarily late words `w_i`, then `ℚT = B`,
    and in particular `∃ m > 0, m * t ∈ T`. -/
lemma sub_rat_alg (T : Subring (DR R))
    (hwords : ∀ I : ℕ, ∃ i > I, ∃ e : ETup i, wVal (UR R) i e ∈ TR R T) :
    TQR R T = BR R ∧ ∃ m : ℕ, 0 < m ∧ (m : RF ℚ) * RatFunc.X ∈ TR R T := by
  classical
  let k := Qbar
  let Tk : Subring (RF k) :=
    (Algebra.adjoin k (embRF k '' (TQR R T : Set (RF ℚ)))).toSubring
  have hTk_le_Bk : Tk ≤ BKR R k := by
    intro x hx
    change x ∈ Algebra.adjoin k (embRF k '' (TQR R T : Set (RF ℚ))) at hx
    refine Algebra.adjoin_induction (hx := hx) ?_ ?_ ?_ ?_
    · rintro _ ⟨f, hf, rfl⟩
      exact emb_mem_BKR R k (TQSubring_le_BRing R T hf)
    · intro c; exact const_mem_BKR R k c
    · intro _ _ _ _ ha hb; exact (BKR R k).add_mem ha hb
    · intro _ _ _ _ ha hb; exact (BKR R k).mul_mem ha hb
  have hTk_const : ∀ c : k, ιC k c ∈ Tk := fun c =>
    Subalgebra.algebraMap_mem _ c
  have hTk_emb : ∀ f ∈ TQR R T, embRF k f ∈ Tk := fun f hf =>
    Algebra.subset_adjoin ⟨f, hf, rfl⟩
  obtain ⟨i0, hi0, e0, hw0_T⟩ := hwords 0
  have hw0_Q : wVal (UR R) i0 e0 ∈ TQR R T := TR_le_TQR R T hw0_T
  let w0 : RF k := embRF k (wVal (UR R) i0 e0)
  have hw0_Tk : w0 ∈ Tk := hTk_emb _ hw0_Q
  let P0k : k[X] := (R.F i0 ^ e0.1.1).map (algebraMap ℚ k)
  let H0k : k[X] := (HP R.F R.Kexp i0 e0).map (algebraMap ℚ k)
  have hP0_monic : P0k.Monic := ((R.hF_monic i0).pow e0.1.1).map (algebraMap ℚ k)
  have hP0_deg : P0k.natDegree = e0.1.1 * (R.F i0).natDegree := by
    dsimp [P0k]
    rw [natDegree_map_eq_of_injective (algebraMap ℚ k).injective,
        Polynomial.Monic.natDegree_pow (R.hF_monic i0)]
  have hH0_deg : H0k.natDegree < P0k.natDegree := by
    dsimp [H0k]
    rw [natDegree_map_eq_of_injective (algebraMap ℚ k).injective, hP0_deg]
    exact R.hword_deg_lt i0 e0
  set d0 : ℕ := P0k.natDegree
  have hXd0_rel : (RatFunc.X : RF k) ^ d0 =
      ∑ j ∈ Finset.range d0,
        (ιC k (H0k.coeff j) * w0 - ιC k (P0k.coeff j)) *
        (RatFunc.X : RF k) ^ j := by
    have hweq0 : wVal (UR R) i0 e0 =
        ιQ (R.F i0 ^ e0.1.1) /
        ιQ (HP R.F R.Kexp i0 e0) :=
      wVal_div_HP R.F R.Kexp i0 e0 (fun r _ => (R.hF_monic r).ne_zero) (R.hword_exp_pos i0 e0)
    have hmul0 : ιP k P0k =
        w0 * ιP k H0k := by
      have hH_ne : ιP k H0k ≠ 0 :=
        RatFunc.algebraMap_ne_zero (Polynomial.map_ne_zero_iff (algebraMap ℚ k).injective |>.mpr
          (Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (R.hF_monic r.1).ne_zero))
      have hw0' : w0 = ιP k P0k / ιP k H0k := by
        dsimp [w0, P0k, H0k]
        rw [hweq0, map_div₀, embRF_alg, embRF_alg]
      rw [hw0', div_mul_cancel₀ _ hH_ne]
    have hCk : ∀ a : k, ιP k (C a) = ιC k a :=
      fun a => (IsScalarTower.algebraMap_apply k k[X] (RF k) a).symm
    have hP0_sum : ιP k P0k =
        (RatFunc.X : RF k) ^ d0 +
        ∑ j ∈ Finset.range d0, ιC k (P0k.coeff j) * (RatFunc.X : RF k) ^ j := by
      conv_lhs => rw [as_sum_range_C_mul_X_pow P0k]
      rw [show P0k.natDegree = d0 from rfl, Finset.sum_range_succ, map_add, map_sum,
          map_mul, map_pow, ← RatFunc.X, show P0k.coeff d0 = 1 from hP0_monic.leadingCoeff,
          map_one, map_one, one_mul, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, ← RatFunc.X, hCk]
    have hH0_sum : ιP k H0k =
        ∑ j ∈ Finset.range d0, ιC k (H0k.coeff j) * (RatFunc.X : RF k) ^ j := by
      have hH_as : H0k = ∑ j ∈ Finset.range d0, C (H0k.coeff j) * X ^ j := by
        conv_lhs => rw [as_sum_range_C_mul_X_pow H0k]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_
        have hgt : H0k.natDegree < j := by simpa [Finset.mem_range] using hnot
        rw [coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
      conv_lhs => rw [hH_as]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, ← RatFunc.X, hCk]
    rw [hP0_sum, hH0_sum, Finset.mul_sum] at hmul0
    have hsub := eq_sub_of_add_eq hmul0
    rw [hsub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  let ι : Tk →+* BKR R k := Subring.inclusion hTk_le_Bk
  let : Algebra Tk (BKR R k) := ι.toAlgebra
  have hsmul_val : ∀ (a : Tk) (b : BKR R k), (a • b).1 = a.1 * b.1 := fun _ _ => rfl
  let Xb : BKR R k := ⟨RatFunc.X, by rw [RatFunc.X]; exact poly_mem_BKR R k X⟩
  let spanX : Submodule Tk (BKR R k) := Submodule.span Tk ((fun j : Fin d0 => Xb ^ j.1) '' Set.univ)
  have hXpow_mem : ∀ n : ℕ, Xb ^ n ∈ spanX := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < d0
      · exact Submodule.subset_span ⟨⟨n, hn⟩, Set.mem_univ _, rfl⟩
      · have hsplit : Xb ^ n = Xb ^ d0 * Xb ^ (n - d0) := by
          rw [← pow_add, show d0 + (n - d0) = n by omega]
        have hsum_eq : Xb ^ n = ∑ j : Fin d0,
            (⟨ιC k (H0k.coeff j.1) * w0 - ιC k (P0k.coeff j.1),
              Tk.sub_mem (Tk.mul_mem (hTk_const _) hw0_Tk) (hTk_const _)⟩ : Tk) • Xb ^ (j.1 + (n - d0)) := by
          apply Subtype.ext
          rw [hsplit]
          simp only [Subring.coe_mul, Subring.coe_pow, AddSubmonoidClass.coe_finsetSum, hsmul_val]
          change (RatFunc.X : RF k) ^ d0 * (RatFunc.X : RF k) ^ (n - d0) = _
          rw [hXd0_rel, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_add]; ring
        rw [hsum_eq]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (ih (j.1 + (n - d0)) (by omega))
  have hspan_mul : ∀ a ∈ spanX, ∀ b ∈ spanX, a * b ∈ spanX := by
    intro a ha
    refine Submodule.span_induction (hx := ha) ?_ ?_ ?_ ?_
    · rintro _ ⟨j, _, rfl⟩ b hb
      refine Submodule.span_induction (hx := hb) ?_ ?_ ?_ ?_
      · rintro _ ⟨m, _, rfl⟩
        rw [← pow_add]; exact hXpow_mem (j.1 + m.1)
      · rw [mul_zero]; exact spanX.zero_mem
      · intro x y _ _ hx hy; rw [mul_add]; exact spanX.add_mem hx hy
      · intro r x _ hx
        have : Xb ^ j.1 * (r • x) = r • (Xb ^ j.1 * x) := by
          apply Subtype.ext; simp only [Subring.coe_mul, hsmul_val]; ring
        rw [this]; exact spanX.smul_mem r hx
    · intro b _; rw [zero_mul]; exact spanX.zero_mem
    · intro x y _ _ hx hy b hb; rw [add_mul]; exact spanX.add_mem (hx b hb) (hy b hb)
    · intro r x _ hx b hb
      have : (r • x) * b = r • (x * b) := by
        apply Subtype.ext; simp only [Subring.coe_mul, hsmul_val]; ring
      rw [this]; exact spanX.smul_mem r (hx b hb)
  have hspan_one : (1 : BKR R k) ∈ spanX := by simpa using hXpow_mem 0
  have hspan_poly : ∀ P : k[X],
      (⟨ιP k P, poly_mem_BKR R k P⟩ : BKR R k) ∈ spanX := by
    intro P
    have heq : (⟨ιP k P, poly_mem_BKR R k P⟩ : BKR R k) =
        ∑ j ∈ Finset.range (P.natDegree + 1),
          (⟨ιC k (P.coeff j), hTk_const (P.coeff j)⟩ : Tk) • Xb ^ j := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, hsmul_val, Subring.coe_pow]
      conv_lhs => rw [as_sum_range_C_mul_X_pow P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hCk : ιP k (C (P.coeff j)) = ιC k (P.coeff j) :=
        (IsScalarTower.algebraMap_apply k k[X] (RF k) (P.coeff j)).symm
      rw [map_mul, map_pow, ← RatFunc.X, hCk]
    rw [heq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hXpow_mem j)
  have hspan_invF : ∀ h : ℕ,
      (⟨(ιP k ((R.F h).map (algebraMap ℚ k)))⁻¹,
        invF_mem_BKR R k h⟩ : BKR R k) ∈ spanX := by
    intro h
    obtain ⟨i, hi, e, hw⟩ := hwords h
    let S_pull : Subring (RF ℚ) := {
      carrier := { f | ∃ hf : embRF k f ∈ BKR R k, (⟨embRF k f, hf⟩ : BKR R k) ∈ spanX }
      zero_mem' := ⟨by rw [map_zero]; exact (BKR R k).zero_mem, by
        have : (⟨embRF k 0, by rw [map_zero]; exact (BKR R k).zero_mem⟩ : BKR R k) = 0 :=
          Subtype.ext (map_zero _)
        rw [this]; exact spanX.zero_mem⟩
      one_mem' := ⟨by rw [map_one]; exact (BKR R k).one_mem, by
        have : (⟨embRF k 1, by rw [map_one]; exact (BKR R k).one_mem⟩ : BKR R k) = 1 :=
          Subtype.ext (map_one _)
        rw [this]; exact hspan_one⟩
      add_mem' := fun {a b} ⟨haB, ha⟩ ⟨hbB, hb⟩ =>
        ⟨by rw [map_add]; exact (BKR R k).add_mem haB hbB, by
          have : (⟨embRF k (a + b), by rw [map_add]; exact (BKR R k).add_mem haB hbB⟩ : BKR R k) =
              ⟨embRF k a, haB⟩ + ⟨embRF k b, hbB⟩ := Subtype.ext (map_add _ _ _)
          rw [this]; exact spanX.add_mem ha hb⟩
      neg_mem' := fun {a} ⟨haB, ha⟩ =>
        ⟨by rw [map_neg]; exact (BKR R k).neg_mem haB, by
          have : (⟨embRF k (-a), by rw [map_neg]; exact (BKR R k).neg_mem haB⟩ : BKR R k) =
              -⟨embRF k a, haB⟩ := Subtype.ext (map_neg _ _)
          rw [this]; exact spanX.neg_mem ha⟩
      mul_mem' := fun {a b} ⟨haB, ha⟩ ⟨hbB, hb⟩ =>
        ⟨by rw [map_mul]; exact (BKR R k).mul_mem haB hbB, by
          have : (⟨embRF k (a * b), by rw [map_mul]; exact (BKR R k).mul_mem haB hbB⟩ : BKR R k) =
              ⟨embRF k a, haB⟩ * ⟨embRF k b, hbB⟩ := Subtype.ext (map_mul _ _ _)
          rw [this]; exact hspan_mul _ ha _ hb⟩
    }
    have hX_in : RatFunc.X ∈ S_pull :=
      ⟨by rw [embRF_X]; exact Xb.2, by
        have : (⟨embRF k RatFunc.X, by rw [embRF_X]; exact Xb.2⟩ : BKR R k) = Xb ^ 1 :=
          Subtype.ext (by simp [Xb, embRF_X])
        rw [this]; exact hXpow_mem 1⟩
    have hQ_in : ∀ q : ℚ, algebraMap ℚ (RF ℚ) q ∈ S_pull := fun q =>
      ⟨by rw [embRF_rat]; exact const_mem_BKR R k _, by
        have : (⟨embRF k (algebraMap ℚ (RF ℚ) q),
            by rw [embRF_rat]; exact const_mem_BKR R k _⟩ : BKR R k) =
            (⟨ιC k (algebraMap ℚ k q), hTk_const _⟩ : Tk) • (1 : BKR R k) := by
          apply Subtype.ext; change embRF k _ = ιC k (algebraMap ℚ k q) * (1 : RF k)
          rw [mul_one, embRF_rat]
        rw [this]; exact spanX.smul_mem _ hspan_one⟩
    have hw_in : wVal (UR R) i e ∈ S_pull :=
      ⟨hTk_le_Bk (hTk_emb _ (TR_le_TQR R T hw)), by
        have : (⟨embRF k (wVal (UR R) i e), hTk_le_Bk (hTk_emb _ (TR_le_TQR R T hw))⟩ : BKR R k) =
            (⟨embRF k (wVal (UR R) i e), hTk_emb _ (TR_le_TQR R T hw)⟩ : Tk) • (1 : BKR R k) := by
          apply Subtype.ext; change embRF k (wVal (UR R) i e) = embRF k (wVal (UR R) i e) * (1 : RF k)
          rw [mul_one]
        rw [this]; exact spanX.smul_mem _ hspan_one⟩
    obtain ⟨_, hmem⟩ := invF_of_word R S_pull hX_in hQ_in hi e hw_in
    convert hmem using 1
    apply Subtype.ext
    change _ = embRF k (ιQ (R.F h))⁻¹
    rw [map_inv₀, embRF_alg]
  have hspan_top : spanX = ⊤ := by
    rw [eq_top_iff]
    intro b _
    obtain ⟨P, M, e, hb⟩ := b.2
    have hpow_mem : ∀ i n : ℕ,
        (ιP k ((R.F i).map (algebraMap ℚ k)) ^ n)⁻¹ ∈ BKR R k := fun i n => by
      rw [← inv_pow]; exact (BKR R k).pow_mem (invF_mem_BKR R k i) n
    have hpow_invF : ∀ i n : ℕ,
        (⟨(ιP k ((R.F i).map (algebraMap ℚ k)) ^ n)⁻¹, hpow_mem i n⟩ :
          BKR R k) ∈ spanX := by
      intro i n
      induction n with
      | zero =>
        convert hspan_one using 1
        apply Subtype.ext; simp
      | succ r ih =>
        have heq : (⟨(ιP k ((R.F i).map (algebraMap ℚ k)) ^ (r + 1))⁻¹,
            hpow_mem i (r + 1)⟩ : BKR R k) =
            ⟨(ιP k ((R.F i).map (algebraMap ℚ k)) ^ r)⁻¹, hpow_mem i r⟩ *
            ⟨(ιP k ((R.F i).map (algebraMap ℚ k)))⁻¹, invF_mem_BKR R k i⟩ := by
          apply Subtype.ext
          change (ιP k ((R.F i).map (algebraMap ℚ k)) ^ (r + 1))⁻¹ =
            (ιP k ((R.F i).map (algebraMap ℚ k)) ^ r)⁻¹ *
            (ιP k ((R.F i).map (algebraMap ℚ k)))⁻¹
          rw [pow_succ, mul_inv]
        rw [heq]; exact hspan_mul _ ih _ (hspan_invF i)
    have hprod_inv : ∀ s : Finset ℕ,
        ∃ hmem : (ιP k (∏ i ∈ s, ((R.F i).map (algebraMap ℚ k)) ^ (e i)))⁻¹ ∈ BKR R k,
          (⟨_, hmem⟩ : BKR R k) ∈ spanX := by
      intro s
      induction s using Finset.induction with
      | empty =>
        refine ⟨by simp, ?_⟩
        have : (⟨(ιP k (∏ i ∈ (∅ : Finset ℕ), ((R.F i).map (algebraMap ℚ k)) ^ (e i)))⁻¹,
            by simp⟩ : BKR R k) = 1 := Subtype.ext (by simp)
        rw [this]; exact hspan_one
      | @insert a t ha ih =>
        obtain ⟨ht_mem, ht_span⟩ := ih
        have ha_mem : (ιP k (((R.F a).map (algebraMap ℚ k)) ^ (e a)))⁻¹ ∈ BKR R k := by
          rw [map_pow, ← inv_pow]; exact (BKR R k).pow_mem (invF_mem_BKR R k a) (e a)
        have hmul_eq : (ιP k (∏ i ∈ insert a t, ((R.F i).map (algebraMap ℚ k)) ^ (e i)))⁻¹ =
            (ιP k (((R.F a).map (algebraMap ℚ k)) ^ (e a)))⁻¹ *
            (ιP k (∏ i ∈ t, ((R.F i).map (algebraMap ℚ k)) ^ (e i)))⁻¹ := by
          rw [Finset.prod_insert ha, map_mul, mul_inv]
        refine ⟨hmul_eq ▸ (BKR R k).mul_mem ha_mem ht_mem, ?_⟩
        have heq : (⟨_, hmul_eq ▸ (BKR R k).mul_mem ha_mem ht_mem⟩ : BKR R k) =
            ⟨_, ha_mem⟩ * ⟨_, ht_mem⟩ := Subtype.ext hmul_eq
        rw [heq]
        refine hspan_mul _ ?_ _ ht_span
        convert hpow_invF a (e a) using 1
        apply Subtype.ext; simp [map_pow]
    obtain ⟨hQinv_mem, hQinv_span⟩ := hprod_inv (Finset.range M)
    have hb_eq : b = ⟨ιP k P, poly_mem_BKR R k P⟩ * ⟨_, hQinv_mem⟩ := by
      apply Subtype.ext
      change b.1 = ιP k P * _
      rw [hb, div_eq_mul_inv]
    rw [hb_eq]
    exact hspan_mul _ (hspan_poly P) _ hQinv_span
  have hfg_Bk : (⊤ : Submodule Tk (BKR R k)).FG := by
    rw [← hspan_top]
    exact ⟨Finset.univ.image (fun j : Fin d0 => Xb ^ j.1), by simp [spanX, Finset.coe_image]⟩
  have : Module.Finite Tk (BKR R k) := ⟨hfg_Bk⟩
  have : Algebra.IsIntegral Tk (BKR R k) := Algebra.IsIntegral.of_finite Tk (BKR R k)
  have hTk_eq_Bk : Tk = BKR R k := by
    apply le_antisymm hTk_le_Bk
    intro b0 hb0
    by_contra hnot
    let rng : Submodule Tk (BKR R k) := LinearMap.range (Algebra.linearMap Tk (BKR R k))
    let Qmod := BKR R k ⧸ rng
    have hQ_fg : (⊤ : Submodule Tk Qmod).FG := by
      have hmap : Submodule.map (Submodule.mkQ rng) (⊤ : Submodule Tk (BKR R k)) = ⊤ :=
        Submodule.map_top (Submodule.mkQ rng) ▸ Submodule.range_mkQ rng
      rw [← hmap]
      exact hfg_Bk.map _
    let J : Ideal Tk := Module.annihilator Tk Qmod
    have hJ_ne_top : J ≠ ⊤ := by
      intro htop
      have h1 : (1 : Tk) ∈ J := htop ▸ Submodule.mem_top
      have h0 : (1 : Tk) • (Submodule.mkQ rng ⟨b0, hb0⟩) = 0 := Module.mem_annihilator.mp h1 _
      rw [one_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      obtain ⟨t, ht⟩ := h0
      have hval : t.1 = b0 := congrArg Subtype.val ht
      exact hnot (hval ▸ t.2)
    obtain ⟨m, hm_max, hJm⟩ := Ideal.exists_le_maximal J hJ_ne_top
    have hker : RingHom.ker (algebraMap Tk (BKR R k)) ≤ m := by
      intro a ha
      rw [RingHom.mem_ker] at ha
      have ha0 : a = 0 := Subtype.ext (congrArg (fun z : BKR R k => z.1) ha)
      rw [ha0]; exact m.zero_mem
    obtain ⟨M_B, hMB_max, hMB_over⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := BKR R k) m hker
    obtain ⟨lam, hlam_ret, hMB_ev⟩ := BKR_algClosed_max R M_B hMB_max
    obtain ⟨ev_lam, hev_lam, hev_lam_c, _⟩ := BKR_eval_hom R k lam hlam_ret
    let I : Ideal (BKR R k) := Ideal.map (algebraMap Tk (BKR R k)) m
    have hI_le_MB : I ≤ M_B := by
      rw [Ideal.map_le_iff_le_comap, ← hMB_over]
    have hword_sub_in_m : ∀ (i : ℕ) (e : ETup i) (hw : wVal (UR R) i e ∈ TR R T),
        let wb : BKR R k := ⟨embRF k (wVal (UR R) i e), hTk_le_Bk (hTk_emb _ (TR_le_TQR R T hw))⟩
        (⟨wb.1 - ιC k (ev_lam wb),
          Tk.sub_mem (hTk_emb _ (TR_le_TQR R T hw)) (hTk_const _)⟩ : Tk) ∈ m := by
      intro i e hw
      dsimp only
      set wb : BKR R k := ⟨embRF k (wVal (UR R) i e), hTk_le_Bk (hTk_emb _ (TR_le_TQR R T hw))⟩
      rw [← hMB_over]
      change (⟨wb.1 - ιC k (ev_lam wb), _⟩ : BKR R k) ∈ M_B
      have hMB_eq_ker : M_B = RingHom.ker ev_lam := by
        refine hMB_max.eq_of_le (fun htop => ?_) (fun x hx => hMB_ev ev_lam hev_lam x hx)
        have h1 : (1 : BKR R k) ∈ RingHom.ker ev_lam := htop ▸ Submodule.mem_top
        rw [RingHom.mem_ker, map_one] at h1; exact one_ne_zero h1
      rw [hMB_eq_ker, RingHom.mem_ker]
      have hdiff : (⟨wb.1 - ιC k (ev_lam wb), _⟩ : BKR R k) =
          wb - ⟨ιC k (ev_lam wb), const_mem_BKR R k _⟩ := Subtype.ext rfl
      rw [hdiff, map_sub, hev_lam_c, sub_self]
    have hI_ne_bot : I ≠ ⊥ := by
      intro hbot
      have hmem : (algebraMap Tk (BKR R k))
          ⟨w0 - ιC k (ev_lam ⟨w0, hTk_le_Bk hw0_Tk⟩),
            Tk.sub_mem hw0_Tk (hTk_const _)⟩ ∈ I :=
        Ideal.mem_map_of_mem (algebraMap Tk (BKR R k)) (hword_sub_in_m i0 e0 hw0_T)
      rw [hbot, Ideal.mem_bot] at hmem
      have hval : w0 - ιC k (ev_lam ⟨w0, hTk_le_Bk hw0_Tk⟩) = 0 := congrArg Subtype.val hmem
      have hweq : w0 = ιC k (ev_lam ⟨w0, hTk_le_Bk hw0_Tk⟩) := sub_eq_zero.mp hval
      have hweq0 : wVal (UR R) i0 e0 =
          ιQ (R.F i0 ^ e0.1.1) /
          ιQ (HP R.F R.Kexp i0 e0) :=
        wVal_div_HP R.F R.Kexp i0 e0 (fun r _ => (R.hF_monic r).ne_zero) (R.hword_exp_pos i0 e0)
      have hH_ne : ιP k H0k ≠ 0 :=
        RatFunc.algebraMap_ne_zero (Polynomial.map_ne_zero_iff (algebraMap ℚ k).injective |>.mpr
          (Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (R.hF_monic r.1).ne_zero))
      have hP0_eq : P0k = C (ev_lam ⟨w0, hTk_le_Bk hw0_Tk⟩) * H0k := by
        apply RatFunc.algebraMap_injective k
        have hCk : ιP k (C (ev_lam ⟨w0, hTk_le_Bk hw0_Tk⟩)) =
            ιC k (ev_lam ⟨w0, hTk_le_Bk hw0_Tk⟩) :=
          (IsScalarTower.algebraMap_apply k k[X] (RF k) _).symm
        rw [map_mul, hCk, ← hweq]
        dsimp [w0, P0k, H0k]
        rw [hweq0, map_div₀, embRF_alg, embRF_alg, div_mul_cancel₀ _ hH_ne]
      have hdeg := congrArg Polynomial.natDegree hP0_eq
      have hle : (C (ev_lam ⟨w0, hTk_le_Bk hw0_Tk⟩) * H0k).natDegree ≤ H0k.natDegree := natDegree_C_mul_le _ _
      omega
    have huniq : ∀ (mu : k) (hmu : ∀ i : ℕ, Polynomial.aeval mu (R.F i) ≠ 0)
        (ev_mu : BKR R k →+* k),
        (∀ P : k[X], ev_mu ⟨ιP k P, poly_mem_BKR R k P⟩ = P.eval mu) →
        (∀ b ∈ I, ev_mu b = 0) → mu = lam := by
      intro mu hmu ev_mu hev_mu hI_mu
      by_contra hne
      obtain ⟨Isep, hIsep⟩ := R.hword_sep lam mu (Ne.symm hne) hlam_ret hmu
      obtain ⟨i, hi, e, hw⟩ := hwords Isep
      have hsep := hIsep i hi.le e
      have hmem_I := Ideal.mem_map_of_mem (algebraMap Tk (BKR R k)) (hword_sub_in_m i e hw)
      have h0 := hI_mu _ hmem_I
      set wb : BKR R k := ⟨embRF k (wVal (UR R) i e), hTk_le_Bk (hTk_emb _ (TR_le_TQR R T hw))⟩
      have hev_eq : ev_mu wb = ev_lam wb := by
        have hdiff : (algebraMap Tk (BKR R k))
            ⟨wb.1 - ιC k (ev_lam wb),
              Tk.sub_mem (hTk_emb _ (TR_le_TQR R T hw)) (hTk_const _)⟩ =
            wb - ⟨ιC k (ev_lam wb), const_mem_BKR R k _⟩ := Subtype.ext rfl
        rw [hdiff, map_sub] at h0
        have hc : ev_mu ⟨ιC k (ev_lam wb), const_mem_BKR R k _⟩ = ev_lam wb := by
          have : (⟨ιC k (ev_lam wb), const_mem_BKR R k _⟩ : BKR R k) =
              ⟨ιP k (C (ev_lam wb)), poly_mem_BKR R k _⟩ :=
            Subtype.ext (IsScalarTower.algebraMap_apply k k[X] (RF k) _)
          rw [this, hev_mu, eval_C]
        rw [hc] at h0; exact sub_eq_zero.mp h0
      have hweq : wVal (UR R) i e =
          ιQ (R.F i ^ e.1.1) /
          ιQ (HP R.F R.Kexp i e) :=
        wVal_div_HP R.F R.Kexp i e (fun r _ => (R.hF_monic r).ne_zero) (R.hword_exp_pos i e)
      set P := (R.F i ^ e.1.1).map (algebraMap ℚ k)
      set H := (HP R.F R.Kexp i e).map (algebraMap ℚ k)
      have hHw : ⟨ιP k H, poly_mem_BKR R k H⟩ * wb =
          ⟨ιP k P, poly_mem_BKR R k P⟩ := by
        apply Subtype.ext; change ιP k H * wb.1 = _
        have hHne : ιP k H ≠ 0 :=
          RatFunc.algebraMap_ne_zero (Polynomial.map_ne_zero_iff (algebraMap ℚ k).injective |>.mpr
            (Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (R.hF_monic r.1).ne_zero))
        dsimp [wb, P, H]
        rw [hweq, map_div₀, embRF_alg, embRF_alg, mul_div_cancel₀ _ hHne]
      have h1 := congrArg ev_lam hHw; rw [map_mul, hev_lam H, hev_lam P] at h1
      have h2 := congrArg ev_mu hHw; rw [map_mul, hev_mu H, hev_mu P, hev_eq] at h2
      have hcross : P.eval lam * H.eval mu = P.eval mu * H.eval lam := by
        rw [← h1, ← h2]; ring
      apply hsep
      simpa [P, H, aeval_def, eval_map] using hcross
    have hsimple : ∃ P : k[X],
        ⟨ιP k P, poly_mem_BKR R k P⟩ ∈ I ∧
        P.eval lam = 0 ∧ P.derivative.eval lam ≠ 0 := by
      obtain ⟨Id, hId⟩ := R.hword_deriv_ret lam hlam_ret
      obtain ⟨i, hi, e, hw⟩ := hwords Id
      have hderiv := hId i hi.le e
      set wb : BKR R k := ⟨embRF k (wVal (UR R) i e), hTk_le_Bk (hTk_emb _ (TR_le_TQR R T hw))⟩
      set P := (R.F i ^ e.1.1).map (algebraMap ℚ k)
      set H := (HP R.F R.Kexp i e).map (algebraMap ℚ k)
      have hweq : wVal (UR R) i e =
          ιQ (R.F i ^ e.1.1) /
          ιQ (HP R.F R.Kexp i e) :=
        wVal_div_HP R.F R.Kexp i e (fun r _ => (R.hF_monic r).ne_zero) (R.hword_exp_pos i e)
      have hHw : ⟨ιP k H, poly_mem_BKR R k H⟩ * wb =
          ⟨ιP k P, poly_mem_BKR R k P⟩ := by
        apply Subtype.ext; change ιP k H * wb.1 = _
        have hHne : ιP k H ≠ 0 :=
          RatFunc.algebraMap_ne_zero (Polynomial.map_ne_zero_iff (algebraMap ℚ k).injective |>.mpr
            (Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (R.hF_monic r.1).ne_zero))
        dsimp [wb, P, H]
        rw [hweq, map_div₀, embRF_alg, embRF_alg, mul_div_cancel₀ _ hHne]
      let Qp : k[X] := P - C (ev_lam wb) * H
      refine ⟨Qp, ?_, ?_, ?_⟩
      · have hmem_I := Ideal.mem_map_of_mem (algebraMap Tk (BKR R k)) (hword_sub_in_m i e hw)
        have hQp_eq : (⟨ιP k Qp, poly_mem_BKR R k Qp⟩ : BKR R k) =
            ⟨ιP k H, poly_mem_BKR R k H⟩ *
            (algebraMap Tk (BKR R k))
              ⟨wb.1 - ιC k (ev_lam wb),
                Tk.sub_mem (hTk_emb _ (TR_le_TQR R T hw)) (hTk_const _)⟩ := by
          apply Subtype.ext
          change ιP k Qp = _
          have h1 : ιP k H * wb.1 = ιP k P :=
            congrArg Subtype.val hHw
          dsimp [Qp]
          have hCk : ιP k (C (ev_lam wb)) = ιC k (ev_lam wb) :=
            (IsScalarTower.algebraMap_apply k k[X] (RF k) (ev_lam wb)).symm
          rw [map_sub, map_mul, ← h1, hCk]
          change ιP k H * wb.1 -
            ιC k (ev_lam wb) * ιP k H =
            ιP k H * (wb.1 - ιC k (ev_lam wb))
          ring
        rw [hQp_eq]; exact I.mul_mem_left _ hmem_I
      · have h1 := congrArg ev_lam hHw; rw [map_mul, hev_lam H, hev_lam P] at h1
        dsimp [Qp]; simp [← h1, mul_comm]
      · intro hd0
        have h1 := congrArg ev_lam hHw; rw [map_mul, hev_lam H, hev_lam P] at h1
        have h2 : P.derivative.eval lam - ev_lam wb * H.derivative.eval lam = 0 := by
          simpa [Qp, derivative_sub, derivative_mul, derivative_C] using hd0
        have h3 : P.derivative.eval lam * H.eval lam - P.eval lam * H.derivative.eval lam = 0 := by
          have := congrArg (· * H.eval lam) h2
          rw [zero_mul, sub_mul, mul_assoc, mul_comm (H.derivative.eval lam) (H.eval lam), ← mul_assoc,
              mul_comm (ev_lam wb) (H.eval lam), h1] at this
          exact this
        apply hderiv
        have hP_d : P.derivative = (R.F i ^ e.1.1).derivative.map (algebraMap ℚ k) :=
          Polynomial.derivative_map (R.F i ^ e.1.1) (algebraMap ℚ k)
        have hH_d : H.derivative = (HP R.F R.Kexp i e).derivative.map (algebraMap ℚ k) :=
          Polynomial.derivative_map (HP R.F R.Kexp i e) (algebraMap ℚ k)
        rw [hP_d, hH_d] at h3
        simpa [P, H, aeval_def, eval_map] using h3
    have hker_le_I := BKR_ideal_uniq R I lam hlam_ret ev_lam hev_lam hI_ne_bot huniq hsimple
    have hle_smul : (⊤ : Submodule Tk Qmod) ≤ m • (⊤ : Submodule Tk Qmod) := by
      intro q _
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective rng q
      have hdiff_in : b - ⟨ιC k (ev_lam b), const_mem_BKR R k _⟩ ∈ I := by
        apply hker_le_I
        rw [map_sub, hev_lam_c, sub_self]
      have hmul_smul : ∀ (r : BKR R k) (x : BKR R k),
          x ∈ m • (⊤ : Submodule Tk (BKR R k)) →
          r * x ∈ m • (⊤ : Submodule Tk (BKR R k)) := by
        intro r x hx
        refine Submodule.smul_induction_on hx ?_ ?_
        · intro a ha y _
          have heq : r * (a • y) = a • (r * y) := by
            apply Subtype.ext; simp only [Subring.coe_mul, hsmul_val]; ring
          rw [heq]; exact Submodule.smul_mem_smul ha Submodule.mem_top
        · intro x1 x2 hx1 hx2
          rw [mul_add]; exact Submodule.add_mem _ hx1 hx2
      have hI_le_smul : ∀ x ∈ I, x ∈ m • (⊤ : Submodule Tk (BKR R k)) := by
        intro x hx
        refine Submodule.span_induction (hx := hx) ?_ ?_ ?_ ?_
        · rintro _ ⟨a, ha, rfl⟩
          have heq : (algebraMap Tk (BKR R k)) a = a • (1 : BKR R k) := by
            apply Subtype.ext; change a.1 = a.1 * (1 : RF k); rw [mul_one]
          rw [heq]; exact Submodule.smul_mem_smul ha Submodule.mem_top
        · exact Submodule.zero_mem _
        · intro _ _ _ _ ha hb; exact Submodule.add_mem _ ha hb
        · intro r _ _ ha; exact hmul_smul r _ ha
      have hmem_smul := hI_le_smul _ hdiff_in
      have hmk_eq : Submodule.mkQ rng b =
          Submodule.mkQ rng (b - ⟨ιC k (ev_lam b), const_mem_BKR R k _⟩) := by
        rw [map_sub]
        have hc0 : Submodule.mkQ rng ⟨ιC k (ev_lam b), const_mem_BKR R k _⟩ = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨⟨ιC k (ev_lam b), hTk_const _⟩, rfl⟩
        rw [hc0, sub_zero]
      rw [hmk_eq]
      refine Submodule.smul_induction_on hmem_smul ?_ ?_
      · intro a ha y _
        rw [map_smul]; exact Submodule.smul_mem_smul ha Submodule.mem_top
      · intro x1 x2 hx1 hx2
        rw [map_add]; exact Submodule.add_mem _ hx1 hx2
    obtain ⟨r, hr_sub, hr_ann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
      (⊤ : Submodule Tk Qmod) hQ_fg hle_smul
    have hr_in_J : r ∈ J := Module.mem_annihilator.mpr fun q => hr_ann q Submodule.mem_top
    have h1_in_m : (1 : Tk) ∈ m := by
      have : (1 : Tk) = r - (r - 1) := by ring
      rw [this]; exact m.sub_mem (hJm hr_in_J) hr_sub
    exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m h1_in_m isUnit_one)
  have hX_in_TQ : RatFunc.X ∈ TQR R T := by
    have hX_Tk : embRF k RatFunc.X ∈ Algebra.adjoin k (embRF k '' (TQR R T : Set (RF ℚ))) := by
      rw [embRF_X]
      change (RatFunc.X : RF k) ∈ Tk
      rw [hTk_eq_Bk, RatFunc.X]; exact poly_mem_BKR R k X
    let SpanSub : Subalgebra k (RF k) := {
      carrier := { z | ∃ (n : ℕ) (c : Fin n → k) (t : Fin n → RF ℚ),
        (∀ j, t j ∈ TQR R T) ∧ z = ∑ j : Fin n, ιC k (c j) * embRF k (t j) }
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
      one_mem' := ⟨1, fun _ => 1, fun _ => 1, fun _ => (TQR R T).one_mem, by simp⟩
      add_mem' := fun {a b} ⟨n1, c1, t1, ht1, ha⟩ ⟨n2, c2, t2, ht2, hb⟩ =>
        ⟨n1 + n2, Fin.append c1 c2, Fin.append t1 t2,
          fun j => Fin.addCases (fun j1 => by simpa using ht1 j1) (fun j2 => by simpa using ht2 j2) j,
          by rw [ha, hb, Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩
      mul_mem' := fun {a b} ⟨n1, c1, t1, ht1, ha⟩ ⟨n2, c2, t2, ht2, hb⟩ => by
        let e : Fin (n1 * n2) ≃ Fin n1 × Fin n2 := finProdFinEquiv.symm
        refine ⟨n1 * n2, fun j => c1 (e j).1 * c2 (e j).2, fun j => t1 (e j).1 * t2 (e j).2,
          fun j => (TQR R T).mul_mem (ht1 _) (ht2 _), ?_⟩
        rw [ha, hb, Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_mul]; ring
      algebraMap_mem' := fun c => ⟨1, fun _ => c, fun _ => 1, fun _ => (TQR R T).one_mem, by simp⟩
    }
    have hle_span : Algebra.adjoin k (embRF k '' (TQR R T : Set (RF ℚ))) ≤ SpanSub := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨1, fun _ => 1, fun _ => f, fun _ => hf, by simp⟩
    obtain ⟨n, c, t, ht_mem, hX_comb⟩ := hle_span hX_Tk
    let S1 : Submodule ℚ k := Submodule.span ℚ {(1 : k)}
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl S1
    let f0 : S1 →ₗ[ℚ] ℚ := (LinearEquiv.toSpanNonzeroSingleton ℚ k (1 : k) one_ne_zero).symm.toLinearMap
    let φ : k →ₗ[ℚ] ℚ := f0.comp (Submodule.projectionOnto S1 W hW)
    have hφ1 : φ 1 = 1 := by
      have hmem : (1 : k) ∈ S1 := Submodule.subset_span (Set.mem_singleton _)
      have hproj : Submodule.projectionOnto S1 W hW (1 : k) = ⟨1, hmem⟩ :=
        Submodule.projectionOnto_apply_left hW ⟨1, hmem⟩
      dsimp [φ]; rw [hproj]
      exact (LinearEquiv.toSpanNonzeroSingleton ℚ k (1 : k) one_ne_zero).symm_apply_eq.mpr (by ext; simp)
    let D : ℚ[X] := ∏ j : Fin n, (t j).denom
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero (t j)
    let P : Fin n → ℚ[X] := fun j => (t j).num * ∏ r ∈ Finset.univ.erase j, (t r).denom
    have hDt : ∀ j : Fin n, ιQ D * t j =
        ιQ (P j) := fun j => by
      have hDsplit : D = (t j).denom * ∏ r ∈ Finset.univ.erase j, (t r).denom :=
        (Finset.mul_prod_erase Finset.univ (fun r => (t r).denom) (Finset.mem_univ j)).symm
      have hdj : ιQ (t j).denom ≠ 0 :=
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (t j))
      have hPj : ιQ (P j) =
          ιQ (t j).num *
          ιQ (∏ r ∈ Finset.univ.erase j, (t r).denom) := by
        dsimp [P]; rw [map_mul]
      conv_lhs => rw [hDsplit]; arg 2; rw [← RatFunc.num_div_denom (t j)]
      rw [map_mul, hPj]; field_simp [hdj]
    have hpoly_eq : (D * X).map (algebraMap ℚ k) = ∑ j : Fin n, C (c j) * (P j).map (algebraMap ℚ k) := by
      apply RatFunc.algebraMap_injective k
      rw [map_sum, ← embRF_alg k (D * X), map_mul, ← RatFunc.X, map_mul, hX_comb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hCk : ιP k (C (c j)) = ιC k (c j) :=
        (IsScalarTower.algebraMap_apply k k[X] (RF k) (c j)).symm
      rw [map_mul, hCk, ← embRF_alg k (P j), ← hDt j, map_mul]
      ring
    have hpoly_Q : D * X = ∑ j : Fin n, C (φ (c j)) * P j := by
      ext d
      rw [finsetSum_coeff]
      have hd := congrArg (fun Q : k[X] => φ (Q.coeff d)) hpoly_eq
      rw [coeff_map, finsetSum_coeff, map_sum] at hd
      have hlhs : φ (algebraMap ℚ k ((D * X).coeff d)) = (D * X).coeff d := by
        have : algebraMap ℚ k ((D * X).coeff d) = ((D * X).coeff d) • (1 : k) := by
          rw [Algebra.smul_def, mul_one]
        rw [this, map_smul, hφ1, smul_eq_mul, mul_one]
      rw [hlhs] at hd
      rw [hd]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff_C_mul, coeff_C_mul, coeff_map]
      have hsmul : c j * algebraMap ℚ k ((P j).coeff d) = ((P j).coeff d) • c j := by
        rw [Algebra.smul_def, mul_comm]
      rw [hsmul, map_smul, smul_eq_mul, mul_comm]
    have hX_eq : RatFunc.X = ∑ j : Fin n, algebraMap ℚ (RF ℚ) (φ (c j)) * t j := by
      have hD_ne' : ιQ D ≠ 0 := RatFunc.algebraMap_ne_zero hD_ne
      apply mul_left_cancel₀ hD_ne'
      rw [Finset.mul_sum, RatFunc.X, ← map_mul, hpoly_Q, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hCQ : ιQ (C (φ (c j))) = algebraMap ℚ (RF ℚ) (φ (c j)) :=
        (IsScalarTower.algebraMap_apply ℚ ℚ[X] (RF ℚ) (φ (c j))).symm
      rw [map_mul, hCQ, ← hDt j]
      ring
    rw [hX_eq]
    exact (TQR R T).sum_mem fun j _ =>
      (TQR R T).mul_mem (ratCast_mem_TQSubring R T _) (ht_mem j)
  have hTQ_eq_B : TQR R T = BR R := by
    apply le_antisymm (TQSubring_le_BRing R T)
    intro f hf
    obtain ⟨P, M, e, hfeq⟩ := BR_eq_div_F R hf
    have hpoly_in : ∀ Q : ℚ[X], ιQ Q ∈ TQR R T := fun Q => by
      rw [as_sum_range_C_mul_X_pow Q, map_sum]
      refine (TQR R T).sum_mem fun j _ => ?_
      have hCQ : ιQ (C (Q.coeff j)) = algebraMap ℚ (RF ℚ) (Q.coeff j) :=
        (IsScalarTower.algebraMap_apply ℚ ℚ[X] (RF ℚ) (Q.coeff j)).symm
      rw [map_mul, map_pow, ← RatFunc.X, hCQ]
      exact (TQR R T).mul_mem (ratCast_mem_TQSubring R T _) ((TQR R T).pow_mem hX_in_TQ j)
    have hinvF_in : ∀ h : ℕ, (ιQ (R.F h))⁻¹ ∈ TQR R T := fun h => by
      obtain ⟨i, hi, e', hw⟩ := hwords h
      exact invF_of_word R (TQR R T) hX_in_TQ (ratCast_mem_TQSubring R T) hi e'
        (TR_le_TQR R T hw)
    rw [hfeq, div_eq_mul_inv, map_prod, ← Finset.prod_inv_distrib]
    refine (TQR R T).mul_mem (hpoly_in P) ((TQR R T).prod_mem fun i _ => ?_)
    rw [map_pow, ← inv_pow]
    exact (TQR R T).pow_mem (hinvF_in i) (e i)
  exact ⟨hTQ_eq_B, hX_in_TQ⟩

/-! ### Lemma 6.3: The local conductor `(T_p : B_p) = L_p B_p` -/

/-- `TpR R T p` is the `ℤ_[p.1]`-subalgebra of `RF ℚ_[p.1]` generated by `embRF '' TR R T`. -/
noncomputable def TpR (T : Subring (DR R)) (p : PNat) : Subring (RF ℚ_[p.1]) where
  carrier := { z | ∃ (n : ℕ) (c : Fin n → ℤ_[p.1]) (t : Fin n → RF ℚ),
    (∀ j, t j ∈ TR R T) ∧
    z = ∑ j : Fin n, ιC ℚ_[p.1] (c j : ℚ_[p.1]) * embRF ℚ_[p.1] (t j) }
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  one_mem' := ⟨1, fun _ => 1, fun _ => 1, fun _ => (TR R T).one_mem, by simp⟩
  add_mem' := fun {a b} ⟨n1, c1, t1, ht1, ha⟩ ⟨n2, c2, t2, ht2, hb⟩ =>
    ⟨n1 + n2, Fin.append c1 c2, Fin.append t1 t2,
      fun j => Fin.addCases (fun j1 => by simpa using ht1 j1) (fun j2 => by simpa using ht2 j2) j,
      by rw [ha, hb, Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩
  neg_mem' := fun {a} ⟨n, c, t, ht, ha⟩ =>
    ⟨n, fun j => -c j, t, ht, by
      rw [ha, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [PadicInt.coe_neg, map_neg]⟩
  mul_mem' := fun {a b} ⟨n1, c1, t1, ht1, ha⟩ ⟨n2, c2, t2, ht2, hb⟩ => by
    let e : Fin (n1 * n2) ≃ Fin n1 × Fin n2 := finProdFinEquiv.symm
    refine ⟨n1 * n2, fun j => c1 (e j).1 * c2 (e j).2, fun j => t1 (e j).1 * t2 (e j).2,
      fun j => (TR R T).mul_mem (ht1 _) (ht2 _), ?_⟩
    rw [ha, hb, Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PadicInt.coe_mul, map_mul, map_mul]; ring

lemma zp_mem_TpR (T : Subring (DR R)) (p : PNat) (z : ℤ_[p.1]) :
    ιC ℚ_[p.1] (z : ℚ_[p.1]) ∈ TpR R T p :=
  ⟨1, fun _ => z, fun _ => 1, fun _ => (TR R T).one_mem, by simp⟩

lemma emb_mem_TpR (T : Subring (DR R)) (p : PNat) {t : RF ℚ} (ht : t ∈ TR R T) :
    embRF ℚ_[p.1] t ∈ TpR R T p :=
  ⟨1, fun _ => 1, fun _ => t, fun _ => ht, by simp⟩

lemma TpR_le_BKR (T : Subring (DR R)) (p : PNat) :
    TpR R T p ≤ BKR R ℚ_[p.1] := by
  rintro z ⟨n, c, t, ht, rfl⟩
  refine (BKR R ℚ_[p.1]).sum_mem fun j _ => (BKR R ℚ_[p.1]).mul_mem (const_mem_BKR R ℚ_[p.1] _) ?_
  obtain ⟨htD, _⟩ := (mem_TR_iff R T (t j)).mp (ht j)
  exact emb_mem_BKR R ℚ_[p.1] htD.1

lemma exists_ppow_TpR (T : Subring (DR R)) (p : PNat)
    (hTQ_eq_B : TQR R T = BR R) (b : BKR R ℚ_[p.1]) :
    ∃ k : ℕ, ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ k) * b.1 ∈ TpR R T p := by
  have hemb_clear : ∀ f ∈ BR R, ∃ k : ℕ,
      ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ k) * embRF ℚ_[p.1] f ∈ TpR R T p := by
    intro f hf
    rw [← hTQ_eq_B] at hf
    obtain ⟨r, hr_pos, hrf⟩ := hf
    let v := padicValNat p.1 r
    have hpow_dvd : p.1 ^ v ∣ r := pow_padicValNat_dvd
    obtain ⟨r', hr'⟩ := hpow_dvd
    have hr'_pos : 0 < r' := by
      by_contra h0; push Not at h0
      have : r' = 0 := by omega
      rw [this, mul_zero] at hr'; omega
    have hnd : ¬ p.1 ∣ r' := by
      intro hd
      have hd1 : p.1 ^ (v + 1) ∣ r := by
        obtain ⟨q, rfl⟩ := hd
        exact ⟨q, by rw [hr', pow_succ]; ring⟩
      have hle : v + 1 ≤ padicValNat p.1 r := (padicValNat_dvd_iff_le hr_pos.ne').mp hd1
      omega
    have hr'_norm : ‖(r' : ℚ_[p.1])‖ = 1 := pnorm_nat1 p hnd
    have hr'_ne : (r' : ℚ_[p.1]) ≠ 0 := Nat.cast_ne_zero.mpr hr'_pos.ne'
    let u : ℤ_[p.1] := ⟨(r' : ℚ_[p.1])⁻¹, by rw [norm_inv, hr'_norm, inv_one]⟩
    refine ⟨v, ?_⟩
    have heq : ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ v) * embRF ℚ_[p.1] f =
        ιC ℚ_[p.1] (u : ℚ_[p.1]) * embRF ℚ_[p.1] ((r : RF ℚ) * f) := by
      rw [map_mul, show (r : RF ℚ) = algebraMap ℚ (RF ℚ) (r : ℚ) by simp,
          embRF_rat, ← mul_assoc, ← map_mul]
      congr 2
      have : ((algebraMap ℚ ℚ_[p.1]) (r : ℚ)) = (p.1 : ℚ_[p.1]) ^ v * (r' : ℚ_[p.1]) := by
        rw [map_natCast, hr']; push_cast; rfl
      rw [this]; change (p.1 : ℚ_[p.1]) ^ v = (r' : ℚ_[p.1])⁻¹ * ((p.1 : ℚ_[p.1]) ^ v * (r' : ℚ_[p.1]))
      field_simp [hr'_ne]
    rw [heq]
    exact (TpR R T p).mul_mem (zp_mem_TpR R T p u) (emb_mem_TpR R T p hrf)
  obtain ⟨P, M, e, hb⟩ := b.2
  have hQ_in_B : (ιQ (∏ i ∈ Finset.range M, R.F i ^ e i))⁻¹ ∈ BR R := by
    have hprod_ne : ∏ i ∈ Finset.range M, R.F i ^ e i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (R.hF_monic i).ne_zero
    refine Or.inr fun h hh => ?_
    rw [pOrd_inv (RatFunc.algebraMap_ne_zero hprod_ne), pOrd_alg hprod_ne]
    have hord0 : pfOrd h (∏ i ∈ Finset.range M, R.F i ^ e i) = 0 := by
      have h1 : pOrd h (ιQ (∏ i ∈ Finset.range M, R.F i ^ e i)) = 0 := by
        rw [map_prod, polyOrd_finset_prod _ _ fun i _ => RatFunc.algebraMap_ne_zero (pow_ne_zero _ (R.hF_monic i).ne_zero)]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_pow, pOrd_pow (RatFunc.algebraMap_ne_zero (R.hF_monic i).ne_zero),
            pOrd_alg (R.hF_monic i).ne_zero, polyFactorOrd_F_eq_zero R hh i]; simp
      rw [pOrd_alg hprod_ne] at h1; exact Int.ofNat.inj h1
    rw [hord0]; norm_num
  obtain ⟨kQ, hkQ⟩ := hemb_clear _ hQ_in_B
  obtain ⟨kX, hkX⟩ := hemb_clear RatFunc.X (X_mem_BR R)
  have hcoeff_clear : ∀ c : ℚ_[p.1], ∃ k : ℕ, ‖(p.1 : ℚ_[p.1]) ^ k * c‖ ≤ 1 := fun c => by
    by_cases hc : c = 0
    · exact ⟨0, by simp [hc]⟩
    · refine ⟨(-c.valuation).toNat, ?_⟩
      rw [Padic.norm_le_one_iff_val_nonneg,
          Padic.valuation_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)) hc,
          Padic.valuation_pow, Padic.valuation_p]
      omega
  choose kc hkc using fun j : Fin (P.natDegree + 1) => hcoeff_clear (P.coeff j.1)
  let kC : ℕ := Finset.univ.sup kc
  let kP : ℕ := kC + P.natDegree * kX
  have hkP : ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ kP) *
      ιP ℚ_[p.1] P ∈ TpR R T p := by
    have hPeq : P = ∑ j ∈ Finset.range (P.natDegree + 1), C (P.coeff j) * X ^ j :=
      as_sum_range_C_mul_X_pow P
    rw [hPeq, map_sum, Finset.mul_sum]
    refine (TpR R T p).sum_mem fun j hj => ?_
    have hjlt : j < P.natDegree + 1 := Finset.mem_range.mp hj
    have hkc_le : kc ⟨j, hjlt⟩ ≤ kC :=
      Finset.le_sup (f := kc) (Finset.mem_univ (⟨j, hjlt⟩ : Fin (P.natDegree + 1)))
    have hnorm_c : ‖(p.1 : ℚ_[p.1]) ^ (kP - j * kX) * P.coeff j‖ ≤ 1 := by
      have hsplit : kP - j * kX = (kP - j * kX - kc ⟨j, hjlt⟩) + kc ⟨j, hjlt⟩ := by
        have : j * kX ≤ P.natDegree * kX := Nat.mul_le_mul_right kX (by omega)
        dsimp [kP]; omega
      rw [hsplit, pow_add, mul_assoc, norm_mul, norm_pow, Padic.norm_p]
      have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
      exact mul_le_one₀ (pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1).le) (norm_nonneg _) (hkc ⟨j, hjlt⟩)
    let zc : ℤ_[p.1] := ⟨(p.1 : ℚ_[p.1]) ^ (kP - j * kX) * P.coeff j, hnorm_c⟩
    have hCp : ιP ℚ_[p.1] (C (P.coeff j)) =
        ιC ℚ_[p.1] (P.coeff j) :=
      (IsScalarTower.algebraMap_apply ℚ_[p.1] ℚ_[p.1][X] (RF ℚ_[p.1]) _).symm
    have hterm_eq : ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ kP) *
        ιP ℚ_[p.1] (C (P.coeff j) * X ^ j) =
        ιC ℚ_[p.1] (zc : ℚ_[p.1]) *
        (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ kX) * embRF ℚ_[p.1] RatFunc.X) ^ j := by
      have hzc_val : (zc : ℚ_[p.1]) = (p.1 : ℚ_[p.1]) ^ (kP - j * kX) * P.coeff j := rfl
      rw [hzc_val, map_mul, map_pow (ιP ℚ_[p.1]),
          RatFunc.algebraMap_X, hCp, mul_pow, embRF_X, ← map_pow, ← pow_mul,
          ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2
      have hsum : (kP - j * kX) + kX * j = kP := by
        have : j * kX ≤ P.natDegree * kX := Nat.mul_le_mul_right kX (by omega)
        dsimp [kP]; rw [mul_comm kX j]; omega
      calc (p.1 : ℚ_[p.1]) ^ kP * P.coeff j
          = (p.1 : ℚ_[p.1]) ^ ((kP - j * kX) + kX * j) * P.coeff j := by rw [hsum]
        _ = (p.1 : ℚ_[p.1]) ^ (kP - j * kX) * P.coeff j * (p.1 : ℚ_[p.1]) ^ (kX * j) := by rw [pow_add]; ring
    rw [hterm_eq]
    exact (TpR R T p).mul_mem (zp_mem_TpR R T p zc) ((TpR R T p).pow_mem hkX j)
  refine ⟨kP + kQ, ?_⟩
  have hQ_emb : embRF ℚ_[p.1] (ιQ (∏ i ∈ Finset.range M, R.F i ^ e i))⁻¹ =
      (ιP ℚ_[p.1] (∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ ℚ_[p.1])) ^ e i))⁻¹ := by
    rw [map_inv₀, embRF_alg, Polynomial.map_prod]
    congr 2; exact Finset.prod_congr rfl fun i _ => Polynomial.map_pow _ _
  have hmul : ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ (kP + kQ)) * b.1 =
      (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ kP) * ιP ℚ_[p.1] P) *
      (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ kQ) *
        embRF ℚ_[p.1] (ιQ (∏ i ∈ Finset.range M, R.F i ^ e i))⁻¹) := by
    rw [hb, div_eq_mul_inv, hQ_emb, pow_add, map_mul]; ring
  rw [hmul]
  exact (TpR R T p).mul_mem hkP hkQ

noncomputable def jPolyQp (p : PNat) : ℚ_[p.1][X] →+* BKR R ℚ_[p.1] where
  toFun P := ⟨ιP ℚ_[p.1] P, poly_mem_BKR R ℚ_[p.1] P⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

lemma BKR_eval_emb_eq (p : PNat) {γ : ℚ_[p.1]} (hγ : ¬ IsAlgebraic ℚ γ)
    (ev : BKR R ℚ_[p.1] →+* ℚ_[p.1])
    (hev_div : ∀ (P : ℚ_[p.1][X]) (M : ℕ) (e : ℕ → ℕ)
      (hmem : ιP ℚ_[p.1] P / ιP ℚ_[p.1] (∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ ℚ_[p.1])) ^ e i) ∈ BKR R ℚ_[p.1]),
      ev ⟨_, hmem⟩ = P.eval γ / ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ ℚ_[p.1])).eval γ ^ e i)
    (f : RF ℚ) (hf : f ∈ BR R) :
    ev ⟨embRF ℚ_[p.1] f, emb_mem_BKR R ℚ_[p.1] hf⟩ = evRF γ hγ f := by
  obtain ⟨P, M, e, hfeq⟩ := BR_eq_div_F R hf
  have h1 : embRF ℚ_[p.1] f =
      ιP ℚ_[p.1] (P.map (algebraMap ℚ ℚ_[p.1])) /
      ιP ℚ_[p.1] (∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ ℚ_[p.1])) ^ e i) := by
    rw [hfeq, map_div₀, embRF_alg, embRF_alg, Polynomial.map_prod]
    congr 2; exact Finset.prod_congr rfl fun i _ => Polynomial.map_pow _ _
  have hmem1 : ιP ℚ_[p.1] (P.map (algebraMap ℚ ℚ_[p.1])) /
      ιP ℚ_[p.1] (∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ ℚ_[p.1])) ^ e i) ∈ BKR R ℚ_[p.1] :=
    ⟨P.map (algebraMap ℚ ℚ_[p.1]), M, e, rfl⟩
  have h2 : (⟨embRF ℚ_[p.1] f, emb_mem_BKR R ℚ_[p.1] hf⟩ : BKR R ℚ_[p.1]) = ⟨_, hmem1⟩ := Subtype.ext h1
  rw [h2, hev_div _ _ _ hmem1, hfeq, map_div₀, evRF_alg, evRF_alg, map_prod]
  congr 1
  · rw [aeval_def, eval_map]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, aeval_def, eval_map]

noncomputable def CpIdeal (T : Subring (DR R)) (hTQ_eq_B : TQR R T = BR R) (p : PNat) :
    Ideal (BKR R ℚ_[p.1]) where
  carrier := { b | ∀ k : ℕ, (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ k))⁻¹ * b.1 ∈ TpR R T p }
  zero_mem' k := by change _ * 0 ∈ _; rw [mul_zero]; exact (TpR R T p).zero_mem
  add_mem' {a b} ha hb k := by
    change _ * (a.1 + b.1) ∈ _; rw [mul_add]; exact (TpR R T p).add_mem (ha k) (hb k)
  smul_mem' a {b} hb k := by
    obtain ⟨d, hd⟩ := exists_ppow_TpR R T p hTQ_eq_B a
    change (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ k))⁻¹ * (a.1 * b.1) ∈ TpR R T p
    have heq : (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ k))⁻¹ * (a.1 * b.1) =
        (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ d) * a.1) *
        ((ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ (k + d)))⁻¹ * b.1) := by
      have hp_ne : ιC ℚ_[p.1] (p.1 : ℚ_[p.1]) ≠ 0 := by
        intro h0
        have h1 : (p.1 : ℚ_[p.1]) = 0 := (ιC ℚ_[p.1]).injective (by simpa using h0)
        exact Nat.cast_ne_zero.mpr p.2.ne_zero h1
      rw [pow_add, map_mul, map_pow, map_pow, mul_inv]
      have hpd : ιC ℚ_[p.1] (p.1 : ℚ_[p.1]) ^ d ≠ 0 := pow_ne_zero d hp_ne
      field_simp [hpd]
    rw [heq]; exact (TpR R T p).mul_mem hd (hb (k + d))

lemma CpIdeal_ev_zero (T : Subring (DR R)) (hTQ_eq_B : TQR R T = BR R) (p : PNat)
    (ev_α ev_β : BKR R ℚ_[p.1] →+* ℚ_[p.1])
    (hev_α_c : ∀ c : ℚ_[p.1], ev_α ⟨ιC ℚ_[p.1] c, const_mem_BKR R ℚ_[p.1] c⟩ = c)
    (hev_β_c : ∀ c : ℚ_[p.1], ev_β ⟨ιC ℚ_[p.1] c, const_mem_BKR R ℚ_[p.1] c⟩ = c)
    (hev_emb_α : ∀ (f : RF ℚ) (hf : f ∈ BR R),
      ev_α ⟨embRF ℚ_[p.1] f, emb_mem_BKR R ℚ_[p.1] hf⟩ = evRF (R.α p) (R.hα_trans p) f)
    (hev_emb_β : ∀ (f : RF ℚ) (hf : f ∈ BR R),
      ev_β ⟨embRF ℚ_[p.1] f, emb_mem_BKR R ℚ_[p.1] hf⟩ = evRF (R.β p) (R.hβ_trans p) f) :
    ∀ b ∈ CpIdeal R T hTQ_eq_B p, ev_α b = 0 ∧ ev_β b = 0 := by
  have hTp_norm : ∀ (x : RF ℚ_[p.1]) (hx : x ∈ TpR R T p),
      ‖ev_α ⟨x, TpR_le_BKR R T p hx⟩‖ ≤ 1 ∧ ‖ev_β ⟨x, TpR_le_BKR R T p hx⟩‖ ≤ 1 := by
    intro x hx
    obtain ⟨n, c, t, ht, rfl⟩ := hx
    have hsum_eq : (⟨∑ j : Fin n, ιC ℚ_[p.1] (c j : ℚ_[p.1]) * embRF ℚ_[p.1] (t j),
        TpR_le_BKR R T p ⟨n, c, t, ht, rfl⟩⟩ : BKR R ℚ_[p.1]) =
        ∑ j : Fin n, ⟨ιC ℚ_[p.1] (c j : ℚ_[p.1]), const_mem_BKR R ℚ_[p.1] _⟩ *
          ⟨embRF ℚ_[p.1] (t j), emb_mem_BKR R ℚ_[p.1] ((mem_TR_iff R T _).mp (ht j)).1.1⟩ := by
      apply Subtype.ext; simp [AddSubmonoidClass.coe_finsetSum]
    rw [hsum_eq, map_sum, map_sum]
    constructor
    · refine pnorm_sum_le _ _ zero_le_one fun j _ => ?_
      rw [map_mul, hev_α_c, hev_emb_α (t j) ((mem_TR_iff R T _).mp (ht j)).1.1, norm_mul]
      exact mul_le_one₀ (PadicInt.norm_le_one (c j)) (norm_nonneg _) (((mem_TR_iff R T _).mp (ht j)).1.2.1 p)
    · refine pnorm_sum_le _ _ zero_le_one fun j _ => ?_
      rw [map_mul, hev_β_c, hev_emb_β (t j) ((mem_TR_iff R T _).mp (ht j)).1.1, norm_mul]
      exact mul_le_one₀ (PadicInt.norm_le_one (c j)) (norm_nonneg _) (((mem_TR_iff R T _).mp (ht j)).1.2.2 p)
  intro b hb
  have hvanish : ∀ x : ℚ_[p.1], (∀ k : ℕ, ‖x‖ ≤ ((p.1 : ℝ)⁻¹) ^ k) → x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hne
    have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (p.1 : ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ hp1)
    have hev := (tendsto_order.mp htend).2 ‖x‖ hpos
    rw [Filter.eventually_atTop] at hev
    obtain ⟨k, hk⟩ := hev
    linarith [hx k, hk k le_rfl]
  have hnorm_k : ∀ k : ℕ, ‖ev_α b‖ ≤ ((p.1 : ℝ)⁻¹) ^ k ∧ ‖ev_β b‖ ≤ ((p.1 : ℝ)⁻¹) ^ k := fun k => by
    have hmem := hb k
    have h1 := hTp_norm _ hmem
    have hfact : (⟨(ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ k))⁻¹ * b.1,
        TpR_le_BKR R T p hmem⟩ : BKR R ℚ_[p.1]) =
        ⟨ιC ℚ_[p.1] (((p.1 : ℚ_[p.1]) ^ k)⁻¹), const_mem_BKR R ℚ_[p.1] _⟩ * b := by
      apply Subtype.ext
      change (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ k))⁻¹ * b.1 =
        ιC ℚ_[p.1] (((p.1 : ℚ_[p.1]) ^ k)⁻¹) * b.1
      rw [map_inv₀]
    rw [hfact, map_mul, map_mul, hev_α_c, hev_β_c, norm_mul, norm_mul, norm_inv, norm_pow, Padic.norm_p] at h1
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
    have hpinv_pos : 0 < ((p.1 : ℝ)⁻¹) ^ k := pow_pos (inv_pos.mpr hp_pos) k
    exact ⟨by simpa using (inv_mul_le_iff₀ hpinv_pos).mp h1.1,
           by simpa using (inv_mul_le_iff₀ hpinv_pos).mp h1.2⟩
  exact ⟨hvanish _ fun k => (hnorm_k k).1, hvanish _ fun k => (hnorm_k k).2⟩

lemma Lp_pow_mem_CpIdeal (T : Subring (DR R)) {Rexp : ℕ}
    (hwords : ∀ I : ℕ, ∃ i > I, ∃ e : ETup i, e.1.1 ≤ Rexp ∧ wVal (UR R) i e ∈ TR R T)
    (hTQ_eq_B : TQR R T = BR R)
    {m : ℕ} (hm : 0 < m) (hmX : (m : RF ℚ) * RatFunc.X ∈ TR R T) (p : PNat) :
    jPolyQp R p (((X - C (R.α p)) * (X - C (R.β p))) ^ Rexp) ∈ CpIdeal R T hTQ_eq_B p := by
  let s : ℕ := padicValNat p.1 m
  have hpsX_in_Tp : ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ s) * (RatFunc.X : RF ℚ_[p.1]) ∈ TpR R T p := by
    obtain ⟨m', hm'⟩ : p.1 ^ s ∣ m := pow_padicValNat_dvd
    have hm'_pos : 0 < m' := by
      by_contra h0; push Not at h0
      have : m' = 0 := by omega
      rw [this, mul_zero] at hm'; omega
    have hnd : ¬ p.1 ∣ m' := by
      intro hd; obtain ⟨q, rfl⟩ := hd
      have hle : s + 1 ≤ padicValNat p.1 m := (padicValNat_dvd_iff_le hm.ne').mp ⟨q, by rw [hm', pow_succ]; ring⟩
      omega
    have hm'_norm : ‖(m' : ℚ_[p.1])‖ = 1 := pnorm_nat1 p hnd
    have hm'_ne : (m' : ℚ_[p.1]) ≠ 0 := Nat.cast_ne_zero.mpr hm'_pos.ne'
    let u : ℤ_[p.1] := ⟨(m' : ℚ_[p.1])⁻¹, by rw [norm_inv, hm'_norm, inv_one]⟩
    have heq : ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ s) * (RatFunc.X : RF ℚ_[p.1]) =
        ιC ℚ_[p.1] (u : ℚ_[p.1]) * embRF ℚ_[p.1] ((m : RF ℚ) * RatFunc.X) := by
      rw [map_mul, embRF_X, show (m : RF ℚ) = algebraMap ℚ (RF ℚ) (m : ℚ) by simp,
          embRF_rat, ← mul_assoc, ← map_mul]
      congr 2
      have : (algebraMap ℚ ℚ_[p.1]) (m : ℚ) = (p.1 : ℚ_[p.1]) ^ s * (m' : ℚ_[p.1]) := by
        rw [map_natCast, hm']; push_cast; rfl
      rw [this]; change (p.1 : ℚ_[p.1]) ^ s = (m' : ℚ_[p.1])⁻¹ * ((p.1 : ℚ_[p.1]) ^ s * (m' : ℚ_[p.1]))
      field_simp [hm'_ne]
    rw [heq]
    exact (TpR R T p).mul_mem (zp_mem_TpR R T p u) (emb_mem_TpR R T p hmX)
  have hInAs_mem_Tp : ∀ P : ℚ_[p.1][X], InAs p s P → ιP ℚ_[p.1] P ∈ TpR R T p := by
    intro P hP
    rw [as_sum_range_C_mul_X_pow P, map_sum]
    refine (TpR R T p).sum_mem fun j _ => ?_
    have hpsj_ne : (p.1 : ℚ_[p.1]) ^ (s * j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)
    have hnorm_q : ‖P.coeff j / (p.1 : ℚ_[p.1]) ^ (s * j)‖ ≤ 1 := by
      rw [norm_div, norm_pow, Padic.norm_p]
      have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
      exact (div_le_one (pow_pos (inv_pos.mpr hp_pos) _)).mpr (hP j)
    let zc : ℤ_[p.1] := ⟨P.coeff j / (p.1 : ℚ_[p.1]) ^ (s * j), hnorm_q⟩
    have hCp : ιP ℚ_[p.1] (C (P.coeff j)) = ιC ℚ_[p.1] (P.coeff j) :=
      (IsScalarTower.algebraMap_apply ℚ_[p.1] ℚ_[p.1][X] (RF ℚ_[p.1]) _).symm
    have hterm : ιP ℚ_[p.1] (C (P.coeff j) * X ^ j) =
        ιC ℚ_[p.1] (zc : ℚ_[p.1]) *
        (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ s) * (RatFunc.X : RF ℚ_[p.1])) ^ j := by
      rw [map_mul, map_pow, ← RatFunc.X, hCp, mul_pow, ← map_pow, ← pow_mul, ← mul_assoc, ← map_mul]
      congr 2; dsimp [zc]; exact (div_mul_cancel₀ _ hpsj_ne).symm
    rw [hterm]
    exact (TpR R T p).mul_mem (zp_mem_TpR R T p zc) ((TpR R T p).pow_mem hpsX_in_Tp j)
  let Lp : ℚ_[p.1][X] := (X - C (R.α p)) * (X - C (R.β p))
  let g : ℚ_[p.1][X] := C ((p.1 : ℚ_[p.1]) ^ (2 * s)) * Lp
  have hg_in_Tp : ιP ℚ_[p.1] g ∈ TpR R T p :=
    hInAs_mem_Tp g (inAs_g p s (R.hα_norm p) (R.hβ_norm p))
  obtain ⟨I_As, hI_As⟩ := R.hword_div_As p s
  have hgR_in_Cp : jPolyQp R p (g ^ Rexp) ∈ CpIdeal R T hTQ_eq_B p := by
    intro k
    obtain ⟨i, hi, e, hea, hw⟩ := hwords (max k I_As)
    obtain ⟨u, v, hu, hv, hdiv_eq⟩ := hI_As i (le_trans (le_max_right _ _) hi.le) e
    have hweq : wVal (UR R) i e = ιQ (R.F i ^ e.1.1) / ιQ (HP R.F R.Kexp i e) :=
      wVal_div_HP R.F R.Kexp i e (fun r _ => (R.hF_monic r).ne_zero) (R.hword_exp_pos i e)
    have hHne : ιP ℚ_[p.1] ((HP R.F R.Kexp i e).map (algebraMap ℚ ℚ_[p.1])) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.map_ne_zero_iff (algebraMap ℚ ℚ_[p.1]).injective |>.mpr
        (Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (R.hF_monic r.1).ne_zero))
    have hpi_ne : ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ i) ≠ 0 := by
      intro h0
      have h1 : (p.1 : ℚ_[p.1]) ^ i = 0 := (ιC ℚ_[p.1]).injective (by simpa using h0)
      exact pow_ne_zero i (Nat.cast_ne_zero.mpr p.2.ne_zero) h1
    have hga_div : (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ i))⁻¹ * ιP ℚ_[p.1] (g ^ e.1.1) =
        ιP ℚ_[p.1] u + ιP ℚ_[p.1] v * embRF ℚ_[p.1] (wVal (UR R) i e) := by
      have h1 := congrArg (ιP ℚ_[p.1]) hdiv_eq
      have hCpi : ιP ℚ_[p.1] (C ((p.1 : ℚ_[p.1]) ^ i)) = ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ i) :=
        (IsScalarTower.algebraMap_apply ℚ_[p.1] ℚ_[p.1][X] (RF ℚ_[p.1]) _).symm
      simp only [map_mul, map_add, hCpi] at h1
      have hw_emb : embRF ℚ_[p.1] (wVal (UR R) i e) =
          ιP ℚ_[p.1] (((R.F i).map (algebraMap ℚ ℚ_[p.1])) ^ e.1.1) /
          ιP ℚ_[p.1] ((HP R.F R.Kexp i e).map (algebraMap ℚ ℚ_[p.1])) := by
        rw [hweq, map_div₀, embRF_alg, embRF_alg, Polynomial.map_pow]
      rw [hw_emb]
      field_simp [hpi_ne, hHne]
      linear_combination h1
    have hga_in_Tp : (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ i))⁻¹ * ιP ℚ_[p.1] (g ^ e.1.1) ∈ TpR R T p := by
      rw [hga_div]
      exact (TpR R T p).add_mem (hInAs_mem_Tp u hu)
        ((TpR R T p).mul_mem (hInAs_mem_Tp v hv) (emb_mem_TpR R T p hw))
    have hscale_eq : (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ k))⁻¹ * (jPolyQp R p (g ^ Rexp)).1 =
        ιC ℚ_[p.1] (((p.1 : ℤ_[p.1]) ^ (i - k) : ℤ_[p.1]) : ℚ_[p.1]) *
        (ιP ℚ_[p.1] g) ^ (Rexp - e.1.1) *
        ((ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ i))⁻¹ * ιP ℚ_[p.1] (g ^ e.1.1)) := by
      change (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ k))⁻¹ * ιP ℚ_[p.1] (g ^ Rexp) = _
      have hik : k ≤ i := le_trans (le_max_left _ _) hi.le
      have hgp : g ^ Rexp = g ^ (Rexp - e.1.1) * g ^ e.1.1 := by rw [← pow_add, Nat.sub_add_cancel hea]
      have hpp : (p.1 : ℚ_[p.1]) ^ i = (p.1 : ℚ_[p.1]) ^ k * (p.1 : ℚ_[p.1]) ^ (i - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hik]
      have hpk_ne : ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ k) ≠ 0 := by
        intro h0
        have h1 : (p.1 : ℚ_[p.1]) ^ k = 0 := (ιC ℚ_[p.1]).injective (by simpa using h0)
        exact pow_ne_zero k (Nat.cast_ne_zero.mpr p.2.ne_zero) h1
      have hpik_ne : ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ (i - k)) ≠ 0 := by
        intro h0
        have h1 : (p.1 : ℚ_[p.1]) ^ (i - k) = 0 := (ιC ℚ_[p.1]).injective (by simpa using h0)
        exact pow_ne_zero (i - k) (Nat.cast_ne_zero.mpr p.2.ne_zero) h1
      have hpp' : ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ i) =
          ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ k) * ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ (i - k)) := by rw [hpp, map_mul]
      rw [hgp, map_mul, map_pow (ιP ℚ_[p.1]) g (Rexp - e.1.1),
          PadicInt.coe_pow, PadicInt.coe_natCast, hpp', mul_inv]
      field_simp [hpk_ne, hpik_ne]
    rw [hscale_eq]
    exact (TpR R T p).mul_mem
      ((TpR R T p).mul_mem (zp_mem_TpR R T p _) ((TpR R T p).pow_mem hg_in_Tp _))
      hga_in_Tp
  have hLp_eq : jPolyQp R p (Lp ^ Rexp) =
      jPolyQp R p (C (((p.1 : ℚ_[p.1]) ^ (2 * s * Rexp))⁻¹)) * jPolyQp R p (g ^ Rexp) := by
    rw [← map_mul]; congr 1
    dsimp only [g]; rw [mul_pow (C ((p.1 : ℚ_[p.1]) ^ (2 * s))) Lp Rexp, ← map_pow, ← pow_mul, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)), map_one, one_mul]
  rw [hLp_eq]; exact (CpIdeal R T hTQ_eq_B p).mul_mem_left _ hgR_in_Cp

lemma Lp_mem_CpIdeal (T : Subring (DR R)) {Rexp : ℕ}
    (hwords : ∀ I : ℕ, ∃ i > I, ∃ e : ETup i, e.1.1 ≤ Rexp ∧ wVal (UR R) i e ∈ TR R T)
    (hTQ_eq_B : TQR R T = BR R) (p : PNat)
    (ev_α ev_β : BKR R ℚ_[p.1] →+* ℚ_[p.1])
    (hev_α : ∀ P : ℚ_[p.1][X], ev_α ⟨ιP ℚ_[p.1] P, poly_mem_BKR R ℚ_[p.1] P⟩ = P.eval (R.α p))
    (hev_β : ∀ P : ℚ_[p.1][X], ev_β ⟨ιP ℚ_[p.1] P, poly_mem_BKR R ℚ_[p.1] P⟩ = P.eval (R.β p))
    (hCp_ev_zero : ∀ b ∈ CpIdeal R T hTQ_eq_B p, ev_α b = 0 ∧ ev_β b = 0)
    (hLpR_in_Cp : jPolyQp R p (((X - C (R.α p)) * (X - C (R.β p))) ^ Rexp) ∈ CpIdeal R T hTQ_eq_B p) :
    jPolyQp R p ((X - C (R.α p)) * (X - C (R.β p))) ∈ CpIdeal R T hTQ_eq_B p := by
  classical
  let Cp := CpIdeal R T hTQ_eq_B p
  let jPoly := jPolyQp R p
  let Lp : ℚ_[p.1][X] := (X - C (R.α p)) * (X - C (R.β p))
  have hCp_sub_Tp : ∀ b ∈ Cp, b.1 ∈ TpR R T p := fun b hb => by
    have h0 := hb 0; simp at h0; exact h0
  let Ck : Ideal ℚ_[p.1][X] := Cp.comap jPoly
  obtain ⟨G, hG_span⟩ := IsPrincipalIdealRing.principal Ck
  have hG_dvd_LpR : G ∣ Lp ^ Rexp := by
    have hmem : Lp ^ Rexp ∈ Ck := hLpR_in_Cp
    rw [hG_span, Ideal.mem_span_singleton] at hmem; exact hmem
  have hG_ne0 : G ≠ 0 := fun h0 => by
    have hLp0 : Lp ^ Rexp = 0 := zero_dvd_iff.mp (h0 ▸ hG_dvd_LpR)
    have hLp_ne : Lp ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    exact pow_ne_zero Rexp hLp_ne hLp0
  have hαβ_ne : R.α p ≠ R.β p := fun heq => by
    have h1 := R.hα_val p; have h2 := R.hβ_val p; rw [heq, h2] at h1; split_ifs at h1 <;> omega
  have hex_ab : ∃ (c : ℚ_[p.1]) (a b : ℕ), c ≠ 0 ∧ 1 ≤ a ∧ 1 ≤ b ∧
      G = C c * (X - C (R.α p)) ^ a * (X - C (R.β p)) ^ b := by
    have hstrip : ∀ (F : ℚ_[p.1][X]) (γ : ℚ_[p.1]), F ≠ 0 →
        ∃ (e : ℕ) (F' : ℚ_[p.1][X]), F = (X - C γ) ^ e * F' ∧ F'.eval γ ≠ 0 := by
      intro F γ
      induction hd : F.natDegree using Nat.strong_induction_on generalizing F with
      | h d ih =>
        intro hF0
        by_cases hr : F.eval γ = 0
        · obtain ⟨Q, hFQ⟩ := dvd_iff_isRoot.mpr hr
          have hQ0 : Q ≠ 0 := fun h0 => hF0 (by rw [hFQ, h0, mul_zero])
          have hQdeg : Q.natDegree < d := by
            have h1 := natDegree_mul (X_sub_C_ne_zero γ) hQ0
            rw [← hFQ, natDegree_X_sub_C, hd] at h1; omega
          obtain ⟨e, F', hQF', hF'ne⟩ := ih Q.natDegree hQdeg Q rfl hQ0
          exact ⟨e + 1, F', by rw [hFQ, hQF', pow_succ', mul_assoc], hF'ne⟩
        · exact ⟨0, F, by simp, hr⟩
    obtain ⟨a, G1, hG1, hG1α⟩ := hstrip G (R.α p) hG_ne0
    have hG1_ne : G1 ≠ 0 := fun h0 => hG_ne0 (by rw [hG1, h0, mul_zero])
    obtain ⟨b, U, hG2, hUβ⟩ := hstrip G1 (R.β p) hG1_ne
    have hUα : U.eval (R.α p) ≠ 0 := fun h0 => hG1α (by rw [hG2, eval_mul, h0, mul_zero])
    have hU_dvd : U ∣ Lp ^ Rexp := dvd_trans ⟨(X - C (R.α p)) ^ a * (X - C (R.β p)) ^ b, by rw [hG1, hG2]; ring⟩ hG_dvd_LpR
    have hU_cop : IsCoprime U (Lp ^ Rexp) := by
      have hcop1 : IsCoprime U (X - C (R.α p)) :=
        ((irreducible_X_sub_C (R.α p)).coprime_iff_not_dvd.mpr fun hdvd =>
          hUα (dvd_iff_isRoot.mp hdvd)).symm
      have hcop2 : IsCoprime U (X - C (R.β p)) :=
        ((irreducible_X_sub_C (R.β p)).coprime_iff_not_dvd.mpr fun hdvd =>
          hUβ (dvd_iff_isRoot.mp hdvd)).symm
      exact IsCoprime.pow_right (IsCoprime.mul_right hcop1 hcop2)
    have hU_unit : IsUnit U := by
      obtain ⟨r, t, hrt⟩ := hU_cop
      obtain ⟨w, hw⟩ := hU_dvd
      refine isUnit_iff_exists_inv.mpr ⟨r + t * w, ?_⟩
      calc U * (r + t * w) = r * U + t * (U * w) := by ring
        _ = r * U + t * Lp ^ Rexp := by rw [← hw]
        _ = 1 := hrt
    rw [isUnit_iff] at hU_unit
    obtain ⟨c, hc_unit, hcU⟩ := hU_unit
    have hG_in_Cp : jPoly G ∈ Cp := by
      change G ∈ Ck; rw [hG_span]; exact Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨hGα0_ev, hGβ0_ev⟩ := hCp_ev_zero _ hG_in_Cp
    have hGα0 : G.eval (R.α p) = 0 := by simpa [jPoly, jPolyQp, hev_α] using hGα0_ev
    have hGβ0 : G.eval (R.β p) = 0 := by simpa [jPoly, jPolyQp, hev_β] using hGβ0_ev
    have ha1 : 1 ≤ a := by
      by_contra h0; have ha0 : a = 0 := by omega
      rw [hG1, ha0, pow_zero, one_mul] at hGα0; exact hG1α hGα0
    have hb1 : 1 ≤ b := by
      by_contra h0; have hb0 : b = 0 := by omega
      rw [hG1, hG2, hb0, pow_zero, one_mul, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hGβ0
      exact hUβ ((mul_eq_zero.mp hGβ0).resolve_left (pow_ne_zero a (sub_ne_zero.mpr hαβ_ne.symm)))
    exact ⟨c, a, b, hc_unit.ne_zero, ha1, hb1, by rw [hG1, hG2, ← hcU]; ring⟩
  obtain ⟨cG, a, b, hcG_ne, ha1, hb1, hG_eq⟩ := hex_ab
  have hmult_one : ∀ (isGuard : Bool), (if isGuard then b else a) = 1 := by
    intro isGuard
    let γ : ℚ_[p.1] := if isGuard then R.β p else R.α p
    let γ' : ℚ_[p.1] := if isGuard then R.α p else R.β p
    let eγ : ℕ := if isGuard then b else a
    let eγ' : ℕ := if isGuard then a else b
    have heγ1 : 1 ≤ eγ := by cases isGuard <;> assumption
    have hG_sym : G = C cG * (X - C γ) ^ eγ * (X - C γ') ^ eγ' := by
      cases isGuard
      · simp only [γ, γ', eγ, eγ', Bool.false_eq_true, ↓reduceIte, hG_eq]
      · simp only [γ, γ', eγ, eγ', ↓reduceIte, hG_eq]; ring
    by_contra hne1
    have heγ2 : 2 ≤ eγ := by omega
    let h_poly : ℚ_[p.1][X] := (X - C γ) ^ eγ * (X - C γ') ^ eγ'
    let q_poly : ℚ_[p.1][X] := (X - C γ) ^ (eγ - 2) * (X - C γ') ^ eγ'
    let h_red : ℚ_[p.1][X] := (X - C γ) ^ (eγ - 1) * (X - C γ') ^ eγ'
    have hh_in_Cp : jPoly h_poly ∈ Cp := by
      have hG_in : jPoly G ∈ Cp := by change G ∈ Ck; rw [hG_span]; exact Ideal.subset_span (Set.mem_singleton _)
      have heq : jPoly h_poly = jPoly (C cG⁻¹) * jPoly G := by
        rw [← map_mul]; congr 1
        rw [hG_sym, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcG_ne, map_one, one_mul]
      rw [heq]; exact Cp.mul_mem_left _ hG_in
    obtain ⟨d, hd_Tp⟩ := exists_ppow_TpR R T p hTQ_eq_B (jPoly q_poly)
    have hh_red_in_Cp : jPoly h_red ∈ Cp := by
      intro k
      obtain ⟨Id, hId⟩ := R.hword_deriv_padic p isGuard (-(k + d : ℤ))
      obtain ⟨i, hi, e, _, hw⟩ := hwords Id
      have hderiv := hId i hi.le e
      dsimp only at hderiv
      set P := (R.F i ^ e.1.1).map (algebraMap ℚ ℚ_[p.1])
      set H := (HP R.F R.Kexp i e).map (algebraMap ℚ ℚ_[p.1])
      set D := (P.derivative.eval γ * H.eval γ - P.eval γ * H.derivative.eval γ) / H.eval γ ^ 2
      have hD_ne : D ≠ 0 := hderiv.1
      have hD_val : D.valuation ≤ -(k + d : ℤ) := hderiv.2
      have hHγ_ne : H.eval γ ≠ 0 := by
        have hH_ne0 : HP R.F R.Kexp i e ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (R.hF_monic r.1).ne_zero
        have heq_ev : H.eval γ = Polynomial.aeval γ (HP R.F R.Kexp i e) := by
          dsimp [H]; rw [aeval_def, eval_map]
        rw [heq_ev]
        cases isGuard
        · exact fun h0 => R.hα_trans p ⟨_, hH_ne0, h0⟩
        · exact fun h0 => R.hβ_trans p ⟨_, hH_ne0, h0⟩
      let u : ℚ_[p.1] := ((p.1 : ℚ_[p.1]) ^ k * D)⁻¹
      have hpk_ne : (p.1 : ℚ_[p.1]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr p.2.ne_zero)
      have hpd_ne : (p.1 : ℚ_[p.1]) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr p.2.ne_zero)
      have hu_div_norm : ‖u / (p.1 : ℚ_[p.1]) ^ d‖ ≤ 1 := by
        rw [Padic.norm_le_one_iff_val_nonneg]
        dsimp [u]
        rw [div_eq_mul_inv, Padic.valuation_mul (inv_ne_zero (mul_ne_zero hpk_ne hD_ne)) (inv_ne_zero hpd_ne),
            Padic.valuation_inv, Padic.valuation_inv, Padic.valuation_mul hpk_ne hD_ne,
            Padic.valuation_pow, Padic.valuation_pow, Padic.valuation_p]
        omega
      let uz : ℤ_[p.1] := ⟨u / (p.1 : ℚ_[p.1]) ^ d, hu_div_norm⟩
      have huq_in_Tp : ιC ℚ_[p.1] u * (jPoly q_poly).1 ∈ TpR R T p := by
        have heq : ιC ℚ_[p.1] u * (jPoly q_poly).1 =
            ιC ℚ_[p.1] (uz : ℚ_[p.1]) *
            (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ d) * (jPoly q_poly).1) := by
          rw [← mul_assoc, ← map_mul]; congr 2; dsimp [uz]; exact (div_mul_cancel₀ _ hpd_ne).symm
        rw [heq]; exact (TpR R T p).mul_mem (zp_mem_TpR R T p uz) hd_Tp
      let wγ : ℚ_[p.1] := P.eval γ / H.eval γ
      have hwγ_norm : ‖wγ‖ ≤ 1 := by
        have hweq : wVal (UR R) i e = ιQ (R.F i ^ e.1.1) / ιQ (HP R.F R.Kexp i e) :=
          wVal_div_HP R.F R.Kexp i e (fun r _ => (R.hF_monic r).ne_zero) (R.hword_exp_pos i e)
        have hwD : wVal (UR R) i e ∈ DR R := ((mem_TR_iff R T _).mp hw).1
        have hev_w : wγ = if isGuard then evRF (R.β p) (R.hβ_trans p) (wVal (UR R) i e)
            else evRF (R.α p) (R.hα_trans p) (wVal (UR R) i e) := by
          cases isGuard <;>
            simp [wγ, γ, P, H, hweq, map_div₀, evRF_alg, aeval_def, eval_map]
        rw [hev_w]
        cases isGuard
        · exact hwD.2.1 p
        · exact hwD.2.2 p
      let wγz : ℤ_[p.1] := ⟨wγ, hwγ_norm⟩
      let E : ℚ_[p.1][X] := P - C wγ * H - C D * H * (X - C γ)
      have hE0 : E.eval γ = 0 := by
        dsimp [E, wγ]; simp [div_mul_cancel₀ _ hHγ_ne]
      have hE'0 : E.derivative.eval γ = 0 := by
        dsimp [E, wγ, D]
        simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
          derivative_X, sub_zero, eval_sub, eval_add, eval_mul, eval_C, eval_X,
          sub_self, mul_zero, mul_one]
        field_simp [hHγ_ne]
        ring
      obtain ⟨E1, hE1⟩ := dvd_iff_isRoot.mpr hE0
      have hE10 : E1.eval γ = 0 := by
        rw [hE1, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
            eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hE'0
        exact hE'0
      obtain ⟨E0, hE0_eq⟩ := dvd_iff_isRoot.mpr hE10
      have hE_div : E = (X - C γ) ^ 2 * E0 := by rw [hE1, hE0_eq, pow_two]; ring
      have hH_rat_ne : ιP ℚ_[p.1] H ≠ 0 :=
        RatFunc.algebraMap_ne_zero (Polynomial.map_ne_zero_iff (algebraMap ℚ ℚ_[p.1]).injective |>.mpr
          (Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (R.hF_monic r.1).ne_zero))
      have hw_emb : embRF ℚ_[p.1] (wVal (UR R) i e) = ιP ℚ_[p.1] P / ιP ℚ_[p.1] H := by
        have hweq : wVal (UR R) i e = ιQ (R.F i ^ e.1.1) / ιQ (HP R.F R.Kexp i e) :=
          wVal_div_HP R.F R.Kexp i e (fun r _ => (R.hF_monic r).ne_zero) (R.hword_exp_pos i e)
        rw [hweq, map_div₀, embRF_alg, embRF_alg]
      have herr_in_Bp : ιC ℚ_[p.1] u * ιP ℚ_[p.1] E0 / ιP ℚ_[p.1] H ∈ BKR R ℚ_[p.1] := by
        refine ⟨C u * E0, i, fun r => if hr : r < i then (wExp R.Kexp i e ⟨r, hr⟩).toNat else 0, ?_⟩
        have hH_prod : H = ∏ r ∈ Finset.range i, ((R.F r).map (algebraMap ℚ ℚ_[p.1])) ^
            (if hr : r < i then (wExp R.Kexp i e ⟨r, hr⟩).toNat else 0) := by
          dsimp [H, HP]; rw [Polynomial.map_prod]
          refine Finset.prod_bij (M := ℚ_[p.1][X]) (fun (r : Fin i) _ => r.1) ?_ ?_ ?_ ?_
          · intro r _; exact Finset.mem_range.mpr r.2
          · intro a _ b _ hab; exact Fin.ext hab
          · intro x hx; exact ⟨⟨x, Finset.mem_range.mp hx⟩, Finset.mem_univ _, rfl⟩
          · intro r _; rw [dif_pos r.2, Polynomial.map_pow]
        have hCu : ιP ℚ_[p.1] (C u) = ιC ℚ_[p.1] u :=
          (IsScalarTower.algebraMap_apply ℚ_[p.1] ℚ_[p.1][X] (RF ℚ_[p.1]) u).symm
        rw [← hH_prod, map_mul, hCu]
      let errB : BKR R ℚ_[p.1] := ⟨_, herr_in_Bp⟩
      have hterm_err_in_Tp : (jPoly h_poly * errB).1 ∈ TpR R T p :=
        hCp_sub_Tp _ (Cp.mul_mem_right errB hh_in_Cp)
      have hmain_eq : (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ k))⁻¹ * (jPoly h_red).1 =
          (ιC ℚ_[p.1] u * (jPoly q_poly).1) *
            (embRF ℚ_[p.1] (wVal (UR R) i e) - ιC ℚ_[p.1] (wγz : ℚ_[p.1])) -
          (jPoly h_poly * errB).1 := by
        have hC : ∀ a : ℚ_[p.1], ιP ℚ_[p.1] (C a) = ιC ℚ_[p.1] a :=
          fun a => (IsScalarTower.algebraMap_apply ℚ_[p.1] ℚ_[p.1][X] (RF ℚ_[p.1]) a).symm
        have hP_eq : P = C wγ * H + C D * H * (X - C γ) + (X - C γ) ^ 2 * E0 := by
          rw [← hE_div]; dsimp [E]; ring
        have hP_rat := congrArg (ιP ℚ_[p.1]) hP_eq
        simp only [map_add, map_mul, map_pow, hC] at hP_rat
        have hq_red : q_poly * (X - C γ) = h_red := by
          dsimp [q_poly, h_red]
          have : (X - C γ) ^ (eγ - 2) * (X - C γ) = (X - C γ) ^ (eγ - 1) := by
            rw [← pow_succ, show eγ - 2 + 1 = eγ - 1 by omega]
          calc (X - C γ) ^ (eγ - 2) * (X - C γ') ^ eγ' * (X - C γ)
              = ((X - C γ) ^ (eγ - 2) * (X - C γ)) * (X - C γ') ^ eγ' := by ring
            _ = (X - C γ) ^ (eγ - 1) * (X - C γ') ^ eγ' := by rw [this]
        have hq_h : q_poly * (X - C γ) ^ 2 = h_poly := by
          dsimp [q_poly, h_poly]
          have : (X - C γ) ^ (eγ - 2) * (X - C γ) ^ 2 = (X - C γ) ^ eγ := by
            rw [← pow_add, show eγ - 2 + 2 = eγ by omega]
          calc (X - C γ) ^ (eγ - 2) * (X - C γ') ^ eγ' * (X - C γ) ^ 2
              = ((X - C γ) ^ (eγ - 2) * (X - C γ) ^ 2) * (X - C γ') ^ eγ' := by ring
            _ = (X - C γ) ^ eγ * (X - C γ') ^ eγ' := by rw [this]
        have huD : ιC ℚ_[p.1] u * ιC ℚ_[p.1] D = (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ k))⁻¹ := by
          rw [← map_mul, ← map_inv₀]; congr 1; dsimp [u]; field_simp [hpk_ne, hD_ne]
        have hq_red_rat : ιP ℚ_[p.1] h_red = ιP ℚ_[p.1] q_poly * ιP ℚ_[p.1] (X - C γ) := by
          rw [← hq_red, map_mul]
        have hq_h_rat : ιP ℚ_[p.1] h_poly = ιP ℚ_[p.1] q_poly * ιP ℚ_[p.1] (X - C γ) ^ 2 := by
          rw [← hq_h, map_mul, map_pow]
        change (ιC ℚ_[p.1] ((p.1 : ℚ_[p.1]) ^ k))⁻¹ * ιP ℚ_[p.1] h_red =
          (ιC ℚ_[p.1] u * ιP ℚ_[p.1] q_poly) * (embRF ℚ_[p.1] (wVal (UR R) i e) - ιC ℚ_[p.1] wγ) -
          ιP ℚ_[p.1] h_poly * (ιC ℚ_[p.1] u * ιP ℚ_[p.1] E0 / ιP ℚ_[p.1] H)
        rw [hw_emb, hP_rat, hq_red_rat, hq_h_rat]
        field_simp [hH_rat_ne]
        linear_combination -(ιP ℚ_[p.1] q_poly * ιP ℚ_[p.1] (X - C γ) * ιP ℚ_[p.1] H * huD)
      rw [hmain_eq]
      exact (TpR R T p).sub_mem
        ((TpR R T p).mul_mem huq_in_Tp
          ((TpR R T p).sub_mem (emb_mem_TpR R T p hw) (zp_mem_TpR R T p wγz)))
        hterm_err_in_Tp
    have hG_dvd_red : G ∣ h_red := by
      have hmem : h_red ∈ Ck := hh_red_in_Cp
      rw [hG_span, Ideal.mem_span_singleton] at hmem; exact hmem
    have hred_ne : h_red ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _))
    have hdeg_le := natDegree_le_of_dvd hG_dvd_red hred_ne
    have hdeg_G : G.natDegree = eγ + eγ' := by
      have hm1 : ((X - C γ) ^ eγ).Monic := (monic_X_sub_C γ).pow eγ
      have hm2 : ((X - C γ') ^ eγ').Monic := (monic_X_sub_C γ').pow eγ'
      rw [hG_sym, mul_assoc, natDegree_C_mul hcG_ne, hm1.natDegree_mul hm2,
          (monic_X_sub_C γ).natDegree_pow, (monic_X_sub_C γ').natDegree_pow,
          natDegree_X_sub_C, natDegree_X_sub_C]
      ring
    have hdeg_red : h_red.natDegree = (eγ - 1) + eγ' := by
      have hm1 : ((X - C γ) ^ (eγ - 1)).Monic := (monic_X_sub_C γ).pow (eγ - 1)
      have hm2 : ((X - C γ') ^ eγ').Monic := (monic_X_sub_C γ').pow eγ'
      rw [hm1.natDegree_mul hm2,
          (monic_X_sub_C γ).natDegree_pow, (monic_X_sub_C γ').natDegree_pow,
          natDegree_X_sub_C, natDegree_X_sub_C]
      ring
    omega
  have ha_eq1 : a = 1 := hmult_one false
  have hb_eq1 : b = 1 := hmult_one true
  have hG_in : jPoly G ∈ Cp := by change G ∈ Ck; rw [hG_span]; exact Ideal.subset_span (Set.mem_singleton _)
  have heq : jPoly Lp = jPoly (C cG⁻¹) * jPoly G := by
    rw [← map_mul]; congr 1
    rw [hG_eq, ha_eq1, hb_eq1, pow_one, pow_one, ← mul_assoc, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hcG_ne, map_one, one_mul]
  rw [heq]; exact Cp.mul_mem_left _ hG_in

lemma sub_loc_cond (T : Subring (DR R)) {Rexp : ℕ} (_hRexp : 1 ≤ Rexp)
    (hwords : ∀ I : ℕ, ∃ i > I, ∃ e : ETup i, e.1.1 ≤ Rexp ∧ wVal (UR R) i e ∈ TR R T)
    (hTQ_eq_B : TQR R T = BR R)
    {m : ℕ} (hm : 0 < m) (hmX : (m : RF ℚ) * RatFunc.X ∈ TR R T)
    (p : PNat) :
    ∀ f ∈ DR R, (m : RF ℚ_[p.1]) * embRF ℚ_[p.1] f ∈ TpR R T p := by
  classical
  let Bp := BKR R ℚ_[p.1]
  let jPoly := jPolyQp R p
  let Cp := CpIdeal R T hTQ_eq_B p
  let Lp : ℚ_[p.1][X] := (X - C (R.α p)) * (X - C (R.β p))
  have hα_ret : ∀ i : ℕ, Polynomial.aeval (R.α p) (R.F i) ≠ 0 := fun i h0 =>
    R.hα_trans p ⟨R.F i, (R.hF_monic i).ne_zero, h0⟩
  have hβ_ret : ∀ i : ℕ, Polynomial.aeval (R.β p) (R.F i) ≠ 0 := fun i h0 =>
    R.hβ_trans p ⟨R.F i, (R.hF_monic i).ne_zero, h0⟩
  obtain ⟨ev_α, hev_α, hev_α_c, hev_α_div⟩ := BKR_eval_hom R ℚ_[p.1] (R.α p) hα_ret
  obtain ⟨ev_β, hev_β, hev_β_c, hev_β_div⟩ := BKR_eval_hom R ℚ_[p.1] (R.β p) hβ_ret
  have hev_emb_α := BKR_eval_emb_eq R p (R.hα_trans p) ev_α hev_α_div
  have hev_emb_β := BKR_eval_emb_eq R p (R.hβ_trans p) ev_β hev_β_div
  have hCp_sub_Tp : ∀ b ∈ Cp, b.1 ∈ TpR R T p := fun b hb => by
    have h0 := hb 0; simp at h0; exact h0
  have hCp_ev_zero := CpIdeal_ev_zero R T hTQ_eq_B p ev_α ev_β hev_α_c hev_β_c hev_emb_α hev_emb_β
  have hLpR_in_Cp := Lp_pow_mem_CpIdeal R T hwords hTQ_eq_B hm hmX p
  have hLp_in_Cp := Lp_mem_CpIdeal R T hwords hTQ_eq_B p ev_α ev_β hev_α hev_β hCp_ev_zero hLpR_in_Cp
  have hαβ_ne : R.α p ≠ R.β p := fun heq => by
    have h1 := R.hα_val p; have h2 := R.hβ_val p; rw [heq, h2] at h1; split_ifs at h1 <;> omega
  intro f hf
  let v1 : ℚ_[p.1] := evRF (R.α p) (R.hα_trans p) f
  let v2 : ℚ_[p.1] := evRF (R.β p) (R.hβ_trans p) f
  have hv1 : ‖v1‖ ≤ 1 := hf.2.1 p
  have hv2 : ‖v2‖ ≤ 1 := hf.2.2 p
  have hβα_norm : ‖R.β p - R.α p‖ = 1 := by
    have hβ_norm1 : ‖R.β p‖ = 1 := by
      have hβ_ne : R.β p ≠ 0 := fun h0 => R.hβ_trans p ⟨X, X_ne_zero, by simp [h0]⟩
      rw [Padic.norm_eq_zpow_neg_valuation hβ_ne, R.hβ_val p]; simp
    have hα_lt1 : ‖R.α p‖ < 1 := by
      have hα_ne : R.α p ≠ 0 := fun h0 => R.hα_trans p ⟨X, X_ne_zero, by simp [h0]⟩
      rw [Padic.norm_eq_zpow_neg_valuation hα_ne, R.hα_val p]
      have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
      split_ifs
      · calc (p.1 : ℝ) ^ (-(2 : ℤ)) = ((p.1 : ℝ)⁻¹) ^ 2 := by rw [inv_pow, ← zpow_natCast, ← zpow_neg]; norm_num
          _ < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) (by decide)
      · simpa [zpow_neg_one] using inv_lt_one_of_one_lt₀ hp1
    rw [sub_eq_add_neg, pnorm_add_l (by rw [norm_neg, hβ_norm1]; exact hα_lt1), hβ_norm1]
  have hβα_ne : R.β p - R.α p ≠ 0 := fun h0 => by rw [h0, norm_zero] at hβα_norm; norm_num at hβα_norm
  let c1 : ℚ_[p.1] := (v2 - v1) / (R.β p - R.α p)
  let c0 : ℚ_[p.1] := v1 - c1 * R.α p
  have hc1_norm : ‖c1‖ ≤ 1 := by
    dsimp [c1]; rw [norm_div, hβα_norm, div_one, sub_eq_add_neg]
    exact (Padic.nonarchimedean _ _).trans (max_le hv2 (by rw [norm_neg]; exact hv1))
  have hc0_norm : ‖c0‖ ≤ 1 := by
    dsimp [c0]; rw [sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le hv1 ?_)
    rw [norm_neg, norm_mul]; exact mul_le_one₀ hc1_norm (norm_nonneg _) (R.hα_norm p)
  let c0z : ℤ_[p.1] := ⟨c0, hc0_norm⟩
  let c1z : ℤ_[p.1] := ⟨c1, hc1_norm⟩
  let approx : RF ℚ_[p.1] :=
    ιC ℚ_[p.1] (c0z : ℚ_[p.1]) * (m : RF ℚ_[p.1]) +
    ιC ℚ_[p.1] (c1z : ℚ_[p.1]) * ((m : RF ℚ_[p.1]) * RatFunc.X)
  have happrox_in_Tp : approx ∈ TpR R T p := by
    have hm_in : (m : RF ℚ_[p.1]) ∈ TpR R T p := by
      have : (m : RF ℚ_[p.1]) = embRF ℚ_[p.1] (m : RF ℚ) := by rw [map_natCast]
      rw [this]; exact emb_mem_TpR R T p (natCast_mem (TR R T) m)
    have hmX_in : (m : RF ℚ_[p.1]) * RatFunc.X ∈ TpR R T p := by
      have : (m : RF ℚ_[p.1]) * RatFunc.X = embRF ℚ_[p.1] ((m : RF ℚ) * RatFunc.X) := by
        rw [map_mul, map_natCast, embRF_X]
      rw [this]; exact emb_mem_TpR R T p hmX
    exact (TpR R T p).add_mem
      ((TpR R T p).mul_mem (zp_mem_TpR R T p c0z) hm_in)
      ((TpR R T p).mul_mem (zp_mem_TpR R T p c1z) hmX_in)
  have hmf_mem : (m : RF ℚ_[p.1]) * embRF ℚ_[p.1] f ∈ Bp :=
    Bp.mul_mem (natCast_mem Bp m) (emb_mem_BKR R ℚ_[p.1] hf.1)
  let diffB : Bp := ⟨(m : RF ℚ_[p.1]) * embRF ℚ_[p.1] f - approx,
    Bp.sub_mem hmf_mem (TpR_le_BKR R T p happrox_in_Tp)⟩
  have hdiff_ev : ev_α diffB = 0 ∧ ev_β diffB = 0 := by
    have hsplit : diffB =
        (m : Bp) * ⟨embRF ℚ_[p.1] f, emb_mem_BKR R ℚ_[p.1] hf.1⟩ -
        (⟨ιC ℚ_[p.1] c0, const_mem_BKR R ℚ_[p.1] _⟩ * (m : Bp) +
         ⟨ιC ℚ_[p.1] c1, const_mem_BKR R ℚ_[p.1] _⟩ * ((m : Bp) * jPoly X)) := by
      apply Subtype.ext
      change (m : RF ℚ_[p.1]) * embRF ℚ_[p.1] f - approx =
        (m : RF ℚ_[p.1]) * embRF ℚ_[p.1] f -
        (ιC ℚ_[p.1] c0 * (m : RF ℚ_[p.1]) +
         ιC ℚ_[p.1] c1 * ((m : RF ℚ_[p.1]) * ιP ℚ_[p.1] X))
      dsimp only [approx, c0z, c1z]
      rw [RatFunc.algebraMap_X]
    rw [hsplit]
    constructor
    · rw [map_sub, map_add, map_mul, map_mul, map_mul, map_mul, map_natCast,
          hev_emb_α f hf.1, hev_α_c, hev_α_c,
          show ev_α (jPoly X) = R.α p by simpa [jPoly, jPolyQp] using hev_α X]
      change (m : ℚ_[p.1]) * v1 - (c0 * (m : ℚ_[p.1]) + c1 * ((m : ℚ_[p.1]) * R.α p)) = 0
      dsimp [c0]; ring
    · rw [map_sub, map_add, map_mul, map_mul, map_mul, map_mul, map_natCast,
          hev_emb_β f hf.1, hev_β_c, hev_β_c,
          show ev_β (jPoly X) = R.β p by simpa [jPoly, jPolyQp] using hev_β X]
      change (m : ℚ_[p.1]) * v2 - (c0 * (m : ℚ_[p.1]) + c1 * ((m : ℚ_[p.1]) * R.β p)) = 0
      dsimp [c0, c1]; field_simp [hβα_ne]; ring
  have hdiff_in_Cp : diffB ∈ Cp := by
    obtain ⟨P, M, e, hdeq⟩ := diffB.2
    set Q := ∏ i ∈ Finset.range M, ((R.F i).map (algebraMap ℚ ℚ_[p.1])) ^ e i
    have hQ_ne : ιP ℚ_[p.1] Q ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ ((R.hF_monic i).map (algebraMap ℚ ℚ_[p.1])).ne_zero)
    have hQd : jPoly Q * diffB = jPoly P := by
      apply Subtype.ext
      change ιP ℚ_[p.1] Q * diffB.1 = ιP ℚ_[p.1] P
      rw [hdeq, mul_div_cancel₀ _ hQ_ne]
    have hPα : P.eval (R.α p) = 0 := by
      have h1 := congrArg ev_α hQd
      rw [map_mul, hdiff_ev.1, mul_zero] at h1
      change 0 = ev_α ⟨ιP ℚ_[p.1] P, poly_mem_BKR R ℚ_[p.1] P⟩ at h1
      rw [hev_α P] at h1; exact h1.symm
    have hPβ : P.eval (R.β p) = 0 := by
      have h1 := congrArg ev_β hQd
      rw [map_mul, hdiff_ev.2, mul_zero] at h1
      change 0 = ev_β ⟨ιP ℚ_[p.1] P, poly_mem_BKR R ℚ_[p.1] P⟩ at h1
      rw [hev_β P] at h1; exact h1.symm
    obtain ⟨P1, hP1⟩ := dvd_iff_isRoot.mpr hPα
    have hP1β : P1.eval (R.β p) = 0 := by
      rw [hP1, eval_mul, eval_sub, eval_X, eval_C] at hPβ
      exact (mul_eq_zero.mp hPβ).resolve_left (sub_ne_zero.mpr hαβ_ne.symm)
    obtain ⟨P2, hP2⟩ := dvd_iff_isRoot.mpr hP1β
    have hP_Lp : P = Lp * P2 := by rw [hP1, hP2]; dsimp [Lp]; ring
    have hQinv : (ιP ℚ_[p.1] Q)⁻¹ ∈ Bp :=
      ⟨1, M, e, by rw [map_one, one_div]⟩
    have hdiff_eq : diffB = jPoly Lp * (jPoly P2 * ⟨_, hQinv⟩) := by
      apply Subtype.ext
      change diffB.1 = ιP ℚ_[p.1] Lp *
        (ιP ℚ_[p.1] P2 * (ιP ℚ_[p.1] Q)⁻¹)
      rw [hdeq, hP_Lp, map_mul, div_eq_mul_inv, mul_assoc]
    rw [hdiff_eq]; exact Cp.mul_mem_right _ hLp_in_Cp
  have hdiff_in_Tp : diffB.1 ∈ TpR R T p := hCp_sub_Tp diffB hdiff_in_Cp
  have hfinal : (m : RF ℚ_[p.1]) * embRF ℚ_[p.1] f = diffB.1 + approx := by
    dsimp [diffB]; ring
  rw [hfinal]
  exact (TpR R T p).add_mem hdiff_in_Tp happrox_in_Tp

/-! ### Proposition 6.4: Integral descent `m * D ⊆ T` (via `Module.Free ℤ` + `PadicInt.toZMod`) -/

lemma sub_int_cond (T : Subring (DR R))
    (hTQ_eq_B : TQR R T = BR R)
    {m : ℕ}
    (hloc : ∀ (p : PNat), ∀ f ∈ DR R, (m : RF ℚ_[p.1]) * embRF ℚ_[p.1] f ∈ TpR R T p) :
    ∀ f ∈ DR R, (m : RF ℚ) * f ∈ TR R T := by
  classical
  intro f hf
  let g : RF ℚ := (m : RF ℚ) * f
  have hg_in_B : g ∈ BR R := (BR R).mul_mem (natCast_mem (BR R) m) hf.1
  have hg_in_TQ : g ∈ TQR R T := hTQ_eq_B ▸ hg_in_B
  let d : ℕ := Nat.find hg_in_TQ
  have hd_spec : 0 < d ∧ (d : RF ℚ) * g ∈ TR R T := Nat.find_spec hg_in_TQ
  have hd_dvd : ∀ n : ℤ, (n : RF ℚ) * g ∈ TR R T → (d : ℤ) ∣ n := by
    intro n hn
    have hrem : ((n % (d : ℤ) : ℤ) : RF ℚ) * g ∈ TR R T := by
      have heq : (n % (d : ℤ) : ℤ) = n - (d : ℤ) * (n / (d : ℤ)) := by
        have := Int.mul_ediv_add_emod n (d : ℤ); omega
      rw [heq, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul]
      refine (TR R T).sub_mem hn ?_
      rw [mul_comm ((d : RF ℚ)) _, mul_assoc]
      exact (TR R T).mul_mem (intCast_mem (TR R T) _) hd_spec.2
    have hr_nn : 0 ≤ n % (d : ℤ) := Int.emod_nonneg n (by omega)
    have hr_lt : n % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos n (by omega)
    set r : ℕ := (n % (d : ℤ)).toNat
    have hr_eq : (r : ℤ) = n % (d : ℤ) := Int.toNat_of_nonneg hr_nn
    by_cases hr0 : r = 0
    · exact Int.dvd_of_emod_eq_zero (by omega)
    · exfalso
      have hmin := Nat.find_min hg_in_TQ (show r < d by omega)
      push Not at hmin
      exact hmin (Nat.pos_of_ne_zero hr0) (by rwa [← Int.cast_natCast, hr_eq])
  by_cases hd1 : d = 1
  · have h1 := hd_spec.2; rw [hd1] at h1; simpa using h1
  · exfalso
    obtain ⟨p0, hp0, hp0_dvd⟩ := Nat.exists_prime_and_dvd hd1
    let p : PNat := ⟨p0, hp0⟩
    have : Fact p.1.Prime := ⟨p.2⟩
    have hg_Tp : embRF ℚ_[p.1] g ∈ TpR R T p := by
      have heq : embRF ℚ_[p.1] g = (m : RF ℚ_[p.1]) * embRF ℚ_[p.1] f := by
        dsimp [g]; rw [map_mul, map_natCast]
      rw [heq]; exact hloc p f hf
    obtain ⟨n, z, t, ht_mem, hcomb⟩ := hg_Tp
    let Sgen : Set (RF ℚ) := insert g (Set.range t)
    have hSgen_fin : Sgen.Finite := (Set.finite_range t).insert g
    let M0 : Submodule ℤ (RF ℚ) := Submodule.span ℤ Sgen
    have hM0_fg : Module.Finite ℤ M0 :=
      (Module.Finite.iff_fg (N := M0)).mpr (Submodule.fg_def.mpr ⟨Sgen, hSgen_fin, rfl⟩)
    have hM0_tf : Module.IsTorsionFree ℤ M0 := inferInstance
    have hM0_free : Module.Free ℤ M0 := Module.free_of_finite_type_torsion_free'
    let b := Module.Free.chooseBasis ℤ M0
    have hM0_form : ∀ u : M0, ∃ (a : ℤ) (w : RF ℚ), w ∈ TR R T ∧ u.1 = (a : RF ℚ) * g + w := by
      intro u
      refine Submodule.span_induction (hx := u.2) ?_ ?_ ?_ ?_
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | ⟨j, rfl⟩
        · exact ⟨1, 0, (TR R T).zero_mem, by simp⟩
        · exact ⟨0, t j, ht_mem j, by simp⟩
      · exact ⟨0, 0, (TR R T).zero_mem, by simp⟩
      · intro x y _ _ ⟨a1, w1, hw1, hx⟩ ⟨a2, w2, hw2, hy⟩
        exact ⟨a1 + a2, w1 + w2, (TR R T).add_mem hw1 hw2, by rw [hx, hy, Int.cast_add]; ring⟩
      · intro r x _ ⟨a, w, hw, hx⟩
        refine ⟨r * a, (r : RF ℚ) * w, (TR R T).mul_mem (intCast_mem _ r) hw, ?_⟩
        rw [zsmul_eq_mul, hx, Int.cast_mul]; ring
    choose πa πw hπw hπeq using hM0_form
    let π : M0 → ZMod p.1 := fun u => (πa u : ZMod p.1)
    have hπ_of_repr : ∀ (u : M0) (a : ℤ) (w : RF ℚ), w ∈ TR R T →
        u.1 = (a : RF ℚ) * g + w → π u = (a : ZMod p.1) := by
      intro u a w hw hu
      have hdiff : ((πa u - a : ℤ) : RF ℚ) * g ∈ TR R T := by
        have heq : ((πa u - a : ℤ) : RF ℚ) * g = w - πw u := by
          have h1 := (hπeq u).symm.trans hu
          rw [Int.cast_sub]; linear_combination h1
        rw [heq]; exact (TR R T).sub_mem hw (hπw u)
      have hdvd_p : (p.1 : ℤ) ∣ (πa u - a) := dvd_trans (Int.ofNat_dvd.mpr hp0_dvd) (hd_dvd _ hdiff)
      have h0 : ((πa u - a : ℤ) : ZMod p.1) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_p
      rw [Int.cast_sub] at h0
      exact sub_eq_zero.mp h0
    have hπ_add : ∀ u v : M0, π (u + v) = π u + π v := fun u v => by
      have heq : (u + v).1 = ((πa u + πa v : ℤ) : RF ℚ) * g + (πw u + πw v) := by
        change u.1 + v.1 = _; rw [hπeq u, hπeq v, Int.cast_add]; ring
      rw [hπ_of_repr (u + v) (πa u + πa v) (πw u + πw v) ((TR R T).add_mem (hπw u) (hπw v)) heq, Int.cast_add]
    have hπ_zsmul : ∀ (r : ℤ) (u : M0), π (r • u) = (r : ZMod p.1) * π u := fun r u => by
      have heq : (r • u).1 = ((r * πa u : ℤ) : RF ℚ) * g + (r : RF ℚ) * πw u := by
        change r • u.1 = _; rw [zsmul_eq_mul, hπeq u, Int.cast_mul]; ring
      rw [hπ_of_repr (r • u) (r * πa u) ((r : RF ℚ) * πw u)
          ((TR R T).mul_mem (intCast_mem _ r) (hπw u)) heq, Int.cast_mul]
    have hπ_sum : ∀ (s : Finset (Module.Free.ChooseBasisIndex ℤ M0))
        (f' : Module.Free.ChooseBasisIndex ℤ M0 → M0), π (∑ l ∈ s, f' l) = ∑ l ∈ s, π (f' l) := by
      intro s f'
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        simpa using hπ_of_repr 0 0 0 (TR R T).zero_mem (by simp)
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hπ_add, ih]
    let gM : M0 := ⟨g, Submodule.subset_span (Set.mem_insert g _)⟩
    let tM : Fin n → M0 := fun j => ⟨t j, Submodule.subset_span (Set.mem_insert_of_mem g ⟨j, rfl⟩)⟩
    let aCoeff := b.repr gM
    let cCoeff : Fin n → _ := fun j => b.repr (tM j)
    have hg_basis : gM = ∑ l, (aCoeff l : ℤ) • b l := (b.sum_repr gM).symm
    have ht_basis : ∀ j : Fin n, tM j = ∑ l, (cCoeff j l : ℤ) • b l := fun j => (b.sum_repr (tM j)).symm
    have hb_Q_linIndep : ∀ q : _ → ℚ,
        (∑ l, algebraMap ℚ (RF ℚ) (q l) * (b l).1 = 0) → ∀ l, q l = 0 := by
      intro q hqsum
      let D : ℕ := ∏ l, (q l).den
      have hD_pos : 0 < D := Finset.prod_pos fun l _ => (q l).pos
      have hD_int : ∀ l, ∃ zq : ℤ, (D : ℚ) * q l = (zq : ℚ) := fun l => by
        obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun r => (q r).den) (Finset.mem_univ l)
        refine ⟨(q l).num * (k : ℤ), ?_⟩
        have hden_ne : ((q l).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q l).pos.ne'
        calc (D : ℚ) * q l = (((q l).den * k : ℕ) : ℚ) * ((q l).num / (q l).den) := by
              dsimp only [D]; rw [hk]; conv_lhs => arg 2; rw [← Rat.num_div_den (q l)]
          _ = (((q l).num * (k : ℤ) : ℤ) : ℚ) := by push_cast; field_simp [hden_ne]
      choose zq hzq using hD_int
      have hZsum : ∑ l, (zq l) • b l = (0 : M0) := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
        simp only [SetLike.val_smul]
        have hmul := congrArg (fun x => (D : RF ℚ) * x) hqsum
        rw [mul_zero, Finset.mul_sum] at hmul
        rw [← hmul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [zsmul_eq_mul, ← mul_assoc]
        congr 1
        have := congrArg (algebraMap ℚ (RF ℚ)) (hzq l)
        simpa only [map_mul, map_natCast, map_intCast] using this.symm
      have hzq0 : ∀ l, zq l = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent zq hZsum
      intro l
      have h1 := hzq l
      rw [hzq0 l, Int.cast_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
    have hcomb_basis : ∑ l, ιC ℚ_[p.1]
        (((aCoeff l : ℤ) : ℚ_[p.1]) - ∑ j : Fin n, (z j : ℚ_[p.1]) * ((cCoeff j l : ℤ) : ℚ_[p.1])) *
        embRF ℚ_[p.1] (b l).1 = 0 := by
      have hg_rat : g = ∑ l, ((aCoeff l : ℤ) : RF ℚ) * (b l).1 := by
        have := congrArg Subtype.val hg_basis
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, zsmul_eq_mul] using this
      have ht_rat : ∀ j : Fin n, t j = ∑ l, ((cCoeff j l : ℤ) : RF ℚ) * (b l).1 := fun j => by
        have := congrArg Subtype.val (ht_basis j)
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, zsmul_eq_mul] using this
      have hemb_g : embRF ℚ_[p.1] g =
          ∑ l, ιC ℚ_[p.1] ((aCoeff l : ℤ) : ℚ_[p.1]) * embRF ℚ_[p.1] (b l).1 := by
        rw [hg_rat, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, show ((aCoeff l : ℤ) : RF ℚ) = algebraMap ℚ (RF ℚ) ((aCoeff l : ℤ) : ℚ) by simp,
            embRF_rat, map_intCast]
      have hemb_t : ∀ j : Fin n, embRF ℚ_[p.1] (t j) =
          ∑ l, ιC ℚ_[p.1] ((cCoeff j l : ℤ) : ℚ_[p.1]) * embRF ℚ_[p.1] (b l).1 := fun j => by
        rw [ht_rat j, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, show ((cCoeff j l : ℤ) : RF ℚ) = algebraMap ℚ (RF ℚ) ((cCoeff j l : ℤ) : ℚ) by simp,
            embRF_rat, map_intCast]
      have hdiff0 : embRF ℚ_[p.1] g -
          ∑ j : Fin n, ιC ℚ_[p.1] (z j : ℚ_[p.1]) * embRF ℚ_[p.1] (t j) = 0 :=
        sub_eq_zero.mpr hcomb
      rw [← hdiff0, hemb_g]
      simp_rw [hemb_t, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_sub, map_sum, sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; ring
    have hcoeff_eq : ∀ l, ((aCoeff l : ℤ) : ℤ_[p.1]) = ∑ j : Fin n, z j * ((cCoeff j l : ℤ) : ℤ_[p.1]) := by
      intro l
      have h0 := embRF_linIndep ℚ_[p.1] (fun l => (b l).1) hb_Q_linIndep _ hcomb_basis l
      have h1 := sub_eq_zero.mp h0
      apply Subtype.ext
      change (algebraMap ℤ_[p.1] ℚ_[p.1]) ((aCoeff l : ℤ) : ℤ_[p.1]) =
             (algebraMap ℤ_[p.1] ℚ_[p.1]) (∑ j : Fin n, z j * ((cCoeff j l : ℤ) : ℤ_[p.1]))
      simp only [map_intCast, map_sum, map_mul]
      exact h1
    have h1_eq_0 : (1 : ZMod p.1) = 0 := by
      have hπg : π gM = 1 := by
        simpa using hπ_of_repr gM 1 0 (TR R T).zero_mem (by simp [gM])
      have hπt : ∀ j : Fin n, π (tM j) = 0 := fun j => by
        simpa using hπ_of_repr (tM j) 0 (t j) (ht_mem j) (by simp [tM])
      calc (1 : ZMod p.1) = π gM := hπg.symm
        _ = π (∑ l, (aCoeff l : ℤ) • b l) := by rw [← hg_basis]
        _ = ∑ l, (aCoeff l : ZMod p.1) * π (b l) := by rw [hπ_sum]; simp_rw [hπ_zsmul]
        _ = ∑ l, (PadicInt.toZMod ((aCoeff l : ℤ) : ℤ_[p.1])) * π (b l) := by
            refine Finset.sum_congr rfl fun l _ => ?_; rw [map_intCast]
        _ = ∑ l, (∑ j : Fin n, PadicInt.toZMod (z j) * (cCoeff j l : ZMod p.1)) * π (b l) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hcoeff_eq l, map_sum]
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_; rw [map_mul, map_intCast]
        _ = ∑ j : Fin n, PadicInt.toZMod (z j) * (∑ l, (cCoeff j l : ZMod p.1) * π (b l)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ j : Fin n, PadicInt.toZMod (z j) * π (tM j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [ht_basis j, hπ_sum]; simp_rw [hπ_zsmul]
        _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hπt j, mul_zero]
    exact one_ne_zero h1_eq_0

/-! ### Final proof: Every subring `T : Subring (DR R)` is atomic -/

theorem sub_isAtom (T : Subring (DR R)) : OMA.S_arxiv_2611_31549.IsAtomic (R := T) := by
  classical
  by_cases hall : ∀ x : T, x ≠ 0 → ¬ IsUnit x → ∃ B : ℕ, ∀ L, HasDLen R T x L → L ≤ B
  · intro x hx hnu
    exact atom_of_bdd R T hx hnu (hall x hx hnu)
  · push Not at hall
    obtain ⟨x0, hx0, _, hunb⟩ := hall
    obtain ⟨Rexp, hRexp, hwords⟩ := sub_dvds R T hx0 (fun B => let ⟨L, hL, hgt⟩ := hunb B; ⟨L, hgt, hL⟩)
    obtain ⟨hTQ_eq_B, m0, hm0_pos, hm0X⟩ :=
      sub_rat_alg R T fun I => by
        obtain ⟨i, hi, e, _, hw⟩ := hwords I; exact ⟨i, hi, e, hw⟩
    let m : ℕ := 2 * m0
    have hm_ge2 : 2 ≤ m := by omega
    have hm_pos : 0 < m := by omega
    have hmX : (m : RF ℚ) * RatFunc.X ∈ TR R T := by
      have heq : (m : RF ℚ) * RatFunc.X = (2 : RF ℚ) * ((m0 : RF ℚ) * RatFunc.X) := by
        dsimp [m]; push_cast; ring
      rw [heq]; exact (TR R T).mul_mem (natCast_mem _ 2) hm0X
    have hmD : ∀ f ∈ DR R, (m : RF ℚ) * f ∈ TR R T :=
      sub_int_cond R T hTQ_eq_B fun p =>
        sub_loc_cond R T hRexp hwords hTQ_eq_B hm_pos hmX p
    intro z hz hnu
    have hz_ord_nn : 0 ≤ pOrd X z.1.1 :=
      ((DR_mem_val R (Subtype.coe_ne_coe.mpr (Subtype.coe_ne_coe.mpr hz))).mp z.1.2).1 X (isRet_X R)
    induction hr : (pOrd X z.1.1).toNat using Nat.strong_induction_on generalizing z with
    | h r ih =>
      by_cases hr1 : r ≤ 1
      · exact atom_low_ord R T hz hnu (by omega)
      · have hord_ge2 : 2 ≤ pOrd X z.1.1 := by omega
        have hzD0 : z.1 ≠ 0 := Subtype.coe_ne_coe.mpr hz
        have hzR0 : z.1.1 ≠ 0 := Subtype.coe_ne_coe.mpr hzD0
        obtain ⟨Jp, hJp⟩ := R.hevent_prim z.1.1 hzR0
        obtain ⟨Nc, hNc⟩ := R.ha_cong m hm_ge2
        let n := max Jp Nc
        have han_cong := hNc n (le_max_right _ _)
        have hquot_mem_D : (aR R n - 1) / (m : RF ℚ) ∈ DR R := by
          refine ⟨?_, fun p => (han_cong p).1, fun p => (han_cong p).2⟩
          rw [div_eq_mul_inv]
          refine (BR R).mul_mem ((BR R).sub_mem (aR_mem_BR R n) (BR R).one_mem) ?_
          have : ((m : RF ℚ))⁻¹ = (((m : ℚ)⁻¹ : ℚ) : RF ℚ) := by push_cast; rfl
          rw [this]; exact rat_mem_BR R (m : ℚ)⁻¹
        have han_sub1_in_T : aR R n - 1 ∈ TR R T := by
          have hm_ne : (m : RF ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          have heq : aR R n - 1 = (m : RF ℚ) * ((aR R n - 1) / (m : RF ℚ)) := by
            rw [mul_div_cancel₀ _ hm_ne]
          rw [heq]; exact hmD _ hquot_mem_D
        have han_in_T : aR R n ∈ TR R T := by
          have heq : aR R n = (aR R n - 1) + 1 := by ring
          rw [heq]; exact (TR R T).add_mem han_sub1_in_T (TR R T).one_mem
        let anD : DR R := ⟨aR R n, aR_mem_DR R n⟩
        have hanD_in_T : anD ∈ T := by
          obtain ⟨hD, hT⟩ := (mem_TR_iff R T (aR R n)).mp han_in_T; exact hT
        let anT : T := ⟨anD, hanD_in_T⟩
        have hanT_irr : Irreducible anT := sub_irr_DR R T (atoms_an R n)
        have han_dvd_z : anD ∣ z.1 := by
          have hanD0 : anD ≠ 0 := Subtype.coe_ne_coe.mp (aR_ne_zero R n)
          have hz_val := (DR_mem_val R hzR0).mp z.1.2
          have hprof : ∀ p : PNat,
              (evRF (R.α p) (R.hα_trans p) (aR R n)).valuation =
                (let j := Nat.count Nat.Prime p.1; if j < 2 * n then 0 else if j = 2 * n then 2 else 1) ∧
              (evRF (R.β p) (R.hβ_trans p) (aR R n)).valuation = 0 := fun p =>
            aFK_vprof p (R.α p) (R.β p) (R.hα_trans p) (R.hβ_trans p) (R.hα_val p) (R.hβ_val p)
              n (fun r _ => (R.hF_monic r).ne_zero)
              (fun r _ => by
                have hpeq : nPr (Nat.count Nat.Prime p.1) = p := Subtype.ext (Nat.nth_count p.2)
                let fv : PNat → ℤ := fun q => (evRF (R.α q) (R.hα_trans q) (UR R r)).valuation
                exact (congrArg fv hpeq).symm.trans (R.hU_prim r (Nat.count Nat.Prime p.1)))
              (fun r _ => R.hU_guard r p)
          rw [DR_dvd_iff R hzD0 hanD0]
          refine ⟨fun h hh => ?_, fun p => ?_, fun p => ?_⟩
          · change pOrd h (aR R n) ≤ pOrd h z.1.1
            rw [polyOrd_aR R hh n]
            split_ifs with hX
            · subst hX; omega
            · exact hz_val.1 h hh
          · change (evRF (R.α p) (R.hα_trans p) (aR R n)).valuation ≤ _
            rw [(hprof p).1]
            dsimp only
            split_ifs with h1 h2
            · exact hz_val.2.1 p
            · let j := Nat.count Nat.Prime p.1
              have hpeq : nPr j = p := Subtype.ext (Nat.nth_count p.2)
              let fv : PNat → ℤ := fun q => (evRF (R.α q) (R.hα_trans q) z.1.1).valuation
              have hzj : fv p = pOrd X z.1.1 :=
                (congrArg fv hpeq).symm.trans (hJp j (by dsimp [j, n] at h2 ⊢; omega))
              change 2 ≤ fv p; omega
            · let j := Nat.count Nat.Prime p.1
              have hpeq : nPr j = p := Subtype.ext (Nat.nth_count p.2)
              let fv : PNat → ℤ := fun q => (evRF (R.α q) (R.hα_trans q) z.1.1).valuation
              have hzj : fv p = pOrd X z.1.1 :=
                (congrArg fv hpeq).symm.trans (hJp j (by dsimp [j, n] at h1 ⊢; omega))
              change 1 ≤ fv p; omega
          · change (evRF (R.β p) (R.hβ_trans p) (aR R n)).valuation ≤ _
            rw [(hprof p).2]; exact hz_val.2.2 p
        obtain ⟨yD, hyD_eq⟩ := han_dvd_z
        have hyD_in_T : yD ∈ T := by
          have hsub_in_T : yD.1 - z.1.1 ∈ TR R T := by
            have hm_ne : (m : RF ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
            have heq : yD.1 - z.1.1 = -((m : RF ℚ) * (yD.1 * ((aR R n - 1) / (m : RF ℚ)))) := by
              have hzy : z.1.1 = aR R n * yD.1 := congrArg Subtype.val hyD_eq
              rw [hzy]; field_simp [hm_ne]; ring
            rw [heq]
            exact (TR R T).neg_mem (hmD _ ((DR R).mul_mem yD.2 hquot_mem_D))
          have hy_in : yD.1 ∈ TR R T := by
            have heq : yD.1 = (yD.1 - z.1.1) + z.1.1 := by ring
            rw [heq]; exact (TR R T).add_mem hsub_in_T ((mem_TR_iff R T _).mpr ⟨z.1.2, z.2⟩)
          obtain ⟨_, hT⟩ := (mem_TR_iff R T yD.1).mp hy_in; exact hT
        let yT : T := ⟨yD, hyD_in_T⟩
        have hz_eq_mul : z = anT * yT := Subtype.ext hyD_eq
        have hyT_ne : yT ≠ 0 := fun h0 => hz (by rw [hz_eq_mul, h0, mul_zero])
        have hy_ord : pOrd X yT.1.1 = pOrd X z.1.1 - 1 := by
          have hzy : z.1.1 = aR R n * yT.1.1 := congrArg Subtype.val hyD_eq
          have hsum := pOrd_mul (h := X) (aR_ne_zero R n)
            (Subtype.coe_ne_coe.mpr (Subtype.coe_ne_coe.mpr hyT_ne))
          rw [← hzy, polyOrd_aR R (isRet_X R) n, if_pos rfl] at hsum
          omega
        have hyT_not_unit : ¬ IsUnit yT := by
          intro hu
          rcases (sub_unit_iff R T yT).mp hu with h1 | h1
          · have : yT.1.1 = 1 := congrArg (fun t : T => t.1.1) h1
            rw [this, pOrd_one] at hy_ord; omega
          · have : yT.1.1 = -1 := congrArg (fun t : T => t.1.1) h1
            rw [this, pOrd_neg, pOrd_one] at hy_ord; omega
        obtain ⟨u, p_list, hp_irr, hy_fac⟩ := ih (pOrd X yT.1.1).toNat (by omega) yT hyT_ne hyT_not_unit
          (by omega) rfl
        refine ⟨u, anT :: p_list, fun a ha => ?_, ?_⟩
        · rcases List.mem_cons.mp ha with rfl | hmem
          · exact hanT_irr
          · exact hp_irr a hmem
        · rw [hz_eq_mul, hy_fac, List.prod_cons]; ring

end SubringAtomicity

theorem main_proof :
    ∃ D : Subring (RF ℚ),
      IsFractionRing D (RF ℚ) ∧
      (∀ S : Subring D, OMA.S_arxiv_2611_31549.IsAtomic (R := S)) ∧
      ∃ a : ℕ → D, StrictMono (fun n => Ideal.span ({a n} : Set D)) := by
  obtain ⟨R⟩ := ex_realiz
  exact ⟨DR R, isFrac_DR R, sub_isAtom R, DR_not_ACCP R⟩

end OMA.Arxiv261131549

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_31549.main :=
  OMA.Arxiv261131549.main_proof
