import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H3_R1
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

-- Step Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H1.R1.H3.R1.H3
-- Credit: @zuzztrugga

/-!
# Burnside's p^a q^b theorem for finite nonabelian simple groups

Proves `OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H3_R1.H3`:
no finite nonabelian simple group has at most two distinct prime divisors.

1. A nonabelian simple group of order divisible by at most two primes has a nontrivial element
   whose conjugacy class has prime-power size `p ^ k` (`k ≥ 1`).
2. Applying Wedderburn-Artin over `ℂ` to `MonoidAlgebra ℂ S` gives an algebra isomorphism
   `MonoidAlgebra ℂ S ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ`.
3. Comparing regular-representation traces yields `0 = 1 + ∑_{i ≠ i₀} d i * χ_i(g)`,
   forcing an index `i ≠ i₀` with `χ_i(g) ≠ 0` and `¬ p ∣ d i`.
4. Both `χ_i(g)` and `|g^S| * χ_i(g) / d i` are algebraic integers, so by Bezout
   `α = χ_i(g) / d i` is a nonzero algebraic integer with `‖α‖ < 1` and all algebraic
   conjugates of norm `≤ 1`, contradicting `1 ≤ |minpoly ℤ α (0)|`.
-/

namespace OMA.BurnsidePaQb

open Polynomial

/- Part 1: Element with prime-power conjugacy class size -/

/-- A finite nonabelian simple group cannot have prime-power order `p ^ a`. -/
lemma not_card_prime_pow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p a : ℕ) (hp : p.Prime)
    (hcard : Nat.card S = p ^ a) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p S := IsPGroup.of_card hcard
  have hbot_lt : ⊥ < Subgroup.center S := hP.bot_lt_center
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun x y => ?_⟩⟩
  have hy : y ∈ Subgroup.center S := htop ▸ Subgroup.mem_top y
  exact Subgroup.mem_center_iff.mp hy x

/-- If every prime factor of `n > 0` belongs to `{p, q}`, then `n = p ^ a * q ^ b`. -/
lemma eq_pow_mul_pow_of_prime_dvd {n p q : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (honly : ∀ r : ℕ, r.Prime → r ∣ n → r = p ∨ r = q) :
    n = p ^ n.factorization p * q ^ n.factorization q := by
  have hsub : n.primeFactors ⊆ {p, q} := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    rcases honly r hrp hrd with rfl | rfl <;> simp
  have hprod : ∏ r ∈ ({p, q} : Finset ℕ), r ^ n.factorization r = n := by
    rw [← Finset.prod_subset hsub]
    · exact Nat.prod_factorization_pow_eq_self hn
    · intro r _ hnot
      have hz : n.factorization r = 0 := by
        by_contra hne
        apply hnot
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hne
      rw [hz, pow_zero]
  rw [Finset.prod_pair hpq] at hprod
  exact hprod.symm

/-- Existence of a nontrivial element whose conjugacy class has prime-power cardinality `p ^ k` (`k ≥ 1`). -/
lemma exists_prime_pow_conj_class {S : Type*} [Group S] [Fintype S] [DecidableEq S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (htwo : ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
      p ∣ Nat.card S → q ∣ Nat.card S → r ∣ Nat.card S → p = q ∨ p = r ∨ q = r) :
    ∃ (g : S) (p k : ℕ), g ≠ 1 ∧ p.Prime ∧ 1 ≤ k ∧
      (Finset.univ.image (fun x : S => x * g * x⁻¹)).card = p ^ k := by
  have hcard_pos : 0 < Nat.card S := Nat.card_pos
  have hcard_ne_one : Nat.card S ≠ 1 := by
    intro h1
    have : Subsingleton S := (Nat.card_eq_one_iff_unique.mp h1).1
    exact hnc ⟨⟨fun x y => Subsingleton.elim _ _⟩⟩
  set p := (Nat.card S).minFac
  have hp : p.Prime := Nat.minFac_prime hcard_ne_one
  have hp_dvd : p ∣ Nat.card S := Nat.minFac_dvd (Nat.card S)
  have hex_q : ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ Nat.card S := by
    by_contra hno
    push Not at hno
    have hsub : (Nat.card S).primeFactors ⊆ {p} := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      by_contra hne
      simp only [Finset.mem_singleton] at hne
      exact hno r hrp hne hrd
    have hcard_eq : Nat.card S = p ^ (Nat.card S).factorization p := by
      have hprod : ∏ r ∈ ({p} : Finset ℕ), r ^ (Nat.card S).factorization r = Nat.card S := by
        rw [← Finset.prod_subset hsub]
        · exact Nat.prod_factorization_pow_eq_self hcard_pos.ne'
        · intro r _ hnot
          have hz : (Nat.card S).factorization r = 0 := by
            by_contra hne
            apply hnot
            rw [← Nat.support_factorization]
            exact Finsupp.mem_support_iff.mpr hne
          rw [hz, pow_zero]
      simpa using hprod.symm
    exact not_card_prime_pow hnc p _ hp hcard_eq
  obtain ⟨q, hq, hqp, hq_dvd⟩ := hex_q
  have hpq : p ≠ q := hqp.symm
  set a := (Nat.card S).factorization p
  set b := (Nat.card S).factorization q
  have hcard_pq : Nat.card S = p ^ a * q ^ b := by
    refine eq_pow_mul_pow_of_prime_dvd hcard_pos.ne' hp hq hpq fun r hr hrd => ?_
    rcases htwo p q r hp hq hr hp_dvd hq_dvd hrd with h | h | h
    · exact False.elim (hpq h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have : Fact q.Prime := ⟨hq⟩
  let Q : Sylow q S := Classical.arbitrary (Sylow q S)
  have hQcard : Nat.card Q = q ^ b := Sylow.card_eq_multiplicity Q
  have hbq_pos : 0 < b :=
    Nat.Prime.factorization_pos_of_dvd hq hcard_pos.ne' hq_dvd
  have hQ_gt1 : 1 < Nat.card Q := by
    rw [hQcard]
    exact one_lt_pow₀ hq.one_lt hbq_pos.ne'
  have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp hQ_gt1
  have hQ_pg : IsPGroup q Q := IsPGroup.of_card hQcard
  have hZ_gt : ⊥ < Subgroup.center Q := hQ_pg.bot_lt_center
  obtain ⟨⟨g, hgQ⟩, hgZ, hg_ne1⟩ : ∃ z : Q, z ∈ Subgroup.center Q ∧ z ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hZ_gt.ne'
    ext z
    simp only [Subgroup.mem_bot]
    exact ⟨fun hz => hall z hz, fun hz => hz ▸ Subgroup.one_mem _⟩
  have hg1 : g ≠ 1 := fun h => hg_ne1 (Subtype.ext h)
  let C : Subgroup S := Subgroup.centralizer ({g} : Set S)
  have hQ_le_C : Q.1 ≤ C := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have hcomm := Subgroup.mem_center_iff.mp hgZ ⟨x, hx⟩
    exact congrArg Subtype.val hcomm.symm
  have hQ_dvd_C : Nat.card Q.1 ∣ Nat.card C := Subgroup.card_dvd_of_le hQ_le_C
  have hC_idx : C.index * Nat.card C = Nat.card S := Subgroup.index_mul_card C
  have hidx_dvd_pa : C.index ∣ p ^ a := by
    have h1 : C.index * Nat.card Q.1 ∣ C.index * Nat.card C := mul_dvd_mul_left C.index hQ_dvd_C
    rw [hQcard, hC_idx, hcard_pq] at h1
    exact (mul_dvd_mul_iff_right (pow_ne_zero b hq.ne_zero)).mp h1
  obtain ⟨k, _, hidx_eq⟩ := (Nat.dvd_prime_pow hp).mp hidx_dvd_pa
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0, pow_zero] at hidx_eq
    have hCtop : C = ⊤ := Subgroup.index_eq_one.mp hidx_eq
    have hg_center : g ∈ Subgroup.center S := by
      rw [Subgroup.mem_center_iff]
      intro x
      have hxC : x ∈ C := hCtop ▸ Subgroup.mem_top x
      exact (Subgroup.mem_centralizer_iff.mp hxC g rfl).symm
    have hZtop : Subgroup.center S = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
        (fun hbot => hg1 (Subgroup.mem_bot.mp (hbot ▸ hg_center)))
    apply hnc
    refine ⟨⟨fun x y => ?_⟩⟩
    exact Subgroup.mem_center_iff.mp (hZtop ▸ Subgroup.mem_top y) x
  have hconj_card : (Finset.univ.image (fun x : S => x * g * x⁻¹)).card = C.index := by
    classical
    let f : S ⧸ C → {y : S // y ∈ Finset.univ.image (fun x : S => x * g * x⁻¹)} :=
      Quotient.lift (fun x => ⟨x * g * x⁻¹, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
        (fun x y hxy => by
          apply Subtype.ext
          have hmem : x⁻¹ * y ∈ C := QuotientGroup.leftRel_apply.mp hxy
          have hcomm : g * (x⁻¹ * y) = (x⁻¹ * y) * g :=
            Subgroup.mem_centralizer_iff.mp hmem g rfl
          calc x * g * x⁻¹ = x * (g * (x⁻¹ * y)) * y⁻¹ := by group
            _ = x * ((x⁻¹ * y) * g) * y⁻¹ := by rw [hcomm]
            _ = y * g * y⁻¹ := by group)
    have hf_bij : Function.Bijective f := by
      constructor
      · intro a b hab
        induction a using Quotient.inductionOn' with | h x =>
        induction b using Quotient.inductionOn' with | h y =>
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply, Subgroup.mem_centralizer_iff]
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        have heq : x * g * x⁻¹ = y * g * y⁻¹ := congrArg Subtype.val hab
        calc g * (x⁻¹ * y) = x⁻¹ * (x * g * x⁻¹) * y := by group
          _ = x⁻¹ * (y * g * y⁻¹) * y := by rw [heq]
          _ = (x⁻¹ * y) * g := by group
      · rintro ⟨y, hy⟩
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨(x : S ⧸ C), rfl⟩
    have hcard_eq := Fintype.card_of_bijective hf_bij
    rw [Fintype.card_coe] at hcard_eq
    rw [← hcard_eq, ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  exact ⟨g, p, k, hg1, hp, hk_pos, hconj_card.trans hidx_eq⟩

/- Part 2: Algebraic-integer and complex norm helpers -/

/-- If `-(p : ℂ)⁻¹` is integral over `ℤ` for a prime `p`, contradiction. -/
lemma not_isIntegral_neg_inv_prime {p : ℕ} (hp : p.Prime)
    (hint : IsIntegral ℤ (-(p : ℂ)⁻¹)) : False := by
  have hint_q : IsIntegral ℤ (-(p : ℚ)⁻¹) := by
    obtain ⟨f, hf_monic, hf_eval⟩ := hint
    refine ⟨f, hf_monic, ?_⟩
    have hmap : (algebraMap ℚ ℂ) (aeval (-(p : ℚ)⁻¹) f) = aeval (-(p : ℂ)⁻¹) f := by
      have h1 : (algebraMap ℚ ℂ) (-(p : ℚ)⁻¹) = -(p : ℂ)⁻¹ := by simp
      rw [← h1]
      exact (Polynomial.aeval_algebraMap_apply ℂ (-(p : ℚ)⁻¹) f).symm
    have hev : aeval (-(p : ℂ)⁻¹) f = 0 := hf_eval
    rw [hev] at hmap
    exact (algebraMap ℚ ℂ).injective (hmap.trans (map_zero _).symm)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hmul : (z : ℚ) * (p : ℚ) = -1 := by
    rw [show (z : ℚ) = algebraMap ℤ ℚ z from rfl, hz]
    field_simp
  have hmul_z : z * (p : ℤ) = -1 := by exact_mod_cast hmul
  have hdvd : (p : ℤ) ∣ (-1 : ℤ) := ⟨z, by linarith⟩
  have hdvd_nat : p ∣ 1 := by
    have h1 : ((p : ℤ).natAbs) ∣ ((-1 : ℤ).natAbs) := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using h1
  have hle : p ≤ 1 := Nat.le_of_dvd one_pos hdvd_nat
  exact absurd hp.two_le (by omega)

/-- Upper bound for sum of a multiset of reals bounded by `1`. -/
lemma multiset_sum_le_card_of_le_one (t : Multiset ℝ) (h : ∀ x ∈ t, x ≤ 1) :
    t.sum ≤ (t.card : ℝ) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a r ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have ha := h a (Multiset.mem_cons_self a r)
    have hr := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    linarith

/-- Product of a multiset of reals in `[0, 1]` is `≤ 1`. -/
lemma multiset_prod_le_one_of_mem_Icc (t : Multiset ℝ) (h : ∀ x ∈ t, 0 ≤ x ∧ x ≤ 1) :
    t.prod ≤ 1 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a r ih =>
    rw [Multiset.prod_cons]
    have ha := h a (Multiset.mem_cons_self a r)
    have hr := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    have hr0 : 0 ≤ r.prod := Multiset.prod_nonneg (fun x hx => (h x (Multiset.mem_cons_of_mem hx)).1)
    nlinarith

/-- Norm of a multiset product in `ℂ` equals the product of norms. -/
lemma norm_multiset_prod_complex (t : Multiset ℂ) :
    ‖t.prod‖ = (t.map norm).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a r ih =>
    rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]

/-- Strict equality in the triangle inequality for unit-norm complex numbers forces them all equal. -/
lemma all_eq_of_norm_sum_eq_card (s : Multiset ℂ) (hne : s ≠ 0)
    (hunit : ∀ z ∈ s, ‖z‖ = 1) (hsum : ‖s.sum‖ = s.card) :
    ∃ ζ : ℂ, ∀ z ∈ s, z = ζ := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) :=
    Nat.cast_pos.mpr (Multiset.card_pos.mpr hne)
  have hsum_ne : s.sum ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hsum
    linarith
  set u : ℂ := s.sum / (s.card : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, hsum, Complex.norm_natCast]
    exact div_self hcard_pos.ne'
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    norm_num at hu_norm
  refine ⟨u, fun z hz => ?_⟩
  have hre_le : ∀ w ∈ s, (w / u).re ≤ 1 := fun w hw => by
    have hnw : ‖w / u‖ = 1 := by rw [norm_div, hunit w hw, hu_norm, div_one]
    have hle := Complex.re_le_norm (w / u)
    linarith
  have hre_sum : (s.map (fun w => (w / u).re)).sum = (s.card : ℝ) := by
    have hdiv_aux : ∀ r : Multiset ℂ, (r.map (fun w => w / u)).sum = r.sum / u := fun r => by
      induction r using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih, add_div]
    have hdiv : (s.map (fun w => w / u)).sum = s.sum / u := hdiv_aux s
    have h1 : (s.map (fun w => w / u)).sum = (s.card : ℂ) := by
      rw [hdiv]
      dsimp only [u]
      field_simp [hsum_ne, hcard_pos.ne']
    have h2 : (s.map (fun w => (w / u).re)).sum = ((s.map (fun w => w / u)).sum).re := by
      have := map_multiset_sum Complex.reAddGroupHom (s.map (fun w => w / u))
      simpa [Multiset.map_map] using this.symm
    rw [h2, h1, Complex.natCast_re]
  have hre_eq : (z / u).re = 1 := by
    by_contra hlt_ne
    have hlt : (z / u).re < 1 := lt_of_le_of_ne (hre_le z hz) hlt_ne
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hz
    have hsum_t : (t.map (fun w => (w / u).re)).sum ≤ (t.card : ℝ) := by
      have hle_t := multiset_sum_le_card_of_le_one (t.map (fun w => (w / u).re)) (by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
        exact hre_le w (ht ▸ Multiset.mem_cons_of_mem hw))
      simpa using hle_t
    have htot : (s.map (fun w => (w / u).re)).sum < (s.card : ℝ) := by
      rw [ht, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith
    linarith
  have hnz : ‖z / u‖ = 1 := by rw [norm_div, hunit z hz, hu_norm, div_one]
  have hsq : (z / u).re ^ 2 + (z / u).im ^ 2 = 1 := by
    have h1 := Complex.sq_norm (z / u)
    rw [hnz, one_pow, Complex.normSq_apply] at h1
    nlinarith
  have him : (z / u).im = 0 := by nlinarith
  have hzu : z / u = 1 := Complex.ext (by simp [hre_eq]) (by simp [him])
  exact (div_eq_one_iff_eq hu_ne).mp hzu

/-- Helper: sum of a multiset whose elements belong to an intermediate field `E` belongs to `E`. -/
lemma multiset_sum_mem_intermediateField (E : IntermediateField ℚ ℂ) (s : Multiset ℂ)
    (hs : ∀ z ∈ s, z ∈ E) : s.sum ∈ E := by
  induction s using Multiset.induction_on with
  | empty => exact E.zero_mem
  | cons a t ih =>
    rw [Multiset.sum_cons]
    exact E.add_mem (hs a (Multiset.mem_cons_self a t))
      (ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz)))

/-- Helper: coercion of `pmap`-sum in `E : IntermediateField ℚ ℂ` equals the sum in `ℂ`. -/
lemma coe_pmap_sum_eq (E : IntermediateField ℚ ℂ) (s : Multiset ℂ)
    (hs : ∀ z ∈ s, z ∈ E) :
    ((s.pmap (fun z (hz : z ∈ E) => (⟨z, hz⟩ : E)) hs).sum : ℂ) = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.pmap_cons, Multiset.sum_cons, Multiset.sum_cons, IntermediateField.coe_add]
    congr 1
    exact ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))

/-- A nonzero algebraic integer that is an average of roots of unity cannot have norm `< 1`. -/
lemma not_norm_lt_one_of_isIntegral_avg_roots {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (s : Multiset ℂ) (hcard : s.card = d) (hroot : ∀ ζ ∈ s, ζ ^ n = 1)
    (hα_ne : s.sum / (d : ℂ) ≠ 0)
    (hα_int : IsIntegral ℤ (s.sum / (d : ℂ)))
    (hα_lt : ‖s.sum / (d : ℂ)‖ < 1) : False := by
  classical
  set α : ℂ := s.sum / (d : ℂ)
  set f : ℤ[X] := minpoly ℤ α
  have hf_monic : f.Monic := minpoly.monic hα_int
  have hf_map_eq : f.map (algebraMap ℤ ℚ) = minpoly ℚ α :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα_int).symm
  have hα_int_q : IsIntegral ℚ α := hα_int.tower_top
  have hf_coeff0_ne : f.coeff 0 ≠ 0 := by
    intro h0
    have hq0 : (minpoly ℚ α).coeff 0 = 0 := by
      rw [← hf_map_eq, Polynomial.coeff_map, h0, map_zero]
    exact minpoly.coeff_zero_ne_zero hα_int_q hα_ne hq0
  have h1_le_c0 : (1 : ℝ) ≤ ‖(f.coeff 0 : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have h1 : (1 : ℤ) ≤ |f.coeff 0| := Int.one_le_abs hf_coeff0_ne
    exact_mod_cast h1
  set g : ℂ[X] := f.map (Int.castRingHom ℂ)
  have hg_monic : g.Monic := hf_monic.map (Int.castRingHom ℂ)
  have hg_splits : g.Splits := IsAlgClosed.splits g
  have hg_eq : g = (g.roots.map (fun r => X - C r)).prod :=
    hg_splits.eq_prod_roots_of_monic hg_monic
  have hc0_norm : ‖(f.coeff 0 : ℂ)‖ = (g.roots.map (fun r => ‖r‖)).prod := by
    have h1 : (f.coeff 0 : ℂ) = g.eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      rfl
    conv_lhs => rw [h1, hg_eq]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub]
    rw [norm_multiset_prod_complex, Multiset.map_map]
    simp only [Function.comp_def, norm_neg]
  have hα_mem_roots : α ∈ g.roots := by
    rw [Polynomial.mem_roots hg_monic.ne_zero, Polynomial.IsRoot.def, Polynomial.eval_map]
    exact minpoly.aeval ℤ α
  have hroot_le_one : ∀ β ∈ g.roots, ‖β‖ ≤ 1 := by
    intro β hβ
    have hβ_eval_q : aeval β (minpoly ℚ α) = 0 := by
      have h1 : Polynomial.eval₂ (Int.castRingHom ℂ) β f = 0 := by
        simpa [g, Polynomial.mem_roots hg_monic.ne_zero, Polynomial.IsRoot.def,
          Polynomial.eval_map] using hβ
      rw [← hf_map_eq, Polynomial.aeval_map_algebraMap]
      simpa [Polynomial.aeval_def] using h1
    let Kα : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α} : Set ℂ)
    let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({z : ℂ | z ∈ s})
    have hs_mem_E : ∀ z ∈ s, z ∈ E := fun z hz => IntermediateField.subset_adjoin ℚ _ hz
    have hα_mem_E : α ∈ E := E.div_mem (multiset_sum_mem_intermediateField E s hs_mem_E)
      (E.natCast_mem d)
    have hKα_le_E : Kα ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      exact hx ▸ hα_mem_E
    let pb := IntermediateField.adjoin.powerBasis hα_int_q
    have hpb_val : (pb.gen : ℂ) = α := by
      rw [IntermediateField.adjoin.powerBasis_gen hα_int_q]
      rfl
    have hpb_min : aeval β (minpoly ℚ pb.gen) = 0 := by
      have hgen_eq : minpoly ℚ pb.gen = minpoly ℚ α := by
        rw [IntermediateField.adjoin.powerBasis_gen hα_int_q]
        convert IntermediateField.minpoly_gen ℚ α
        · rfl
        · exact Subsingleton.elim _ _
      rw [hgen_eq]
      exact hβ_eval_q
    let σ₀ : Kα →ₐ[ℚ] ℂ := pb.lift β hpb_min
    have hσ₀_α : σ₀ ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ = β := by
      have hgen : pb.gen = ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ :=
        Subtype.ext hpb_val
      rw [← hgen]
      exact pb.lift_gen β hpb_min
    let : Algebra Kα E := (IntermediateField.inclusion hKα_le_E).toRingHom.toAlgebra
    let : Algebra Kα ℂ := σ₀.toRingHom.toAlgebra
    have : IsScalarTower ℚ Kα E := IsScalarTower.of_algebraMap_eq' rfl
    have : Algebra.IsAlgebraic ℚ E := by
      open IntermediateField.algebraAdjoinAdjoin in
      have hgen_int : ∀ x ∈ ({z : ℂ | z ∈ s} : Set ℂ), IsIntegral ℚ x := fun x hx =>
        ⟨X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', by simp [hroot x hx]⟩
      have : Algebra.IsIntegral ℚ (Algebra.adjoin ℚ ({z : ℂ | z ∈ s} : Set ℂ)) :=
        Algebra.IsIntegral.adjoin hgen_int
      have : Algebra.IsAlgebraic ℚ (Algebra.adjoin ℚ ({z : ℂ | z ∈ s} : Set ℂ)) :=
        Algebra.IsIntegral.isAlgebraic
      exact Algebra.IsAlgebraic.trans ℚ (Algebra.adjoin ℚ ({z : ℂ | z ∈ s} : Set ℂ)) E
    have : Algebra.IsAlgebraic Kα E := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := Kα) (A := E)
    let σ_Kα : E →ₐ[Kα] ℂ := IsAlgClosed.lift
    let σ : E →ₐ[ℚ] ℂ :=
      { toRingHom := σ_Kα.toRingHom
        commutes' := fun q => by
          have h1 : algebraMap ℚ E q = algebraMap Kα E (algebraMap ℚ Kα q) :=
            (IsScalarTower.algebraMap_apply ℚ Kα E q).symm
          rw [h1]
          change σ_Kα (algebraMap Kα E (algebraMap ℚ Kα q)) = algebraMap ℚ ℂ q
          rw [σ_Kα.commutes]
          change σ₀ (algebraMap ℚ Kα q) = algebraMap ℚ ℂ q
          exact σ₀.commutes q }
    have hσ_α : σ ⟨α, hα_mem_E⟩ = β := by
      have h1 : (⟨α, hα_mem_E⟩ : E) =
          algebraMap Kα E ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ := rfl
      rw [h1]
      change σ_Kα (algebraMap Kα E ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩) = β
      rw [σ_Kα.commutes]
      exact hσ₀_α
    have hα_E : (⟨α, hα_mem_E⟩ : E) =
        (s.pmap (fun z (hz : z ∈ E) => (⟨z, hz⟩ : E)) hs_mem_E).sum / (d : E) := by
      apply Subtype.ext
      rw [IntermediateField.coe_div, coe_pmap_sum_eq E s hs_mem_E]
      simp [α]
    have hβ_eq : β = (s.pmap (fun z (hz : z ∈ E) => σ ⟨z, hz⟩) hs_mem_E).sum / (d : ℂ) := by
      rw [← hσ_α, hα_E, map_div₀, map_natCast, map_multiset_sum, Multiset.map_pmap]
    rw [hβ_eq, norm_div, Complex.norm_natCast]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [div_le_one hd_pos]
    set t := s.pmap (fun z (hz : z ∈ E) => σ ⟨z, hz⟩) hs_mem_E
    have ht_card : t.card = d := by simp [t, hcard]
    have ht_le1 : ∀ w ∈ t, ‖w‖ ≤ 1 := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_pmap.mp hw
      have hpow : (σ ⟨z, hs_mem_E z hz⟩) ^ n = 1 := by
        rw [← map_pow]
        have hz1 : (⟨z, hs_mem_E z hz⟩ : E) ^ n = 1 := by
          apply Subtype.ext
          simpa using hroot z hz
        rw [hz1, map_one]
      have hnorm_pow : ‖σ ⟨z, hs_mem_E z hz⟩‖ ^ n = 1 := by
        rw [← norm_pow, hpow, norm_one]
      by_contra hgt
      push Not at hgt
      have : (1 : ℝ) < ‖σ ⟨z, hs_mem_E z hz⟩‖ ^ n := one_lt_pow₀ hgt hn.ne'
      linarith
    calc ‖t.sum‖ ≤ (t.map norm).sum := norm_multiset_sum_le t
      _ ≤ ((t.map norm).card : ℝ) := multiset_sum_le_card_of_le_one (t.map norm) (by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
          exact ht_le1 w hw)
      _ = (d : ℝ) := by simp [ht_card]
  obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hα_mem_roots
  have hprod_rest_le : (rest.map (fun r => ‖r‖)).prod ≤ 1 := by
    refine multiset_prod_le_one_of_mem_Icc (rest.map (fun r => ‖r‖)) fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    exact ⟨norm_nonneg r, hroot_le_one r (hrest ▸ Multiset.mem_cons_of_mem hr)⟩
  have hprod_lt : (g.roots.map (fun r => ‖r‖)).prod < 1 := by
    rw [hrest, Multiset.map_cons, Multiset.prod_cons]
    have h0 : 0 ≤ (rest.map (fun r => ‖r‖)).prod :=
      Multiset.prod_nonneg (fun x hx => by
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
        exact norm_nonneg r)
    nlinarith [norm_nonneg α]
  linarith [h1_le_c0, hc0_norm, hprod_lt]

/- Part 3: Matrix algebra helpers -/

/-- A matrix commuting with every matrix is a scalar multiple of the identity. -/
lemma matrix_eq_scalar_of_central {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℂ)
    (hcent : ∀ B : Matrix (Fin d) (Fin d) ℂ, A * B = B * A) :
    ∃ c : ℂ, A = c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  refine ⟨A i0 i0, ?_⟩
  ext r s
  by_cases hrs : r = s
  · subst hrs
    have h := congrFun (congrFun (hcent (Matrix.single r i0 1)) r) i0
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply] at h
    rw [Finset.sum_eq_single r, Finset.sum_eq_single i0] at h
    · simpa [Matrix.smul_apply, Matrix.one_apply] using h
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · have h := congrFun (congrFun (hcent (Matrix.single s s 1)) r) s
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply] at h
    rw [Finset.sum_eq_single s, Finset.sum_eq_single s] at h
    · simp only [and_self, ↓reduceIte, mul_one, Ne.symm hrs, false_and, zero_mul] at h
      simpa [Matrix.smul_apply, Matrix.one_apply, hrs] using h
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- If every matrix in `Matrix (Fin d) (Fin d) ℂ` is a scalar multiple of `1`, then `d = 1`. -/
lemma eq_one_of_forall_scalar {d : ℕ} [NeZero d]
    (h : ∀ A : Matrix (Fin d) (Fin d) ℂ, ∃ c : ℂ, A = c • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    d = 1 := by
  by_contra hd1
  have hd2 : 2 ≤ d := by have := NeZero.ne d; omega
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨c, hc⟩ := h (Matrix.single i0 i1 1)
  have h01 := congrFun (congrFun hc i0) i1
  simp [Matrix.single, Matrix.smul_apply, hne] at h01

/-- Any `ℂ`-algebra hom `Matrix (Fin d) (Fin d) ℂ →ₐ[ℂ] ℂ` forces `d = 1`. -/
lemma eq_one_of_algHom_matrix_to_field {d : ℕ} [NeZero d]
    (φ : Matrix (Fin d) (Fin d) ℂ →ₐ[ℂ] ℂ) : d = 1 := by
  by_contra hd1
  have hd2 : 2 ≤ d := by have := NeZero.ne d; omega
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hcomm : ∀ A B : Matrix (Fin d) (Fin d) ℂ, φ (A * B) = φ (B * A) := fun A B => by
    rw [map_mul, map_mul, mul_comm]
  have heq_diag : ∀ r : Fin d, φ (Matrix.single r r 1) = φ (Matrix.single i0 i0 1) := fun r => by
    have h1 : Matrix.single r i0 (1 : ℂ) * Matrix.single i0 r 1 = Matrix.single r r 1 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single i0]
      · by_cases ha : r = a <;> by_cases hb : r = b <;> simp [ha, hb]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have h2 : Matrix.single i0 r (1 : ℂ) * Matrix.single r i0 1 = Matrix.single i0 i0 1 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single r]
      · by_cases ha : i0 = a <;> by_cases hb : i0 = b <;> simp [ha, hb]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [← h1, hcomm, h2]
  have hprod0 : Matrix.single i0 i0 (1 : ℂ) * Matrix.single i1 i1 1 = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i0
    · subst hk; simp [Ne.symm hne]
    · simp [Ne.symm hk]
  have hsq0 : φ (Matrix.single i0 i0 1) * φ (Matrix.single i0 i0 1) = 0 := by
    calc φ (Matrix.single i0 i0 1) * φ (Matrix.single i0 i0 1)
        = φ (Matrix.single i0 i0 1) * φ (Matrix.single i1 i1 1) := by rw [heq_diag i1]
      _ = φ (Matrix.single i0 i0 1 * Matrix.single i1 i1 1) := (map_mul φ _ _).symm
      _ = 0 := by rw [hprod0, map_zero]
  have hzero : φ (Matrix.single i0 i0 1) = 0 := mul_self_eq_zero.mp hsq0
  have hsum1 : ∑ r : Fin d, Matrix.single r r (1 : ℂ) = 1 := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b <;> simp [hab]
    · intro k _ hk; simp [hk]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have h10 : (1 : ℂ) = 0 := by
    calc (1 : ℂ) = φ 1 := (map_one φ).symm
      _ = φ (∑ r : Fin d, Matrix.single r r 1) := by rw [hsum1]
      _ = ∑ r : Fin d, φ (Matrix.single r r 1) := map_sum φ _ _
      _ = ∑ _r : Fin d, (0 : ℂ) := Finset.sum_congr rfl fun r _ => (heq_diag r).trans hzero
      _ = 0 := Finset.sum_const_zero
  exact one_ne_zero h10

/-- Trace of left-multiplication by `single g 1` on `MonoidAlgebra ℂ S` is `0` for `g ≠ 1`. -/
lemma trace_mulLeft_monoidAlgebra_ne_one {S : Type*} [Group S] [Fintype S] [DecidableEq S]
    {g : S} (hg : g ≠ 1) :
    LinearMap.trace ℂ (MonoidAlgebra ℂ S) (LinearMap.mulLeft ℂ (MonoidAlgebra.single g (1 : ℂ))) = 0 := by
  let b : Module.Basis S ℂ (MonoidAlgebra ℂ S) :=
    Finsupp.basisSingleOne.map (MonoidAlgebra.coeffLinearEquiv ℂ).symm
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  change ∑ x : S, LinearMap.toMatrix b b (LinearMap.mulLeft ℂ (MonoidAlgebra.single g (1 : ℂ))) x x = 0
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
  have hbx : b x = MonoidAlgebra.single x (1 : ℂ) := rfl
  rw [hbx, MonoidAlgebra.single_mul_single, one_mul]
  change (Finsupp.single (g * x) (1 : ℂ)) x = 0
  rw [Finsupp.single_apply, if_neg]
  intro heq
  exact hg (mul_right_cancel (heq.trans (one_mul x).symm))

/-- Trace of left-multiplication on a finite product of matrix algebras equals `∑ i, d i * (M i).trace`. -/
lemma trace_mulLeft_pi_matrix {m : ℕ} {d : Fin m → ℕ}
    (M : Π i : Fin m, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    LinearMap.trace ℂ (Π i : Fin m, Matrix (Fin (d i)) (Fin (d i)) ℂ) (LinearMap.mulLeft ℂ M) =
      ∑ i : Fin m, (d i : ℂ) * (M i).trace := by
  let idx := Σ i : Fin m, Fin (d i) × Fin (d i)
  let b : Module.Basis idx ℂ (Π i : Fin m, Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
    Pi.basis (fun i => Matrix.stdBasis ℂ (Fin (d i)) (Fin (d i)))
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  change ∑ p : idx, LinearMap.toMatrix b b (LinearMap.mulLeft ℂ M) p p = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm : ∀ p : Fin (d i) × Fin (d i),
      LinearMap.toMatrix b b (LinearMap.mulLeft ℂ M) ⟨i, p⟩ ⟨i, p⟩ = M i p.1 p.1 := by
    rintro ⟨r, c⟩
    rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
    have hbi : b ⟨i, (r, c)⟩ =
        (Pi.single i (Matrix.single r c (1 : ℂ)) : Π j : Fin m, Matrix (Fin (d j)) (Fin (d j)) ℂ) := by
      dsimp only [b]
      rw [Pi.basis_apply, Matrix.stdBasis_eq_single]
    rw [hbi]
    have hrepr : ∀ v : Π j : Fin m, Matrix (Fin (d j)) (Fin (d j)) ℂ,
        b.repr v ⟨i, (r, c)⟩ = v i r c := fun v => by
      dsimp only [b]
      rw [Pi.basis_repr]
      simp [Matrix.stdBasis]
    rw [hrepr]
    have hmul : (M * (Pi.single i (Matrix.single r c (1 : ℂ)) :
        Π j : Fin m, Matrix (Fin (d j)) (Fin (d j)) ℂ)) i = M i * Matrix.single r c 1 := by
      simp [Pi.mul_apply]
    rw [hmul]
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  change ∑ r : Fin (d i), ∑ _c : Fin (d i), M i r r = (d i : ℂ) * ∑ r : Fin (d i), M i r r
  simp [Finset.mul_sum, mul_comm]

/-- If `A^n = 1` (`n > 0`) and every eigenvalue of `A` equals `ζ`, then `A = ζ • 1`. -/
lemma matrix_eq_scalar_of_pow_eq_one_and_roots_eq {d n : ℕ} [NeZero d] (hn : 0 < n)
    (A : Matrix (Fin d) (Fin d) ℂ) (hAn : A ^ n = 1) (ζ : ℂ)
    (hroots : ∀ r ∈ A.charpoly.roots, r = ζ) :
    A = ζ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hmin_dvd_xn : minpoly ℂ A ∣ (X : ℂ[X]) ^ n - 1 := by
    refine minpoly.dvd ℂ A ?_
    simp [hAn]
  have hsep_xn : ((X : ℂ[X]) ^ n - 1).Separable := by
    simpa using Polynomial.separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr hn.ne') one_ne_zero
  have hsep_min : (minpoly ℂ A).Separable := hsep_xn.of_dvd hmin_dvd_xn
  have hmin_dvd_char : minpoly ℂ A ∣ A.charpoly :=
    minpoly.dvd ℂ A (Matrix.aeval_self_charpoly A)
  have hchar_eq : A.charpoly = (X - C ζ) ^ d := by
    have hsp := IsAlgClosed.splits A.charpoly
    have hmon := Matrix.charpoly_monic A
    rw [hsp.eq_prod_roots_of_monic hmon]
    have hcard : A.charpoly.roots.card = d := by
      rw [← hsp.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hmap : A.charpoly.roots.map (fun r => X - C r) = Multiset.replicate d (X - C ζ) := by
      refine Multiset.eq_replicate.mpr ⟨by simp [hcard], fun p hp => ?_⟩
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
      rw [hroots r hr]
    rw [hmap, Multiset.prod_replicate]
  have hmin_dvd_pow : minpoly ℂ A ∣ (X - C ζ) ^ d := hchar_eq ▸ hmin_dvd_char
  have hA_int : IsIntegral ℂ A :=
    ⟨A.charpoly, Matrix.charpoly_monic A, Matrix.aeval_self_charpoly A⟩
  have hmin_splits : (minpoly ℂ A).Splits := IsAlgClosed.splits _
  have hmin_monic : (minpoly ℂ A).Monic := minpoly.monic hA_int
  have hmin_eq : minpoly ℂ A = X - C ζ := by
    have hroots_sub : ∀ r ∈ (minpoly ℂ A).roots, r = ζ := fun r hr => by
      obtain ⟨Q, hQ⟩ := hmin_dvd_pow
      have hmr : (minpoly ℂ A).eval r = 0 := (Polynomial.mem_roots hmin_monic.ne_zero).mp hr
      have hroot_pow : ((X - C ζ) ^ d).eval r = 0 := by
        rw [hQ, Polynomial.eval_mul, hmr, zero_mul]
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        pow_eq_zero_iff (NeZero.ne d), sub_eq_zero] at hroot_pow
      exact hroot_pow
    have hnodup : (minpoly ℂ A).roots.Nodup := Polynomial.nodup_roots hsep_min
    have hcard_pos : 0 < (minpoly ℂ A).roots.card := by
      rw [← hmin_splits.natDegree_eq_card_roots]
      exact minpoly.natDegree_pos hA_int
    have hcard_le : (minpoly ℂ A).roots.card ≤ 1 := by
      have hsub : (minpoly ℂ A).roots ≤ ({ζ} : Multiset ℂ) := by
        rw [Multiset.le_iff_count]
        intro r
        by_cases hr : r ∈ (minpoly ℂ A).roots
        · have hreq := hroots_sub r hr
          subst hreq
          have hc1 : (minpoly ℂ A).roots.count r ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnodup r
          simpa using hc1
        · rw [Multiset.count_eq_zero_of_notMem hr]
          exact Nat.zero_le _
      exact (Multiset.card_le_card hsub).trans (by simp)
    have hcard1 : (minpoly ℂ A).roots.card = 1 := by omega
    obtain ⟨r, hr_eq⟩ := Multiset.card_eq_one.mp hcard1
    have hreq : r = ζ := hroots_sub r (hr_eq ▸ Multiset.mem_singleton_self r)
    rw [hmin_splits.eq_prod_roots_of_monic hmin_monic, hr_eq, hreq]
    simp
  have haev : aeval A (X - C ζ) = 0 := hmin_eq ▸ minpoly.aeval ℂ A
  simpa [sub_eq_zero, Algebra.algebraMap_eq_smul_one] using haev

/- Part 4: Burnside's conjugacy class lemma via Wedderburn-Artin -/

/-- No finite nonabelian simple group has a nontrivial element of prime-power conjugacy class size. -/
lemma not_prime_pow_conj_class {S : Type*} [Group S] [Fintype S] [DecidableEq S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {g : S} {p k : ℕ}
    (hg1 : g ≠ 1) (hp : p.Prime) (_hk : 1 ≤ k)
    (hconj : (Finset.univ.image (fun x : S => x * g * x⁻¹)).card = p ^ k) : False := by
  have : NeZero (Nat.card S : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  -- Wedderburn-Artin decomposition of `ℂ[S]` over algebraically closed `ℂ`.
  obtain ⟨m, d, hd_nz, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ S)
  let ρ : ∀ i : Fin m, S →* Matrix (Fin (d i)) (Fin (d i)) ℂ := fun i =>
    { toFun := fun x => e (MonoidAlgebra.single x 1) i
      map_one' := by
        have h1 : (MonoidAlgebra.single (1 : S) (1 : ℂ)) = 1 := rfl
        rw [h1, map_one]; rfl
      map_mul' := fun x y => by
        have hm : MonoidAlgebra.single (x * y) (1 : ℂ) =
            MonoidAlgebra.single x 1 * MonoidAlgebra.single y 1 := by
          rw [MonoidAlgebra.single_mul_single, one_mul]
        rw [hm, map_mul]; rfl }
  let χ : Fin m → S → ℂ := fun i x => (ρ i x).trace
  -- Step A: Regular-representation trace identity `∑ i, d i * χ i g = 0`.
  have hsum_zero : ∑ i : Fin m, (d i : ℂ) * χ i g = 0 := by
    have htr1 := trace_mulLeft_monoidAlgebra_ne_one hg1
    have hconj_lin :
        e.toLinearEquiv.conj (LinearMap.mulLeft ℂ (MonoidAlgebra.single g (1 : ℂ))) =
          LinearMap.mulLeft ℂ (e (MonoidAlgebra.single g 1)) := by
      ext v
      simp [LinearEquiv.conj_apply]
    have htr2 : LinearMap.trace ℂ (MonoidAlgebra ℂ S)
        (LinearMap.mulLeft ℂ (MonoidAlgebra.single g (1 : ℂ))) =
        LinearMap.trace ℂ (Π i : Fin m, Matrix (Fin (d i)) (Fin (d i)) ℂ)
          (LinearMap.mulLeft ℂ (e (MonoidAlgebra.single g 1))) := by
      rw [← hconj_lin, LinearMap.trace_conj']
    rw [htr1, trace_mulLeft_pi_matrix] at htr2
    exact htr2.symm
  -- Step B: Locate the unique trivial coordinate `i₀ : Fin m` using the augmentation map.
  let aug : MonoidAlgebra ℂ S →ₐ[ℂ] ℂ := MonoidAlgebra.lift ℂ ℂ S (1 : S →* ℂ)
  have haug_single : ∀ x : S, aug (MonoidAlgebra.single x 1) = 1 := fun x => by
    simp [aug]
  let ψ : (Π i : Fin m, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] ℂ := aug.comp e.symm.toAlgHom
  have hψ_idem_val : ∀ i : Fin m, ψ (Pi.single i 1) = 0 ∨ ψ (Pi.single i 1) = 1 := fun i => by
    have hsq : (Pi.single i (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
        Π j : Fin m, Matrix (Fin (d j)) (Fin (d j)) ℂ) * Pi.single i 1 = Pi.single i 1 := by
      ext j r c
      by_cases hj : j = i
      · subst hj; simp [Pi.mul_apply, Pi.single_eq_same]
      · simp [Pi.mul_apply, Pi.single_eq_of_ne hj]
    have h := congrArg ψ hsq
    rw [map_mul] at h
    have h0 : ψ (Pi.single i 1) * (ψ (Pi.single i 1) - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (sub_eq_zero.mp h2)
  have hsum_idem : ∑ i : Fin m, (Pi.single i (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
      Π j : Fin m, Matrix (Fin (d j)) (Fin (d j)) ℂ) = 1 := by
    ext j r c
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hex_i0 : ∃ i0 : Fin m, ψ (Pi.single i0 1) = 1 := by
    by_contra hno
    push Not at hno
    have hall0 : ∀ i : Fin m, ψ (Pi.single i 1) = 0 := fun i =>
      (hψ_idem_val i).resolve_right (hno i)
    have h10 : (1 : ℂ) = 0 := by
      calc (1 : ℂ) = ψ 1 := (map_one ψ).symm
        _ = ψ (∑ i : Fin m, Pi.single i 1) := by rw [hsum_idem]
        _ = ∑ i : Fin m, ψ (Pi.single i 1) := map_sum ψ _ _
        _ = 0 := Finset.sum_eq_zero fun i _ => hall0 i
    exact one_ne_zero h10
  obtain ⟨i0, hi0⟩ := hex_i0
  let ψ0 : Matrix (Fin (d i0)) (Fin (d i0)) ℂ →ₐ[ℂ] ℂ :=
    { toFun := fun A => ψ (Pi.single i0 A)
      map_one' := hi0
      map_mul' := fun A B => by
        rw [← map_mul]
        congr 1
        ext j r c
        by_cases hj : j = i0
        · subst hj; simp [Pi.mul_apply, Pi.single_eq_same]
        · simp [Pi.mul_apply, Pi.single_eq_of_ne hj]
      map_zero' := by simp
      map_add' := fun A B => by rw [← map_add, Pi.single_add]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Pi.single_smul, map_smul, hi0, smul_eq_mul, mul_one]
        rfl }
  have hd_i0 : d i0 = 1 := eq_one_of_algHom_matrix_to_field ψ0
  have hχ_i0 : ∀ x : S, χ i0 x = 1 := fun x => by
    have hval : ψ0 (ρ i0 x) = 1 := by
      change ψ (Pi.single i0 (e (MonoidAlgebra.single x 1) i0)) = 1
      have hmul_eq : Pi.single i0 (e (MonoidAlgebra.single x 1) i0) =
          Pi.single i0 1 * e (MonoidAlgebra.single x 1) := by
        ext j r c
        by_cases hj : j = i0
        · subst hj; simp [Pi.mul_apply, Pi.single_eq_same]
        · simp [Pi.mul_apply, Pi.single_eq_of_ne hj]
      rw [hmul_eq, map_mul, hi0, one_mul]
      simp [ψ, haug_single]
    let z0 : Fin (d i0) := ⟨0, by omega⟩
    have hmat : ρ i0 x = (ρ i0 x z0 z0) • (1 : Matrix (Fin (d i0)) (Fin (d i0)) ℂ) := by
      ext r c
      have hr : r = z0 := Fin.ext (by omega)
      have hc : c = z0 := Fin.ext (by omega)
      subst hr hc
      simp [Matrix.smul_apply]
    have hsc : ρ i0 x z0 z0 = 1 := by
      have h1 := congrArg ψ0 hmat
      rw [hval, map_smul, map_one, smul_eq_mul, mul_one] at h1
      exact h1.symm
    change (ρ i0 x).trace = 1
    rw [hmat, hsc, one_smul, Matrix.trace_one, Fintype.card_fin, hd_i0, Nat.cast_one]
  -- Helper: any element of `MonoidAlgebra ℂ S` is a finite `ℂ`-linear combination of `single x 1`.
  have hma_sum : ∀ w : MonoidAlgebra ℂ S, w = ∑ x : S, w.coeff x • MonoidAlgebra.single x (1 : ℂ) := by
    intro w
    apply MonoidAlgebra.ext
    ext y
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single y]
    · simp
    · intro x _ hxy
      simp [hxy]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  -- Step C: For every `i ≠ i0`, `d i ≠ 1` and `ρ i g` is NOT a scalar matrix.
  have hd_ne_one : ∀ i : Fin m, i ≠ i0 → d i ≠ 1 := by
    intro i hi hdi1
    let z0 : Fin (d i) := ⟨0, by omega⟩
    have hmat_eq : ∀ A : Matrix (Fin (d i)) (Fin (d i)) ℂ,
        A = (A z0 z0) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := fun A => by
      ext r c
      have hr : r = z0 := Fin.ext (by omega)
      have hc : c = z0 := Fin.ext (by omega)
      subst hr hc
      simp [Matrix.smul_apply]
    let φ : S →* ℂˣ :=
      { toFun := fun x => Units.mkOfMulEqOne (ρ i x z0 z0) (ρ i x⁻¹ z0 z0) (by
          have h1 : (ρ i x * ρ i x⁻¹) z0 z0 = 1 := by
            rw [← map_mul, mul_inv_cancel, map_one, Matrix.one_apply_eq]
          rw [hmat_eq (ρ i x), hmat_eq (ρ i x⁻¹), smul_mul_smul_comm, mul_one,
            Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
          exact h1)
        map_one' := by
          apply Units.ext
          change ρ i 1 z0 z0 = 1
          rw [map_one, Matrix.one_apply_eq]
        map_mul' := fun x y => by
          apply Units.ext
          change ρ i (x * y) z0 z0 = ρ i x z0 z0 * ρ i y z0 z0
          rw [map_mul]
          conv_lhs => rw [hmat_eq (ρ i x), hmat_eq (ρ i y)]
          simp only [smul_mul_smul_comm, mul_one, Matrix.smul_apply, Matrix.one_apply_eq,
            smul_eq_mul] }
    have hker_top : φ.ker = ⊤ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance with hbot | htop
      · exfalso
        have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hbot
        exact hnc ⟨⟨fun x y => hinj (by rw [map_mul, map_mul, mul_comm])⟩⟩
      · exact htop
    have hρ_triv : ∀ x : S, ρ i x = 1 := fun x => by
      have hx : x ∈ φ.ker := hker_top ▸ Subgroup.mem_top x
      have hx1 : ρ i x z0 z0 = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hx)
      rw [hmat_eq (ρ i x), hx1, one_smul]
    have he_eq : ∀ z : MonoidAlgebra ℂ S, e z i = (aug z) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
      intro z
      rw [hma_sum z, map_sum, map_sum, Finset.sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, map_smul, Pi.smul_apply, haug_single x, smul_eq_mul, mul_one]
      change z.coeff x • ρ i x = z.coeff x • 1
      rw [hρ_triv x]
    let z_i : MonoidAlgebra ℂ S := e.symm (Pi.single i 1)
    have haug_zi : aug z_i = 0 := by
      have hmul : (Pi.single i0 (1 : Matrix (Fin (d i0)) (Fin (d i0)) ℂ) :
          Π j : Fin m, Matrix (Fin (d j)) (Fin (d j)) ℂ) * Pi.single i 1 = 0 := by
        ext j r c
        by_cases hj : j = i0
        · subst hj; simp [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi.symm]
        · simp [Pi.mul_apply, Pi.single_eq_of_ne hj]
      have h1 : ψ (Pi.single i0 1) * ψ (Pi.single i 1) = 0 := by
        rw [← map_mul, hmul, map_zero]
      rw [hi0, one_mul] at h1
      exact h1
    have hzi_i : e z_i i = 1 := by simp [z_i]
    rw [he_eq z_i, haug_zi, zero_smul] at hzi_i
    have h01 := congrFun (congrFun hzi_i z0) z0
    simp at h01
  have hnot_scalar : ∀ i : Fin m, i ≠ i0 → ∀ c : ℂ, ρ i g ≠ c • 1 := by
    intro i hi c hc
    let K : Subgroup S :=
      { carrier := {x : S | ∃ a : ℂ, ρ i x = a • 1}
        mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [map_mul, ha, hb, smul_mul_smul_comm, mul_one]⟩
        one_mem' := ⟨1, by rw [map_one, one_smul]⟩
        inv_mem' := fun {x} ⟨a, ha⟩ => by
          have ha_ne : a ≠ 0 := by
            intro h0
            rw [h0, zero_smul] at ha
            have h1 : ρ i x * ρ i x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
            rw [ha, zero_mul] at h1
            have := congrFun (congrFun h1 ⟨0, Nat.pos_of_ne_zero (NeZero.ne (d i))⟩)
              ⟨0, Nat.pos_of_ne_zero (NeZero.ne (d i))⟩
            simp at this
          refine ⟨a⁻¹, ?_⟩
          have h1 : ρ i x * ρ i x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
          rw [ha, smul_mul_assoc, one_mul] at h1
          calc ρ i x⁻¹ = a⁻¹ • (a • ρ i x⁻¹) := by rw [smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
            _ = a⁻¹ • 1 := by rw [h1] }
    have hK_norm : K.Normal := ⟨fun x ⟨a, ha⟩ y => ⟨a, by
      rw [map_mul, map_mul, ha, mul_smul_comm, mul_one, smul_mul_assoc, ← map_mul,
        mul_inv_cancel, map_one]⟩⟩
    have hgK : g ∈ K := ⟨c, hc⟩
    have hKtop : K = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal K hK_norm).resolve_left
        (fun hbot => hg1 (Subgroup.mem_bot.mp (hbot ▸ hgK)))
    have hall_scalar : ∀ A : Matrix (Fin (d i)) (Fin (d i)) ℂ, ∃ a : ℂ, A = a • 1 := by
      intro A
      let z := e.symm (Pi.single i A)
      have hz_sc : ∀ x : S, ∃ a : ℂ, ρ i x = a • 1 := fun x => by
        have hx : x ∈ K := hKtop ▸ Subgroup.mem_top x
        exact hx
      choose sc hsc using hz_sc
      refine ⟨∑ x : S, z.coeff x * sc x, ?_⟩
      have hzi : e z i = A := by simp [z]
      conv_lhs => rw [← hzi, hma_sum z]
      rw [map_sum, Finset.sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, Pi.smul_apply]
      change z.coeff x • ρ i x = (z.coeff x * sc x) • 1
      rw [hsc x, smul_smul]
    exact hd_ne_one i hi (eq_one_of_forall_scalar hall_scalar)
  -- Step D: For every `i`, `χ i g` is a sum of `d i` roots of unity (hence integral over `ℤ`).
  set n := Fintype.card S
  have hn_pos : 0 < n := Fintype.card_pos
  have hgn : g ^ n = 1 := pow_card_eq_one
  have hroots_info : ∀ i : Fin m,
      (ρ i g).charpoly.roots.card = d i ∧
      (∀ ζ ∈ (ρ i g).charpoly.roots, ζ ^ n = 1) ∧
      χ i g = (ρ i g).charpoly.roots.sum := by
    intro i
    have hsp := IsAlgClosed.splits (ρ i g).charpoly
    have hcard : (ρ i g).charpoly.roots.card = d i := by
      rw [← hsp.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have htr : χ i g = (ρ i g).charpoly.roots.sum :=
      Matrix.trace_eq_sum_roots_charpoly_of_splits hsp
    have hpow1 : (ρ i g) ^ n = 1 := by rw [← map_pow, hgn, map_one]
    have hrt : ∀ ζ ∈ (ρ i g).charpoly.roots, ζ ^ n = 1 := by
      intro ζ hζ
      have hisroot : (ρ i g).charpoly.IsRoot ζ :=
        (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hζ
      let f_lin : Module.End ℂ (Fin (d i) → ℂ) := Matrix.toLin' (ρ i g)
      have heig : f_lin.HasEigenvalue ζ := by
        rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
        simpa [f_lin, Matrix.charpoly_toLin'] using hisroot
      obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
      have hv_ne : v ≠ 0 := hv.2
      have hv_eq : (ρ i g).mulVec v = ζ • v := by
        simpa [f_lin, Matrix.toLin'_apply] using hv.apply_eq_smul
      have hpow_v : ∀ t : ℕ, ((ρ i g) ^ t).mulVec v = (ζ ^ t) • v := fun t => by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eq, smul_smul,
            pow_succ', mul_comm]
      have h1 : (ζ ^ n) • v = v := by
        have h2 := hpow_v n
        rw [hpow1, Matrix.one_mulVec] at h2
        exact h2.symm
      have h2 : (ζ ^ n - 1) • v = 0 := by rw [sub_smul, one_smul, h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv_ne)
    exact ⟨hcard, hrt, htr⟩
  have hχ_int : ∀ i : Fin m, IsIntegral ℤ (χ i g) := by
    intro i
    obtain ⟨_, hrt, htr⟩ := hroots_info i
    rw [htr]
    have hint_each : ∀ ζ ∈ (ρ i g).charpoly.roots, IsIntegral ℤ ζ := fun ζ hζ =>
      ⟨X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn_pos.ne', by simp [hrt ζ hζ]⟩
    generalize (ρ i g).charpoly.roots = s at hint_each ⊢
    induction s using Multiset.induction_on with
    | empty => exact isIntegral_zero
    | cons a t ih =>
      rw [Multiset.sum_cons]
      exact (hint_each a (Multiset.mem_cons_self a t)).add
        (ih fun ζ hζ => hint_each ζ (Multiset.mem_cons_of_mem hζ))
  -- Step E: Pick `i ≠ i0` with `χ i g ≠ 0` and `¬ p ∣ d i`.
  have hex_good : ∃ i : Fin m, i ≠ i0 ∧ χ i g ≠ 0 ∧ ¬ p ∣ d i := by
    by_contra hno
    push Not at hno
    have hsplit : (1 : ℂ) + ∑ i ∈ Finset.univ.erase i0, (d i : ℂ) * χ i g = 0 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i => (d i : ℂ) * χ i g) (Finset.mem_univ i0)
      rw [hd_i0, Nat.cast_one, hχ_i0 g, mul_one, hsum_zero] at h1
      exact h1
    have hdiv_sum : -(p : ℂ)⁻¹ =
        ∑ i ∈ Finset.univ.erase i0, ((d i / p : ℕ) : ℂ) * χ i g := by
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      apply mul_left_cancel₀ hp_ne
      rw [mul_neg, mul_inv_cancel₀ hp_ne, Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.univ.erase i0,
          (p : ℂ) * (((d i / p : ℕ) : ℂ) * χ i g) = (d i : ℂ) * χ i g := fun i hi => by
        by_cases hχ0 : χ i g = 0
        · simp [hχ0]
        · have hdvd : p ∣ d i := hno i (Finset.ne_of_mem_erase hi) hχ0
          rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
      rw [Finset.sum_congr rfl hterm]
      linear_combination -hsplit
    have hint_neg_inv : IsIntegral ℤ (-(p : ℂ)⁻¹) := by
      rw [hdiv_sum]
      refine IsIntegral.sum _ fun i _ => ?_
      have hi_int : IsIntegral ℤ (((d i / p : ℕ) : ℂ)) := by
        convert isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := ((d i / p : ℕ) : ℤ))
        norm_cast
      exact hi_int.mul (hχ_int i)
    exact not_isIntegral_neg_inv_prime hp hint_neg_inv
  obtain ⟨i, hi_ne, hχ_ne, hndvd⟩ := hex_good
  -- Step F: Integrality of `ω = |g^S| * χ i g / d i` via central class sum in `ℤ[S]`.
  let Cset : Finset S := Finset.univ.image (fun x : S => x * g * x⁻¹)
  let Kz : MonoidAlgebra ℤ S := ∑ x ∈ Cset, MonoidAlgebra.single x (1 : ℤ)
  have hKz_int : ∃ P : ℤ[X], P.Monic ∧ Polynomial.aeval Kz P = 0 := by
    let lK : Module.End ℤ (MonoidAlgebra ℤ S) := LinearMap.mulLeft ℤ Kz
    refine ⟨lK.charpoly, LinearMap.charpoly_monic lK, ?_⟩
    have hch : Polynomial.aeval lK lK.charpoly = 0 := LinearMap.aeval_self_charpoly lK
    have hact : ∀ Q : ℤ[X], (Polynomial.aeval lK Q) (1 : MonoidAlgebra ℤ S) =
        Polynomial.aeval Kz Q := fun Q => by
      induction Q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
      | monomial r a =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul, LinearMap.smul_apply]
        have hpow : ∀ t : ℕ, (lK ^ t) (1 : MonoidAlgebra ℤ S) = Kz ^ t := fun t => by
          induction t with
          | zero => simp
          | succ t iht =>
            rw [pow_succ', Module.End.mul_apply, iht, pow_succ']
            rfl
        rw [hpow r]
    rw [← hact, hch, LinearMap.zero_apply]
  let zToC : MonoidAlgebra ℤ S →+* MonoidAlgebra ℂ S :=
    MonoidAlgebra.mapRingHom (M := S) (Int.castRingHom ℂ)
  let Kc : MonoidAlgebra ℂ S := zToC Kz
  have hKc_eq : Kc = ∑ x ∈ Cset, MonoidAlgebra.single x (1 : ℂ) := by
    simp [Kc, Kz, zToC, map_sum]
  have hKc_central : ∀ w : MonoidAlgebra ℂ S, Kc * w = w * Kc := by
    intro w
    have hcomm_y : ∀ y : S, Kc * MonoidAlgebra.single y (1 : ℂ) = MonoidAlgebra.single y 1 * Kc := by
      intro y
      rw [hKc_eq, Finset.sum_mul, Finset.mul_sum]
      have hbij : Finset.image (fun x => y * x * y⁻¹) Cset = Cset := by
        ext z
        simp only [Finset.mem_image, Cset]
        constructor
        · rintro ⟨_, ⟨x, _, rfl⟩, rfl⟩
          exact ⟨y * x, Finset.mem_univ _, by group⟩
        · rintro ⟨x, _, rfl⟩
          exact ⟨y⁻¹ * x * g * (y⁻¹ * x)⁻¹, ⟨y⁻¹ * x, Finset.mem_univ _, rfl⟩, by group⟩
      conv_lhs => rw [← hbij]
      rw [Finset.sum_image (fun a _ b _ hab => by
        have := congrArg (fun t => y⁻¹ * t * y) hab
        simpa [mul_assoc] using this)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [MonoidAlgebra.single_mul_single, mul_one]
      congr 1
      group
    rw [hma_sum w, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, hcomm_y y]
  have heKc_central : ∀ B : Matrix (Fin (d i)) (Fin (d i)) ℂ, e Kc i * B = B * e Kc i := by
    intro B
    have h1 := congrArg (fun u => e u i) (hKc_central (e.symm (Pi.single i B)))
    simp only [map_mul, Pi.mul_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same] at h1
    exact h1
  obtain ⟨ω, hω_mat⟩ := matrix_eq_scalar_of_central (e Kc i) heKc_central
  have hω_eq : ω = ((Cset.card : ℂ) * χ i g) / (d i : ℂ) := by
    have htr_lhs : (e Kc i).trace = ω * (d i : ℂ) := by
      rw [hω_mat, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
    have htr_rhs : (e Kc i).trace = (Cset.card : ℂ) * χ i g := by
      rw [hKc_eq, map_sum, Finset.sum_apply, Matrix.trace_sum]
      have hconj_tr : ∀ x ∈ Cset, (e (MonoidAlgebra.single x 1) i).trace = χ i g := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
        change (ρ i (y * g * y⁻¹)).trace = (ρ i g).trace
        rw [map_mul, map_mul, Matrix.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel,
          map_one, one_mul]
      rw [Finset.sum_congr rfl hconj_tr, Finset.sum_const, nsmul_eq_mul]
    have hd_ne : (d i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (d i))
    rw [eq_div_iff hd_ne]
    exact htr_lhs.symm.trans htr_rhs
  have hω_int : IsIntegral ℤ ω := by
    obtain ⟨P, hP_monic, hP_eval⟩ := hKz_int
    refine ⟨P, hP_monic, ?_⟩
    let φi : MonoidAlgebra ℤ S →+* Matrix (Fin (d i)) (Fin (d i)) ℂ :=
      (Pi.evalRingHom (fun j => Matrix (Fin (d j)) (Fin (d j)) ℂ) i).comp
        (e.toRingHom.comp zToC)
    have h1 : Polynomial.eval₂ (Int.castRingHom (Matrix (Fin (d i)) (Fin (d i)) ℂ)) (φi Kz) P = 0 := by
      have hcomp := Polynomial.hom_eval₂ P (Int.castRingHom (MonoidAlgebra ℤ S)) φi Kz
      have hcast : φi.comp (Int.castRingHom (MonoidAlgebra ℤ S)) =
          Int.castRingHom (Matrix (Fin (d i)) (Fin (d i)) ℂ) := RingHom.ext_int _ _
      rw [hcast] at hcomp
      rw [← hcomp]
      have haev : Polynomial.eval₂ (Int.castRingHom (MonoidAlgebra ℤ S)) Kz P = 0 := by
        have hrg : algebraMap ℤ (MonoidAlgebra ℤ S) = Int.castRingHom (MonoidAlgebra ℤ S) :=
          RingHom.ext_int _ _
        rw [← hrg]
        exact hP_eval
      rw [haev, map_zero]
    have hφKz : φi Kz = ω • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := hω_mat
    rw [hφKz] at h1
    have h2_aux : ∀ Q : ℤ[X], Polynomial.eval₂ (Int.castRingHom (Matrix (Fin (d i)) (Fin (d i)) ℂ))
        (ω • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)) Q =
        (Polynomial.aeval ω Q) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := fun Q => by
      induction Q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp [Polynomial.eval₂_add, hp₁, hp₂, add_smul]
      | monomial r a =>
        simp only [Polynomial.eval₂_monomial, Polynomial.aeval_monomial, eq_intCast]
        rw [_root_.smul_pow, one_pow]
        ext u v
        simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.intCast_apply]
    rw [h2_aux P] at h1
    let z0 : Fin (d i) := ⟨0, Nat.pos_of_ne_zero (NeZero.ne (d i))⟩
    have h3 := congrFun (congrFun h1 z0) z0
    have h4 : Polynomial.aeval ω P = 0 := by
      simpa [Matrix.smul_apply, Matrix.one_apply] using h3
    simpa [Polynomial.aeval_def] using h4
  -- Step G: Combine `χ i g` and `ω` via Bezout to show `α = χ i g / d i` is integral over `ℤ`.
  have hcop : Nat.Coprime (d i) Cset.card := by
    rw [hconj]
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
  have hbez : (d i : ℤ) * Nat.gcdA (d i) Cset.card +
      (Cset.card : ℤ) * Nat.gcdB (d i) Cset.card = 1 := by
    have h := Nat.gcd_eq_gcd_ab (d i) Cset.card
    rw [hcop.gcd_eq_one] at h
    exact h.symm
  set α : ℂ := χ i g / (d i : ℂ)
  have hα_comb : α = (Nat.gcdA (d i) Cset.card : ℂ) * χ i g +
      (Nat.gcdB (d i) Cset.card : ℂ) * ω := by
    have hd_ne : (d i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (d i))
    have hbezC : (d i : ℂ) * (Nat.gcdA (d i) Cset.card : ℂ) +
        (Cset.card : ℂ) * (Nat.gcdB (d i) Cset.card : ℂ) = 1 := by exact_mod_cast hbez
    calc α = (1 : ℂ) * χ i g / (d i : ℂ) := by simp [α]
      _ = ((d i : ℂ) * (Nat.gcdA (d i) Cset.card : ℂ) +
            (Cset.card : ℂ) * (Nat.gcdB (d i) Cset.card : ℂ)) * χ i g / (d i : ℂ) := by
          rw [hbezC]
      _ = (Nat.gcdA (d i) Cset.card : ℂ) * χ i g +
            (Nat.gcdB (d i) Cset.card : ℂ) * ω := by
          rw [hω_eq]
          field_simp [hd_ne]
  have hα_int : IsIntegral ℤ α := by
    rw [hα_comb]
    exact ((isIntegral_algebraMap (x := Nat.gcdA (d i) Cset.card)).mul (hχ_int i)).add
      ((isIntegral_algebraMap (x := Nat.gcdB (d i) Cset.card)).mul hω_int)
  -- Step H: Show `α ≠ 0` and `‖α‖ < 1`, then apply `not_norm_lt_one_of_isIntegral_avg_roots`.
  have hd_pos : 0 < d i := Nat.pos_of_ne_zero (NeZero.ne (d i))
  have hα_ne : α ≠ 0 := div_ne_zero hχ_ne (Nat.cast_ne_zero.mpr hd_pos.ne')
  obtain ⟨hrcard, hrpow, hrsum⟩ := hroots_info i
  have hrunit : ∀ ζ ∈ (ρ i g).charpoly.roots, ‖ζ‖ = 1 := fun ζ hζ => by
    have h1 : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hrpow ζ hζ, norm_one]
    have h0 : 0 ≤ ‖ζ‖ := norm_nonneg ζ
    rcases lt_trichotomy ‖ζ‖ 1 with hlt | heq | hgt
    · have : ‖ζ‖ ^ n < 1 := pow_lt_one₀ h0 hlt hn_pos.ne'
      linarith
    · exact heq
    · have : 1 < ‖ζ‖ ^ n := one_lt_pow₀ hgt hn_pos.ne'
      linarith
  have hsum_le : ‖(ρ i g).charpoly.roots.sum‖ ≤ (d i : ℝ) := by
    calc ‖(ρ i g).charpoly.roots.sum‖
        ≤ ((ρ i g).charpoly.roots.map norm).sum := norm_multiset_sum_le _
      _ = ((ρ i g).charpoly.roots.map (fun _ => (1 : ℝ))).sum := by
          congr 1
          exact Multiset.map_congr rfl fun ζ hζ => hrunit ζ hζ
      _ = (d i : ℝ) := by simp [hrcard]
  have hsum_lt : ‖(ρ i g).charpoly.roots.sum‖ < (d i : ℝ) := by
    refine lt_of_le_of_ne hsum_le fun heq => ?_
    have hne_ms : (ρ i g).charpoly.roots ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hrcard
      omega
    obtain ⟨ζ, hζ⟩ := all_eq_of_norm_sum_eq_card (ρ i g).charpoly.roots hne_ms hrunit
      (by rwa [hrcard])
    have hpow1 : (ρ i g) ^ n = 1 := by rw [← map_pow, hgn, map_one]
    exact hnot_scalar i hi_ne ζ
      (matrix_eq_scalar_of_pow_eq_one_and_roots_eq hn_pos (ρ i g) hpow1 ζ hζ)
  have hα_lt : ‖α‖ < 1 := by
    dsimp only [α]
    rw [hrsum, norm_div, Complex.norm_natCast]
    exact (div_lt_one (Nat.cast_pos.mpr hd_pos)).mpr hsum_lt
  exact not_norm_lt_one_of_isIntegral_avg_roots hd_pos hn_pos (ρ i g).charpoly.roots
    hrcard hrpow (by rwa [← hrsum]) (by rwa [← hrsum]) (by rwa [← hrsum])

end OMA.BurnsidePaQb

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H3_R1.H3 := by
  classical
  intro S _ _ _ hnc _hodd _hcube _hge htwo
  let : Fintype S := Fintype.ofFinite S
  obtain ⟨g, p, k, hg1, hp, hk, hconj⟩ :=
    OMA.BurnsidePaQb.exists_prime_pow_conj_class hnc htwo
  exact OMA.BurnsidePaQb.not_prime_pow_conj_class hnc hg1 hp hk hconj
