import OMAStatements.S_mo_109659
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.GaussLemma

open Polynomial OMA.S_mo_109659

namespace OMA.P_mo_109659

/-! ### Section 0: Non-monic Hensel lifting and uniqueness in any Henselian local ring -/

private lemma mem_maxIdeal_iff_not_isUnit {R : Type*} [CommRing R] [IsLocalRing R] {x : R} :
    x ∈ IsLocalRing.maximalIdeal R ↔ ¬ IsUnit x := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

private lemma eval_sub_eval_mem_maxIdeal {C : Type*} [CommRing C] [IsLocalRing C]
    (h : C[X]) {x y : C} (hxy : x - y ∈ IsLocalRing.maximalIdeal C) :
    h.eval x - h.eval y ∈ IsLocalRing.maximalIdeal C := by
  have hsub := Polynomial.sub_dvd_eval_sub x y h
  rcases hsub with ⟨q, hq⟩
  rw [hq]
  exact Ideal.mul_mem_right q _ hxy

private lemma isUnit_add_mem_maxIdeal {C : Type*} [CommRing C] [IsLocalRing C]
    {u m : C} (hu : IsUnit u) (hm : m ∈ IsLocalRing.maximalIdeal C) :
    IsUnit (u + m) := by
  by_contra hnu
  have hmem : u + m ∈ IsLocalRing.maximalIdeal C := mem_maxIdeal_iff_not_isUnit.mpr hnu
  have hu_mem : u ∈ IsLocalRing.maximalIdeal C := by
    have := Ideal.sub_mem _ hmem hm
    simpa using this
  exact mem_maxIdeal_iff_not_isUnit.mp hu_mem hu

private lemma henselian_root_unique_mem_maxIdeal {C : Type*} [CommRing C] [IsLocalRing C]
    (g : C[X]) (hg1 : IsUnit (g.derivative.eval 0))
    {c₁ c₂ : C} (hc₁ : c₁ ∈ IsLocalRing.maximalIdeal C) (hc₂ : c₂ ∈ IsLocalRing.maximalIdeal C)
    (hr₁ : g.IsRoot c₁) (hr₂ : g.IsRoot c₂) : c₁ = c₂ := by
  have hd : IsUnit (g.derivative.eval c₁) := by
    have hdiff : g.derivative.eval c₁ - g.derivative.eval 0 ∈ IsLocalRing.maximalIdeal C :=
      eval_sub_eval_mem_maxIdeal g.derivative (by simpa using hc₁)
    have hEq : g.derivative.eval c₁ = g.derivative.eval 0 +
        (g.derivative.eval c₁ - g.derivative.eval 0) := by ring
    rw [hEq]
    exact isUnit_add_mem_maxIdeal hg1 hdiff
  have htaylor : g.eval c₂ = (Polynomial.taylor c₁ g).eval (c₂ - c₁) := by
    rw [Polynomial.taylor_eval, sub_add_cancel]
  have h0 : (Polynomial.taylor c₁ g).eval (c₂ - c₁) = 0 := by
    rw [← htaylor]; exact hr₂
  let p := Polynomial.taylor c₁ g
  have hp0 : p.coeff 0 = 0 := by
    simp only [p, Polynomial.taylor_coeff_zero]; exact hr₁
  have hp1 : p.coeff 1 = g.derivative.eval c₁ := by
    simp only [p, Polynomial.taylor_coeff_one]
  let δ := c₂ - c₁
  have hδ : δ ∈ IsLocalRing.maximalIdeal C := Ideal.sub_mem _ hc₂ hc₁
  have hsum : p.eval δ = δ * (g.derivative.eval c₁ +
      δ * ∑ i ∈ Finset.Ico 2 (p.natDegree + 2), p.coeff i * δ ^ (i - 2)) := by
    rw [Polynomial.eval_eq_sum_range' (n := p.natDegree + 2) (by omega)]
    rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ p.natDegree + 2 by omega)]
    rw [Finset.sum_range_succ, Finset.sum_range_one, hp0, hp1, zero_mul, zero_add, pow_one]
    rw [mul_add, mul_comm δ (g.derivative.eval c₁)]
    congr 1
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
    have hpow : δ * δ * δ ^ (i - 2) = δ ^ i := by
      calc δ * δ * δ ^ (i - 2) = δ ^ 2 * δ ^ (i - 2) := by ring
        _ = δ ^ (2 + (i - 2)) := by rw [← pow_add]
        _ = δ ^ i := by rw [Nat.add_sub_of_le hi2]
    calc p.coeff i * δ ^ i = p.coeff i * (δ * δ * δ ^ (i - 2)) := by rw [hpow]
      _ = δ * δ * (p.coeff i * δ ^ (i - 2)) := by ring
  have hunit : IsUnit (g.derivative.eval c₁ +
      δ * ∑ i ∈ Finset.Ico 2 (p.natDegree + 2), p.coeff i * δ ^ (i - 2)) :=
    isUnit_add_mem_maxIdeal hd (Ideal.mul_mem_right _ _ hδ)
  have hmul0 : δ * (g.derivative.eval c₁ +
      δ * ∑ i ∈ Finset.Ico 2 (p.natDegree + 2), p.coeff i * δ ^ (i - 2)) = 0 := by
    rw [← hsum]; exact h0
  rcases hunit with ⟨u, hu⟩
  have hδ0 : δ = 0 := by
    calc δ = δ * ((u : C) * ((u⁻¹ : Cˣ) : C)) := by simp
      _ = (δ * (u : C)) * ((u⁻¹ : Cˣ) : C) := by ring
      _ = 0 := by rw [hu, hmul0, zero_mul]
  exact (sub_eq_zero.mp hδ0).symm

private lemma henselian_exists_root_mem_maxIdeal {C : Type*} [CommRing C]
    [HenselianLocalRing C] (g : C[X])
    (hg0 : g.eval 0 ∈ IsLocalRing.maximalIdeal C)
    (hg1 : IsUnit (g.derivative.eval 0)) :
    ∃ c : C, c ∈ IsLocalRing.maximalIdeal C ∧ g.IsRoot c := by
  by_cases hb0 : g.eval 0 = 0
  · exact ⟨0, Ideal.zero_mem _, hb0⟩
  · let b₀ := g.eval 0
    let b₁ := g.derivative.eval 0
    let d := g.natDegree
    have hd1 : 1 ≤ d := by
      by_contra hlt
      have hd0 : d = 0 := by omega
      have hder0 : g.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C]
      rw [hder0, Polynomial.eval_zero] at hg1
      exact not_isUnit_zero hg1
    let Q : C[X] := X ^ d +
      ∑ i ∈ Finset.Ico 1 (d + 1), Polynomial.C (g.coeff i * b₀ ^ (i - 1)) * X ^ (d - i)
    have hQ_monic : Q.Monic := by
      have hlt : (∑ i ∈ Finset.Ico 1 (d + 1),
          Polynomial.C (g.coeff i * b₀ ^ (i - 1)) * X ^ (d - i)).degree < (X ^ d : C[X]).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi => ?_
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        calc (Polynomial.C (g.coeff i * b₀ ^ (i - 1)) * X ^ (d - i)).degree
            ≤ (Polynomial.C (g.coeff i * b₀ ^ (i - 1))).degree + (X ^ (d - i)).degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ 0 + ((d - i : ℕ) : WithBot ℕ) := by
              gcongr
              · exact Polynomial.degree_C_le
              · rw [Polynomial.degree_X_pow]
          _ < (d : WithBot ℕ) := by
              rw [zero_add]
              exact_mod_cast (show d - i < d by omega)
      exact (Polynomial.monic_X_pow d).add_of_left hlt
    have hsplit : Finset.Ico 1 (d + 1) = insert 1 (Finset.Ico 2 (d + 1)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot1 : (1 : ℕ) ∉ Finset.Ico 2 (d + 1) := by simp
    have hcoeff1 : g.coeff 1 = b₁ := by
      dsimp only [b₁]
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp
    have hQ_eval : Q.eval (-b₁) ∈ IsLocalRing.maximalIdeal C := by
      simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      rw [hsplit, Finset.sum_insert hnot1, hcoeff1, Nat.sub_self, pow_zero, mul_one]
      have hcancel : (-b₁) ^ d + b₁ * (-b₁) ^ (d - 1) = 0 := by
        have hpow : (-b₁) ^ d = (-b₁) * (-b₁) ^ (d - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
        rw [hpow]; ring
      rw [← add_assoc, hcancel, zero_add]
      refine Ideal.sum_mem _ fun i hi => ?_
      have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
      have hpow_mem : b₀ ^ (i - 1) ∈ IsLocalRing.maximalIdeal C :=
        Ideal.pow_mem_of_mem _ hg0 _ (by omega)
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hpow_mem)
    have hQ_deriv : IsUnit (Q.derivative.eval (-b₁)) := by
      have hder : Q.derivative = Polynomial.C (d : C) * X ^ (d - 1) +
          ∑ i ∈ Finset.Ico 1 (d + 1),
            Polynomial.C (g.coeff i * b₀ ^ (i - 1) * ((d - i : ℕ) : C)) * X ^ (d - i - 1) := by
        simp only [Q, map_add, map_sum, Polynomial.derivative_X_pow, Polynomial.derivative_mul,
          Polynomial.derivative_C, zero_mul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← map_mul]
      rw [hder]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum]
      rw [hsplit, Finset.sum_insert hnot1, hcoeff1, Nat.sub_self, pow_zero, mul_one]
      have hlead : (d : C) * (-b₁) ^ (d - 1) + b₁ * ((d - 1 : ℕ) : C) * (-b₁) ^ (d - 1 - 1) =
          (-b₁) ^ (d - 1) := by
        by_cases hd2 : d = 1
        · rw [hd2]; simp
        · have hge2 : 2 ≤ d := by omega
          have hpow : (-b₁) ^ (d - 1) = (-b₁) * (-b₁) ^ (d - 1 - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ d - 1 by omega), pow_succ']
          have hcast : ((d - 1 : ℕ) : C) = (d : C) - 1 := by
            rw [Nat.cast_sub hd1, Nat.cast_one]
          rw [hpow, hcast]; ring
      rw [← add_assoc, hlead]
      refine isUnit_add_mem_maxIdeal (hg1.neg.pow (d - 1)) ?_
      refine Ideal.sum_mem _ fun i hi => ?_
      have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
      have hpow_mem : b₀ ^ (i - 1) ∈ IsLocalRing.maximalIdeal C :=
        Ideal.pow_mem_of_mem _ hg0 _ (by omega)
      rw [mul_assoc, mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hpow_mem)
    obtain ⟨z, hz_root, hz_mod⟩ :=
      HenselianLocalRing.is_henselian Q hQ_monic (-b₁) hQ_eval hQ_deriv
    have hz_unit : IsUnit z := by
      have hEq : z = (-b₁) + (z - (-b₁)) := by ring
      rw [hEq]
      exact isUnit_add_mem_maxIdeal hg1.neg hz_mod
    rcases hz_unit with ⟨u, hu⟩
    let c : C := b₀ * ((u⁻¹ : Cˣ) : C)
    refine ⟨c, Ideal.mul_mem_right _ _ hg0, ?_⟩
    have hmul : (u : C) ^ d * g.eval c = b₀ * Q.eval z := by
      rw [Polynomial.eval_eq_sum_range (p := g)]
      rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ d + 1 by omega)]
      rw [Finset.sum_range_one, pow_zero, mul_one, mul_add]
      have hcoeff0 : g.coeff 0 = b₀ := Polynomial.coeff_zero_eq_eval_zero g
      rw [hcoeff0, mul_comm ((u : C) ^ d) b₀]
      simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, mul_add, ← hu]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
      have hpow_u : (u : C) ^ d * ((u⁻¹ : Cˣ) : C) ^ i = (u : C) ^ (d - i) := by
        calc (u : C) ^ d * ((u⁻¹ : Cˣ) : C) ^ i
            = (u : C) ^ (d - i + i) * ((u⁻¹ : Cˣ) : C) ^ i := by rw [Nat.sub_add_cancel hid]
          _ = (u : C) ^ (d - i) * ((u : C) * ((u⁻¹ : Cˣ) : C)) ^ i := by rw [pow_add, mul_pow]; ring
          _ = (u : C) ^ (d - i) := by simp
      have hpow_b : b₀ ^ i = b₀ * b₀ ^ (i - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hi1, pow_succ']
      calc (u : C) ^ d * (g.coeff i * c ^ i)
          = g.coeff i * b₀ ^ i * ((u : C) ^ d * ((u⁻¹ : Cˣ) : C) ^ i) := by
              simp only [c, mul_pow]; ring
        _ = g.coeff i * (b₀ * b₀ ^ (i - 1)) * (u : C) ^ (d - i) := by rw [hpow_b, hpow_u]
        _ = b₀ * (g.coeff i * b₀ ^ (i - 1) * (u : C) ^ (d - i)) := by ring
    have h0 : (u : C) ^ d * g.eval c = 0 := by
      rw [hmul, hz_root, mul_zero]
    calc g.eval c = ((u⁻¹ : Cˣ) : C) ^ d * ((u : C) ^ d * g.eval c) := by
          rw [← mul_assoc, ← mul_pow]; simp
      _ = 0 := by rw [h0, mul_zero]

private lemma henselian_exists_unique_root_mem_maxIdeal {C : Type*} [CommRing C]
    [HenselianLocalRing C] (g : C[X])
    (hg0 : g.eval 0 ∈ IsLocalRing.maximalIdeal C)
    (hg1 : IsUnit (g.derivative.eval 0)) :
    ∃! c : C, c ∈ IsLocalRing.maximalIdeal C ∧ g.IsRoot c := by
  obtain ⟨c, hc_mem, hc_root⟩ := henselian_exists_root_mem_maxIdeal g hg0 hg1
  exact ⟨c, ⟨hc_mem, hc_root⟩, fun y ⟨hy_mem, hy_root⟩ =>
    (henselian_root_unique_mem_maxIdeal g hg1 hc_mem hy_mem hc_root hy_root).symm⟩

/-! ### Section 1: Part 1 — General Henselian local subalgebra `algebraicPart A` -/

section GeneralAlgebraicPart

variable (A : Type*) [CommRing A] [IsDomain A] [IsLocalRing A]

omit [IsDomain A] in
private lemma completionOfLocal_henselianLocalRing
    (hfg : (IsLocalRing.maximalIdeal A).FG) :
    HenselianLocalRing (completionOfLocal A) := by
  have := AdicCompletion.isLocalRing_of_fg hfg
  have := AdicCompletion.isAdicComplete_of_fg hfg
  have hring : HenselianRing (completionOfLocal A) (IsLocalRing.maximalIdeal (completionOfLocal A)) :=
    IsAdicComplete.henselianRing _ _
  refine ⟨fun f hf a₀ h1 h2 => ?_⟩
  exact hring.is_henselian f hf a₀ h1 (h2.map (Ideal.Quotient.mk _))

private lemma algebraicPart_isUnit_iff (y : algebraicPart A) :
    IsUnit y ↔ IsUnit (y : completionOfLocal A) := by
  constructor
  · intro hy
    exact hy.map (algebraicPart A).val.toRingHom
  · rintro ⟨u, hu⟩
    have hy_nzd : (y : completionOfLocal A) ∈ nonZeroDivisors (completionOfLocal A) := by
      rw [mem_nonZeroDivisors_iff]
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · calc x = ((u⁻¹ : (completionOfLocal A)ˣ) : _) * ((u : completionOfLocal A) * x) := by
              rw [← mul_assoc]; simp
          _ = ((u⁻¹ : (completionOfLocal A)ˣ) : _) * ((y : completionOfLocal A) * x) := by rw [hu]
          _ = 0 := by rw [hx, mul_zero]
      · calc x = x * ((u : completionOfLocal A) * ((u⁻¹ : (completionOfLocal A)ˣ) : _)) := by simp
          _ = (x * (y : completionOfLocal A)) * ((u⁻¹ : (completionOfLocal A)ˣ) : _) := by
              rw [← hu]; ring
          _ = 0 := by rw [hx, zero_mul]
    have hprod_alg : IsAlgebraic A ((y : completionOfLocal A) *
        ((u⁻¹ : (completionOfLocal A)ˣ) : completionOfLocal A)) := by
      rw [← hu, Units.mul_inv]
      exact isAlgebraic_one
    have hinv_alg : IsAlgebraic A ((u⁻¹ : (completionOfLocal A)ˣ) : completionOfLocal A) :=
      IsAlgebraic.of_mul hy_nzd y.2 hprod_alg
    refine isUnit_iff_exists_inv.mpr ⟨⟨((u⁻¹ : (completionOfLocal A)ˣ) : _), hinv_alg⟩, ?_⟩
    ext
    simp [← hu]

private lemma algebraicPart_isLocalRing (hfg : (IsLocalRing.maximalIdeal A).FG) :
    IsLocalRing (algebraicPart A) := by
  have := AdicCompletion.isLocalRing_of_fg hfg
  have hnt : Nontrivial (algebraicPart A) := by
    refine ⟨⟨0, 1, fun h => zero_ne_one (congr_arg Subtype.val h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (a : completionOfLocal A) with ha | hb
  · exact Or.inl ((algebraicPart_isUnit_iff A a).mpr ha)
  · exact Or.inr ((algebraicPart_isUnit_iff A (1 - a)).mpr hb)

private lemma algebraicPart_val_isLocalHom (hfg : (IsLocalRing.maximalIdeal A).FG) :
    letI := algebraicPart_isLocalRing A hfg
    letI := AdicCompletion.isLocalRing_of_fg hfg
    IsLocalHom (algebraicPart A).val.toRingHom := by
  have := algebraicPart_isLocalRing A hfg
  have := AdicCompletion.isLocalRing_of_fg hfg
  exact ⟨fun a ha => (algebraicPart_isUnit_iff A a).mpr ha⟩

private lemma algebraicPart_algebraMap_isLocalHom (hfg : (IsLocalRing.maximalIdeal A).FG) :
    letI := algebraicPart_isLocalRing A hfg
    IsLocalHom (algebraMap A (algebraicPart A)) := by
  have := algebraicPart_isLocalRing A hfg
  have := AdicCompletion.isLocalRing_of_fg hfg
  have hloc := AdicCompletion.algebraMap_isLocalHom_of_fg hfg
  refine ⟨fun a ha => ?_⟩
  have ha' : IsUnit (algebraMap A (completionOfLocal A) a) :=
    (algebraicPart_isUnit_iff A (algebraMap A (algebraicPart A) a)).mp ha
  exact isUnit_of_map_unit (algebraMap A (completionOfLocal A)) a ha'

private lemma isIntegral_over_algebraicPart_isAlgebraic
    [Nontrivial (completionOfLocal A)]
    {a : completionOfLocal A} {f : (algebraicPart A)[X]}
    (hf : f.Monic) (hroot : (f.map (algebraicPart A).val.toRingHom).IsRoot a) :
    IsAlgebraic A a := by
  classical
  have ⟨r, hr0, hint⟩ := Algebra.IsAlgebraic.exists_integral_multiples A
    (f.support.image (Polynomial.coeff f))
  let Rint := integralClosure A (completionOfLocal A)
  let n := f.natDegree
  have hmem_i : ∀ i, r ^ (n - i) • (f.coeff i : completionOfLocal A) ∈ Rint := fun i => by
    by_cases hi : i ∈ f.support
    · have hci : IsIntegral A (r • (f.coeff i : completionOfLocal A)) := by
        have := hint (f.coeff i) (Finset.mem_image_of_mem _ hi)
        exact this.map (algebraicPart A).val
      by_cases hni : n = i
      · subst hni
        simp only [Nat.sub_self, pow_zero, one_smul]
        have hlead : (f.coeff n : completionOfLocal A) = 1 := congr_arg Subtype.val hf.coeff_natDegree
        rw [hlead]
        exact isIntegral_one
      · have hlt : i < n := lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp i hi) (Ne.symm hni)
        have hpow : r ^ (n - i) = r ^ (n - i - 1) * r := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n - i by omega), pow_succ]
        rw [hpow, mul_smul]
        exact hci.smul _
    · have h0 : f.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [h0]
  let g : Rint[X] := ∑ i ∈ Finset.range (n + 1),
    Polynomial.C (⟨r ^ (n - i) • (f.coeff i : completionOfLocal A), hmem_i i⟩ : Rint) * X ^ i
  have hg_monic : g.Monic := by
    have hsplit : g = ∑ i ∈ Finset.range n,
        Polynomial.C (⟨r ^ (n - i) • (f.coeff i : completionOfLocal A), hmem_i i⟩ : Rint) * X ^ i +
        X ^ n := by
      simp only [g, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul]
      congr 1
      have h1 : (⟨(f.coeff n : completionOfLocal A), by simpa using hmem_i n⟩ : Rint) = 1 := by
        exact Subtype.ext (congr_arg (fun x : algebraicPart A => x.1) (hf.coeff_natDegree : f.coeff n = 1))
      rw [h1, map_one, one_mul]
    rw [hsplit, add_comm]
    refine (Polynomial.monic_X_pow n).add_of_left ?_
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi => ?_
    have hin : i < n := Finset.mem_range.mp hi
    calc (Polynomial.C _ * X ^ i).degree
        ≤ (Polynomial.C _).degree + (X ^ i).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (i : WithBot ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · rw [Polynomial.degree_X_pow]
      _ < (n : WithBot ℕ) := by rw [zero_add]; exact_mod_cast hin
  have hg_root : Polynomial.aeval (r • a) g = 0 := by
    have h1 : Polynomial.aeval (r • a) g =
        (algebraMap A (completionOfLocal A) r) ^ n *
          (f.map (algebraicPart A).val.toRingHom).eval a := by
      simp only [g, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Polynomial.eval_eq_sum_range, Polynomial.coeff_map, Finset.mul_sum]
      have hdeg : (f.map (algebraicPart A).val.toRingHom).natDegree = n :=
        hf.natDegree_map _
      rw [hdeg]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [Rint, Subalgebra.algebraMap_eq, Algebra.smul_def, map_pow, mul_pow]
      have hpow : (algebraMap A (completionOfLocal A) r) ^ (n - i) *
          (algebraMap A (completionOfLocal A) r) ^ i =
          (algebraMap A (completionOfLocal A) r) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hin]
      calc (algebraMap A (completionOfLocal A) r) ^ (n - i) * (f.coeff i : completionOfLocal A) *
            ((algebraMap A (completionOfLocal A) r) ^ i * a ^ i)
          = ((algebraMap A (completionOfLocal A) r) ^ (n - i) *
              (algebraMap A (completionOfLocal A) r) ^ i) *
              ((f.coeff i : completionOfLocal A) * a ^ i) := by ring
        _ = (algebraMap A (completionOfLocal A) r) ^ n *
              ((f.coeff i : completionOfLocal A) * a ^ i) := by rw [hpow]
    rw [h1, hroot, mul_zero]
  have hint_ra : IsIntegral Rint (r • a) := ⟨g, hg_monic, hg_root⟩
  have hint_A : IsIntegral A (r • a) := isIntegral_trans (B := completionOfLocal A) _ hint_ra
  exact IsAlgebraic.iff_exists_smul_integral.mpr ⟨r, hr0, hint_A⟩

private lemma algebraicPart_henselianLocalRing (hfg : (IsLocalRing.maximalIdeal A).FG) :
    HenselianLocalRing (algebraicPart A) := by
  have := algebraicPart_isLocalRing A hfg
  have := completionOfLocal_henselianLocalRing A hfg
  have hloc := algebraicPart_val_isLocalHom A hfg
  refine ⟨fun f hf a₀ h1 h2 => ?_⟩
  let ι := (algebraicPart A).val.toRingHom
  have h1' : (f.map ι).eval (ι a₀) ∈ IsLocalRing.maximalIdeal (completionOfLocal A) := by
    rw [Polynomial.eval_map_apply]
    have hmem : f.eval a₀ ∈ IsLocalRing.maximalIdeal (algebraicPart A) := h1
    rw [mem_maxIdeal_iff_not_isUnit] at hmem ⊢
    intro hu
    exact hmem (isUnit_of_map_unit ι _ hu)
  have h2' : IsUnit ((f.map ι).derivative.eval (ι a₀)) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
    exact h2.map ι
  obtain ⟨a, ha_root, ha_mod⟩ :=
    HenselianLocalRing.is_henselian (f.map ι) (hf.map ι) (ι a₀) h1' h2'
  have ha_alg : IsAlgebraic A a :=
    isIntegral_over_algebraicPart_isAlgebraic A hf ha_root
  refine ⟨⟨a, ha_alg⟩, ?_, ?_⟩
  · show f.eval ⟨a, ha_alg⟩ = 0
    apply Subtype.ext
    change ι (f.eval ⟨a, ha_alg⟩) = 0
    rw [← Polynomial.eval_map_apply]
    exact ha_root
  · rw [mem_maxIdeal_iff_not_isUnit]
    intro hu
    have hu' : IsUnit (a - ι a₀) := hu.map ι
    exact mem_maxIdeal_iff_not_isUnit.mp ha_mod hu'

private noncomputable def algebraicPart_residueFieldEquiv
    (hfg : (IsLocalRing.maximalIdeal A).FG) :
    letI := algebraicPart_isLocalRing A hfg
    IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField (algebraicPart A) := by
  have := algebraicPart_isLocalRing A hfg
  have := AdicCompletion.isLocalRing_of_fg hfg
  have := algebraicPart_algebraMap_isLocalHom A hfg
  have := algebraicPart_val_isLocalHom A hfg
  have := AdicCompletion.algebraMap_isLocalHom_of_fg hfg
  have hbij := AdicCompletion.residueField_map_bijective_of_fg hfg
  let f1 := IsLocalRing.ResidueField.map (algebraMap A (algebraicPart A))
  let f2 := IsLocalRing.ResidueField.map (algebraicPart A).val.toRingHom
  have hcomp : f2.comp f1 = IsLocalRing.ResidueField.map (algebraMap A (completionOfLocal A)) := by
    rw [← IsLocalRing.ResidueField.map_comp]
    rfl
  have hf1_bij : Function.Bijective f1 := by
    refine ⟨f1.injective, ?_⟩
    intro y
    obtain ⟨x, hx⟩ := hbij.2 (f2 y)
    refine ⟨x, f2.injective ?_⟩
    have hx' : f2 (f1 x) = f2 y := by
      change (f2.comp f1) x = f2 y
      rw [hcomp]
      exact hx
    exact hx'
  exact RingEquiv.ofBijective f1 hf1_bij

end GeneralAlgebraicPart

/-! ### Section 2: Part 2 — Universal property for characteristic-0 DVRs -/

section DVRUniversalProperty

variable (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

private lemma dvr_maximalIdeal_fg : (IsLocalRing.maximalIdeal A).FG := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
  exact Submodule.fg_span_singleton ϖ

omit [IsDiscreteValuationRing A] in
private lemma dvr_pow_not_mem_span_succ {ϖ : A} (hϖ : Irreducible ϖ) (n : ℕ) :
    ϖ ^ n ∉ (Ideal.span {ϖ}) ^ (n + 1) := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro ⟨r, hr⟩
  have hne : ϖ ^ n ≠ 0 := pow_ne_zero n hϖ.ne_zero
  have h1 : ϖ ^ n * 1 = ϖ ^ n * (ϖ * r) := by rw [mul_one, ← mul_assoc, ← pow_succ, hr]
  exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨r, (mul_left_cancel₀ hne h1).symm⟩)

private lemma dvr_completion_varpi_pow_ne_zero {ϖ : A} (hϖ : Irreducible ϖ) (n : ℕ) :
    (algebraMap A (completionOfLocal A) ϖ) ^ n ≠ 0 := by
  intro h
  have hmax : IsLocalRing.maximalIdeal A = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  let J := IsLocalRing.maximalIdeal A
  have hev := congr_arg (AdicCompletion.evalₐ J (n + 1)) h
  rw [map_pow, map_zero] at hev
  have hmk : Ideal.Quotient.mk (J ^ (n + 1)) (ϖ ^ n) = 0 := by
    have hof : AdicCompletion.evalₐ J (n + 1) (algebraMap A (completionOfLocal A) ϖ) =
        Ideal.Quotient.mk (J ^ (n + 1)) ϖ := AdicCompletion.evalₐ_of J (n + 1) ϖ
    rw [hof, ← map_pow] at hev
    exact hev
  rw [Ideal.Quotient.eq_zero_iff_mem] at hmk; dsimp only [J] at hmk; rw [hmax] at hmk
  exact dvr_pow_not_mem_span_succ A hϖ n hmk

private lemma dvr_completion_algebraMap_injective :
    Function.Injective (algebraMap A (completionOfLocal A)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have := AdicCompletion.isLocalRing_of_fg (dvr_maximalIdeal_fg A)
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 hϖ
  have h0 : (algebraMap A (completionOfLocal A) ϖ) ^ n = 0 := by
    rw [← map_pow, ← hu, map_mul, ha, zero_mul]
  exact dvr_completion_varpi_pow_ne_zero A hϖ n h0

private lemma dvr_completion_maximalIdeal {ϖ : A} (hϖ : Irreducible ϖ) :
    letI := AdicCompletion.isLocalRing_of_fg (dvr_maximalIdeal_fg A)
    IsLocalRing.maximalIdeal (completionOfLocal A) =
      Ideal.span {algebraMap A (completionOfLocal A) ϖ} := by
  have := AdicCompletion.isLocalRing_of_fg (dvr_maximalIdeal_fg A)
  rw [AdicCompletion.maximalIdeal_eq_map_of_fg (dvr_maximalIdeal_fg A)]
  conv_lhs => arg 2; rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
  rw [Ideal.map_span, Set.image_singleton]

private lemma dvr_completion_exists_pow_mul_unit {ϖ : A} (hϖ : Irreducible ϖ)
    (x : completionOfLocal A) (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : completionOfLocal A),
      IsUnit u ∧ x = (algebraMap A (completionOfLocal A) ϖ) ^ n * u := by
  classical
  have := AdicCompletion.isLocalRing_of_fg (dvr_maximalIdeal_fg A)
  have hcomp := AdicCompletion.isAdicComplete_of_fg (dvr_maximalIdeal_fg A)
  let P := IsLocalRing.maximalIdeal (completionOfLocal A)
  have hP : P = Ideal.span {algebraMap A (completionOfLocal A) ϖ} :=
    dvr_completion_maximalIdeal A hϖ
  have hnotall : ∃ m : ℕ, x ∉ P ^ m := by
    by_contra hall
    push Not at hall
    apply hx
    apply hcomp.toIsHausdorff.haus
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact hall n
  let m := Nat.find hnotall
  have hm_not : x ∉ P ^ m := Nat.find_spec hnotall
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    apply hm_not
    rw [hm0, pow_zero, Ideal.one_eq_top]
    trivial
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
  have hmem : x ∈ P ^ n := by
    by_contra hnot
    exact Nat.find_min hnotall (by omega : n < m) hnot
  have hnot_succ : x ∉ P ^ (n + 1) := by simpa [hn] using hm_not
  rw [hP, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨u, hu⟩
  refine ⟨n, u, ?_, hu⟩
  by_contra hnu
  have humem : u ∈ P := mem_maxIdeal_iff_not_isUnit.mpr hnu
  rw [hP, Ideal.mem_span_singleton] at humem
  rcases humem with ⟨v, hv⟩
  apply hnot_succ
  rw [hP, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨v, by rw [hu, hv, ← mul_assoc, ← pow_succ]⟩

private lemma dvr_completion_isDomain : IsDomain (completionOfLocal A) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have := AdicCompletion.isLocalRing_of_fg (dvr_maximalIdeal_fg A)
  have : NoZeroDivisors (completionOfLocal A) := by
    refine ⟨fun {x y} hxy => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨n, u, hu, rfl⟩ := dvr_completion_exists_pow_mul_unit A hϖ x hne.1
    obtain ⟨m, v, hv, rfl⟩ := dvr_completion_exists_pow_mul_unit A hϖ y hne.2
    have hprod : (algebraMap A (completionOfLocal A) ϖ) ^ (n + m) * (u * v) = 0 := by
      calc (algebraMap A (completionOfLocal A) ϖ) ^ (n + m) * (u * v)
          = (algebraMap A (completionOfLocal A) ϖ) ^ n * u *
              ((algebraMap A (completionOfLocal A) ϖ) ^ m * v) := by rw [pow_add]; ring
        _ = 0 := hxy
    rcases hu.mul hv with ⟨w, hw⟩
    have h0 : (algebraMap A (completionOfLocal A) ϖ) ^ (n + m) = 0 := by
      calc (algebraMap A (completionOfLocal A) ϖ) ^ (n + m)
          = (algebraMap A (completionOfLocal A) ϖ) ^ (n + m) *
              ((w : completionOfLocal A) * ((w⁻¹ : (completionOfLocal A)ˣ) : _)) := by simp
        _ = ((algebraMap A (completionOfLocal A) ϖ) ^ (n + m) * (u * v)) *
              ((w⁻¹ : (completionOfLocal A)ˣ) : _) := by rw [hw]; ring
        _ = 0 := by rw [hprod, zero_mul]
    exact dvr_completion_varpi_pow_ne_zero A hϖ (n + m) h0
  exact NoZeroDivisors.to_isDomain _

private lemma dvr_completion_approx {ϖ : A} (hϖ : Irreducible ϖ)
    (x : completionOfLocal A) (M : ℕ) :
    ∃ a₀ : A, ∃ y : completionOfLocal A,
      x = algebraMap A (completionOfLocal A) a₀ +
        (algebraMap A (completionOfLocal A) ϖ) ^ M * y := by
  have := AdicCompletion.isLocalRing_of_fg (dvr_maximalIdeal_fg A)
  have := AdicCompletion.algebraMap_isLocalHom_of_fg (dvr_maximalIdeal_fg A)
  have hbij := AdicCompletion.residueField_map_bijective_of_fg (dvr_maximalIdeal_fg A)
  have hres : ∀ z : completionOfLocal A, ∃ a : A, ∃ w : completionOfLocal A,
      z = algebraMap A (completionOfLocal A) a + algebraMap A (completionOfLocal A) ϖ * w := by
    intro z
    obtain ⟨r, hr⟩ := hbij.2 (IsLocalRing.residue _ z)
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    have hdiff : z - algebraMap A (completionOfLocal A) a ∈
        IsLocalRing.maximalIdeal (completionOfLocal A) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change IsLocalRing.residue (completionOfLocal A) (z - algebraMap A (completionOfLocal A) a) = 0
      rw [map_sub, ← IsLocalRing.ResidueField.map_residue, hr, sub_self]
    rw [dvr_completion_maximalIdeal A hϖ, Ideal.mem_span_singleton] at hdiff
    rcases hdiff with ⟨w, hw⟩
    exact ⟨a, w, by linear_combination hw⟩
  induction M with
  | zero => exact ⟨0, x, by simp⟩
  | succ M ih =>
    obtain ⟨a₀, y, hy⟩ := ih
    obtain ⟨a₁, w, hw⟩ := hres y
    refine ⟨a₀ + ϖ ^ M * a₁, w, ?_⟩
    rw [hy, hw, map_add, map_mul, map_pow, pow_succ]
    ring

private lemma dvr_algebraMap_dvd_iff {ϖ : A} (hϖ : Irreducible ϖ) (k : ℕ) (a : A) :
    (algebraMap A (completionOfLocal A) ϖ) ^ k ∣ algebraMap A (completionOfLocal A) a ↔
      ϖ ^ k ∣ a := by
  constructor
  · rintro ⟨y, hy⟩
    have hmax : IsLocalRing.maximalIdeal A = Ideal.span {ϖ} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
    let J := IsLocalRing.maximalIdeal A
    have hev := congr_arg (AdicCompletion.evalₐ J k) hy
    have hof : AdicCompletion.evalₐ J k (algebraMap A (completionOfLocal A) a) =
        Ideal.Quotient.mk (J ^ k) a := AdicCompletion.evalₐ_of J k a
    have hofϖ : AdicCompletion.evalₐ J k (algebraMap A (completionOfLocal A) ϖ) =
        Ideal.Quotient.mk (J ^ k) ϖ := AdicCompletion.evalₐ_of J k ϖ
    rw [hof, map_mul, map_pow, hofϖ, ← map_pow] at hev
    have hzero : Ideal.Quotient.mk (J ^ k) (ϖ ^ k) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]; dsimp only [J]; rw [hmax, Ideal.span_singleton_pow]
      exact Ideal.subset_span rfl
    rw [hzero, zero_mul, Ideal.Quotient.eq_zero_iff_mem] at hev
    dsimp only [J] at hev
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hev
    exact hev
  · rintro ⟨r, rfl⟩
    exact ⟨algebraMap A (completionOfLocal A) r, by rw [map_mul, map_pow]⟩

private lemma dvr_linearized_poly {ϖ : A} (hϖ : Irreducible ϖ)
    (b : algebraicPart A) (f : A[X])
    (hf_root : f.eval₂ (algebraMap A (completionOfLocal A)) b.1 = 0)
    (_hf_deriv : f.derivative.eval₂ (algebraMap A (completionOfLocal A)) b.1 ≠ 0)
    (r : ℕ) (u₀ : completionOfLocal A) (hu₀ : IsUnit u₀)
    (hr : f.derivative.eval₂ (algebraMap A (completionOfLocal A)) b.1 =
      (algebraMap A (completionOfLocal A) ϖ) ^ r * u₀)
    (M : ℕ) (hM : 2 * r + 2 ≤ M)
    (a₀ : A) (c : completionOfLocal A)
    (hb_eq : b.1 = algebraMap A (completionOfLocal A) a₀ +
      (algebraMap A (completionOfLocal A) ϖ) ^ (M - 1) * c)
    (hc_mem : algebraMap A (completionOfLocal A) ϖ ∣ c) :
    ∃ g : A[X],
      g.eval 0 ∈ IsLocalRing.maximalIdeal A ∧
      IsUnit (g.derivative.eval 0) ∧
      Polynomial.C (ϖ ^ (M - 1 + r)) * g =
        (Polynomial.taylor a₀ f).comp (Polynomial.C (ϖ ^ (M - 1)) * X) := by
  have := dvr_completion_isDomain A
  have := AdicCompletion.isLocalRing_of_fg (dvr_maximalIdeal_fg A)
  have hmax : IsLocalRing.maximalIdeal A = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  let ι := algebraMap A (completionOfLocal A)
  let t := Polynomial.taylor a₀ f
  have ht0 : t.coeff 0 = f.eval a₀ := Polynomial.taylor_coeff_zero a₀ f
  have ht1 : t.coeff 1 = f.derivative.eval a₀ := Polynomial.taylor_coeff_one a₀ f
  -- Show ϖ ^ (M + r) ∣ f.eval a₀
  have hfa0_dvd : ϖ ^ (M + r) ∣ f.eval a₀ := by
    rw [← dvr_algebraMap_dvd_iff A hϖ (M + r)]
    rcases hc_mem with ⟨c', hc'⟩
    have ht_eval : (t.map ι).eval (ι ϖ ^ (M - 1) * c) = 0 := by
      have h1 : (t.map ι).eval (ι ϖ ^ (M - 1) * c) =
          (f.map ι).eval (ι a₀ + ι ϖ ^ (M - 1) * c) := by
        simp only [t, Polynomial.map_taylor, Polynomial.taylor_eval, add_comm]
      rw [h1, ← hb_eq, Polynomial.eval_map]
      exact hf_root
    rw [Polynomial.eval_eq_sum_range' (n := t.natDegree + 2) (by
      have : (t.map ι).natDegree ≤ t.natDegree := Polynomial.natDegree_map_le; omega)] at ht_eval
    rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ t.natDegree + 2 by omega)] at ht_eval
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one,
      Polynomial.coeff_map, Polynomial.coeff_map, ht0, ht1] at ht_eval
    have hEq : ι (f.eval a₀) = -(ι (f.derivative.eval a₀) * (ι ϖ ^ (M - 1) * c) +
        ∑ i ∈ Finset.Ico 2 (t.natDegree + 2),
          (t.map ι).coeff i * (ι ϖ ^ (M - 1) * c) ^ i) := by
      linear_combination ht_eval
    rw [hEq]
    refine dvd_neg.mpr (dvd_add ?_ ?_)
    · -- f'(a₀) ≡ f'(b) mod ϖ^M, so ϖ^r ∣ f'(a₀), and c = ϖ * c', giving ϖ^(M+r)
      have hdiff : ι ϖ ^ (M - 1) ∣
          (f.derivative.eval₂ ι b.1 - ι (f.derivative.eval a₀)) := by
        have hsub := Polynomial.sub_dvd_eval_sub b.1 (ι a₀) (f.derivative.map ι)
        have hsub' : ι ϖ ^ (M - 1) * c ∣ (f.derivative.map ι).eval b.1 - (f.derivative.map ι).eval (ι a₀) := by
          simpa only [show b.1 - ι a₀ = ι ϖ ^ (M - 1) * c by linear_combination hb_eq] using hsub
        rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hsub'
        exact dvd_trans (dvd_mul_right _ _) hsub'
      have hr_dvd_fa0 : ι ϖ ^ r ∣ ι (f.derivative.eval a₀) := by
        have h1 : ι ϖ ^ r ∣ f.derivative.eval₂ ι b.1 := ⟨u₀, hr⟩
        have h2 : ι ϖ ^ r ∣ (f.derivative.eval₂ ι b.1 - ι (f.derivative.eval a₀)) :=
          dvd_trans (pow_dvd_pow _ (by omega : r ≤ M - 1)) hdiff
        have h3 := dvd_sub h1 h2
        simpa using h3
      rcases hr_dvd_fa0 with ⟨w, hw⟩
      refine ⟨w * c', ?_⟩
      rw [hw, hc']
      have hexp : M + r = r + (M - 1) + 1 := by omega
      rw [hexp, pow_add, pow_add, pow_one]; ring
    · refine Finset.dvd_sum fun i hi => ?_
      have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
      have hexp : M + r ≤ (M - 1) * i := by
        have h2 : (M - 1) * 2 ≤ (M - 1) * i := Nat.mul_le_mul_left (M - 1) hi2
        omega
      refine dvd_mul_of_dvd_right ?_ _
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ hexp) _
  -- Show f'(a₀) = ϖ ^ r * u with IsUnit u
  have hf'a0 : ∃ u : A, IsUnit u ∧ f.derivative.eval a₀ = ϖ ^ r * u := by
    have hdiff : ι ϖ ^ (M - 1) ∣
        (f.derivative.eval₂ ι b.1 - ι (f.derivative.eval a₀)) := by
      have hsub := Polynomial.sub_dvd_eval_sub b.1 (ι a₀) (f.derivative.map ι)
      have hsub' : ι ϖ ^ (M - 1) * c ∣ (f.derivative.map ι).eval b.1 - (f.derivative.map ι).eval (ι a₀) := by
        simpa only [show b.1 - ι a₀ = ι ϖ ^ (M - 1) * c by linear_combination hb_eq] using hsub
      rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hsub'
      exact dvd_trans (dvd_mul_right _ _) hsub'
    have hr_dvd : ϖ ^ r ∣ f.derivative.eval a₀ := by
      rw [← dvr_algebraMap_dvd_iff A hϖ r]
      have h1 : ι ϖ ^ r ∣ f.derivative.eval₂ ι b.1 := ⟨u₀, hr⟩
      have h2 : ι ϖ ^ r ∣ (f.derivative.eval₂ ι b.1 - ι (f.derivative.eval a₀)) :=
        dvd_trans (pow_dvd_pow _ (by omega : r ≤ M - 1)) hdiff
      simpa using dvd_sub h1 h2
    rcases hr_dvd with ⟨u, hu⟩
    refine ⟨u, ?_, hu⟩
    have hloc := AdicCompletion.algebraMap_isLocalHom_of_fg (dvr_maximalIdeal_fg A)
    apply isUnit_of_map_unit ι
    rcases hdiff with ⟨q, hq⟩
    have hEq : ι ϖ ^ r * (u₀ - ι u) = ι ϖ ^ (M - 1) * q := by
      calc ι ϖ ^ r * (u₀ - ι u)
          = ι ϖ ^ r * u₀ - ι (ϖ ^ r * u) := by rw [map_mul, map_pow]; ring
        _ = f.derivative.eval₂ ι b.1 - ι (f.derivative.eval a₀) := by rw [hr, hu]
        _ = ι ϖ ^ (M - 1) * q := hq
    have hEq2 : ι ϖ ^ r * (u₀ - ι u) = ι ϖ ^ r * (ι ϖ ^ (M - 1 - r) * q) := by
      rw [hEq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : r ≤ M - 1)]
    have hdiff_u : u₀ - ι u = ι ϖ ^ (M - 1 - r) * q :=
      mul_left_cancel₀ (dvr_completion_varpi_pow_ne_zero A hϖ r) hEq2
    have hmem : -(u₀ - ι u) ∈ IsLocalRing.maximalIdeal (completionOfLocal A) := by
      rw [Ideal.neg_mem_iff, hdiff_u, dvr_completion_maximalIdeal A hϖ]
      have h1 : ι ϖ ∈ Ideal.span {ι ϖ} := Ideal.subset_span rfl
      exact Ideal.mul_mem_right q _ (Ideal.pow_mem_of_mem _ h1 _ (by omega : 0 < M - 1 - r))
    have hiu : ι u = u₀ + -(u₀ - ι u) := by ring
    rw [hiu]
    exact isUnit_add_mem_maxIdeal hu₀ hmem
  rcases hfa0_dvd with ⟨d₀, hd₀⟩
  rcases hf'a0 with ⟨u, hu_unit, hu_eq⟩
  let g : A[X] := Polynomial.C (ϖ * d₀) + Polynomial.C u * X +
    ∑ i ∈ Finset.Ico 2 (t.natDegree + 2),
      Polynomial.C (t.coeff i * ϖ ^ ((M - 1) * i - (M - 1 + r))) * X ^ i
  refine ⟨g, ?_, ?_, ?_⟩
  · -- g.eval 0 ∈ maximalIdeal A
    have hge0 : g.eval 0 = ϖ * d₀ := by
      simp only [g, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, mul_zero, add_zero, Polynomial.eval_finsetSum, Polynomial.eval_pow]
      have hsum0 : ∑ i ∈ Finset.Ico 2 (t.natDegree + 2),
          t.coeff i * ϖ ^ ((M - 1) * i - (M - 1 + r)) * (0 : A) ^ i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
        rw [zero_pow hi0, mul_zero]
      rw [hsum0, add_zero]
    rw [hge0, hmax, Ideal.mem_span_singleton]
    exact ⟨d₀, rfl⟩
  · -- IsUnit (g.derivative.eval 0)
    have hg'0 : g.derivative.eval 0 = u := by
      have hder : g.derivative = Polynomial.C u +
          ∑ i ∈ Finset.Ico 2 (t.natDegree + 2),
            Polynomial.C (t.coeff i * ϖ ^ ((M - 1) * i - (M - 1 + r)) * (i : A)) *
              X ^ (i - 1) := by
        simp only [g, map_add, map_sum, Polynomial.derivative_C, Polynomial.derivative_mul,
          Polynomial.derivative_X, Polynomial.derivative_X_pow, zero_mul, zero_add, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← map_mul]
      rw [hder]
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      have hsum0 : ∑ i ∈ Finset.Ico 2 (t.natDegree + 2),
          t.coeff i * ϖ ^ ((M - 1) * i - (M - 1 + r)) * (i : A) * (0 : A) ^ (i - 1) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi1 : i - 1 ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
        rw [zero_pow hi1, mul_zero]
      rw [hsum0, add_zero]
    rw [hg'0]
    exact hu_unit
  · -- C (ϖ^(M - 1 + r)) * g = t.comp (C (ϖ^(M - 1)) * X)
    have hcomp_eq : t.comp (Polynomial.C (ϖ ^ (M - 1)) * X) =
        ∑ i ∈ Finset.range (t.natDegree + 2),
          Polynomial.C (t.coeff i * (ϖ ^ (M - 1)) ^ i) * X ^ i := by
      rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range' (f := Polynomial.C) (x := Polynomial.C (ϖ ^ (M - 1)) * X) (p := t) (n := t.natDegree + 2) (by omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    rw [hcomp_eq, ← Finset.sum_range_add_sum_Ico _ (show 2 ≤ t.natDegree + 2 by omega)]
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one, pow_zero,
      mul_one, pow_one, ht0, ht1]
    simp only [g, mul_add, Finset.mul_sum, ← mul_assoc, ← map_mul]
    congr 1
    · congr 1
      · congr 1
        rw [hd₀]
        have hexp : M + r = (M - 1 + r) + 1 := by omega
        rw [hexp, pow_succ]
      · congr 2
        rw [hu_eq, pow_add]; ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
      have hle : M - 1 + r ≤ (M - 1) * i := by
        have h2 : (M - 1) * 2 ≤ (M - 1) * i := Nat.mul_le_mul_left (M - 1) hi2
        omega
      congr 2
      rw [← pow_mul]
      calc ϖ ^ (M - 1 + r) * t.coeff i * ϖ ^ ((M - 1) * i - (M - 1 + r))
          = t.coeff i * (ϖ ^ (M - 1 + r) * ϖ ^ ((M - 1) * i - (M - 1 + r))) := by ring
        _ = t.coeff i * ϖ ^ ((M - 1) * i) := by rw [← pow_add, Nat.add_sub_of_le hle]

private lemma dvr_exists_sep_poly [CharZero A] {ϖ : A} (_hϖ : Irreducible ϖ)
    (b : algebraicPart A) :
    ∃ f : A[X],
      f.eval₂ (algebraMap A (completionOfLocal A)) b.1 = 0 ∧
      f.derivative.eval₂ (algebraMap A (completionOfLocal A)) b.1 ≠ 0 := by
  have := dvr_completion_isDomain A
  have hinj := dvr_completion_algebraMap_injective A
  let K := FractionRing A
  let KHat := FractionRing (completionOfLocal A)
  have hmap_inj : Function.Injective (algebraMap A (completionOfLocal A)) := hinj
  let j : K →+* KHat := IsLocalization.map KHat (algebraMap A (completionOfLocal A))
    (show nonZeroDivisors A ≤ Submonoid.comap (algebraMap A (completionOfLocal A))
      (nonZeroDivisors (completionOfLocal A)) from fun y hy =>
        mem_nonZeroDivisors_of_ne_zero (fun h0 =>
          nonZeroDivisors.ne_zero hy (hinj (by simpa using h0))))
  let : Algebra K KHat := j.toAlgebra
  have htower : IsScalarTower A K KHat := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap (completionOfLocal A) KHat (algebraMap A (completionOfLocal A) a) =
      j (algebraMap A K a)
    symm
    exact IsLocalization.map_eq _ a
  have hcharK : CharZero K := IsFractionRing.charZero A
  have hb_algK : IsAlgebraic K (algebraMap (completionOfLocal A) KHat b.1) := by
    rcases b.2 with ⟨p, hp0, hproot⟩
    refine ⟨p.map (algebraMap A K),
      (Polynomial.map_ne_zero_iff (IsFractionRing.injective A K)).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      show (algebraMap K KHat).comp (algebraMap A K) =
        (algebraMap (completionOfLocal A) KHat).comp (algebraMap A (completionOfLocal A)) from
        RingHom.ext fun a => (IsScalarTower.algebraMap_apply A K KHat a).symm,
      ← Polynomial.hom_eval₂]
    change algebraMap (completionOfLocal A) KHat (Polynomial.aeval b.1 p) = 0
    rw [hproot, map_zero]
  let q := minpoly K (algebraMap (completionOfLocal A) KHat b.1)
  have hq_int : IsIntegral K (algebraMap (completionOfLocal A) KHat b.1) :=
    hb_algK.isIntegral
  have hq_irred : Irreducible q := minpoly.irreducible hq_int
  have hq_sep : q.Separable := hq_irred.separable
  have hq_root : Polynomial.aeval (algebraMap (completionOfLocal A) KHat b.1) q = 0 :=
    minpoly.aeval K _
  have hq_deriv_ne : Polynomial.aeval (algebraMap (completionOfLocal A) KHat b.1) q.derivative ≠ 0 := by
    intro h0
    have hdvd : q ∣ q.derivative := minpoly.dvd K _ h0
    have hcop : IsCoprime q q.derivative := hq_sep
    have hunit : IsUnit q := by
      rcases hcop with ⟨u, v, huv⟩
      rcases hdvd with ⟨w, hw⟩
      refine isUnit_iff_exists_inv.mpr ⟨u + v * w, ?_⟩
      calc q * (u + v * w) = u * q + v * (q * w) := by ring
        _ = u * q + v * q.derivative := by rw [hw]
        _ = 1 := huv
    exact hq_irred.not_isUnit hunit
  -- Clear denominators of q using a single nonzero denominator d ∈ A
  obtain ⟨f, d, hd0, hfq⟩ : ∃ (f : A[X]) (d : A), d ≠ 0 ∧
      f.map (algebraMap A K) = Polynomial.C (algebraMap A K d) * q := by
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) q.support q.coeff
    refine ⟨∑ i ∈ q.support, Polynomial.C (if hi : i ∈ q.support then (hs i hi).choose else 0) *
        X ^ i, s.1, nonZeroDivisors.ne_zero s.2, ?_⟩
    ext i
    simp only [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    by_cases hi : i ∈ q.support
    · simp only [hi, ↓reduceIte, ↓reduceDIte]
      have hspec := (hs i hi).choose_spec
      simpa [Algebra.smul_def] using hspec
    · have h0 : q.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [hi, h0]
  have hcomp_eq : (algebraMap K KHat).comp (algebraMap A K) =
      (algebraMap (completionOfLocal A) KHat).comp (algebraMap A (completionOfLocal A)) :=
    RingHom.ext fun a => (IsScalarTower.algebraMap_apply A K KHat a).symm
  refine ⟨f, ?_, ?_⟩
  · apply IsFractionRing.injective (completionOfLocal A) KHat
    rw [map_zero, Polynomial.hom_eval₂, ← hcomp_eq, ← Polynomial.eval₂_map, hfq]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change _ * Polynomial.aeval (algebraMap (completionOfLocal A) KHat b.1) q = 0
    rw [hq_root, mul_zero]
  · intro h0
    apply hq_deriv_ne
    have h1 : (f.derivative.map (algebraMap A K)).eval₂ (algebraMap K KHat)
        (algebraMap (completionOfLocal A) KHat b.1) = 0 := by
      rw [Polynomial.eval₂_map, hcomp_eq, ← Polynomial.hom_eval₂, h0, map_zero]
    rw [← Polynomial.derivative_map, hfq, Polynomial.derivative_C_mul,
      Polynomial.eval₂_mul, Polynomial.eval₂_C] at h1
    have hd_ne : algebraMap K KHat (algebraMap A K d) ≠ 0 := by
      intro hz
      rw [← RingHom.comp_apply, hcomp_eq, RingHom.comp_apply] at hz
      exact hd0 (hinj (IsFractionRing.injective (completionOfLocal A) KHat (by simpa using hz)))
    exact (mul_eq_zero.mp h1).resolve_left hd_ne

private structure DVRWitness (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (ϖ : A) (C : Type) [CommRing C] [IsLocalRing C] (φ : A →+* C) (b : algebraicPart A) where
  M : ℕ
  a₀ : A
  g : A[X]
  c : completionOfLocal A
  cTilde : C
  hM1 : 1 ≤ M
  hb_eq : b.1 = algebraMap A (completionOfLocal A) a₀ +
    (algebraMap A (completionOfLocal A) ϖ) ^ (M - 1) * c
  hc_dvd : algebraMap A (completionOfLocal A) ϖ ∣ c
  hgc : g.eval₂ (algebraMap A (completionOfLocal A)) c = 0
  hg0 : g.eval 0 ∈ IsLocalRing.maximalIdeal A
  hg1 : IsUnit (g.derivative.eval 0)
  hcTilde_mem : cTilde ∈ IsLocalRing.maximalIdeal C
  hcTilde_root : (g.map φ).IsRoot cTilde

private lemma dvr_exists_witness [CharZero A] {ϖ : A} (hϖ : Irreducible ϖ)
    (C : Type) [CommRing C] [IsDomain C] [HenselianLocalRing C]
    (φ : A →+* C) [IsLocalHom φ] (b : algebraicPart A) :
    Nonempty (DVRWitness A ϖ C φ b) := by
  have := dvr_completion_isDomain A
  obtain ⟨f, hf_root, hf_deriv⟩ := dvr_exists_sep_poly A hϖ b
  obtain ⟨r, u₀, hu₀, hr⟩ := dvr_completion_exists_pow_mul_unit A hϖ _ hf_deriv
  let M := 2 * r + 2
  obtain ⟨a₀, y, hy⟩ := dvr_completion_approx A hϖ b.1 M
  let c := algebraMap A (completionOfLocal A) ϖ * y
  have hb_eq : b.1 = algebraMap A (completionOfLocal A) a₀ +
      (algebraMap A (completionOfLocal A) ϖ) ^ (M - 1) * c := by
    rw [hy]
    have hpow : (algebraMap A (completionOfLocal A) ϖ) ^ M =
        (algebraMap A (completionOfLocal A) ϖ) ^ (M - 1) *
          algebraMap A (completionOfLocal A) ϖ := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ M by omega), pow_succ]
    rw [hpow, mul_assoc]
  obtain ⟨g, hg0, hg1, hg_eq⟩ := dvr_linearized_poly A hϖ b f hf_root hf_deriv
    r u₀ hu₀ hr M (le_refl M) a₀ c hb_eq ⟨y, rfl⟩
  have hgc : g.eval₂ (algebraMap A (completionOfLocal A)) c = 0 := by
    have h1 := congr_arg (Polynomial.eval₂ (algebraMap A (completionOfLocal A)) c) hg_eq
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_comp,
      Polynomial.eval₂_X] at h1
    have h2 : (Polynomial.taylor a₀ f).eval₂ (algebraMap A (completionOfLocal A))
        (algebraMap A (completionOfLocal A) (ϖ ^ (M - 1)) * c) = 0 := by
      rw [← Polynomial.eval_map, Polynomial.map_taylor, Polynomial.taylor_eval,
        map_pow, add_comm, ← hb_eq, Polynomial.eval_map]
      exact hf_root
    rw [h2, map_pow] at h1
    exact (mul_eq_zero.mp h1).resolve_left
      (dvr_completion_varpi_pow_ne_zero A hϖ (M - 1 + r))
  have hg0C : (g.map φ).eval 0 ∈ IsLocalRing.maximalIdeal C := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
    rw [mem_maxIdeal_iff_not_isUnit] at hg0 ⊢
    intro hu
    exact hg0 (isUnit_of_map_unit φ _ hu)
  have hg1C : IsUnit ((g.map φ).derivative.eval 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_zero,
      Polynomial.coeff_zero_eq_eval_zero]
    exact hg1.map φ
  obtain ⟨cTilde, ⟨hcTilde_mem, hcTilde_root⟩, _⟩ :=
    henselian_exists_unique_root_mem_maxIdeal (g.map φ) hg0C hg1C
  exact ⟨⟨M, a₀, g, c, cTilde, by omega, hb_eq, ⟨y, rfl⟩, hgc, hg0, hg1, hcTilde_mem, hcTilde_root⟩⟩

set_option maxHeartbeats 600000 in
private lemma dvr_universal_property [CharZero A]
    (C : Type) [CommRing C] [IsDomain C] [HenselianLocalRing C]
    (φ : A →+* C) [IsLocalHom φ] :
    ∃! (ψ : algebraicPart A →+* C),
      letI := algebraicPart_isLocalRing A (dvr_maximalIdeal_fg A)
      IsLocalHom ψ ∧ ψ.comp (algebraMap A (algebraicPart A)) = φ := by
  classical
  have hfg := dvr_maximalIdeal_fg A
  have := algebraicPart_isLocalRing A hfg
  have := algebraicPart_algebraMap_isLocalHom A hfg
  have := algebraicPart_val_isLocalHom A hfg
  have := AdicCompletion.isLocalRing_of_fg hfg
  have := AdicCompletion.algebraMap_isLocalHom_of_fg hfg
  have := dvr_completion_isDomain A
  have hinjA := dvr_completion_algebraMap_injective A
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hmaxA : IsLocalRing.maximalIdeal A = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  by_cases hφϖ : φ ϖ = 0
  · -- Case 1: φ ϖ = 0, so φ factors through the residue field A / (ϖ) ≃+* B / m_B
    have hker : IsLocalRing.maximalIdeal A ≤ RingHom.ker φ := by
      rw [hmaxA, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact hφϖ
    let φbar : IsLocalRing.ResidueField A →+* C :=
      Ideal.Quotient.lift (IsLocalRing.maximalIdeal A) φ (fun a ha => hker ha)
    let e := algebraicPart_residueFieldEquiv A hfg
    let ψ : algebraicPart A →+* C :=
      (φbar.comp e.symm.toRingHom).comp (IsLocalRing.residue (algebraicPart A))
    have hψ_comp : ψ.comp (algebraMap A (algebraicPart A)) = φ := by
      ext a
      change φbar (e.symm (IsLocalRing.residue (algebraicPart A)
        (algebraMap A (algebraicPart A) a))) = φ a
      have he_apply : e (IsLocalRing.residue A a) =
          IsLocalRing.residue (algebraicPart A) (algebraMap A (algebraicPart A) a) := by
        change IsLocalRing.ResidueField.map (algebraMap A (algebraicPart A))
          (IsLocalRing.residue A a) = _
        exact IsLocalRing.ResidueField.map_residue _ a
      rw [← he_apply, RingEquiv.symm_apply_apply]
      rfl
    have hψ_loc : IsLocalHom ψ := by
      refine ⟨fun b hb => ?_⟩
      by_contra hnb
      have hmem : b ∈ IsLocalRing.maximalIdeal (algebraicPart A) :=
        mem_maxIdeal_iff_not_isUnit.mpr hnb
      have hres0 : IsLocalRing.residue (algebraicPart A) b = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      have h0 : ψ b = 0 := by
        change φbar (e.symm (IsLocalRing.residue (algebraicPart A) b)) = 0
        rw [hres0, map_zero, map_zero]
      rw [h0] at hb
      exact not_isUnit_zero hb
    refine ⟨ψ, ⟨hψ_loc, hψ_comp⟩, ?_⟩
    rintro ψ' ⟨hψ'_loc, hψ'_comp⟩
    ext b
    obtain ⟨a₀, y, hy⟩ := dvr_completion_approx A hϖ b.1 1
    rw [pow_one] at hy
    have hy_alg : IsAlgebraic A y := by
      have hprod : algebraMap A (completionOfLocal A) ϖ * y =
          b.1 - algebraMap A (completionOfLocal A) a₀ := by linear_combination hy.symm
      have halg_prod : IsAlgebraic A (algebraMap A (completionOfLocal A) ϖ * y) := by
        rw [hprod]; exact b.2.sub (isAlgebraic_algebraMap _)
      have hϖ_nzd : algebraMap A (completionOfLocal A) ϖ ∈
          nonZeroDivisors (completionOfLocal A) :=
        mem_nonZeroDivisors_of_ne_zero (by simpa using dvr_completion_varpi_pow_ne_zero A hϖ 1)
      exact IsAlgebraic.of_mul hϖ_nzd (isAlgebraic_algebraMap ϖ) halg_prod
    have hb_eq : b = algebraMap A (algebraicPart A) a₀ +
        algebraMap A (algebraicPart A) ϖ * ⟨y, hy_alg⟩ :=
      Subtype.ext hy
    have hψ'b : ψ' b = φ a₀ := by
      rw [hb_eq, map_add, map_mul]
      have h1 : ψ' (algebraMap A (algebraicPart A) a₀) = φ a₀ :=
        RingHom.congr_fun hψ'_comp a₀
      have h2 : ψ' (algebraMap A (algebraicPart A) ϖ) = 0 := by
        rw [show ψ' (algebraMap A (algebraicPart A) ϖ) = φ ϖ from
          RingHom.congr_fun hψ'_comp ϖ, hφϖ]
      rw [h1, h2, zero_mul, add_zero]
    have hψb : ψ b = φ a₀ := by
      rw [hb_eq, map_add, map_mul]
      have h1 : ψ (algebraMap A (algebraicPart A) a₀) = φ a₀ :=
        RingHom.congr_fun hψ_comp a₀
      have h2 : ψ (algebraMap A (algebraicPart A) ϖ) = 0 := by
        rw [show ψ (algebraMap A (algebraicPart A) ϖ) = φ ϖ from
          RingHom.congr_fun hψ_comp ϖ, hφϖ]
      rw [h1, h2, zero_mul, add_zero]
    rw [hψ'b, hψb]
  · -- Case 2: φ ϖ ≠ 0, so φ is injective!
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      by_contra ha0
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 hϖ
      have h0 : φ ϖ ^ n = 0 := by rw [← map_pow, ← hu, map_mul, ha, zero_mul]
      exact pow_ne_zero n hφϖ h0
    -- Helper: for any b ∈ B, define liftVal b via Taylor-Newton linearization
    -- First show that ANY valid linearization triple (a₀, M, g) gives the same value in C
    -- and agrees with any K-embedding ι : K(θ) → FractionRing C!
    let K := FractionRing A
    let KHat := FractionRing (completionOfLocal A)
    let KC := FractionRing C
    let jHat : K →+* KHat := IsLocalization.map KHat (algebraMap A (completionOfLocal A))
      (show nonZeroDivisors A ≤ Submonoid.comap (algebraMap A (completionOfLocal A))
        (nonZeroDivisors (completionOfLocal A)) from fun y hy =>
          mem_nonZeroDivisors_of_ne_zero (fun h0 =>
            nonZeroDivisors.ne_zero hy (hinjA (by simpa using h0))))
    let jC : K →+* KC := IsLocalization.map KC φ
      (show nonZeroDivisors A ≤ Submonoid.comap φ (nonZeroDivisors C) from fun y hy =>
        mem_nonZeroDivisors_of_ne_zero (fun h0 =>
          nonZeroDivisors.ne_zero hy (hφ_inj (by simpa using h0))))
    let : Algebra K KHat := jHat.toAlgebra
    let : Algebra K KC := jC.toAlgebra
    have hAKHat : ∀ a : A, algebraMap K KHat (algebraMap A K a) =
        algebraMap (completionOfLocal A) KHat (algebraMap A (completionOfLocal A) a) :=
      fun a => IsLocalization.map_eq _ a
    have hAKC : ∀ a : A, algebraMap K KC (algebraMap A K a) = algebraMap C KC (φ a) :=
      fun a => IsLocalization.map_eq _ a
    -- For each b : algebraicPart A, pick a canonical DVRWitness
    let witnessOf : (b : algebraicPart A) → DVRWitness A ϖ C φ b :=
      fun b => Classical.choice (dvr_exists_witness A hϖ C φ b)
    -- Define the underlying function ψFun : algebraicPart A → C
    let ψFun : algebraicPart A → C := fun b =>
      let w := witnessOf b
      φ w.a₀ + φ ϖ ^ (w.M - 1) * w.cTilde
    -- Key compatibility lemma: for ANY K-algebra hom ι : L →ₐ[K] KC on a subfield L ≤ KHat
    -- containing b, if ι(b) ∈ C and ι(b) ≡ φ(a₀) mod φ(ϖ)^M C for the witness of b,
    -- then ι(b) = algebraMap C KC (ψFun b).
    have hagree : ∀ (b : algebraicPart A) (xC : C),
        (∃ (L : IntermediateField K KHat) (ι : L →ₐ[K] KC)
          (hbL : algebraMap (completionOfLocal A) KHat b.1 ∈ L),
          ι ⟨algebraMap (completionOfLocal A) KHat b.1, hbL⟩ = algebraMap C KC xC) →
        ∀ (M : ℕ) (a₀ : A) (g : A[X]) (c : completionOfLocal A) (cTilde : C),
          1 ≤ M →
          b.1 = algebraMap A (completionOfLocal A) a₀ +
            (algebraMap A (completionOfLocal A) ϖ) ^ (M - 1) * c →
          algebraMap A (completionOfLocal A) ϖ ∣ c →
          g.eval₂ (algebraMap A (completionOfLocal A)) c = 0 →
          g.eval 0 ∈ IsLocalRing.maximalIdeal A →
          IsUnit (g.derivative.eval 0) →
          cTilde ∈ IsLocalRing.maximalIdeal C →
          (g.map φ).IsRoot cTilde →
          (φ ϖ ^ M ∣ xC - φ a₀) →
          xC = φ a₀ + φ ϖ ^ (M - 1) * cTilde := by
      intro b xC ⟨L, ι, hbL, hιb⟩ M a₀ g c cTilde hM1 hb_eq hc_dvd hgc hg0 hg1 hcTilde_mem hcTilde_root hdvd
      rcases hdvd with ⟨yC, hyC⟩
      let cC : C := φ ϖ * yC
      have hxC_eq : xC = φ a₀ + φ ϖ ^ (M - 1) * cC := by
        have hpow : φ ϖ ^ M = φ ϖ ^ (M - 1) * φ ϖ := by
          conv_lhs => rw [← Nat.sub_add_cancel hM1, pow_succ]
        linear_combination hyC + hpow * yC
      have hcC_mem : cC ∈ IsLocalRing.maximalIdeal C := by
        have hϖC : φ ϖ ∈ IsLocalRing.maximalIdeal C := by
          rw [mem_maxIdeal_iff_not_isUnit]
          intro hu
          exact hϖ.not_isUnit (isUnit_of_map_unit φ _ hu)
        exact Ideal.mul_mem_right yC _ hϖC
      have hcL : algebraMap (completionOfLocal A) KHat c ∈ L := by
        have hEq : algebraMap (completionOfLocal A) KHat b.1 =
            algebraMap K KHat (algebraMap A K a₀) +
            algebraMap K KHat (algebraMap A K (ϖ ^ (M - 1))) *
              algebraMap (completionOfLocal A) KHat c := by
          rw [hb_eq, map_add, map_mul, map_pow, hAKHat, hAKHat, map_pow, map_pow]
        have hne : algebraMap K KHat (algebraMap A K (ϖ ^ (M - 1))) ≠ 0 := by
          intro h0
          rw [hAKHat, map_pow] at h0
          exact dvr_completion_varpi_pow_ne_zero A hϖ (M - 1)
            (IsFractionRing.injective (completionOfLocal A) KHat (by simpa using h0))
        have hsolve : algebraMap (completionOfLocal A) KHat c =
            (algebraMap K KHat (algebraMap A K (ϖ ^ (M - 1))))⁻¹ *
              (algebraMap (completionOfLocal A) KHat b.1 -
                algebraMap K KHat (algebraMap A K a₀)) := by
          rw [hEq, add_sub_cancel_left, inv_mul_cancel_left₀ hne]
        rw [hsolve]
        exact L.mul_mem (L.inv_mem (L.algebraMap_mem _)) (L.sub_mem hbL (L.algebraMap_mem _))
      have hιc : ι ⟨algebraMap (completionOfLocal A) KHat c, hcL⟩ = algebraMap C KC cC := by
        have h1 : algebraMap K KC (algebraMap A K (ϖ ^ (M - 1))) *
            ι ⟨algebraMap (completionOfLocal A) KHat c, hcL⟩ =
            algebraMap K KC (algebraMap A K (ϖ ^ (M - 1))) * algebraMap C KC cC := by
          have hEq : (⟨algebraMap (completionOfLocal A) KHat b.1, hbL⟩ : L) =
              algebraMap K L (algebraMap A K a₀) +
              algebraMap K L (algebraMap A K (ϖ ^ (M - 1))) *
                ⟨algebraMap (completionOfLocal A) KHat c, hcL⟩ := by
            ext
            change algebraMap (completionOfLocal A) KHat b.1 =
              algebraMap K KHat (algebraMap A K a₀) +
              algebraMap K KHat (algebraMap A K (ϖ ^ (M - 1))) *
                algebraMap (completionOfLocal A) KHat c
            rw [hb_eq, map_add, map_mul, map_pow, hAKHat, hAKHat, map_pow, map_pow]
          have h2 := congr_arg ι hEq
          rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hιb, hxC_eq,
            map_add, map_mul, map_pow] at h2
          have h3 : algebraMap K KC (algebraMap A K a₀) = algebraMap C KC (φ a₀) := hAKC a₀
          have h4 : algebraMap K KC (algebraMap A K (ϖ ^ (M - 1))) =
              algebraMap C KC (φ ϖ) ^ (M - 1) := by
            rw [hAKC, map_pow, map_pow]
          rw [h3, h4] at h2
          rw [h4]
          linear_combination h2.symm
        have hneC : algebraMap K KC (algebraMap A K (ϖ ^ (M - 1))) ≠ 0 := by
          intro h0
          rw [hAKC, map_pow, map_pow] at h0
          exact hφϖ (IsFractionRing.injective C KC (by simpa using eq_zero_of_pow_eq_zero h0))
        exact mul_left_cancel₀ hneC h1
      have hcC_root : (g.map φ).IsRoot cC := by
        apply IsFractionRing.injective C KC
        rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂]
        have hcompC : (algebraMap C KC).comp φ = (algebraMap K KC).comp (algebraMap A K) :=
          RingHom.ext fun a => (hAKC a).symm
        rw [hcompC, ← Polynomial.eval₂_map, ← hιc]
        have hmapι := Polynomial.hom_eval₂ (g.map (algebraMap A K)) (algebraMap K L)
          ι.toRingHom ⟨algebraMap (completionOfLocal A) KHat c, hcL⟩
        have hcompι : ι.toRingHom.comp (algebraMap K L) = algebraMap K KC :=
          RingHom.ext fun x => ι.commutes x
        rw [← hcompι]
        change Polynomial.eval₂ (ι.toRingHom.comp (algebraMap K L))
          (ι.toRingHom ⟨algebraMap (completionOfLocal A) KHat c, hcL⟩) (g.map (algebraMap A K)) = 0
        rw [← hmapι]
        have h0L : (g.map (algebraMap A K)).eval₂ (algebraMap K L)
            ⟨algebraMap (completionOfLocal A) KHat c, hcL⟩ = 0 := by
          apply Subtype.ext
          change L.val.toRingHom ((g.map (algebraMap A K)).eval₂ (algebraMap K L)
            ⟨algebraMap (completionOfLocal A) KHat c, hcL⟩) = 0
          rw [Polynomial.hom_eval₂]
          have hcompHat : L.val.toRingHom.comp (algebraMap K L) = algebraMap K KHat :=
            RingHom.ext fun x => rfl
          rw [hcompHat, Polynomial.eval₂_map]
          have hcompA : (algebraMap K KHat).comp (algebraMap A K) =
              (algebraMap (completionOfLocal A) KHat).comp (algebraMap A (completionOfLocal A)) :=
            RingHom.ext fun a => hAKHat a
          rw [hcompA,
            show L.val.toRingHom ⟨algebraMap (completionOfLocal A) KHat c, hcL⟩ =
              algebraMap (completionOfLocal A) KHat c from rfl,
            ← Polynomial.hom_eval₂, hgc, map_zero]
        rw [h0L, map_zero]
      have hg1C : IsUnit ((g.map φ).derivative.eval 0) := by
        rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_zero,
          Polynomial.coeff_zero_eq_eval_zero]
        exact hg1.map φ
      have heq_c : cC = cTilde :=
        henselian_root_unique_mem_maxIdeal (g.map φ) hg1C hcC_mem hcTilde_mem hcC_root hcTilde_root
      rw [hxC_eq, heq_c]
    -- Helper: for ANY finite set of elements in B, build a K-hom ι : L →ₐ[K] KC agreeing with ψFun
    have hex_joint_hom : ∀ (b₁ b₂ : algebraicPart A),
        ∃ (L : IntermediateField K KHat) (ι : L →ₐ[K] KC),
          ∀ b ∈ ({b₁, b₂, b₁ + b₂, b₁ * b₂} : Finset (algebraicPart A)),
            ∃ hbL : algebraMap (completionOfLocal A) KHat b.1 ∈ L,
              ι ⟨algebraMap (completionOfLocal A) KHat b.1, hbL⟩ = algebraMap C KC (ψFun b) := by
      intro b₁ b₂
      have hcharK : CharZero K := IsFractionRing.charZero A
      let S : Set KHat := {algebraMap (completionOfLocal A) KHat b₁.1,
        algebraMap (completionOfLocal A) KHat b₂.1}
      let L := IntermediateField.adjoin K S
      have hfin : FiniteDimensional K L := by
        refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
        have halg_of : ∀ b : algebraicPart A,
            IsIntegral K (algebraMap (completionOfLocal A) KHat b.1) := by
          intro b
          rcases b.2 with ⟨p, hp0, hproot⟩
          have halgK : IsAlgebraic K (algebraMap (completionOfLocal A) KHat b.1) := by
            refine ⟨p.map (algebraMap A K),
              (Polynomial.map_ne_zero_iff (IsFractionRing.injective A K)).mpr hp0, ?_⟩
            rw [Polynomial.aeval_def, Polynomial.eval₂_map,
              show (algebraMap K KHat).comp (algebraMap A K) =
                (algebraMap (completionOfLocal A) KHat).comp (algebraMap A (completionOfLocal A)) from
                RingHom.ext fun a => hAKHat a,
              ← Polynomial.hom_eval₂]
            change algebraMap (completionOfLocal A) KHat (Polynomial.aeval b.1 p) = 0
            rw [hproot, map_zero]
          exact halgK.isIntegral
        rcases hx with rfl | rfl
        · exact halg_of b₁
        · exact halg_of b₂
      obtain ⟨θ₀, hθ₀⟩ := Field.exists_primitive_element K L
      -- Scale θ₀ by a power of ϖ so it lies in completionOfLocal A (hence in algebraicPart A)
      obtain ⟨⟨num, den⟩, hθ₀_eq⟩ := IsLocalization.mk'_surjective
        (nonZeroDivisors (completionOfLocal A)) θ₀.1
      obtain ⟨k₀, u₀, hu₀, hden⟩ := dvr_completion_exists_pow_mul_unit A hϖ den.1
        (nonZeroDivisors.ne_zero den.2)
      rcases hu₀ with ⟨wu, hwu⟩
      let θ_val : completionOfLocal A := num * ((wu⁻¹ : (completionOfLocal A)ˣ) : _)
      have hθ_rel : algebraMap (completionOfLocal A) KHat θ_val =
          algebraMap K KHat (algebraMap A K (ϖ ^ k₀)) * θ₀.1 := by
        have hspec := IsLocalization.mk'_spec' KHat num den
        dsimp only at hθ₀_eq
        rw [hθ₀_eq, hden, ← hwu, map_mul, map_pow] at hspec
        have hEq : algebraMap (completionOfLocal A) KHat (num * ((wu⁻¹ : (completionOfLocal A)ˣ) : _)) =
            algebraMap (completionOfLocal A) KHat (algebraMap A (completionOfLocal A) ϖ ^ k₀) * θ₀.1 := by
          have h1 : algebraMap (completionOfLocal A) KHat (wu : _) *
              (algebraMap (completionOfLocal A) KHat num *
                algebraMap (completionOfLocal A) KHat ((wu⁻¹ : (completionOfLocal A)ˣ) : _)) =
              algebraMap (completionOfLocal A) KHat num := by
            rw [mul_left_comm, ← map_mul]; simp
          rw [map_mul]
          have hwu_ne : algebraMap (completionOfLocal A) KHat (wu : _) ≠ 0 := by
            intro h0
            exact wu.ne_zero (IsFractionRing.injective (completionOfLocal A) KHat (by simp [h0]))
          apply mul_left_cancel₀ hwu_ne
          rw [h1, ← hspec, map_pow]; ring
        rw [hAKHat, map_pow]
        exact hEq
      have hθL : algebraMap (completionOfLocal A) KHat θ_val ∈ L := by
        rw [hθ_rel]
        exact L.mul_mem (L.algebraMap_mem _) θ₀.2
      let θ : L := ⟨algebraMap (completionOfLocal A) KHat θ_val, hθL⟩
      have hθ_gen : IntermediateField.adjoin K ({θ} : Set L) = ⊤ := by
        rw [eq_top_iff, ← hθ₀, IntermediateField.adjoin_le_iff]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        have hne : algebraMap K L (algebraMap A K (ϖ ^ k₀)) ≠ 0 := by
          intro h0
          have h1 := congr_arg L.val h0
          change algebraMap K KHat (algebraMap A K (ϖ ^ k₀)) = 0 at h1
          rw [hAKHat, map_pow] at h1
          exact dvr_completion_varpi_pow_ne_zero A hϖ k₀
            (IsFractionRing.injective (completionOfLocal A) KHat (by simpa using h1))
        have hθ₀_eq' : θ₀ = (algebraMap K L (algebraMap A K (ϖ ^ k₀)))⁻¹ * θ := by
          apply mul_left_cancel₀ hne
          rw [mul_inv_cancel_left₀ hne]
          ext; exact hθ_rel.symm
        rw [hθ₀_eq']
        exact IntermediateField.mul_mem _ (IntermediateField.inv_mem _
          (IntermediateField.algebraMap_mem _ _)) (IntermediateField.subset_adjoin _ _ rfl)
      have hθ_alg : IsAlgebraic A θ_val := by
        have hθ_intK : IsIntegral K (algebraMap (completionOfLocal A) KHat θ_val) :=
          Algebra.IsIntegral.isIntegral θ |>.map L.val
        rcases hθ_intK with ⟨p, hp_monic, hp_root⟩
        obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) p.support p.coeff
        let fA : A[X] := ∑ i ∈ p.support,
          Polynomial.C (if hi : i ∈ p.support then (hs i hi).choose else 0) * X ^ i
        have hfA_eq : fA.map (algebraMap A K) = Polynomial.C (algebraMap A K s.1) * p := by
          ext i
          simp only [fA, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
          by_cases hi : i ∈ p.support
          · simp only [hi, ↓reduceIte, ↓reduceDIte]
            have hspec := (hs i hi).choose_spec
            simpa [Algebra.smul_def] using hspec
          · simp [hi, Polynomial.notMem_support_iff.mp hi]
        have hfA_ne : fA ≠ 0 := by
          intro h0
          have h1 := congr_arg (Polynomial.map (algebraMap A K)) h0
          rw [Polynomial.map_zero, hfA_eq] at h1
          have hs_ne : Polynomial.C (algebraMap A K s.1) ≠ 0 := by
            rw [Polynomial.C_ne_zero]
            intro h2
            exact nonZeroDivisors.ne_zero s.2 (IsFractionRing.injective A K (by simp [h2]))
          exact hp_monic.ne_zero ((mul_eq_zero.mp h1).resolve_left hs_ne)
        refine ⟨fA, hfA_ne, ?_⟩
        apply IsFractionRing.injective (completionOfLocal A) KHat
        rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
        have hcompHat : (algebraMap (completionOfLocal A) KHat).comp (algebraMap A (completionOfLocal A)) =
            (algebraMap K KHat).comp (algebraMap A K) :=
          RingHom.ext fun a => (hAKHat a).symm
        rw [hcompHat, ← Polynomial.eval₂_map, hfA_eq, Polynomial.eval₂_mul, Polynomial.eval₂_C]
        rw [hp_root, mul_zero]
      let θB : algebraicPart A := ⟨θ_val, hθ_alg⟩
      let T : Finset (algebraicPart A) := {b₁, b₂, b₁ + b₂, b₁ * b₂}
      have hTL : ∀ b ∈ T, algebraMap (completionOfLocal A) KHat b.1 ∈ L := by
        intro b hb
        have hb1L : algebraMap (completionOfLocal A) KHat b₁.1 ∈ L :=
          IntermediateField.subset_adjoin K S (Or.inl rfl)
        have hb2L : algebraMap (completionOfLocal A) KHat b₂.1 ∈ L :=
          IntermediateField.subset_adjoin K S (Or.inr rfl)
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · exact hb1L
        · exact hb2L
        · rw [Subalgebra.coe_add, map_add]; exact L.add_mem hb1L hb2L
        · rw [Subalgebra.coe_mul, map_mul]; exact L.mul_mem hb1L hb2L
      -- Express each b ∈ T as ϖ^m * b = P(θ) with P : A[X]
      have hex_poly : ∀ b ∈ T, ∃ (P : A[X]) (m : ℕ),
          (algebraMap A (completionOfLocal A) ϖ) ^ m * b.1 =
            P.eval₂ (algebraMap A (completionOfLocal A)) θ_val := by
        intro b hb
        have hb_mem : (⟨algebraMap (completionOfLocal A) KHat b.1, hTL b hb⟩ : L) ∈
            Algebra.adjoin K ({θ} : Set L) := by
          rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
            (Algebra.IsIntegral.isIntegral θ).isAlgebraic]
          change _ ∈ IntermediateField.adjoin K ({θ} : Set L)
          rw [hθ_gen]; trivial
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hb_mem
        rcases hb_mem with ⟨Q, hQ⟩
        obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) Q.support Q.coeff
        obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible
          (nonZeroDivisors.ne_zero s.2) hϖ
        let P : A[X] := Polynomial.C (u : A) *
          ∑ i ∈ Q.support, Polynomial.C (if hi : i ∈ Q.support then (hs i hi).choose else 0) * X ^ i
        refine ⟨P, m, ?_⟩
        apply IsFractionRing.injective (completionOfLocal A) KHat
        rw [map_mul, map_pow, Polynomial.hom_eval₂]
        have hcompHat : (algebraMap (completionOfLocal A) KHat).comp (algebraMap A (completionOfLocal A)) =
            (algebraMap K KHat).comp (algebraMap A K) :=
          RingHom.ext fun a => (hAKHat a).symm
        rw [hcompHat, ← Polynomial.eval₂_map]
        have hP_map : P.map (algebraMap A K) = Polynomial.C (algebraMap A K (ϖ ^ m)) * Q := by
          ext i
          simp only [P, Polynomial.map_mul, Polynomial.map_C, Polynomial.coeff_C_mul,
            Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
          by_cases hi : i ∈ Q.support
          · simp only [hi, ↓reduceIte, ↓reduceDIte]
            have hspec := (hs i hi).choose_spec
            have hspec' : algebraMap A K (hs i hi).choose =
                algebraMap A K s.1 * Q.coeff i := by simpa [Algebra.smul_def] using hspec
            rw [hspec', ← mul_assoc, ← map_mul, mul_comm (u : A), hu]
          · simp [hi, Polynomial.notMem_support_iff.mp hi]
        rw [hP_map, Polynomial.eval₂_mul, Polynomial.eval₂_C]
        have hQ_val := congr_arg L.val hQ
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← Polynomial.aeval_algHom_apply] at hQ_val
        change Polynomial.aeval (algebraMap (completionOfLocal A) KHat θ_val) Q =
          algebraMap (completionOfLocal A) KHat b.1 at hQ_val
        rw [Polynomial.aeval_def] at hQ_val
        rw [hAKHat, map_pow, map_pow]
        exact (congr_arg (fun z => algebraMap (completionOfLocal A) KHat
          (algebraMap A (completionOfLocal A) ϖ) ^ m * z) hQ_val).symm
      -- Pick a uniform M_θ large enough for θ AND for every b ∈ T
      obtain ⟨fθ, hfθ_root, hfθ_deriv⟩ := dvr_exists_sep_poly A hϖ θB
      -- Also ensure fθ is a scalar multiple of minpoly K θ_val so any root of fθ is a root of minpoly K θ_val
      let qθ := minpoly K (algebraMap (completionOfLocal A) KHat θ_val)
      have hqθ_int : IsIntegral K (algebraMap (completionOfLocal A) KHat θ_val) :=
        Algebra.IsIntegral.isIntegral θ |>.map L.val
      have hqθ_irred : Irreducible qθ := minpoly.irreducible hqθ_int
      have hqθ_deriv_ne : Polynomial.aeval (algebraMap (completionOfLocal A) KHat θ_val) qθ.derivative ≠ 0 := by
        intro h0
        have hdvd : qθ ∣ qθ.derivative := minpoly.dvd K _ h0
        rcases hqθ_irred.separable with ⟨u, v, huv⟩
        rcases hdvd with ⟨w, hw⟩
        exact hqθ_irred.not_isUnit (isUnit_iff_exists_inv.mpr ⟨u + v * w, by
          calc qθ * (u + v * w) = u * qθ + v * (qθ * w) := by ring
            _ = u * qθ + v * qθ.derivative := by rw [hw]
            _ = 1 := huv⟩)
      obtain ⟨f₀, d₀, hd₀_ne, hf₀_eq⟩ : ∃ (f₀ : A[X]) (d₀ : A), d₀ ≠ 0 ∧
          f₀.map (algebraMap A K) = Polynomial.C (algebraMap A K d₀) * qθ := by
        obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) qθ.support qθ.coeff
        refine ⟨∑ i ∈ qθ.support, Polynomial.C (if hi : i ∈ qθ.support then (hs i hi).choose else 0) *
            X ^ i, s.1, nonZeroDivisors.ne_zero s.2, ?_⟩
        ext i
        simp only [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
        by_cases hi : i ∈ qθ.support
        · simp only [hi, ↓reduceIte, ↓reduceDIte]
          simpa [Algebra.smul_def] using (hs i hi).choose_spec
        · simp [hi, Polynomial.notMem_support_iff.mp hi]
      have hf₀_root : f₀.eval₂ (algebraMap A (completionOfLocal A)) θ_val = 0 := by
        apply IsFractionRing.injective (completionOfLocal A) KHat
        rw [map_zero, Polynomial.hom_eval₂,
          show (algebraMap (completionOfLocal A) KHat).comp (algebraMap A (completionOfLocal A)) =
            (algebraMap K KHat).comp (algebraMap A K) from
            RingHom.ext fun a => (hAKHat a).symm,
          ← Polynomial.eval₂_map, hf₀_eq, Polynomial.eval₂_mul, Polynomial.eval₂_C]
        change _ * Polynomial.aeval (algebraMap (completionOfLocal A) KHat θ_val) qθ = 0
        rw [minpoly.aeval, mul_zero]
      have hf₀_deriv : f₀.derivative.eval₂ (algebraMap A (completionOfLocal A)) θ_val ≠ 0 := by
        intro h0
        apply hqθ_deriv_ne
        have h1 : (f₀.derivative.map (algebraMap A K)).eval₂ (algebraMap K KHat)
            (algebraMap (completionOfLocal A) KHat θ_val) = 0 := by
          rw [Polynomial.eval₂_map,
            show (algebraMap K KHat).comp (algebraMap A K) =
              (algebraMap (completionOfLocal A) KHat).comp (algebraMap A (completionOfLocal A)) from
              RingHom.ext fun a => hAKHat a,
            ← Polynomial.hom_eval₂, h0, map_zero]
        rw [← Polynomial.derivative_map, hf₀_eq, Polynomial.derivative_C_mul,
          Polynomial.eval₂_mul, Polynomial.eval₂_C] at h1
        exact (mul_eq_zero.mp h1).resolve_left (by
          intro hz
          rw [hAKHat] at hz
          exact hd₀_ne (hinjA (IsFractionRing.injective (completionOfLocal A) KHat (by simpa using hz))))
      obtain ⟨rθ, uθ, huθ, hrθ⟩ := dvr_completion_exists_pow_mul_unit A hϖ _ hf₀_deriv
      -- Choose Mθ large enough for θ and for all b ∈ T
      let M_need : ℕ := T.sup (fun b =>
        (if hb : b ∈ T then (hex_poly b hb).choose_spec.choose else 0) + (witnessOf b).M + 1)
      let Mθ := max (2 * rθ + 2) (M_need + 1)
      obtain ⟨aθ, yθ, hyθ⟩ := dvr_completion_approx A hϖ θ_val Mθ
      let cθ := algebraMap A (completionOfLocal A) ϖ * yθ
      have hθ_eq : θ_val = algebraMap A (completionOfLocal A) aθ +
          (algebraMap A (completionOfLocal A) ϖ) ^ (Mθ - 1) * cθ := by
        rw [hyθ]
        have hpow : (algebraMap A (completionOfLocal A) ϖ) ^ Mθ =
            (algebraMap A (completionOfLocal A) ϖ) ^ (Mθ - 1) *
              algebraMap A (completionOfLocal A) ϖ := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ Mθ), pow_succ]
        rw [hpow, mul_assoc]
      obtain ⟨gθ, hgθ0, hgθ1, hgθ_eq⟩ := dvr_linearized_poly A hϖ θB f₀ hf₀_root hf₀_deriv
        rθ uθ huθ hrθ Mθ (le_max_left _ _) aθ cθ hθ_eq ⟨yθ, rfl⟩
      have hgθ0C : (gθ.map φ).eval 0 ∈ IsLocalRing.maximalIdeal C := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
          mem_maxIdeal_iff_not_isUnit]
        intro hu; exact mem_maxIdeal_iff_not_isUnit.mp hgθ0 (isUnit_of_map_unit φ _ hu)
      have hgθ1C : IsUnit ((gθ.map φ).derivative.eval 0) := by
        rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_zero,
          Polynomial.coeff_zero_eq_eval_zero]
        exact hgθ1.map φ
      obtain ⟨cTildeθ, ⟨hcTildeθ_mem, hcTildeθ_root⟩, _⟩ :=
        henselian_exists_unique_root_mem_maxIdeal (gθ.map φ) hgθ0C hgθ1C
      let θC : C := φ aθ + φ ϖ ^ (Mθ - 1) * cTildeθ
      have hf₀_rootC : (f₀.map φ).eval θC = 0 := by
        have h1 := congr_arg (Polynomial.eval₂ φ cTildeθ) hgθ_eq
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_comp,
          Polynomial.eval₂_X] at h1
        have h2 : gθ.eval₂ φ cTildeθ = 0 := by rwa [← Polynomial.eval_map]
        rw [h2, mul_zero] at h1
        have h3 : (Polynomial.taylor aθ f₀).eval₂ φ (φ (ϖ ^ (Mθ - 1)) * cTildeθ) =
            (f₀.map φ).eval θC := by
          rw [← Polynomial.eval_map, Polynomial.map_taylor, Polynomial.taylor_eval, map_pow,
            add_comm]
        rw [← h3]; exact h1.symm
      have hqθ_rootKC : Polynomial.aeval (algebraMap C KC θC) qθ = 0 := by
        have h1 : (f₀.map (algebraMap A K)).eval₂ (algebraMap K KC) (algebraMap C KC θC) = 0 := by
          rw [Polynomial.eval₂_map,
            show (algebraMap K KC).comp (algebraMap A K) = (algebraMap C KC).comp φ from
              RingHom.ext fun a => hAKC a,
            ← Polynomial.hom_eval₂, ← Polynomial.eval_map, hf₀_rootC, map_zero]
        rw [hf₀_eq, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h1
        exact (mul_eq_zero.mp h1).resolve_left (by
          intro hz
          rw [hAKC] at hz
          exact hd₀_ne (hφ_inj (IsFractionRing.injective C KC (by simpa using hz))))
      -- Construct ι : L →ₐ[K] KC via PowerBasis on θ
      let pb : PowerBasis K L :=
        (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral θ)).map
          (IntermediateField.equivOfEq hθ_gen |>.trans IntermediateField.topEquiv)
      have hpb_gen : pb.gen = θ := by
        simp [pb, IntermediateField.adjoin.powerBasis_gen]
      have hmin_eq : minpoly K pb.gen = qθ := by
        rw [hpb_gen]
        exact (minpoly.algHom_eq L.val L.val.injective θ).symm
      let ι : L →ₐ[K] KC := pb.lift (algebraMap C KC θC) (by rw [hmin_eq]; exact hqθ_rootKC)
      have hιθ : ι θ = algebraMap C KC θC := by
        rw [← hpb_gen]; exact pb.lift_gen _ _
      refine ⟨L, ι, fun b hb => ?_⟩
      refine ⟨hTL b hb, ?_⟩
      -- Show ι(b) = algebraMap C KC (ψFun b) via hex_poly and hagree!
      let P := (hex_poly b hb).choose
      let m := (hex_poly b hb).choose_spec.choose
      have hPm : (algebraMap A (completionOfLocal A) ϖ) ^ m * b.1 =
          P.eval₂ (algebraMap A (completionOfLocal A)) θ_val :=
        (hex_poly b hb).choose_spec.choose_spec
      -- Expand P(aθ + ϖ^(Mθ-1) * cθ) = P(aθ) + ϖ^(Mθ-1) * Q_cθ
      have hPaθ_dvd : ϖ ^ m ∣ P.eval aθ := by
        rw [← dvr_algebraMap_dvd_iff A hϖ m]
        have hsub := Polynomial.sub_dvd_eval_sub θ_val (algebraMap A (completionOfLocal A) aθ)
          (P.map (algebraMap A (completionOfLocal A)))
        rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hsub
        have hsub' : (algebraMap A (completionOfLocal A) ϖ) ^ (Mθ - 1) * cθ ∣
            P.eval₂ (algebraMap A (completionOfLocal A)) θ_val -
              algebraMap A (completionOfLocal A) (P.eval aθ) := by
          simpa only [show θ_val - algebraMap A (completionOfLocal A) aθ =
            (algebraMap A (completionOfLocal A) ϖ) ^ (Mθ - 1) * cθ by linear_combination hθ_eq] using hsub
        have h1 : (algebraMap A (completionOfLocal A) ϖ) ^ m ∣
            P.eval₂ (algebraMap A (completionOfLocal A)) θ_val := ⟨b.1, hPm.symm⟩
        have hm_le : m ≤ Mθ - 1 := by
          have hle : m + (witnessOf b).M + 1 ≤ M_need := by
            have hsup := Finset.le_sup (f := fun b =>
              (if hb : b ∈ T then (hex_poly b hb).choose_spec.choose else 0) +
                (witnessOf b).M + 1) hb
            rw [dif_pos hb] at hsup
            exact hsup
          omega
        have h2 : (algebraMap A (completionOfLocal A) ϖ) ^ m ∣
            (P.eval₂ (algebraMap A (completionOfLocal A)) θ_val -
              algebraMap A (completionOfLocal A) (P.eval aθ)) :=
          dvd_trans (pow_dvd_pow _ hm_le) (dvd_trans (dvd_mul_right _ _) hsub')
        simpa using dvd_sub h1 h2
      rcases hPaθ_dvd with ⟨a_b, ha_b⟩
      -- Expand P(aθ + X) - P(aθ) = X * R(X)
      let R : A[X] := (Polynomial.taylor aθ P).divX
      have hP_taylor : Polynomial.taylor aθ P = Polynomial.C (P.eval aθ) + X * R := by
        rw [add_comm, ← Polynomial.taylor_coeff_zero, Polynomial.X_mul_divX_add]
      have hhm : m ≤ Mθ - 1 := by
        have hle : m + (witnessOf b).M + 1 ≤ M_need := by
          have hsup := Finset.le_sup (f := fun b =>
            (if hb : b ∈ T then (hex_poly b hb).choose_spec.choose else 0) +
              (witnessOf b).M + 1) hb
          rw [dif_pos hb] at hsup
          exact hsup
        omega
      let xC : C := φ a_b + φ ϖ ^ (Mθ - 1 - m) * cTildeθ *
        (R.map φ).eval (φ ϖ ^ (Mθ - 1) * cTildeθ)
      have hιb_eq : ι ⟨algebraMap (completionOfLocal A) KHat b.1, hTL b hb⟩ = algebraMap C KC xC := by
        have hPm_L : algebraMap K L (algebraMap A K (ϖ ^ m)) *
            ⟨algebraMap (completionOfLocal A) KHat b.1, hTL b hb⟩ =
            (P.map (algebraMap A K)).eval₂ (algebraMap K L) θ := by
          ext
          change algebraMap K KHat (algebraMap A K (ϖ ^ m)) *
              algebraMap (completionOfLocal A) KHat b.1 =
            L.val.toRingHom ((P.map (algebraMap A K)).eval₂ (algebraMap K L) θ)
          rw [Polynomial.hom_eval₂]
          have hcomp1 : L.val.toRingHom.comp (algebraMap K L) = algebraMap K KHat :=
            RingHom.ext fun _ => rfl
          rw [hcomp1, Polynomial.eval₂_map,
            show (algebraMap K KHat).comp (algebraMap A K) =
              (algebraMap (completionOfLocal A) KHat).comp (algebraMap A (completionOfLocal A)) from
              RingHom.ext fun a => hAKHat a,
            show L.val.toRingHom θ = algebraMap (completionOfLocal A) KHat θ_val from rfl,
            ← Polynomial.hom_eval₂, hAKHat, map_pow, ← map_mul, hPm]
        have h1 := congr_arg ι.toRingHom hPm_L
        rw [map_mul, Polynomial.hom_eval₂,
          show ι.toRingHom.comp (algebraMap K L) = algebraMap K KC from
            RingHom.ext fun x => ι.commutes x,
          show ι.toRingHom (algebraMap K L (algebraMap A K (ϖ ^ m))) =
            algebraMap K KC (algebraMap A K (ϖ ^ m)) from ι.commutes _,
          show ι.toRingHom θ = algebraMap C KC θC from hιθ,
          Polynomial.eval₂_map,
          show (algebraMap K KC).comp (algebraMap A K) = (algebraMap C KC).comp φ from
            RingHom.ext fun a => hAKC a,
          ← Polynomial.hom_eval₂] at h1
        have hP_evalC : P.eval₂ φ θC = φ (ϖ ^ m) * xC := by
          rw [← Polynomial.eval_map]
          have h2 : (P.map φ).eval θC = ((Polynomial.taylor aθ P).map φ).eval (φ ϖ ^ (Mθ - 1) * cTildeθ) := by
            rw [Polynomial.map_taylor, Polynomial.taylor_eval, add_comm]
          rw [h2, hP_taylor, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
            Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
            Polynomial.eval_X, ha_b, map_mul, map_pow]
          have hpow : φ ϖ ^ m * φ ϖ ^ (Mθ - 1 - m) = φ ϖ ^ (Mθ - 1) := by
            rw [← pow_add, Nat.add_sub_of_le hhm]
          simp only [xC]; rw [mul_add, ← mul_assoc, ← mul_assoc, hpow]
        rw [hP_evalC, map_mul, hAKC] at h1
        have hne : algebraMap C KC (φ (ϖ ^ m)) ≠ 0 := by
          intro h0
          rw [map_pow, map_pow] at h0
          exact hφϖ (IsFractionRing.injective C KC (by simpa using eq_zero_of_pow_eq_zero h0))
        exact mul_left_cancel₀ hne h1
      -- Now compare xC with ψFun b via hagree!
      let w := witnessOf b
      have hMb_le : w.M ≤ Mθ - 1 - m := by
        have hle : m + w.M + 1 ≤ M_need := by
          have hsup := Finset.le_sup (f := fun b =>
            (if hb : b ∈ T then (hex_poly b hb).choose_spec.choose else 0) +
              (witnessOf b).M + 1) hb
          rw [dif_pos hb] at hsup
          exact hsup
        omega
      -- Show ϖ^w.M ∣ a_b - w.a₀ in A
      have hab_mod : ϖ ^ w.M ∣ a_b - w.a₀ := by
        rw [← dvr_algebraMap_dvd_iff A hϖ w.M]
        have h1 : (algebraMap A (completionOfLocal A) ϖ) ^ m * b.1 =
            algebraMap A (completionOfLocal A) (ϖ ^ m * a_b) +
            (algebraMap A (completionOfLocal A) ϖ) ^ (Mθ - 1) * cθ *
              (R.map (algebraMap A (completionOfLocal A))).eval
                ((algebraMap A (completionOfLocal A) ϖ) ^ (Mθ - 1) * cθ) := by
          rw [hPm, ← Polynomial.eval_map]
          have h2 : (P.map (algebraMap A (completionOfLocal A))).eval θ_val =
              ((Polynomial.taylor aθ P).map (algebraMap A (completionOfLocal A))).eval
                ((algebraMap A (completionOfLocal A) ϖ) ^ (Mθ - 1) * cθ) := by
            rw [Polynomial.map_taylor, Polynomial.taylor_eval, add_comm, ← hθ_eq]
          rw [h2, hP_taylor, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
            Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
            Polynomial.eval_X, ha_b]
        have h2 : b.1 = algebraMap A (completionOfLocal A) a_b +
            (algebraMap A (completionOfLocal A) ϖ) ^ (Mθ - 1 - m) * cθ *
              (R.map (algebraMap A (completionOfLocal A))).eval
                ((algebraMap A (completionOfLocal A) ϖ) ^ (Mθ - 1) * cθ) := by
          apply mul_left_cancel₀ (dvr_completion_varpi_pow_ne_zero A hϖ m)
          rw [h1, map_mul, map_pow, mul_add]
          have hpow : (algebraMap A (completionOfLocal A) ϖ) ^ m *
              (algebraMap A (completionOfLocal A) ϖ) ^ (Mθ - 1 - m) =
              (algebraMap A (completionOfLocal A) ϖ) ^ (Mθ - 1) := by
            rw [← pow_add, Nat.add_sub_of_le hhm]
          linear_combination -hpow * cθ *
            (R.map (algebraMap A (completionOfLocal A))).eval
              ((algebraMap A (completionOfLocal A) ϖ) ^ (Mθ - 1) * cθ)
        have hdiff : algebraMap A (completionOfLocal A) (a_b - w.a₀) =
            (algebraMap A (completionOfLocal A) ϖ) ^ (w.M - 1) * w.c -
            (algebraMap A (completionOfLocal A) ϖ) ^ (Mθ - 1 - m) * cθ *
              (R.map (algebraMap A (completionOfLocal A))).eval
                ((algebraMap A (completionOfLocal A) ϖ) ^ (Mθ - 1) * cθ) := by
          rw [map_sub]
          linear_combination w.hb_eq - h2
        rw [hdiff]
        refine dvd_sub ?_ ?_
        · rcases w.hc_dvd with ⟨y, hy⟩
          exact ⟨y, by rw [hy, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel w.hM1]⟩
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hMb_le) _) _
      have hdvdC : φ ϖ ^ w.M ∣ xC - φ w.a₀ := by
        have h1 : xC - φ w.a₀ = φ (a_b - w.a₀) +
            φ ϖ ^ (Mθ - 1 - m) * cTildeθ * (R.map φ).eval (φ ϖ ^ (Mθ - 1) * cTildeθ) := by
          simp only [xC, map_sub]; ring
        rw [h1]
        refine dvd_add ?_ ?_
        · rcases hab_mod with ⟨q, hq⟩
          exact ⟨φ q, by rw [hq, map_mul, map_pow]⟩
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hMb_le) _) _
      have hxC_eq_ψ : xC = ψFun b :=
        hagree b xC ⟨L, ι, hTL b hb, hιb_eq⟩ w.M w.a₀ w.g w.c w.cTilde
          w.hM1 w.hb_eq w.hc_dvd w.hgc w.hg0 w.hg1 w.hcTilde_mem w.hcTilde_root hdvdC
      rw [hιb_eq, hxC_eq_ψ]
    -- Show ψFun extends φ on A
    have hψFun_alg : ∀ a : A, ψFun (algebraMap A (algebraicPart A) a) = φ a := by
      intro a
      let b := algebraMap A (algebraicPart A) a
      let w := witnessOf b
      let L : IntermediateField K KHat := ⊥
      let ι : L →ₐ[K] KC := (Algebra.ofId K KC).comp (IntermediateField.botEquiv K KHat).toAlgHom
      have hbL : algebraMap (completionOfLocal A) KHat b.1 ∈ L := by
        change algebraMap (completionOfLocal A) KHat (algebraMap A (completionOfLocal A) a) ∈ L
        rw [← hAKHat]
        exact L.algebraMap_mem _
      have hιb : ι ⟨algebraMap (completionOfLocal A) KHat b.1, hbL⟩ = algebraMap C KC (φ a) := by
        have hEq : (⟨algebraMap (completionOfLocal A) KHat b.1, hbL⟩ : L) =
            algebraMap K L (algebraMap A K a) := by
          ext; exact (hAKHat a).symm
        rw [hEq, AlgHom.commutes]
        exact hAKC a
      have hdvdA : ϖ ^ w.M ∣ a - w.a₀ := by
        rw [← dvr_algebraMap_dvd_iff A hϖ w.M, map_sub]
        have h1 : algebraMap A (completionOfLocal A) a -
            algebraMap A (completionOfLocal A) w.a₀ =
            (algebraMap A (completionOfLocal A) ϖ) ^ (w.M - 1) * w.c := by
          change b.1 - algebraMap A (completionOfLocal A) w.a₀ = _
          linear_combination w.hb_eq
        rw [h1]
        rcases w.hc_dvd with ⟨y, hy⟩
        exact ⟨y, by rw [hy, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel w.hM1]⟩
      have hdvdC : φ ϖ ^ w.M ∣ φ a - φ w.a₀ := by
        rcases hdvdA with ⟨q, hq⟩
        exact ⟨φ q, by rw [← map_sub, hq, map_mul, map_pow]⟩
      exact (hagree b (φ a) ⟨L, ι, hbL, hιb⟩ w.M w.a₀ w.g w.c w.cTilde
        w.hM1 w.hb_eq w.hc_dvd w.hgc w.hg0 w.hg1 w.hcTilde_mem w.hcTilde_root hdvdC).symm
    -- Assemble RingHom ψ from ψFun
    let ψ : algebraicPart A →+* C :=
      { toFun := ψFun
        map_one' := by simpa only [map_one] using hψFun_alg 1
        map_zero' := by simpa only [map_zero] using hψFun_alg 0
        map_add' := fun b₁ b₂ => by
          obtain ⟨L, ι, hι⟩ := hex_joint_hom b₁ b₂
          obtain ⟨h1, e1⟩ := hι b₁ (by simp)
          obtain ⟨h2, e2⟩ := hι b₂ (by simp)
          obtain ⟨h12, e12⟩ := hι (b₁ + b₂) (by simp)
          apply IsFractionRing.injective C KC
          rw [← e12, map_add, ← e1, ← e2, ← map_add]
          congr 1; ext; simp
        map_mul' := fun b₁ b₂ => by
          obtain ⟨L, ι, hι⟩ := hex_joint_hom b₁ b₂
          obtain ⟨h1, e1⟩ := hι b₁ (by simp)
          obtain ⟨h2, e2⟩ := hι b₂ (by simp)
          obtain ⟨h12, e12⟩ := hι (b₁ * b₂) (by simp)
          apply IsFractionRing.injective C KC
          rw [← e12, map_mul, ← e1, ← e2, ← map_mul]
          congr 1; ext; simp }
    have hψ_comp : ψ.comp (algebraMap A (algebraicPart A)) = φ :=
      RingHom.ext hψFun_alg
    have hψ_loc : IsLocalHom ψ := by
      refine ⟨fun b hb => ?_⟩
      by_contra hnb
      have hmem : b ∈ IsLocalRing.maximalIdeal (algebraicPart A) :=
        mem_maxIdeal_iff_not_isUnit.mpr hnb
      have hmem_hat : b.1 ∈ IsLocalRing.maximalIdeal (completionOfLocal A) := by
        rw [mem_maxIdeal_iff_not_isUnit]
        intro hu
        exact hnb ((algebraicPart_isUnit_iff A b).mpr hu)
      let w := witnessOf b
      have ha₀_mem : w.a₀ ∈ IsLocalRing.maximalIdeal A := by
        have hdvd_hat : (algebraMap A (completionOfLocal A) ϖ) ^ 1 ∣
            algebraMap A (completionOfLocal A) w.a₀ := by
          rw [pow_one]
          rw [dvr_completion_maximalIdeal A hϖ, Ideal.mem_span_singleton] at hmem_hat
          rcases hmem_hat with ⟨q, hq⟩
          rcases w.hc_dvd with ⟨y, hy⟩
          refine ⟨q - (algebraMap A (completionOfLocal A) ϖ) ^ (w.M - 1) * y, ?_⟩
          linear_combination hq - w.hb_eq -
            (algebraMap A (completionOfLocal A) ϖ) ^ (w.M - 1) * hy
        have hdvd1 : ϖ ^ 1 ∣ w.a₀ := (dvr_algebraMap_dvd_iff A hϖ 1 w.a₀).mp hdvd_hat
        have hdvd : ϖ ∣ w.a₀ := by rwa [pow_one] at hdvd1
        exact (SetLike.ext_iff.mp hmaxA w.a₀).mpr (Ideal.mem_span_singleton.mpr hdvd)
      have hφa₀ : φ w.a₀ ∈ IsLocalRing.maximalIdeal C := by
        rw [mem_maxIdeal_iff_not_isUnit] at ha₀_mem ⊢
        intro hu; exact ha₀_mem (isUnit_of_map_unit φ _ hu)
      have hψb_mem : ψ b ∈ IsLocalRing.maximalIdeal C := by
        change φ w.a₀ + φ ϖ ^ (w.M - 1) * w.cTilde ∈ IsLocalRing.maximalIdeal C
        exact Ideal.add_mem _ hφa₀ (Ideal.mul_mem_left _ _ w.hcTilde_mem)
      exact mem_maxIdeal_iff_not_isUnit.mp hψb_mem hb
    refine ⟨ψ, ⟨hψ_loc, hψ_comp⟩, ?_⟩
    -- Uniqueness: any local hom ψ' extending φ must agree on every b ∈ B
    rintro ψ' ⟨hψ'_loc, hψ'_comp⟩
    ext b
    let w := witnessOf b
    have hcb_alg : IsAlgebraic A w.c := by
      have hprod : (algebraMap A (completionOfLocal A) ϖ) ^ (w.M - 1) * w.c =
          b.1 - algebraMap A (completionOfLocal A) w.a₀ := by linear_combination w.hb_eq.symm
      have halg_prod : IsAlgebraic A ((algebraMap A (completionOfLocal A) ϖ) ^ (w.M - 1) * w.c) := by
        rw [hprod]; exact b.2.sub (isAlgebraic_algebraMap _)
      have hpow_nzd : (algebraMap A (completionOfLocal A) ϖ) ^ (w.M - 1) ∈
          nonZeroDivisors (completionOfLocal A) :=
        mem_nonZeroDivisors_of_ne_zero (dvr_completion_varpi_pow_ne_zero A hϖ (w.M - 1))
      exact IsAlgebraic.of_mul hpow_nzd ((isAlgebraic_algebraMap ϖ).pow _) halg_prod
    let cB : algebraicPart A := ⟨w.c, hcb_alg⟩
    have hb_eqB : b = algebraMap A (algebraicPart A) w.a₀ +
        (algebraMap A (algebraicPart A) ϖ) ^ (w.M - 1) * cB :=
      Subtype.ext w.hb_eq
    have hcB_mem : cB ∈ IsLocalRing.maximalIdeal (algebraicPart A) := by
      rw [mem_maxIdeal_iff_not_isUnit]
      intro hu
      have hu' := (algebraicPart_isUnit_iff A cB).mp hu
      have hmem : w.c ∈ IsLocalRing.maximalIdeal (completionOfLocal A) := by
        rw [dvr_completion_maximalIdeal A hϖ, Ideal.mem_span_singleton]
        exact w.hc_dvd
      exact mem_maxIdeal_iff_not_isUnit.mp hmem hu'
    have hψ'c_mem : ψ' cB ∈ IsLocalRing.maximalIdeal C := by
      rw [mem_maxIdeal_iff_not_isUnit] at hcB_mem ⊢
      intro hu; exact hcB_mem (isUnit_of_map_unit ψ' _ hu)
    have hψ'c_root : (w.g.map φ).IsRoot (ψ' cB) := by
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      have h0B : w.g.eval₂ (algebraMap A (algebraicPart A)) cB = 0 := by
        apply Subtype.ext
        change (algebraicPart A).val.toRingHom (w.g.eval₂ (algebraMap A (algebraicPart A)) cB) = 0
        rw [Polynomial.hom_eval₂]
        exact w.hgc
      have hhom := Polynomial.hom_eval₂ w.g (algebraMap A (algebraicPart A)) ψ' cB
      rw [hψ'_comp, h0B, map_zero] at hhom
      exact hhom.symm
    have hg1C : IsUnit ((w.g.map φ).derivative.eval 0) := by
      rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_zero,
        Polynomial.coeff_zero_eq_eval_zero]
      exact w.hg1.map φ
    have hceq : ψ' cB = w.cTilde :=
      henselian_root_unique_mem_maxIdeal (w.g.map φ) hg1C hψ'c_mem
        w.hcTilde_mem hψ'c_root w.hcTilde_root
    conv_lhs => rw [hb_eqB]
    rw [map_add, map_mul, map_pow, hceq,
      show ψ' (algebraMap A (algebraicPart A) w.a₀) = φ w.a₀ from RingHom.congr_fun hψ'_comp w.a₀,
      show ψ' (algebraMap A (algebraicPart A) ϖ) = φ ϖ from RingHom.congr_fun hψ'_comp ϖ]
    rfl

end DVRUniversalProperty

/-! ### Section 3: Part 3 — Sharpness on `ZLoc p` -/

section ZLocSharpness

variable (p : ℕ) [Fact p.Prime]

omit [Fact (Nat.Prime p)] in
private lemma primeIdealInt_eq_span :
    primeIdealInt p = Ideal.span {(p : ℤ)} := by
  ext n
  rw [primeIdealInt, RingHom.mem_ker, Ideal.mem_span_singleton]
  change (n : ZMod p) = 0 ↔ (p : ℤ) ∣ n
  exact ZMod.intCast_zmod_eq_zero_iff_dvd n p

private lemma zloc_maximalIdeal :
    IsLocalRing.maximalIdeal (ZLoc p) = Ideal.span {(p : ZLoc p)} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := primeIdealInt p)]
  conv_lhs => arg 2; rw [primeIdealInt_eq_span p]
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

private lemma zloc_to_rat :
    ∃ ι : ZLoc p →+* ℚ, Function.Injective ι := by
  have hunit : ∀ s : (primeIdealInt p).primeCompl, IsUnit ((Int.castRingHom ℚ) s.1) := by
    intro s
    have hs0 : (s.1 : ℤ) ≠ 0 := by
      intro h0
      have hmem : s.1 ∈ primeIdealInt p := by rw [h0]; exact Ideal.zero_mem _
      exact s.2 hmem
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hs0)
  refine ⟨IsLocalization.lift hunit, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (primeIdealInt p).primeCompl x
  rw [IsLocalization.lift_mk'_spec, mul_zero] at hx
  have ha0 : a = 0 := Int.cast_eq_zero.mp hx
  dsimp only; rw [ha0, IsLocalization.mk'_zero]

private lemma zloc_sharpness :
    (∃ x : algebraicPart (ZLoc p),
      ∀ a : ZLoc p, algebraMap (ZLoc p) (algebraicPart (ZLoc p)) a ≠ x) ∧
    ¬ IsLocalRing (integralClosure (ZLoc p) (completionOfLocal (ZLoc p))) := by
  have hfg : (IsLocalRing.maximalIdeal (ZLoc p)).FG := by
    rw [zloc_maximalIdeal p]
    exact Submodule.fg_span_singleton _
  have := completionOfLocal_henselianLocalRing (ZLoc p) hfg
  have := AdicCompletion.algebraMap_isLocalHom_of_fg hfg
  -- Define f(T) = T^2 - T + p over ZLoc p
  let f : (ZLoc p)[X] := X ^ 2 - X + C (p : ZLoc p)
  have hf_monic : f.Monic := by
    have hdeg : (-X + C (p : ZLoc p) : (ZLoc p)[X]).degree < (X ^ 2 : (ZLoc p)[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
      rw [max_lt_iff]
      exact ⟨by rw [Polynomial.degree_neg, Polynomial.degree_X]; decide,
        lt_of_le_of_lt Polynomial.degree_C_le (by decide)⟩
    have hEq : f = X ^ 2 + (-X + C (p : ZLoc p)) := by simp only [f]; ring
    rw [hEq]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg
  let fHat := f.map (algebraMap (ZLoc p) (completionOfLocal (ZLoc p)))
  have hfHat_eval : fHat.eval 1 ∈ IsLocalRing.maximalIdeal (completionOfLocal (ZLoc p)) := by
    have h1 : fHat.eval 1 = algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) (p : ZLoc p) := by
      simp [fHat, f]
    rw [h1, AdicCompletion.maximalIdeal_eq_map_of_fg hfg]
    exact Ideal.mem_map_of_mem _ (by rw [zloc_maximalIdeal p]; exact Ideal.subset_span rfl)
  have hfHat_deriv : IsUnit (fHat.derivative.eval 1) := by
    have hder : fHat.derivative = 2 * X - 1 := by
      simp only [fHat, f, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, map_add, map_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_X, Polynomial.derivative_C, Nat.cast_ofNat, add_zero,
        Polynomial.C_ofNat]
      ring
    rw [hder]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_one]
    have h1 : (2 : completionOfLocal (ZLoc p)) * 1 - 1 = 1 := by ring
    rw [h1]
    exact isUnit_one
  obtain ⟨x, hx_root, hx_mod⟩ :=
    HenselianLocalRing.is_henselian fHat (hf_monic.map _) 1 hfHat_eval hfHat_deriv
  have hx_int : IsIntegral (ZLoc p) x := ⟨f, hf_monic, by rw [← Polynomial.eval_map]; exact hx_root⟩
  have hx_alg : IsAlgebraic (ZLoc p) x := hx_int.isAlgebraic
  have hx_eq : x ^ 2 - x + (p : completionOfLocal (ZLoc p)) = 0 := by
    simpa [fHat, f] using hx_root
  obtain ⟨ιQ, hιQ_inj⟩ := zloc_to_rat p
  have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  -- Helper: no u, v ∈ ZLoc p with u ≠ 0 can satisfy u * x + v = 0
  have hlin_indep : ∀ (u v : ZLoc p),
      algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) u * x +
        algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) v = 0 →
      u = 0 ∧ v = 0 := by
    -- Wait: we also need algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) injective!
    have hp_not_unit : ¬ IsUnit (p : ZLoc p) := by
      rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, zloc_maximalIdeal p]
      exact Ideal.subset_span rfl
    have hp_ne0 : (p : ZLoc p) ≠ 0 := by
      intro h0
      have h1 := congr_arg ιQ h0
      simp only [map_natCast, map_zero] at h1
      exact (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.mp h1)
    have hpow_ne0 : ∀ n : ℕ, (p : completionOfLocal (ZLoc p)) ^ n ≠ 0 := by
      intro n h
      let J := IsLocalRing.maximalIdeal (ZLoc p)
      have hev := congr_arg (AdicCompletion.evalₐ J (n + 1)) h
      rw [map_pow, map_natCast, map_zero] at hev
      have hmk : Ideal.Quotient.mk (J ^ (n + 1)) ((p : ZLoc p) ^ n) = 0 := by
        simpa only [map_pow, map_natCast] using hev
      rw [Ideal.Quotient.eq_zero_iff_mem] at hmk
      dsimp only [J] at hmk
      rw [zloc_maximalIdeal p, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmk
      rcases hmk with ⟨r, hr⟩
      have h1 : (p : ZLoc p) ^ n * 1 = (p : ZLoc p) ^ n * ((p : ZLoc p) * r) := by
        rw [mul_one, ← mul_assoc, ← pow_succ, hr]
      exact hp_not_unit (isUnit_iff_exists_inv.mpr ⟨r, (mul_left_cancel₀ (pow_ne_zero n hp_ne0) h1).symm⟩)
    have hinj_zloc : Function.Injective (algebraMap (ZLoc p) (completionOfLocal (ZLoc p))) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalization.mk'_surjective (primeIdealInt p).primeCompl a
      have hm_eq : algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) (m : ZLoc p) = 0 := by
        have hspec := IsLocalization.mk'_spec' (ZLoc p) m s
        have h1 := congr_arg (algebraMap (ZLoc p) (completionOfLocal (ZLoc p))) hspec
        rw [map_mul, ha, mul_zero] at h1
        simpa using h1.symm
      by_contra ha0
      have hm0 : m ≠ 0 := by
        intro h0; apply ha0; subst h0; exact IsLocalization.mk'_zero _
      -- Factor out powers of p from m ∈ ℤ
      have hex_factor : ∀ (n : ℕ) (m : ℤ), m ≠ 0 → m.natAbs = n →
          ∃ (k : ℕ) (t : ℤ), ¬ (p : ℤ) ∣ t ∧ m = (p : ℤ) ^ k * t := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro m hm0 hm_abs
          by_cases hdvd : (p : ℤ) ∣ m
          · rcases hdvd with ⟨m', rfl⟩
            have hm'0 : m' ≠ 0 := right_ne_zero_of_mul hm0
            have hlt : m'.natAbs < n := by
              rw [← hm_abs, Int.natAbs_mul, Int.natAbs_natCast]
              have hp2 := (Fact.out : p.Prime).two_le
              have hpos : 0 < m'.natAbs := Int.natAbs_pos.mpr hm'0
              nlinarith
            obtain ⟨k, t, hnt, hEq⟩ := ih m'.natAbs hlt m' hm'0 rfl
            exact ⟨k + 1, t, hnt, by rw [hEq, pow_succ']; ring⟩
          · exact ⟨0, m, hdvd, by simp⟩
      obtain ⟨k, t, hnt, hm_eq_kt⟩ := hex_factor m.natAbs m hm0 rfl
      have ht_mem : t ∈ (primeIdealInt p).primeCompl := by
        intro h
        have h' : t ∈ Ideal.span {(p : ℤ)} := by rwa [← primeIdealInt_eq_span p]
        exact hnt (Ideal.mem_span_singleton.mp h')
      have ht_unit : IsUnit (t : ZLoc p) := by
        simpa only [eq_intCast] using IsLocalization.map_units (ZLoc p) ⟨t, ht_mem⟩
      rcases ht_unit with ⟨ut, hut⟩
      have h0 : (p : completionOfLocal (ZLoc p)) ^ k = 0 := by
        have h1 : (p : completionOfLocal (ZLoc p)) ^ k *
            algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) (t : ZLoc p) = 0 := by
          have : (m : ZLoc p) = (p : ZLoc p) ^ k * (t : ZLoc p) := by
            rw [hm_eq_kt]; push_cast; rfl
          rw [this, map_mul, map_pow, map_natCast] at hm_eq
          exact hm_eq
        calc (p : completionOfLocal (ZLoc p)) ^ k
            = (p : completionOfLocal (ZLoc p)) ^ k *
                (algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) (ut : ZLoc p) *
                  algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) ((ut⁻¹ : (ZLoc p)ˣ) : ZLoc p)) := by
              rw [← map_mul]; simp
          _ = ((p : completionOfLocal (ZLoc p)) ^ k *
                algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) (t : ZLoc p)) *
                algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) ((ut⁻¹ : (ZLoc p)ˣ) : ZLoc p) := by
              rw [hut]; ring
          _ = 0 := by rw [h1, zero_mul]
      exact hpow_ne0 k h0
    intro u v huv
    by_cases hu0 : u = 0
    · refine ⟨hu0, ?_⟩
      rw [hu0, map_zero, zero_mul, zero_add] at huv
      exact hinj_zloc (by simpa using huv)
    · exfalso
      -- u * x = -v, so u^2 * x^2 - u^2 * x + p * u^2 = 0 => v^2 + u * v + p * u^2 = 0
      have hux : algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) u * x =
          -(algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) v) := by linear_combination huv
      have hquad : algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) (v ^ 2 + u * v + p * u ^ 2) = 0 := by
        rw [map_add, map_add, map_pow, map_mul, map_mul, map_pow, map_natCast]
        linear_combination (algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) u) ^ 2 * hx_eq -
          (algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) u * x -
            algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) v -
            algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) u) * huv
      have hquadA : v ^ 2 + u * v + (p : ZLoc p) * u ^ 2 = 0 :=
        hinj_zloc (by simpa using hquad)
      have hquadQ : ιQ v ^ 2 + ιQ u * ιQ v + (p : ℚ) * ιQ u ^ 2 = 0 := by
        have := congr_arg ιQ hquadA
        simpa only [map_add, map_mul, map_pow, map_natCast, map_zero] using this
      have hiu_ne : ιQ u ≠ 0 := fun h0 => hu0 (hιQ_inj (by simpa using h0))
      have hsq : (2 * ιQ v + ιQ u) ^ 2 + (4 * (p : ℚ) - 1) * ιQ u ^ 2 = 0 := by
        linear_combination 4 * hquadQ
      have hpos1 : 0 ≤ (2 * ιQ v + ιQ u) ^ 2 := sq_nonneg _
      have hpos2 : 0 < (4 * (p : ℚ) - 1) * ιQ u ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_ne_zero hiu_ne)
      linarith
  refine ⟨?_, ?_⟩
  · -- Part 3a: x ∈ algebraicPart (ZLoc p) is not in the image of ZLoc p
    refine ⟨⟨x, hx_alg⟩, fun a ha => ?_⟩
    have hx_a : algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) 1 * x +
        algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) (-a) = 0 := by
      have ha' : algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) a = x :=
        congr_arg Subtype.val ha
      rw [map_one, one_mul, map_neg, ha', add_neg_cancel]
    exact one_ne_zero (hlin_indep 1 (-a) hx_a).1
  · -- Part 3b: integralClosure (ZLoc p) (completionOfLocal (ZLoc p)) is NOT a local ring
    intro hloc_int
    let x_int : integralClosure (ZLoc p) (completionOfLocal (ZLoc p)) := ⟨x, hx_int⟩
    have hsum1 : x_int + (1 - x_int) = 1 := by ring
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum1 with hxu | h1xu
    · -- If x_int is a unit in integralClosure, its inverse y is integral over ZLoc p
      rcases isUnit_iff_exists_inv.mp hxu with ⟨y_int, hy_int⟩
      have hxy : x * y_int.1 = 1 := congr_arg Subtype.val hy_int
      rcases y_int.2 with ⟨h, hh_monic, hh_root⟩
      let n := h.natDegree
      -- Reverse polynomial h_rev(T) = ∑ i ≤ n, h.coeff i * T^(n - i) satisfies h_rev(x) = 0 and h_rev(0) = 1
      let h_rev : (ZLoc p)[X] := ∑ i ∈ Finset.range (n + 1), C (h.coeff i) * X ^ (n - i)
      have hrev_0 : h_rev.eval 0 = 1 := by
        dsimp only [h_rev]
        rw [Polynomial.eval_finsetSum, Finset.sum_range_succ]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Nat.sub_self, pow_zero, mul_one]
        have hsum0 : ∑ i ∈ Finset.range n, h.coeff i * (0 : ZLoc p) ^ (n - i) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hne : n - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
          rw [zero_pow hne, mul_zero]
        rw [hsum0, zero_add]
        exact hh_monic.coeff_natDegree
      have hrev_x : h_rev.eval₂ (algebraMap (ZLoc p) (completionOfLocal (ZLoc p))) x = 0 := by
        have h1 : h_rev.eval₂ (algebraMap (ZLoc p) (completionOfLocal (ZLoc p))) x =
            x ^ n * Polynomial.aeval y_int.1 h := by
          dsimp only [h_rev]
          rw [Polynomial.eval₂_finsetSum, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
            Finset.mul_sum]
          simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
            Polynomial.eval₂_X]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : x ^ n * y_int.1 ^ i = x ^ (n - i) := by
            calc x ^ n * y_int.1 ^ i
                = x ^ (n - i + i) * y_int.1 ^ i := by rw [Nat.sub_add_cancel hin]
              _ = x ^ (n - i) * (x * y_int.1) ^ i := by rw [pow_add, mul_pow]; ring
              _ = x ^ (n - i) := by rw [hxy, one_pow, mul_one]
          calc algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) (h.coeff i) * x ^ (n - i)
              = algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) (h.coeff i) * (x ^ n * y_int.1 ^ i) := by
                  rw [hpow]
            _ = x ^ n * (algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) (h.coeff i) * y_int.1 ^ i) := by
                  ring
        rw [h1, Polynomial.aeval_def, hh_root, mul_zero]
      -- Divide h_rev by monic f = X^2 - X + p in (ZLoc p)[X]
      let q := h_rev /ₘ f
      let r := h_rev %ₘ f
      have hdiv : r + f * q = h_rev := Polynomial.modByMonic_add_div h_rev f
      have hr_deg : r.degree < f.degree := Polynomial.degree_modByMonic_lt h_rev hf_monic
      have hf_deg : f.degree = 2 := by
        have hdeg : (-X + C (p : ZLoc p) : (ZLoc p)[X]).degree < (X ^ 2 : (ZLoc p)[X]).degree := by
          rw [Polynomial.degree_X_pow]
          refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
          rw [max_lt_iff]
          exact ⟨by rw [Polynomial.degree_neg, Polynomial.degree_X]; decide,
            lt_of_le_of_lt Polynomial.degree_C_le (by decide)⟩
        have hEq : f = X ^ 2 + (-X + C (p : ZLoc p)) := by simp only [f]; ring
        rw [hEq, Polynomial.degree_add_eq_left_of_degree_lt hdeg, Polynomial.degree_X_pow]; rfl
      rw [hf_deg] at hr_deg
      have hr_eq : r = C (r.coeff 1) * X + C (r.coeff 0) := by
        ext i
        rcases i with _ | _ | i
        · simp
        · simp
        · have hge : (2 : WithBot ℕ) ≤ ((i + 2 : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega : 2 ≤ i + 2)
          have h0 : r.coeff (i + 2) = 0 := Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr_deg hge)
          simp [h0]
      have hr_x : algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) (r.coeff 1) * x +
          algebraMap (ZLoc p) (completionOfLocal (ZLoc p)) (r.coeff 0) = 0 := by
        have h1 := congr_arg (Polynomial.eval₂ (algebraMap (ZLoc p) (completionOfLocal (ZLoc p))) x) hdiv
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hrev_x] at h1
        have hfx : f.eval₂ (algebraMap (ZLoc p) (completionOfLocal (ZLoc p))) x = 0 := by
          rwa [← Polynomial.eval_map]
        rw [hfx, zero_mul, add_zero, hr_eq, Polynomial.eval₂_add, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C] at h1
        exact h1
      have ⟨hr1, hr0⟩ := hlin_indep (r.coeff 1) (r.coeff 0) hr_x
      have hr_zero : r = 0 := by rw [hr_eq, hr1, hr0]; simp
      rw [hr_zero, zero_add] at hdiv
      have h0 := congr_arg (Polynomial.eval 0) hdiv
      rw [Polynomial.eval_mul, hrev_0] at h0
      have hf0 : f.eval 0 = (p : ZLoc p) := by simp [f]
      rw [hf0] at h0
      have hp_unit : IsUnit (p : ZLoc p) := isUnit_iff_exists_inv.mpr ⟨q.eval 0, h0⟩
      have hp_mem : (p : ZLoc p) ∈ IsLocalRing.maximalIdeal (ZLoc p) := by
        rw [zloc_maximalIdeal p]; exact Ideal.subset_span rfl
      exact mem_maxIdeal_iff_not_isUnit.mp hp_mem hp_unit
    · -- If 1 - x_int is a unit in integralClosure, then 1 - x is a unit in completionOfLocal
      have hu : IsUnit (1 - x) := h1xu.map (integralClosure (ZLoc p) _).val.toRingHom
      have hmem : 1 - x ∈ IsLocalRing.maximalIdeal (completionOfLocal (ZLoc p)) := by
        have := (Ideal.neg_mem_iff _).mpr hx_mod
        simpa using this
      exact mem_maxIdeal_iff_not_isUnit.mp hmem hu

end ZLocSharpness

end OMA.P_mo_109659

theorem OMA.solution : type_of% @OMA.S_mo_109659.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ _ hfg _
    have := OMA.P_mo_109659.algebraicPart_isLocalRing A hfg
    have := OMA.P_mo_109659.algebraicPart_henselianLocalRing A hfg
    refine ⟨inferInstance, OMA.P_mo_109659.algebraicPart_algebraMap_isLocalHom A hfg,
      ⟨OMA.P_mo_109659.algebraicPart_residueFieldEquiv A hfg⟩⟩
  · intro A _ _ _ _
    have hfg := OMA.P_mo_109659.dvr_maximalIdeal_fg A
    have := OMA.P_mo_109659.algebraicPart_isLocalRing A hfg
    have := OMA.P_mo_109659.algebraicPart_henselianLocalRing A hfg
    refine ⟨inferInstance, OMA.P_mo_109659.algebraicPart_algebraMap_isLocalHom A hfg, ?_⟩
    intro C _ _ _ φ _
    exact OMA.P_mo_109659.dvr_universal_property A C φ
  · intro p _
    exact OMA.P_mo_109659.zloc_sharpness p
