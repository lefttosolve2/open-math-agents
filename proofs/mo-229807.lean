import OMAStatements.S_mo_229807
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MO229807Proof

open OMA.S_mo_229807 Polynomial

section DerivBasics

variable {F : Type*} [Field F] (d : FieldDerivation F)

private lemma deriv_zero : d.toFun 0 = 0 := by
  have h := d.map_add 0 0
  rw [add_zero] at h
  have h' : d.toFun 0 + 0 = d.toFun 0 + d.toFun 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private lemma deriv_neg (a : F) : d.toFun (-a) = -d.toFun a := by
  have h := d.map_add a (-a)
  rw [add_neg_cancel, deriv_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma deriv_sub (a b : F) : d.toFun (a - b) = d.toFun a - d.toFun b := by
  rw [sub_eq_add_neg, d.map_add, deriv_neg, sub_eq_add_neg]

private lemma deriv_one : d.toFun 1 = 0 := by
  have h := d.map_mul 1 1
  rw [one_mul, one_mul, mul_one] at h
  have h' : d.toFun 1 + 0 = d.toFun 1 + d.toFun 1 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private lemma coeff_mapDeriv (q : Polynomial F) (n : ℕ) :
    (mapDeriv d q).coeff n = d.toFun (q.coeff n) := by
  classical
  unfold mapDeriv
  rw [Polynomial.sum_def, finsetSum_coeff]
  by_cases hn : n ∈ q.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro j _ hj; simp [coeff_monomial, hj]
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · simp only [mem_support_iff, not_not] at hn
      rw [hn, deriv_zero]
    · intro j hj
      have hne : j ≠ n := fun h => hn (h ▸ hj)
      simp [coeff_monomial, hne]

private lemma mapDeriv_zero : mapDeriv d 0 = 0 := by
  ext n; simp [coeff_mapDeriv, deriv_zero]

private lemma mapDeriv_monomial (n : ℕ) (a : F) :
    mapDeriv d (monomial n a) = monomial n (d.toFun a) := by
  ext k
  rw [coeff_mapDeriv, coeff_monomial, coeff_monomial]
  split_ifs with h
  · rfl
  · exact deriv_zero d

private lemma mapDeriv_C (a : F) : mapDeriv d (C a) = C (d.toFun a) := by
  rw [← monomial_zero_left, mapDeriv_monomial, monomial_zero_left]

private lemma mapDeriv_add (p q : Polynomial F) :
    mapDeriv d (p + q) = mapDeriv d p + mapDeriv d q := by
  ext n; simp [coeff_mapDeriv, coeff_add, d.map_add]

private lemma mapDeriv_mul (p q : Polynomial F) :
    mapDeriv d (p * q) = mapDeriv d p * q + p * mapDeriv d q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [add_mul, mapDeriv_add, h₁, h₂, mapDeriv_add, add_mul, add_mul]; ring
  | monomial n a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ =>
      rw [mul_add, mapDeriv_add, h₁, h₂, mapDeriv_add, mul_add, mul_add]; ring
    | monomial m b =>
      simp only [monomial_mul_monomial, mapDeriv_monomial, d.map_mul, map_add]; ring

private lemma mulT_one : mulT d 1 = X := by
  rw [mulT, mul_one, ← C_1, mapDeriv_C, deriv_one, map_zero, add_zero]

private lemma mulT_add (p q : Polynomial F) : mulT d (p + q) = mulT d p + mulT d q := by
  simp only [mulT, mul_add, mapDeriv_add]; ring

private lemma coeff_mulT_succ (q : Polynomial F) (n : ℕ) :
    (mulT d q).coeff (n + 1) = q.coeff n + d.toFun (q.coeff (n + 1)) := by
  simp [mulT, coeff_add, coeff_X_mul, coeff_mapDeriv]

private lemma natDegree_mulT_eq {q : Polynomial F} (hq : q ≠ 0) :
    (mulT d q).natDegree = q.natDegree + 1 := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    cases n with
    | zero => omega
    | succ m =>
      rw [coeff_mulT_succ]
      have hm1 : q.natDegree < m := by omega
      have hm2 : q.natDegree < m + 1 := by omega
      rw [coeff_eq_zero_of_natDegree_lt hm1, coeff_eq_zero_of_natDegree_lt hm2, deriv_zero,
        add_zero]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_mulT_succ, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), deriv_zero,
      add_zero]
    exact leadingCoeff_ne_zero.mpr hq

private lemma mulT_ne_zero {q : Polynomial F} (hq : q ≠ 0) : mulT d q ≠ 0 := by
  intro h
  have hc := congrArg (fun r : Polynomial F => r.coeff (q.natDegree + 1)) h
  rw [coeff_zero, coeff_mulT_succ, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
    deriv_zero, add_zero] at hc
  exact leadingCoeff_ne_zero.mpr hq hc

private lemma leadingCoeff_mulT {q : Polynomial F} (hq : q ≠ 0) :
    (mulT d q).leadingCoeff = q.leadingCoeff := by
  rw [leadingCoeff, natDegree_mulT_eq d hq, coeff_mulT_succ,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), deriv_zero, add_zero, leadingCoeff]

private lemma iter_mulT_ne_zero (i : ℕ) {q : Polynomial F} (hq : q ≠ 0) :
    (mulT d)^[i] q ≠ 0 := by
  induction i with
  | zero => exact hq
  | succ k ih => rw [Function.iterate_succ_apply']; exact mulT_ne_zero d ih

private lemma natDegree_iter_mulT (i : ℕ) {q : Polynomial F} (hq : q ≠ 0) :
    ((mulT d)^[i] q).natDegree = q.natDegree + i := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', natDegree_mulT_eq d (iter_mulT_ne_zero d k hq), ih]
    omega

private lemma leadingCoeff_iter_mulT (i : ℕ) {q : Polynomial F} (hq : q ≠ 0) :
    ((mulT d)^[i] q).leadingCoeff = q.leadingCoeff := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', leadingCoeff_mulT d (iter_mulT_ne_zero d k hq), ih]

private lemma oreMul_linear (a b : F) (q : Polynomial F) :
    oreMul d (C a * X + C b) q = C a * mulT d q + C b * q := by
  classical
  unfold oreMul
  rw [Polynomial.sum_def]
  have hsub : (C a * X + C b).support ⊆ {0, 1} := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push Not at h
    rw [mem_support_iff, coeff_add, coeff_C_mul, coeff_X, if_neg h.2.symm, mul_zero, zero_add,
      coeff_C, if_neg h.1] at hi
    exact hi rfl
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)]
    have h0 : (C a * X + C b).coeff 0 = b := by simp
    have h1 : (C a * X + C b).coeff 1 = a := by simp
    rw [h0, h1]
    simp [add_comm]
  · intro i _ hi
    simp only [mem_support_iff, not_not] at hi
    rw [hi, map_zero, zero_mul]

private lemma natDegree_oreMul_linear {a b : F} (ha : a ≠ 0) {q : Polynomial F} (hq : q ≠ 0) :
    (oreMul d (C a * X + C b) q).natDegree = q.natDegree + 1 := by
  rw [oreMul_linear]
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [coeff_add, coeff_C_mul, coeff_C_mul]
    have h1 : (mulT d q).natDegree < n := by rw [natDegree_mulT_eq d hq]; exact hn
    have h2 : q.natDegree < n := by omega
    rw [coeff_eq_zero_of_natDegree_lt h1, coeff_eq_zero_of_natDegree_lt h2, mul_zero, mul_zero,
      add_zero]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
      mul_zero, add_zero]
    rw [← natDegree_mulT_eq d hq, ← leadingCoeff, leadingCoeff_mulT d hq]
    exact mul_ne_zero ha (leadingCoeff_ne_zero.mpr hq)

private lemma oreMul_linear_ne_zero {a b : F} (ha : a ≠ 0) {q : Polynomial F} (hq : q ≠ 0) :
    oreMul d (C a * X + C b) q ≠ 0 := by
  intro h
  have hc := congrArg (fun r : Polynomial F => r.coeff (q.natDegree + 1)) h
  rw [oreMul_linear, coeff_zero, coeff_add, coeff_C_mul, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), mul_zero, add_zero,
    ← natDegree_mulT_eq d hq, ← leadingCoeff, leadingCoeff_mulT d hq] at hc
  exact mul_ne_zero ha (leadingCoeff_ne_zero.mpr hq) hc

private lemma oreProd_linear_stats (fs : List (Polynomial F))
    (hfs : ∀ f ∈ fs, IsLinearFactor f) :
    oreProd d fs ≠ 0 ∧ (oreProd d fs).natDegree = fs.length := by
  induction fs with
  | nil => simp [oreProd]
  | cons f rest ih =>
    have hf : IsLinearFactor f := hfs f (by simp)
    have hrest := ih fun g hg => hfs g (by simp [hg])
    rcases hf with ⟨a, b, ha, rfl⟩
    simp only [oreProd, List.length_cons]
    exact ⟨oreMul_linear_ne_zero d ha hrest.1, by
      rw [natDegree_oreMul_linear d ha hrest.1, hrest.2]⟩

private lemma riccati_of_isDClosed (hd : IsDClosed d) (x : F) :
    ∃ v : F, d.toFun v + v ^ 2 = x := by
  have hdeg : (X ^ 2 - C x : Polynomial F).natDegree = 2 := by
    apply le_antisymm
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      rw [coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C, if_neg (by omega), sub_zero]
    · refine le_natDegree_of_ne_zero ?_
      rw [coeff_sub, coeff_X_pow, if_pos rfl, coeff_C, if_neg (by omega), sub_zero]
      exact one_ne_zero
  rcases hd (X ^ 2 - C x) (by omega) with ⟨fs, hlin, heq⟩
  have hst := oreProd_linear_stats d fs hlin
  have hlen : fs.length = 2 := by rw [← hst.2, ← heq, hdeg]
  match fs, hlen with
  | [f₁, f₂], _ =>
    rcases hlin f₁ (by simp) with ⟨a₁, b₁, ha₁, rfl⟩
    rcases hlin f₂ (by simp) with ⟨a₂, b₂, ha₂, rfl⟩
    have hf₂1 : oreMul d (C a₂ * X + C b₂) 1 = C a₂ * X + C b₂ := by
      rw [oreMul_linear, mulT_one, mul_one]
    have hprod : oreProd d [C a₁ * X + C b₁, C a₂ * X + C b₂] =
        C (a₁ * a₂) * X ^ 2 + C (a₁ * b₂ + a₁ * d.toFun a₂ + b₁ * a₂) * X +
          C (a₁ * d.toFun b₂ + b₁ * b₂) := by
      have hmdX : mapDeriv d X = 0 := by
        rw [← monomial_one_one_eq_X, mapDeriv_monomial, deriv_one, map_zero]
      simp only [oreProd, hf₂1, oreMul_linear, mulT, mapDeriv_add, mapDeriv_mul, mapDeriv_C,
        hmdX, mul_zero, add_zero]
      simp only [map_add, map_mul]
      ring
    rw [hprod] at heq
    have hc2 := congrArg (fun r : Polynomial F => r.coeff 2) heq
    have hc1 := congrArg (fun r : Polynomial F => r.coeff 1) heq
    have hc0 := congrArg (fun r : Polynomial F => r.coeff 0) heq
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      show (2 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 0 by omega,
      show (0 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 2 by omega,
      ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub] at hc2 hc1 hc0
    have hda : a₁ * d.toFun a₂ + d.toFun a₁ * a₂ = 0 := by
      rw [← d.map_mul, ← hc2, deriv_one]
    refine ⟨-(a₁ * b₂), ?_⟩
    have hb₁ : b₁ = d.toFun a₁ - a₁ * b₂ * a₁ := by
      apply mul_right_cancel₀ ha₂
      have h1 : (a₁ * b₂) * (a₁ * a₂) = a₁ * b₂ := by rw [← hc2, mul_one]
      linear_combination hc1.symm - hda + h1
    rw [deriv_neg, d.map_mul]
    rw [hb₁] at hc0
    linear_combination hc0

end DerivBasics

section FieldConstruction

variable {K : Type*} [Field K]

private def evalSub (E : Subfield K) (α : K) : Polynomial E →+* K :=
  Polynomial.eval₂RingHom E.subtype α

private lemma evalSub_C (E : Subfield K) (α : K) (a : E) :
    evalSub E α (C a) = (a : K) := by
  simp [evalSub]

private lemma evalSub_X (E : Subfield K) (α : K) :
    evalSub E α X = α := by
  simp [evalSub]

private def adjoinRat (E : Subfield K) (α : K) : Subfield K where
  carrier := {y : K | ∃ f g : Polynomial E, evalSub E α g ≠ 0 ∧ y = evalSub E α f / evalSub E α g}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f₁, g₁, hg₁, rfl⟩ ⟨f₂, g₂, hg₂, rfl⟩
    refine ⟨f₁ * g₂ + f₂ * g₁, g₁ * g₂, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hg₁ hg₂
    · simp only [map_add, map_mul]; field_simp
  neg_mem' := by
    rintro _ ⟨f, g, hg, rfl⟩
    exact ⟨-f, g, hg, by simp [neg_div]⟩
  mul_mem' := by
    rintro _ _ ⟨f₁, g₁, hg₁, rfl⟩ ⟨f₂, g₂, hg₂, rfl⟩
    refine ⟨f₁ * f₂, g₁ * g₂, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hg₁ hg₂
    · simp only [map_mul]; field_simp
  inv_mem' := by
    rintro _ ⟨f, g, hg, rfl⟩
    by_cases hf : evalSub E α f = 0
    · exact ⟨0, 1, by simp, by simp [hf]⟩
    · exact ⟨g, f, hf, by field_simp⟩

private lemma le_adjoinRat (E : Subfield K) (α : K) : E ≤ adjoinRat E α := by
  intro a ha
  exact ⟨C ⟨a, ha⟩, 1, by simp, by simp [evalSub]⟩

private lemma mem_adjoinRat_self (E : Subfield K) (α : K) : α ∈ adjoinRat E α :=
  ⟨X, 1, by simp, by simp [evalSub]⟩

private def IsTransOver (E : Subfield K) (x : K) : Prop :=
  ∀ p : Polynomial K, (∀ i, p.coeff i ∈ E) → p.eval x = 0 → p = 0

private lemma isTransOver_inj (E : Subfield K) (x : K) (h : IsTransOver E x)
    (p : Polynomial E) (hp : evalSub E x p = 0) : p = 0 := by
  have hm : p.map E.subtype = 0 := by
    refine h (p.map E.subtype) (fun i => ?_) ?_
    · rw [coeff_map]; exact (p.coeff i).2
    · rw [eval_map]; exact hp
  ext i
  have := congrArg (fun r : Polynomial K => r.coeff i) hm
  simpa [coeff_map] using this

private lemma finset_mem_chain {ι : Type*} (S : Set (Subfield K)) (hC : IsChain (· ≤ ·) S)
    (hne : S.Nonempty) (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, ∃ E ∈ S, f i ∈ E) : ∃ E ∈ S, ∀ i ∈ s, f i ∈ E := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rcases hne with ⟨E, hES⟩
    exact ⟨E, hES, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a t ha ih =>
    rcases ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) with ⟨E₁, hE₁S, hE₁⟩
    rcases hf a (Finset.mem_insert_self a t) with ⟨E₂, hE₂S, hE₂⟩
    by_cases heq : E₁ = E₂
    · refine ⟨E₁, hE₁S, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | ht
      · exact heq ▸ hE₂
      · exact hE₁ i ht
    · rcases hC hE₁S hE₂S heq with hle | hle
      · refine ⟨E₂, hE₂S, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | ht
        · exact hE₂
        · exact hle (hE₁ i ht)
      · refine ⟨E₁, hE₁S, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | ht
        · exact hle hE₂
        · exact hE₁ i ht

private def chainUnion (S : Set (Subfield K)) (hC : IsChain (· ≤ ·) S)
    (hne : S.Nonempty) : Subfield K where
  carrier := {y : K | ∃ E ∈ S, y ∈ E}
  zero_mem' := let ⟨E, hE⟩ := hne; ⟨E, hE, E.zero_mem⟩
  one_mem' := let ⟨E, hE⟩ := hne; ⟨E, hE, E.one_mem⟩
  add_mem' := by
    rintro a b ⟨E₁, hE₁, ha⟩ ⟨E₂, hE₂, hb⟩
    by_cases heq : E₁ = E₂
    · exact ⟨E₁, hE₁, E₁.add_mem ha (heq ▸ hb)⟩
    · rcases hC hE₁ hE₂ heq with hle | hle
      · exact ⟨E₂, hE₂, E₂.add_mem (hle ha) hb⟩
      · exact ⟨E₁, hE₁, E₁.add_mem ha (hle hb)⟩
  neg_mem' := by rintro a ⟨E, hE, ha⟩; exact ⟨E, hE, E.neg_mem ha⟩
  mul_mem' := by
    rintro a b ⟨E₁, hE₁, ha⟩ ⟨E₂, hE₂, hb⟩
    by_cases heq : E₁ = E₂
    · exact ⟨E₁, hE₁, E₁.mul_mem ha (heq ▸ hb)⟩
    · rcases hC hE₁ hE₂ heq with hle | hle
      · exact ⟨E₂, hE₂, E₂.mul_mem (hle ha) hb⟩
      · exact ⟨E₁, hE₁, E₁.mul_mem ha (hle hb)⟩
  inv_mem' := by rintro a ⟨E, hE, ha⟩; exact ⟨E, hE, E.inv_mem ha⟩

private lemma exists_max_trans_subfield [CharZero K] (x : K)
    (hx : ∀ p : Polynomial ℚ, p.eval₂ (Rat.castHom K) x = 0 → p = 0) :
    ∃ L₀ : Subfield K, IsTransOver L₀ x ∧
      ∀ E : Subfield K, IsTransOver E x → L₀ ≤ E → E = L₀ := by
  let S : Set (Subfield K) := {E | IsTransOver E x}
  have hbot : (⊥ : Subfield K) ∈ S := by
    intro p hp hev
    have hcoeff : ∀ i, ∃ q : ℚ, (q : K) = p.coeff i := by
      intro i
      have hmem : p.coeff i ∈ (Rat.castHom K).fieldRange := by
        have hle : (⊥ : Subfield K) ≤ (Rat.castHom K).fieldRange := bot_le
        exact hle (hp i)
      simpa [RingHom.mem_fieldRange] using hmem
    classical
    let p₀ : Polynomial ℚ :=
      ∑ i ∈ p.support, monomial i (Classical.choose (hcoeff i))
    have hmap : p₀.map (Rat.castHom K) = p := by
      ext i
      rw [coeff_map, finsetSum_coeff]
      by_cases hi : i ∈ p.support
      · rw [Finset.sum_eq_single i]
        · simp [Classical.choose_spec (hcoeff i)]
        · intro j _ hj; simp [coeff_monomial, hj]
        · intro h; exact absurd hi h
      · rw [Finset.sum_eq_zero]
        · simp only [mem_support_iff, not_not] at hi
          simp [hi]
        · intro j hj
          have hne : j ≠ i := fun h => hi (h ▸ hj)
          simp [coeff_monomial, hne]
    have hp0 : p₀ = 0 := by
      apply hx
      rw [← eval_map, hmap]
      exact hev
    rw [← hmap, hp0, Polynomial.map_zero]
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hc
    by_cases hne : c.Nonempty
    · refine ⟨chainUnion c hc hne, ?_, fun z hz a ha => ⟨z, hz, ha⟩⟩
      intro p hp hev
      rcases finset_mem_chain c hc hne p.support (fun i => p.coeff i)
          (fun i _ => hp i) with ⟨E, hEc, hE⟩
      refine hcS hEc p (fun i => ?_) hev
      by_cases hi : i ∈ p.support
      · exact hE i hi
      · simp only [mem_support_iff, not_not] at hi
        rw [hi]; exact E.zero_mem
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨⊥, hbot, fun z hz => absurd hz (Set.notMem_empty z)⟩
  rcases zorn_le₀ S hchain with ⟨L₀, hL₀S, hmax⟩
  exact ⟨L₀, hL₀S, fun E hES hle => (hmax hES hle).antisymm hle⟩

private lemma alg_bivar_of_max (L₀ : Subfield K) (x : K)
    (hmax : ∀ E : Subfield K, IsTransOver E x → L₀ ≤ E → E = L₀) (α : K) :
    ∃ Q : Polynomial (Polynomial L₀), Q ≠ 0 ∧
      (Q.map (evalSub L₀ x)).eval α = 0 := by
  classical
  by_cases hα : α ∈ L₀
  · refine ⟨X - C (C ⟨α, hα⟩), ?_, ?_⟩
    · intro h
      have hc := congrArg (fun r : Polynomial (Polynomial L₀) => r.coeff 1) h
      simp at hc
    · simp [evalSub]
  · have hnt : ¬ IsTransOver (adjoinRat L₀ α) x := by
      intro ht
      have heq := hmax (adjoinRat L₀ α) ht (le_adjoinRat L₀ α)
      exact hα (heq ▸ mem_adjoinRat_self L₀ α)
    simp only [IsTransOver, not_forall] at hnt
    rcases hnt with ⟨p, hp, hev, hpne⟩
    have hrep : ∀ i, ∃ fg : Polynomial L₀ × Polynomial L₀,
        evalSub L₀ α fg.2 ≠ 0 ∧ p.coeff i = evalSub L₀ α fg.1 / evalSub L₀ α fg.2 := by
      intro i
      rcases hp i with ⟨f, g, hg, hfg⟩
      exact ⟨(f, g), hg, hfg⟩
    let f : ℕ → Polynomial L₀ := fun i => (Classical.choose (hrep i)).1
    let g : ℕ → Polynomial L₀ := fun i => (Classical.choose (hrep i)).2
    have hgne : ∀ i, evalSub L₀ α (g i) ≠ 0 := fun i => (Classical.choose_spec (hrep i)).1
    have hpeq : ∀ i, p.coeff i = evalSub L₀ α (f i) / evalSub L₀ α (g i) :=
      fun i => (Classical.choose_spec (hrep i)).2
    let h : ℕ → Polynomial L₀ :=
      fun i => f i * ∏ j ∈ p.support.erase i, g j
    let D : K := ∏ j ∈ p.support, evalSub L₀ α (g j)
    have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hgne j
    have hheval : ∀ i ∈ p.support, evalSub L₀ α (h i) = D * p.coeff i := by
      intro i hi
      simp only [h, map_mul, map_prod, D]
      rw [hpeq i, ← Finset.mul_prod_erase p.support (fun j => evalSub L₀ α (g j)) hi]
      have hgi := hgne i
      field_simp
    have hsum0 : ∑ i ∈ p.support, evalSub L₀ α (h i) * x ^ i = 0 := by
      have : ∑ i ∈ p.support, evalSub L₀ α (h i) * x ^ i =
          D * ∑ i ∈ p.support, p.coeff i * x ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hheval i hi]; ring
      have heq_sum : ∑ i ∈ p.support, p.coeff i * x ^ i = p.eval x := by
        rw [eval_eq_sum, Polynomial.sum_def]
      rw [this, heq_sum, hev, mul_zero]
    let Q : Polynomial (Polynomial L₀) :=
      ∑ i ∈ p.support, ∑ j ∈ (h i).support,
        monomial j (monomial i ((h i).coeff j))
    have hQne : Q ≠ 0 := by
      have hsupp : p.support.Nonempty := support_nonempty.mpr hpne
      rcases hsupp with ⟨i₀, hi₀⟩
      have hc0 : p.coeff i₀ ≠ 0 := mem_support_iff.mp hi₀
      have hh0 : h i₀ ≠ 0 := by
        intro hz
        have := hheval i₀ hi₀
        rw [hz, map_zero] at this
        exact mul_ne_zero hDne hc0 this.symm
      rcases support_nonempty.mpr hh0 with ⟨j₀, hj₀⟩
      intro hQ0
      have hcf := congrArg (fun R : Polynomial (Polynomial L₀) => (R.coeff j₀).coeff i₀) hQ0
      simp only [Q, coeff_zero, finsetSum_coeff, coeff_monomial] at hcf
      rw [Finset.sum_eq_single i₀] at hcf
      · rw [Finset.sum_eq_single j₀] at hcf
        · simp at hcf
          exact mem_support_iff.mp hj₀ hcf
        · intro j _ hj; simp [hj]
        · intro hab; exact absurd hj₀ hab
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs
        · simp [coeff_monomial, hi]
        · simp
      · intro hab; exact absurd hi₀ hab
    have hQeval : (Q.map (evalSub L₀ x)).eval α = 0 := by
      simp only [Q, Polynomial.map_sum, eval_finsetSum]
      rw [← hsum0]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_eq :
          ∑ j ∈ (h i).support,
            (map (evalSub L₀ x) (monomial j (monomial i ((h i).coeff j)))).eval α =
          (∑ j ∈ (h i).support, ((h i).coeff j : K) * α ^ j) * x ^ i := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_monomial, eval_monomial, evalSub, coe_eval₂RingHom, eval₂_monomial,
          Subfield.coe_subtype]
        ring
      rw [hi_eq]
      congr 1
      symm
      change (h i).eval₂ L₀.subtype α = _
      rw [eval₂_eq_sum, Polynomial.sum_def]
      rfl
    exact ⟨Q, hQne, hQeval⟩

private noncomputable def makeBaseDeriv (L₀ : Subfield K) (x : K) (ht : IsTransOver L₀ x) :
    FieldDerivation (adjoinRat L₀ x) := by
  classical
  let rep : adjoinRat L₀ x → Polynomial L₀ × Polynomial L₀ :=
    fun y => Classical.choose (show ∃ fg : Polynomial L₀ × Polynomial L₀,
      evalSub L₀ x fg.2 ≠ 0 ∧ (y : K) = evalSub L₀ x fg.1 / evalSub L₀ x fg.2 from
        let ⟨f, g, hg, hfg⟩ := y.2; ⟨(f, g), hg, hfg⟩)
  have hwd : ∀ f₁ g₁ f₂ g₂ : Polynomial L₀,
      evalSub L₀ x g₁ ≠ 0 → evalSub L₀ x g₂ ≠ 0 →
      evalSub L₀ x f₁ / evalSub L₀ x g₁ = evalSub L₀ x f₂ / evalSub L₀ x g₂ →
      (evalSub L₀ x f₁.derivative * evalSub L₀ x g₁ -
        evalSub L₀ x f₁ * evalSub L₀ x g₁.derivative) / (evalSub L₀ x g₁) ^ 2 =
      (evalSub L₀ x f₂.derivative * evalSub L₀ x g₂ -
        evalSub L₀ x f₂ * evalSub L₀ x g₂.derivative) / (evalSub L₀ x g₂) ^ 2 := by
    intro f₁ g₁ f₂ g₂ hg₁ hg₂ heq
    have hmul : evalSub L₀ x (f₁ * g₂ - f₂ * g₁) = 0 := by
      simp only [map_sub, map_mul]
      field_simp at heq
      linear_combination heq
    have hpoly : f₁ * g₂ = f₂ * g₁ := sub_eq_zero.mp (isTransOver_inj L₀ x ht _ hmul)
    have hder := congrArg Polynomial.derivative hpoly
    simp only [derivative_mul] at hder
    have hde := congrArg (evalSub L₀ x) hder
    simp only [map_add, map_mul] at hde
    have heq' : evalSub L₀ x f₁ * evalSub L₀ x g₂ = evalSub L₀ x f₂ * evalSub L₀ x g₁ := by
      field_simp [hg₁, hg₂] at heq; linear_combination heq
    field_simp [hg₁, hg₂]
    linear_combination evalSub L₀ x g₁ * evalSub L₀ x g₂ * hde -
      (evalSub L₀ x g₁.derivative * evalSub L₀ x g₂ +
        evalSub L₀ x g₁ * evalSub L₀ x g₂.derivative) * heq'
  let val : adjoinRat L₀ x → K := fun y =>
    let f := (rep y).1
    let g := (rep y).2
    (evalSub L₀ x f.derivative * evalSub L₀ x g -
      evalSub L₀ x f * evalSub L₀ x g.derivative) / (evalSub L₀ x g) ^ 2
  have hval_eq : ∀ (y : adjoinRat L₀ x) (f g : Polynomial L₀),
      evalSub L₀ x g ≠ 0 → (y : K) = evalSub L₀ x f / evalSub L₀ x g →
      val y = (evalSub L₀ x f.derivative * evalSub L₀ x g -
        evalSub L₀ x f * evalSub L₀ x g.derivative) / (evalSub L₀ x g) ^ 2 := by
    intro y f g hg hy
    have hspec := Classical.choose_spec (show ∃ fg : Polynomial L₀ × Polynomial L₀,
      evalSub L₀ x fg.2 ≠ 0 ∧ (y : K) = evalSub L₀ x fg.1 / evalSub L₀ x fg.2 from
        let ⟨f', g', hg', hfg'⟩ := y.2; ⟨(f', g'), hg', hfg'⟩)
    exact hwd _ _ f g hspec.1 hg (hspec.2.symm.trans hy)
  have hmem : ∀ y : adjoinRat L₀ x, val y ∈ adjoinRat L₀ x := by
    intro y
    have hspec := Classical.choose_spec (show ∃ fg : Polynomial L₀ × Polynomial L₀,
      evalSub L₀ x fg.2 ≠ 0 ∧ (y : K) = evalSub L₀ x fg.1 / evalSub L₀ x fg.2 from
        let ⟨f', g', hg', hfg'⟩ := y.2; ⟨(f', g'), hg', hfg'⟩)
    refine ⟨(rep y).1.derivative * (rep y).2 - (rep y).1 * (rep y).2.derivative,
      (rep y).2 ^ 2, ?_, ?_⟩
    · rw [map_pow]; exact pow_ne_zero 2 hspec.1
    · simp only [val, map_sub, map_mul, map_pow]
  refine
    { toFun := fun y => ⟨val y, hmem y⟩
      map_add := ?_
      map_mul := ?_ }
  · intro a b
    ext
    rcases a.2 with ⟨f₁, g₁, hg₁, ha⟩
    rcases b.2 with ⟨f₂, g₂, hg₂, hb⟩
    have hsum : ((a + b : adjoinRat L₀ x) : K) =
        evalSub L₀ x (f₁ * g₂ + f₂ * g₁) / evalSub L₀ x (g₁ * g₂) := by
      simp only [Subfield.coe_add, ha, hb, map_add, map_mul]; field_simp
    have h1 := hval_eq a f₁ g₁ hg₁ ha
    have h2 := hval_eq b f₂ g₂ hg₂ hb
    have h3 := hval_eq (a + b) (f₁ * g₂ + f₂ * g₁) (g₁ * g₂)
      (by rw [map_mul]; exact mul_ne_zero hg₁ hg₂) hsum
    change val (a + b) = val a + val b
    rw [h1, h2, h3]
    simp only [derivative_mul, map_add, map_mul]
    field_simp [hg₁, hg₂]; ring
  · intro a b
    ext
    rcases a.2 with ⟨f₁, g₁, hg₁, ha⟩
    rcases b.2 with ⟨f₂, g₂, hg₂, hb⟩
    have hprod : ((a * b : adjoinRat L₀ x) : K) =
        evalSub L₀ x (f₁ * f₂) / evalSub L₀ x (g₁ * g₂) := by
      simp only [Subfield.coe_mul, ha, hb, map_mul]; field_simp
    have h1 := hval_eq a f₁ g₁ hg₁ ha
    have h2 := hval_eq b f₂ g₂ hg₂ hb
    have h3 := hval_eq (a * b) (f₁ * f₂) (g₁ * g₂)
      (by rw [map_mul]; exact mul_ne_zero hg₁ hg₂) hprod
    change val (a * b) = (a : K) * val b + val a * (b : K)
    rw [h1, h2, h3, ha, hb]
    simp only [derivative_mul, map_add, map_mul]
    field_simp [hg₁, hg₂]; ring

private lemma makeBaseDeriv_spec (L₀ : Subfield K) (x : K) (ht : IsTransOver L₀ x)
    (y : adjoinRat L₀ x) (f g : Polynomial L₀) (hg : evalSub L₀ x g ≠ 0)
    (hy : (y : K) = evalSub L₀ x f / evalSub L₀ x g) :
    ((makeBaseDeriv L₀ x ht).toFun y : K) =
      (evalSub L₀ x f.derivative * evalSub L₀ x g -
        evalSub L₀ x f * evalSub L₀ x g.derivative) / (evalSub L₀ x g) ^ 2 := by
  classical
  have hspec := Classical.choose_spec (show ∃ fg : Polynomial L₀ × Polynomial L₀,
    evalSub L₀ x fg.2 ≠ 0 ∧ (y : K) = evalSub L₀ x fg.1 / evalSub L₀ x fg.2 from
      let ⟨f', g', hg', hfg'⟩ := y.2; ⟨(f', g'), hg', hfg'⟩)
  set rep := Classical.choose (show ∃ fg : Polynomial L₀ × Polynomial L₀,
    evalSub L₀ x fg.2 ≠ 0 ∧ (y : K) = evalSub L₀ x fg.1 / evalSub L₀ x fg.2 from
      let ⟨f', g', hg', hfg'⟩ := y.2; ⟨(f', g'), hg', hfg'⟩)
  have heq : evalSub L₀ x rep.1 / evalSub L₀ x rep.2 = evalSub L₀ x f / evalSub L₀ x g :=
    hspec.2.symm.trans hy
  have hmul : evalSub L₀ x (rep.1 * g - f * rep.2) = 0 := by
    simp only [map_sub, map_mul]
    have h1 := hspec.1
    field_simp [h1, hg] at heq
    linear_combination heq
  have hpoly : rep.1 * g = f * rep.2 := sub_eq_zero.mp (isTransOver_inj L₀ x ht _ hmul)
  have hder := congrArg Polynomial.derivative hpoly
  simp only [derivative_mul] at hder
  have hde := congrArg (evalSub L₀ x) hder
  simp only [map_add, map_mul] at hde
  have heq' : evalSub L₀ x rep.1 * evalSub L₀ x g = evalSub L₀ x f * evalSub L₀ x rep.2 := by
    have h1 := hspec.1
    field_simp [h1, hg] at heq; linear_combination heq
  change (evalSub L₀ x rep.1.derivative * evalSub L₀ x rep.2 -
    evalSub L₀ x rep.1 * evalSub L₀ x rep.2.derivative) / (evalSub L₀ x rep.2) ^ 2 = _
  field_simp [hspec.1, hg]
  linear_combination evalSub L₀ x rep.2 * evalSub L₀ x g * hde -
    (evalSub L₀ x rep.2.derivative * evalSub L₀ x g +
      evalSub L₀ x rep.2 * evalSub L₀ x g.derivative) * heq'

private structure PartialDeriv (K : Type*) [Field K] where
  carrier : Subfield K
  deriv : FieldDerivation carrier

private def pdLe (P₁ P₂ : PartialDeriv K) : Prop :=
  ∃ h : P₁.carrier ≤ P₂.carrier,
    ∀ a : P₁.carrier, (P₂.deriv.toFun ⟨a.1, h a.2⟩ : K) = (P₁.deriv.toFun a : K)

private lemma pdLe_refl (P : PartialDeriv K) : pdLe P P :=
  ⟨le_rfl, fun _ => rfl⟩

private lemma pdLe_trans {P₁ P₂ P₃ : PartialDeriv K} (h₁ : pdLe P₁ P₂) (h₂ : pdLe P₂ P₃) :
    pdLe P₁ P₃ :=
  ⟨h₁.1.trans h₂.1, fun a => (h₂.2 ⟨a.1, h₁.1 a.2⟩).trans (h₁.2 a)⟩

private lemma pdLe_antisymm {P₁ P₂ : PartialDeriv K} (h₁ : pdLe P₁ P₂) (h₂ : pdLe P₂ P₁) :
    P₁ = P₂ := by
  cases P₁ with
  | mk c₁ d₁ =>
    cases P₂ with
    | mk c₂ d₂ =>
      have hc : c₁ = c₂ := le_antisymm h₁.1 h₂.1
      subst hc
      congr 1
      cases d₁ with
      | mk f₁ _ _ =>
        cases d₂ with
        | mk f₂ _ _ =>
          congr 1
          funext a
          ext
          exact (h₁.2 a).symm

private lemma extend_simple_alg [CharZero K] (E : Subfield K) (dE : FieldDerivation E)
    (α : K) (halg : ∃ p : Polynomial E, p ≠ 0 ∧ evalSub E α p = 0) :
    ∃ (E' : Subfield K) (dE' : FieldDerivation E'),
      pdLe ⟨E, dE⟩ ⟨E', dE'⟩ ∧ α ∈ E' := by
  classical
  let Pdeg : ℕ → Prop := fun n => ∃ p : Polynomial E, p ≠ 0 ∧ evalSub E α p = 0 ∧ p.natDegree = n
  have hex : ∃ n, Pdeg n := let ⟨p, hp, hev⟩ := halg; ⟨p.natDegree, p, hp, hev, rfl⟩
  let m := Nat.find hex
  rcases Nat.find_spec hex with ⟨f, hfne, hfev, hfdeg⟩
  change f.natDegree = m at hfdeg
  have hmin : ∀ g : Polynomial E, g ≠ 0 → evalSub E α g = 0 → m ≤ g.natDegree :=
    fun g hg hev => Nat.find_min' hex ⟨g, hg, hev, rfl⟩
  have hmpos : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0] at hfdeg
    rw [eq_C_of_natDegree_eq_zero hfdeg] at hfne hfev
    simp only [evalSub_C, ZeroMemClass.coe_eq_zero] at hfev
    exact hfne (by rw [hfev, map_zero])
  have hfder_ne : f.derivative ≠ 0 := by
    intro hd0
    have hcoeff : ∀ k : ℕ, ((k + 1 : ℕ) : E) * f.coeff (k + 1) = 0 := by
      intro k
      have := congrArg (fun r : Polynomial E => r.coeff k) hd0
      simpa [coeff_derivative, mul_comm] using this
    have hc := hcoeff (m - 1)
    have hidx : m - 1 + 1 = m := by omega
    rw [hidx] at hc
    have hmne : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlm := mul_eq_zero.mp hc
    rcases hlm with h1 | h2
    · exact hmne h1
    · rw [← hfdeg] at h2
      exact leadingCoeff_ne_zero.mpr hfne h2
  have hfder_ev : evalSub E α f.derivative ≠ 0 := by
    intro h0
    have hlt : f.derivative.natDegree < m := by
      have := natDegree_derivative_lt (show f.natDegree ≠ 0 by omega)
      omega
    exact absurd (hmin f.derivative hfder_ne h0) (not_le_of_gt hlt)
  have hdiv_zero : ∀ g : Polynomial E, evalSub E α g = 0 → f ∣ g := by
    intro g hg
    let r := g % f
    have hrev : evalSub E α r = 0 := by
      have hdiv := EuclideanDomain.div_add_mod g f
      have he := congrArg (evalSub E α) hdiv
      simp only [map_add, map_mul, hfev, zero_mul, zero_add] at he
      exact he.trans hg
    have hr0 : r = 0 := by
      by_contra hrne
      have hlt : r.natDegree < f.natDegree :=
        Polynomial.natDegree_mod_lt g (by intro hz; rw [hz] at hfdeg; omega)
      exact absurd (hmin r hrne hrev) (by omega)
    exact EuclideanDomain.mod_eq_zero.mp hr0
  let E' : Subfield K :=
    { carrier := {y : K | ∃ g : Polynomial E, y = evalSub E α g}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨1, by simp⟩
      add_mem' := by rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨g₁ + g₂, by simp⟩
      neg_mem' := by rintro _ ⟨g, rfl⟩; exact ⟨-g, by simp⟩
      mul_mem' := by rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨g₁ * g₂, by simp⟩
      inv_mem' := by
        rintro _ ⟨g, rfl⟩
        by_cases hg : evalSub E α g = 0
        · exact ⟨0, by simp [hg]⟩
        · have hnd : ¬ f ∣ g := fun hd => by
            rcases hd with ⟨q, rfl⟩
            simp [map_mul, hfev] at hg
          let d := EuclideanDomain.gcd f g
          have hd_dvd_f : d ∣ f := EuclideanDomain.gcd_dvd_left f g
          have hd_dvd_g : d ∣ g := EuclideanDomain.gcd_dvd_right f g
          have hd_ne : d ≠ 0 := fun h => hfne (zero_dvd_iff.mp (h ▸ hd_dvd_f))
          have hdeg_le : d.natDegree ≤ f.natDegree := natDegree_le_of_dvd hd_dvd_f hfne
          have hd_deg0 : d.natDegree = 0 := by
            by_contra hdpos
            rcases hd_dvd_f with ⟨q, hfq⟩
            have hqne : q ≠ 0 := fun h => hfne (by rw [hfq, h, mul_zero])
            have hsum : d.natDegree + q.natDegree = f.natDegree := by
              rw [hfq, natDegree_mul hd_ne hqne]
            have hqlt : q.natDegree < m := by omega
            have hqev : evalSub E α q ≠ 0 := fun h => absurd (hmin q hqne h) (by omega)
            have hdev : evalSub E α d = 0 := by
              have := congrArg (evalSub E α) hfq
              rw [hfev, map_mul] at this
              exact (mul_eq_zero.mp this.symm).resolve_right hqev
            have hf_dvd_d : f ∣ d := hdiv_zero d hdev
            exact hnd (hf_dvd_d.trans hd_dvd_g)
          have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
          let c : E := d.coeff 0
          have hcdef : d.coeff 0 = c := rfl
          have hcne : c ≠ 0 := by
            intro h0
            apply hd_ne
            rw [eq_C_of_natDegree_eq_zero hd_deg0, hcdef, h0, map_zero]
          refine ⟨C c⁻¹ * EuclideanDomain.gcdB f g, ?_⟩
          have hde : evalSub E α d = (c : K) := by
            conv_lhs => rw [eq_C_of_natDegree_eq_zero hd_deg0]
            exact evalSub_C E α c
          have hbe := congrArg (evalSub E α) hbez
          change evalSub E α d = _ at hbe
          rw [hde] at hbe
          simp only [map_add, map_mul, hfev, zero_mul, zero_add] at hbe
          have hcK : (c : K) ≠ 0 := by exact_mod_cast hcne
          have hinv : ((c⁻¹ : E) : K) = (c : K)⁻¹ := map_inv₀ E.subtype c
          simp only [map_mul, evalSub_C, hinv]
          field_simp [hg, hcK]
          linear_combination hbe }
  let w : K := -(evalSub E α (mapDeriv dE f)) / evalSub E α f.derivative
  have hw_mem : w ∈ E' := by
    rw [show w = -(evalSub E α (mapDeriv dE f)) * (evalSub E α f.derivative)⁻¹ from
      div_eq_mul_inv _ _]
    exact E'.mul_mem (E'.neg_mem ⟨mapDeriv dE f, rfl⟩) (E'.inv_mem ⟨f.derivative, rfl⟩)
  let D : Polynomial E → K := fun g =>
    evalSub E α (mapDeriv dE g) + evalSub E α g.derivative * w
  have hD_add : ∀ g₁ g₂ : Polynomial E, D (g₁ + g₂) = D g₁ + D g₂ := by
    intro g₁ g₂
    simp only [D, mapDeriv_add, map_add]; ring
  have hD_mul : ∀ g₁ g₂ : Polynomial E,
      D (g₁ * g₂) = evalSub E α g₁ * D g₂ + D g₁ * evalSub E α g₂ := by
    intro g₁ g₂
    simp only [D, mapDeriv_mul, derivative_mul, map_add, map_mul]; ring
  have hDf : D f = 0 := by
    simp only [D, w]; field_simp [hfder_ev]; ring
  have hD_zero : ∀ g : Polynomial E, evalSub E α g = 0 → D g = 0 := by
    intro g hg
    rcases hdiv_zero g hg with ⟨q, rfl⟩
    rw [hD_mul, hfev, hDf, zero_mul, zero_mul, add_zero]
  have hD_wd : ∀ g₁ g₂ : Polynomial E, evalSub E α g₁ = evalSub E α g₂ → D g₁ = D g₂ := by
    intro g₁ g₂ heq
    have hs : D (g₁ - g₂) = 0 := hD_zero (g₁ - g₂) (by simp [map_sub, heq])
    have h1 : D g₁ = D (g₁ - g₂ + g₂) := by rw [sub_add_cancel]
    rw [h1, hD_add, hs, zero_add]
  have hD_mem : ∀ g : Polynomial E, D g ∈ E' := by
    intro g
    exact E'.add_mem ⟨mapDeriv dE g, rfl⟩ (E'.mul_mem ⟨g.derivative, rfl⟩ hw_mem)
  let dE' : FieldDerivation E' :=
    { toFun := fun y => ⟨D (Classical.choose y.2), hD_mem _⟩
      map_add := fun a b => by
        ext
        change D (Classical.choose (a + b).2) = D (Classical.choose a.2) + D (Classical.choose b.2)
        rw [← hD_add]
        apply hD_wd
        rw [← Classical.choose_spec (a + b).2, map_add, ← Classical.choose_spec a.2,
          ← Classical.choose_spec b.2]
        rfl
      map_mul := fun a b => by
        ext
        change D (Classical.choose (a * b).2) =
          (a : K) * D (Classical.choose b.2) + D (Classical.choose a.2) * (b : K)
        let ga := Classical.choose a.2
        let gb := Classical.choose b.2
        let gab := Classical.choose (a * b).2
        have ha : (a : K) = evalSub E α ga := Classical.choose_spec a.2
        have hb : (b : K) = evalSub E α gb := Classical.choose_spec b.2
        have hab : ((a * b : E') : K) = evalSub E α gab := Classical.choose_spec (a * b).2
        change D gab = (a : K) * D gb + D ga * (b : K)
        rw [ha, hb, ← hD_mul]
        apply hD_wd
        rw [← hab, map_mul, ← ha, ← hb]
        rfl }
  have hle : E ≤ E' := fun a ha => ⟨C ⟨a, ha⟩, by simp [evalSub_C]⟩
  refine ⟨E', dE', ⟨hle, fun a => ?_⟩, ⟨X, by simp [evalSub_X]⟩⟩
  change D (Classical.choose (hle a.2)) = (dE.toFun a : K)
  have heq : evalSub E α (Classical.choose (hle a.2)) = evalSub E α (C a) := by
    rw [← Classical.choose_spec (hle a.2), evalSub_C]
  rw [hD_wd _ (C a) heq]
  simp [D, mapDeriv_C, evalSub_C]

private lemma exists_full_deriv [CharZero K] (x : K)
    (hx : ∀ p : Polynomial ℚ, p.eval₂ (Rat.castHom K) x = 0 → p = 0) :
    ∃ (L₀ : Subfield K) (d : FieldDerivation K),
      IsTransOver L₀ x ∧
      (∀ a ∈ L₀, d.toFun a = 0) ∧
      d.toFun x = 1 ∧
      (∀ α : K, ∃ Q : Polynomial (Polynomial L₀), Q ≠ 0 ∧
        (Q.map (evalSub L₀ x)).eval α = 0) := by
  classical
  rcases exists_max_trans_subfield x hx with ⟨L₀, ht, hmax⟩
  let L : Subfield K := adjoinRat L₀ x
  let dL : FieldDerivation L := makeBaseDeriv L₀ x ht
  let P₀ : PartialDeriv K := ⟨L, dL⟩
  let S : Set (PartialDeriv K) := {P | pdLe P₀ P}
  have hchain : ∀ c ⊆ S, IsChain pdLe c → ∃ ub ∈ S, ∀ P ∈ c, pdLe P ub := by
    intro c hcS hc
    by_cases hne : c.Nonempty
    · let csub : Set (Subfield K) := PartialDeriv.carrier '' c
      have hcsub : IsChain (· ≤ ·) csub := by
        rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ hne'
        have hPne : P₁ ≠ P₂ := fun h => hne' (h ▸ rfl)
        rcases hc hP₁ hP₂ hPne with h12 | h21
        · exact Or.inl h12.1
        · exact Or.inr h21.1
      have hnesub : csub.Nonempty := let ⟨P, hP⟩ := hne; ⟨P.carrier, P, hP, rfl⟩
      let U : Subfield K := chainUnion csub hcsub hnesub
      have hexP : ∀ a : U, ∃ P ∈ c, (a : K) ∈ P.carrier := fun a =>
        let ⟨_, ⟨P, hP, rfl⟩, ha⟩ := a.2; ⟨P, hP, ha⟩
      have hagree : ∀ (P₁ P₂ : PartialDeriv K), P₁ ∈ c → P₂ ∈ c →
          ∀ (y : K) (h1 : y ∈ P₁.carrier) (h2 : y ∈ P₂.carrier),
          (P₁.deriv.toFun ⟨y, h1⟩ : K) = (P₂.deriv.toFun ⟨y, h2⟩ : K) := by
        intro P₁ P₂ hP₁ hP₂ y h1 h2
        by_cases heq : P₁ = P₂
        · subst heq; rfl
        · rcases hc hP₁ hP₂ heq with h12 | h21
          · exact (h12.2 ⟨y, h1⟩).symm
          · exact h21.2 ⟨y, h2⟩
      let val : U → K := fun a =>
        let P := Classical.choose (hexP a)
        (P.deriv.toFun ⟨a.1, (Classical.choose_spec (hexP a)).2⟩ : K)
      have hval_eq : ∀ (a : U) (P : PartialDeriv K) (hP : P ∈ c) (ha : (a : K) ∈ P.carrier),
          val a = (P.deriv.toFun ⟨a.1, ha⟩ : K) := fun a P hP ha =>
        hagree _ P (Classical.choose_spec (hexP a)).1 hP a.1
          (Classical.choose_spec (hexP a)).2 ha
      have hmem : ∀ a : U, val a ∈ U := fun a =>
        ⟨(Classical.choose (hexP a)).carrier,
          ⟨_, (Classical.choose_spec (hexP a)).1, rfl⟩,
          ((Classical.choose (hexP a)).deriv.toFun
            ⟨a.1, (Classical.choose_spec (hexP a)).2⟩).2⟩
      let dU : FieldDerivation U :=
        { toFun := fun a => ⟨val a, hmem a⟩
          map_add := fun a b => by
            ext
            rcases hexP a with ⟨P₁, hP₁, ha⟩
            rcases hexP b with ⟨P₂, hP₂, hb⟩
            by_cases heq : P₁ = P₂
            · subst heq
              change val (a + b) = val a + val b
              rw [hval_eq (a + b) P₁ hP₁ (P₁.carrier.add_mem ha hb),
                hval_eq a P₁ hP₁ ha, hval_eq b P₁ hP₁ hb]
              exact congrArg Subtype.val (P₁.deriv.map_add ⟨a.1, ha⟩ ⟨b.1, hb⟩)
            · rcases hc hP₁ hP₂ heq with h12 | h21
              · change val (a + b) = val a + val b
                rw [hval_eq (a + b) P₂ hP₂ (P₂.carrier.add_mem (h12.1 ha) hb),
                  hval_eq a P₂ hP₂ (h12.1 ha), hval_eq b P₂ hP₂ hb]
                exact congrArg Subtype.val (P₂.deriv.map_add ⟨a.1, h12.1 ha⟩ ⟨b.1, hb⟩)
              · change val (a + b) = val a + val b
                rw [hval_eq (a + b) P₁ hP₁ (P₁.carrier.add_mem ha (h21.1 hb)),
                  hval_eq a P₁ hP₁ ha, hval_eq b P₁ hP₁ (h21.1 hb)]
                exact congrArg Subtype.val (P₁.deriv.map_add ⟨a.1, ha⟩ ⟨b.1, h21.1 hb⟩)
          map_mul := fun a b => by
            ext
            rcases hexP a with ⟨P₁, hP₁, ha⟩
            rcases hexP b with ⟨P₂, hP₂, hb⟩
            by_cases heq : P₁ = P₂
            · subst heq
              change val (a * b) = (a : K) * val b + val a * (b : K)
              rw [hval_eq (a * b) P₁ hP₁ (P₁.carrier.mul_mem ha hb),
                hval_eq a P₁ hP₁ ha, hval_eq b P₁ hP₁ hb]
              exact congrArg Subtype.val (P₁.deriv.map_mul ⟨a.1, ha⟩ ⟨b.1, hb⟩)
            · rcases hc hP₁ hP₂ heq with h12 | h21
              · change val (a * b) = (a : K) * val b + val a * (b : K)
                rw [hval_eq (a * b) P₂ hP₂ (P₂.carrier.mul_mem (h12.1 ha) hb),
                  hval_eq a P₂ hP₂ (h12.1 ha), hval_eq b P₂ hP₂ hb]
                exact congrArg Subtype.val (P₂.deriv.map_mul ⟨a.1, h12.1 ha⟩ ⟨b.1, hb⟩)
              · change val (a * b) = (a : K) * val b + val a * (b : K)
                rw [hval_eq (a * b) P₁ hP₁ (P₁.carrier.mul_mem ha (h21.1 hb)),
                  hval_eq a P₁ hP₁ ha, hval_eq b P₁ hP₁ (h21.1 hb)]
                exact congrArg Subtype.val (P₁.deriv.map_mul ⟨a.1, ha⟩ ⟨b.1, h21.1 hb⟩) }
      let ub : PartialDeriv K := ⟨U, dU⟩
      have hub : ∀ P ∈ c, pdLe P ub := fun P hP =>
        ⟨fun y hy => ⟨P.carrier, ⟨P, hP, rfl⟩, hy⟩,
          fun a => hval_eq ⟨a.1, ⟨P.carrier, ⟨P, hP, rfl⟩, a.2⟩⟩ P hP a.2⟩
      rcases hne with ⟨P, hP⟩
      exact ⟨ub, pdLe_trans (hcS hP) (hub P hP), hub⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨P₀, pdLe_refl P₀, fun P hP => absurd hP (Set.notMem_empty P)⟩
  let po : Preorder (PartialDeriv K) :=
    { le := pdLe
      le_refl := pdLe_refl
      le_trans := fun _ _ _ => pdLe_trans }
  rcases @zorn_le_nonempty₀ (PartialDeriv K) po S
      (fun c hcS hc _ _ => hchain c hcS hc) P₀ (pdLe_refl P₀) with
    ⟨Pmax, hPmaxS, hPmax⟩
  have hfull : ∀ α : K, α ∈ Pmax.carrier := by
    intro α
    rcases alg_bivar_of_max L₀ x hmax α with ⟨Q, hQne, hQev⟩
    let φ : Polynomial L₀ →+* Pmax.carrier :=
      Polynomial.eval₂RingHom
        (RingHom.codRestrict L₀.subtype Pmax.carrier
          (fun a => hPmaxS.1 (le_adjoinRat L₀ x a.2)))
        ⟨x, hPmaxS.1 (mem_adjoinRat_self L₀ x)⟩
    have hφ_coe : ∀ p : Polynomial L₀, (φ p : K) = evalSub L₀ x p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | monomial n a => simp [φ, evalSub]
    have hQmap_ne : Q.map φ ≠ 0 := by
      intro hz
      apply hQne
      refine Polynomial.ext fun j => ?_
      have hc := congrArg (fun R : Polynomial Pmax.carrier => (R.coeff j : K)) hz
      rw [coeff_zero, ZeroMemClass.coe_zero, coeff_map, hφ_coe] at hc
      rw [coeff_zero]
      exact isTransOver_inj L₀ x ht _ hc
    have hQmap_ev : evalSub Pmax.carrier α (Q.map φ) = 0 := by
      have hcomp : Pmax.carrier.subtype.comp φ = evalSub L₀ x := by
        ext1
        · ext a; simp [φ, evalSub]
        · simp [φ, evalSub]
      change (Q.map φ).eval₂ Pmax.carrier.subtype α = 0
      rw [eval₂_map, hcomp, ← eval_map]
      exact hQev
    rcases extend_simple_alg Pmax.carrier Pmax.deriv α ⟨Q.map φ, hQmap_ne, hQmap_ev⟩ with
      ⟨E', dE', hle', hα'⟩
    have hE'S : ⟨E', dE'⟩ ∈ S := pdLe_trans hPmaxS hle'
    have heq := pdLe_antisymm hle' (hPmax.le_of_ge hE'S hle')
    exact (congrArg PartialDeriv.carrier heq) ▸ hα'
  let d : FieldDerivation K :=
    { toFun := fun a => (Pmax.deriv.toFun ⟨a, hfull a⟩ : K)
      map_add := fun a b => congrArg Subtype.val (Pmax.deriv.map_add ⟨a, hfull a⟩ ⟨b, hfull b⟩)
      map_mul := fun a b => congrArg Subtype.val (Pmax.deriv.map_mul ⟨a, hfull a⟩ ⟨b, hfull b⟩) }
  refine ⟨L₀, d, ht, ?_, ?_, alg_bivar_of_max L₀ x hmax⟩
  · intro a ha
    have haL : a ∈ L := le_adjoinRat L₀ x ha
    have h1 : d.toFun a = (dL.toFun ⟨a, haL⟩ : K) := hPmaxS.2 ⟨a, haL⟩
    rw [h1, makeBaseDeriv_spec L₀ x ht ⟨a, haL⟩ (C ⟨a, ha⟩) 1 (by simp) (by simp [evalSub_C])]
    simp
  · have hxL : x ∈ L := mem_adjoinRat_self L₀ x
    have h1 : d.toFun x = (dL.toFun ⟨x, hxL⟩ : K) := hPmaxS.2 ⟨x, hxL⟩
    rw [h1, makeBaseDeriv_spec L₀ x ht ⟨x, hxL⟩ X 1 (by simp) (by simp [evalSub_X])]
    simp

end FieldConstruction

section AiryNoAlg

variable {C₀ : Type*} [Field C₀]

private noncomputable def derivX (P : Polynomial (Polynomial C₀)) : Polynomial (Polynomial C₀) :=
  P.sum fun j p => monomial j p.derivative

private lemma coeff_derivX (P : Polynomial (Polynomial C₀)) (j : ℕ) :
    (derivX P).coeff j = (P.coeff j).derivative := by
  classical
  unfold derivX
  rw [Polynomial.sum_def, finsetSum_coeff]
  by_cases hj : j ∈ P.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [coeff_monomial, hk]
    · intro h; exact absurd hj h
  · rw [Finset.sum_eq_zero]
    · simp only [mem_support_iff, not_not] at hj
      rw [hj, derivative_zero]
    · intro k hk
      have hne : k ≠ j := fun h => hj (h ▸ hk)
      simp [coeff_monomial, hne]

private lemma derivX_zero : derivX (0 : Polynomial (Polynomial C₀)) = 0 := by
  ext j; simp [coeff_derivX]

private lemma derivX_monomial (j : ℕ) (p : Polynomial C₀) :
    derivX (monomial j p) = monomial j p.derivative := by
  ext k
  rw [coeff_derivX, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

private lemma derivX_C (p : Polynomial C₀) : derivX (C p) = C p.derivative := by
  rw [← monomial_zero_left, derivX_monomial, monomial_zero_left]

private lemma derivX_X : derivX (X : Polynomial (Polynomial C₀)) = 0 := by
  rw [← monomial_one_one_eq_X, derivX_monomial, derivative_one, map_zero]

private lemma derivX_add (P Q : Polynomial (Polynomial C₀)) :
    derivX (P + Q) = derivX P + derivX Q := by
  ext j; simp [coeff_derivX, coeff_add, derivative_add]

private lemma derivX_neg (P : Polynomial (Polynomial C₀)) :
    derivX (-P) = -derivX P := by
  ext j; simp [coeff_derivX, coeff_neg, derivative_neg]

private lemma derivX_sub (P Q : Polynomial (Polynomial C₀)) :
    derivX (P - Q) = derivX P - derivX Q := by
  ext j; simp [coeff_derivX, coeff_sub, derivative_sub]

private lemma derivX_mul (P Q : Polynomial (Polynomial C₀)) :
    derivX (P * Q) = derivX P * Q + P * derivX Q := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [add_mul, derivX_add, h₁, h₂, derivX_add, add_mul, add_mul]; ring
  | monomial n p =>
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ h₁ h₂ =>
      rw [mul_add, derivX_add, h₁, h₂, derivX_add, mul_add, mul_add]; ring
    | monomial m q =>
      simp only [monomial_mul_monomial, derivX_monomial, derivative_mul, map_add]

private lemma derivX_pow (P : Polynomial (Polynomial C₀)) (k : ℕ) :
    derivX (P ^ k) = (k : Polynomial (Polynomial C₀)) * P ^ (k - 1) * derivX P := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    rw [← C_1, derivX_C, derivative_one, map_zero]
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      rw [pow_succ, derivX_mul, ih]
      push_cast
      rw [pow_succ]; ring

private noncomputable def opL (n : ℕ) (f : Polynomial (Polynomial C₀)) :
    Polynomial (Polynomial C₀) :=
  (C X - X ^ 2) * f.derivative + C (n : Polynomial C₀) * X * f

private lemma opL_add (n : ℕ) (f g : Polynomial (Polynomial C₀)) :
    opL n (f + g) = opL n f + opL n g := by
  simp only [opL, derivative_add, mul_add]; ring

private lemma opL_mul_quad (n : ℕ) (g : Polynomial (Polynomial C₀)) :
    opL (n + 2) ((X ^ 2 - C X) * g) = (X ^ 2 - C X) * opL n g := by
  simp only [opL, derivative_mul, derivative_sub, derivative_pow, derivative_X, derivative_C,
    sub_zero, mul_one, Nat.cast_add, Nat.cast_ofNat, map_add, map_ofNat]
  ring

private lemma opL_mul_quad_pow (n j : ℕ) (g : Polynomial (Polynomial C₀)) :
    opL (n + 2 * j) ((X ^ 2 - C X) ^ j * g) = (X ^ 2 - C X) ^ j * opL n g := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [show n + 2 * (m + 1) = (n + 2 * m) + 2 by omega, pow_succ', mul_assoc,
      opL_mul_quad, ih, ← mul_assoc]

private lemma quad_monic : (X ^ 2 - C X : Polynomial (Polynomial C₀)).Monic := by
  rw [Monic, leadingCoeff]
  have hd : (X ^ 2 - C X : Polynomial (Polynomial C₀)).natDegree = 2 := by
    apply le_antisymm
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C, if_neg (by omega), sub_zero]
    · refine le_natDegree_of_ne_zero ?_
      rw [coeff_sub, coeff_X_pow, if_pos rfl, coeff_C, if_neg (by omega), sub_zero]
      exact one_ne_zero
  rw [hd, coeff_sub, coeff_X_pow, if_pos rfl, coeff_C, if_neg (by omega), sub_zero]

private lemma quad_natDegree : (X ^ 2 - C X : Polynomial (Polynomial C₀)).natDegree = 2 := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C, if_neg (by omega), sub_zero]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_sub, coeff_X_pow, if_pos rfl, coeff_C, if_neg (by omega), sub_zero]
    exact one_ne_zero

private lemma quad_ne_zero : (X ^ 2 - C X : Polynomial (Polynomial C₀)) ≠ 0 :=
  quad_monic.ne_zero

private lemma quad_dvd_of_dvd_mul_X [CharZero C₀] {m : ℕ} (hm : m ≠ 0)
    {f : Polynomial (Polynomial C₀)}
    (hd : (X ^ 2 - C X) ∣ C (m : Polynomial C₀) * X * f) :
    (X ^ 2 - C X) ∣ f := by
  let q : Polynomial (Polynomial C₀) := X ^ 2 - C X
  have hqm : q.Monic := quad_monic
  have hqd : q.natDegree = 2 := quad_natDegree
  let r := f %ₘ q
  have hdiv : f = r + q * (f /ₘ q) := (modByMonic_add_div f q).symm
  have hrdeg : r.natDegree < 2 := by
    have hqne1 : q ≠ 1 := fun h1 => by
      have := congrArg Polynomial.natDegree h1
      rw [hqd, natDegree_one] at this; omega
    have hlt := natDegree_modByMonic_lt f hqm hqne1
    rw [hqd] at hlt
    exact hlt
  let r0 : Polynomial C₀ := r.coeff 0
  let r1 : Polynomial C₀ := r.coeff 1
  have hreq : r = C r0 + C r1 * X := by
    ext k
    match k with
    | 0 => simp [r0]
    | 1 => simp [r1]
    | k + 2 =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k + 2)]
      simp
  have hd' : q ∣ C (m : Polynomial C₀) * X * r := by
    rw [hdiv] at hd
    have : C (m : Polynomial C₀) * X * (r + q * (f /ₘ q)) =
        C (m : Polynomial C₀) * X * r + q * (C (m : Polynomial C₀) * X * (f /ₘ q)) := by ring
    rw [this] at hd
    exact (dvd_add_left (dvd_mul_right q _)).mp hd
  have hrem : C (m : Polynomial C₀) * X * r =
      q * (C ((m : Polynomial C₀) * r1)) +
        (C ((m : Polynomial C₀) * X * r1) + C ((m : Polynomial C₀) * r0) * X) := by
    rw [hreq]; simp only [q, map_mul]; ring
  rw [hrem] at hd'
  have hd'' : q ∣ (C ((m : Polynomial C₀) * X * r1) + C ((m : Polynomial C₀) * r0) * X) :=
    (dvd_add_right (dvd_mul_right q _)).mp hd'
  have hlin0 : C ((m : Polynomial C₀) * X * r1) + C ((m : Polynomial C₀) * r0) * X = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd hd'' hne
    have hlt : (C ((m : Polynomial C₀) * X * r1) +
        C ((m : Polynomial C₀) * r0) * X).natDegree ≤ 1 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      match k with
      | 0 => omega
      | 1 => omega
      | k + 2 => simp
    omega
  have hmne : (m : Polynomial C₀) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hr0z : r0 = 0 := by
    have hc := congrArg (fun P : Polynomial (Polynomial C₀) => P.coeff 1) hlin0
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, ite_true, ite_false, zero_add, mul_one,
      coeff_zero, show (1 : ℕ) ≠ 0 by omega] at hc
    exact (mul_eq_zero.mp hc).resolve_left hmne
  have hr1z : r1 = 0 := by
    have hc := congrArg (fun P : Polynomial (Polynomial C₀) => P.coeff 0) hlin0
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, show (1 : ℕ) ≠ 0 by omega,
      ite_true, ite_false, add_zero, mul_zero, coeff_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero hmne Polynomial.X_ne_zero)
  have hrz : r = 0 := by simp [hreq, hr0z, hr1z]
  exact ⟨f /ₘ q, by rw [hrz, zero_add] at hdiv; exact hdiv⟩

private lemma quad_pow_dvd_of_opL [CharZero C₀] (k j : ℕ) (hj : j ≤ k)
    (f g : Polynomial (Polynomial C₀))
    (h : opL (2 * k) f = (X ^ 2 - C X) ^ j * g) :
    (X ^ 2 - C X) ^ j ∣ f := by
  induction j generalizing f g with
  | zero => exact one_dvd f
  | succ m ih =>
    have h' : opL (2 * k) f = (X ^ 2 - C X) ^ m * ((X ^ 2 - C X) * g) := by
      rw [h, pow_succ, mul_assoc]
    have hml : m ≤ k := by omega
    rcases ih hml f ((X ^ 2 - C X) * g) h' with ⟨s, rfl⟩
    have heq : 2 * k = 2 * (k - m) + 2 * m := by omega
    rw [heq, opL_mul_quad_pow] at h
    have hs : opL (2 * (k - m)) s = (X ^ 2 - C X) * g := by
      apply mul_left_cancel₀ (pow_ne_zero m quad_ne_zero)
      rw [h, pow_succ, mul_assoc]
    have hd : (X ^ 2 - C X) ∣ C ((2 * (k - m) : ℕ) : Polynomial C₀) * X * s := by
      refine ⟨g + s.derivative, ?_⟩
      have h1 : (C X - X ^ 2) * s.derivative + C ((2 * (k - m) : ℕ) : Polynomial C₀) * X * s =
          (X ^ 2 - C X) * g := hs
      rw [show C ((2 * (k - m) : ℕ) : Polynomial C₀) * X * s =
          (X ^ 2 - C X) * g - (C X - X ^ 2) * s.derivative from eq_sub_of_add_eq' h1]
      ring
    have h2km : 2 * (k - m) ≠ 0 := by omega
    rcases quad_dvd_of_dvd_mul_X h2km hd with ⟨t, rfl⟩
    exact ⟨t, by ring⟩

private lemma opL_eq_zero_form [CharZero C₀] : ∀ (m : ℕ) (f : Polynomial (Polynomial C₀)),
    f ≠ 0 → opL m f = 0 →
    ∃ k : ℕ, m = 2 * k ∧ ∃ h : Polynomial C₀, h ≠ 0 ∧ f = C h * (X ^ 2 - C X) ^ k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro f hfne hop
    rcases m with _ | m'
    · simp only [opL, Nat.cast_zero, map_zero, zero_mul, add_zero] at hop
      have hne_q : (C X - X ^ 2 : Polynomial (Polynomial C₀)) ≠ 0 := by
        intro hz
        exact quad_ne_zero (by
          rw [show (X ^ 2 - C X : Polynomial (Polynomial C₀)) = -(C X - X ^ 2) by ring,
            hz, neg_zero])
      have hd0 : f.derivative = 0 := (mul_eq_zero.mp hop).resolve_left hne_q
      have hdeg0 : f.natDegree = 0 := by
        by_contra hpos
        have hc := congrArg (fun P : Polynomial (Polynomial C₀) => P.coeff (f.natDegree - 1)) hd0
        rw [coeff_zero, coeff_derivative, show f.natDegree - 1 + 1 = f.natDegree by omega,
          show (((f.natDegree - 1 : ℕ) : Polynomial C₀) + 1) = (f.natDegree : Polynomial C₀) by
            rw [← Nat.cast_succ]
            exact congrArg (Nat.cast : ℕ → Polynomial C₀) (by omega)] at hc
        have hne : (f.natDegree : Polynomial C₀) ≠ 0 := Nat.cast_ne_zero.mpr hpos
        exact leadingCoeff_ne_zero.mpr hfne ((mul_eq_zero.mp hc).resolve_right hne)
      refine ⟨0, rfl, f.coeff 0, ?_, ?_⟩
      · intro h0; apply hfne; rw [eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero]
      · simp [← eq_C_of_natDegree_eq_zero hdeg0]
    · rcases m' with _ | r
      · exfalso
        have hd : (X ^ 2 - C X) ∣ C ((1 : ℕ) : Polynomial C₀) * X * f := by
          refine ⟨f.derivative, ?_⟩
          have h1 : (C X - X ^ 2) * f.derivative +
              C ((1 : ℕ) : Polynomial C₀) * X * f = 0 := hop
          rw [eq_neg_of_add_eq_zero_right h1]; ring
        rcases quad_dvd_of_dvd_mul_X Nat.one_ne_zero hd with ⟨g, rfl⟩
        have hgne : g ≠ 0 := fun h => hfne (by rw [h, mul_zero])
        have hgop : (C X - X ^ 2) * g.derivative - X * g = 0 := by
          apply mul_left_cancel₀ quad_ne_zero
          rw [mul_zero]
          have h1 : (X ^ 2 - C X) * ((C X - X ^ 2) * g.derivative - X * g) =
              opL 1 ((X ^ 2 - C X) * g) := by
            simp only [opL, derivative_mul, derivative_sub, derivative_pow, derivative_X,
              derivative_C, sub_zero, mul_one, Nat.cast_one, map_one, one_mul, Nat.cast_ofNat]
            rw [map_ofNat]
            ring
          rw [h1, hop]
        by_cases hg0 : g.natDegree = 0
        · rw [eq_C_of_natDegree_eq_zero hg0] at hgop hgne
          simp only [derivative_C, mul_zero, zero_sub, neg_eq_zero] at hgop
          exact hgne ((mul_eq_zero.mp hgop).resolve_left Polynomial.X_ne_zero)
        · have hlc := congrArg
            (fun P : Polynomial (Polynomial C₀) => P.coeff (g.natDegree + 1)) hgop
          rw [coeff_zero, coeff_sub, sub_mul, coeff_sub, coeff_C_mul, coeff_X_pow_mul',
            if_pos (by omega : 2 ≤ g.natDegree + 1),
            show g.natDegree + 1 - 2 = g.natDegree - 1 by omega, coeff_X_mul] at hlc
          have h1 : g.derivative.coeff (g.natDegree + 1) = 0 :=
            coeff_eq_zero_of_natDegree_lt (by
              have := natDegree_derivative_lt hg0; omega)
          have h2 : g.derivative.coeff (g.natDegree - 1) =
              g.coeff g.natDegree * (g.natDegree : Polynomial C₀) := by
            rw [coeff_derivative, show g.natDegree - 1 + 1 = g.natDegree by omega,
              show (((g.natDegree - 1 : ℕ) : Polynomial C₀) + 1) =
                (g.natDegree : Polynomial C₀) by
                rw [← Nat.cast_succ]
                exact congrArg (Nat.cast : ℕ → Polynomial C₀) (by omega)]
          rw [h1, h2, mul_zero, zero_sub] at hlc
          have hfac : g.leadingCoeff * ((g.natDegree + 1 : ℕ) : Polynomial C₀) = 0 := by
            push_cast; rw [leadingCoeff]; linear_combination -hlc
          have hne : ((g.natDegree + 1 : ℕ) : Polynomial C₀) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by omega)
          exact leadingCoeff_ne_zero.mpr hgne ((mul_eq_zero.mp hfac).resolve_right hne)
      · have hd : (X ^ 2 - C X) ∣ C ((r + 2 : ℕ) : Polynomial C₀) * X * f := by
          refine ⟨f.derivative, ?_⟩
          have h1 : (C X - X ^ 2) * f.derivative +
              C ((r + 2 : ℕ) : Polynomial C₀) * X * f = 0 := hop
          rw [eq_neg_of_add_eq_zero_right h1]; ring
        rcases quad_dvd_of_dvd_mul_X (Nat.succ_ne_zero (r + 1)) hd with ⟨g, rfl⟩
        have hgne : g ≠ 0 := fun h => hfne (by rw [h, mul_zero])
        rw [opL_mul_quad] at hop
        have hgop : opL r g = 0 := (mul_eq_zero.mp hop).resolve_left quad_ne_zero
        rcases ih r (by omega) g hgne hgop with ⟨k, rfl, h, hhne, rfl⟩
        exact ⟨k + 1, by omega, h, hhne, by rw [pow_succ]; ring⟩

private noncomputable def wCoeff (P : Polynomial (Polynomial C₀)) (a b : ℕ) : C₀ :=
  (P.coeff b).coeff a

private lemma wCoeff_add (P Q : Polynomial (Polynomial C₀)) (a b : ℕ) :
    wCoeff (P + Q) a b = wCoeff P a b + wCoeff Q a b := by
  simp [wCoeff, coeff_add]

private lemma wCoeff_neg (P : Polynomial (Polynomial C₀)) (a b : ℕ) :
    wCoeff (-P) a b = -wCoeff P a b := by
  simp [wCoeff, coeff_neg]

private noncomputable def wPart (m : ℕ) (P : Polynomial (Polynomial C₀)) :
    Polynomial (Polynomial C₀) :=
  ∑ b ∈ Finset.range (m + 1),
    if (m - b) % 2 = 0 then monomial b (monomial ((m - b) / 2) (wCoeff P ((m - b) / 2) b)) else 0

private lemma wCoeff_wPart (m : ℕ) (P : Polynomial (Polynomial C₀)) (a b : ℕ) :
    wCoeff (wPart m P) a b = if 2 * a + b = m then wCoeff P a b else 0 := by
  classical
  simp only [wCoeff, wPart, finsetSum_coeff]
  by_cases hbm : b < m + 1
  · rw [Finset.sum_eq_single b]
    · split_ifs with h1 h2 h3
      · have : (m - b) / 2 = a := by omega
        simp [this]
      · simp only [coeff_monomial, ite_true]
        split_ifs with ha
        · exfalso; exact h2 (by omega)
        · rfl
      · exfalso; exact h1 (by omega)
      · rfl
    · intro k _ hk
      split_ifs
      · simp [coeff_monomial, hk]
      · exact coeff_zero _
    · intro h; exact absurd (Finset.mem_range.mpr hbm) h
  · rw [Finset.sum_eq_zero]
    · rw [if_neg (by omega)]
    · intro k hk
      have hne : k ≠ b := fun h => hbm (h ▸ Finset.mem_range.mp hk)
      split_ifs
      · simp [coeff_monomial, hne]
      · exact coeff_zero _

private lemma wPart_ext {P Q : Polynomial (Polynomial C₀)}
    (h : ∀ a b, wCoeff P a b = wCoeff Q a b) : P = Q := by
  ext b a
  exact h a b

private lemma wPart_add (m : ℕ) (P Q : Polynomial (Polynomial C₀)) :
    wPart m (P + Q) = wPart m P + wPart m Q := by
  apply wPart_ext; intro a b
  rw [wCoeff_wPart, wCoeff_add, wCoeff_add, wCoeff_wPart, wCoeff_wPart]
  split_ifs <;> simp

private lemma wPart_neg (m : ℕ) (P : Polynomial (Polynomial C₀)) :
    wPart m (-P) = -wPart m P := by
  apply wPart_ext; intro a b
  rw [wCoeff_wPart, wCoeff_neg, wCoeff_neg, wCoeff_wPart]
  split_ifs <;> simp

private lemma wPart_C_C (m : ℕ) (c : C₀) (P : Polynomial (Polynomial C₀)) :
    wPart m (C (C c) * P) = C (C c) * wPart m P := by
  apply wPart_ext; intro a b
  have h1 : ∀ R : Polynomial (Polynomial C₀), wCoeff (C (C c) * R) a b = c * wCoeff R a b := by
    intro R; simp [wCoeff, coeff_C_mul]
  rw [wCoeff_wPart, h1, h1, wCoeff_wPart]
  split_ifs <;> ring

private lemma wCoeff_derivX (P : Polynomial (Polynomial C₀)) (a b : ℕ) :
    wCoeff (derivX P) a b = wCoeff P (a + 1) b * ((a + 1 : ℕ) : C₀) := by
  simp [wCoeff, coeff_derivX, coeff_derivative]

private lemma wCoeff_opL (n : ℕ) (P : Polynomial (Polynomial C₀)) (a b : ℕ) :
    wCoeff (opL n P) a b =
      (if 1 ≤ a then wCoeff P (a - 1) (b + 1) * ((b + 1 : ℕ) : C₀) else 0) -
      (if 1 ≤ b then wCoeff P a (b - 1) * ((b - 1 : ℕ) : C₀) else 0) +
      (if 1 ≤ b then (n : C₀) * wCoeff P a (b - 1) else 0) := by
  have h0 : wCoeff (opL n P) a b =
      (X * P.derivative.coeff b).coeff a -
      ((X ^ 2 * P.derivative).coeff b).coeff a +
      ((C (n : Polynomial C₀) * X * P).coeff b).coeff a := by
    simp only [opL, sub_mul, wCoeff, coeff_add, coeff_sub, coeff_C_mul]
  rw [h0]
  have h1 : (X * P.derivative.coeff b).coeff a =
      if 1 ≤ a then wCoeff P (a - 1) (b + 1) * ((b + 1 : ℕ) : C₀) else 0 := by
    cases a with
    | zero => simp
    | succ a' =>
      rw [coeff_X_mul, coeff_derivative,
        show ((b : Polynomial C₀) + 1) = C ((b + 1 : ℕ) : C₀) by push_cast; simp, coeff_mul_C]
      simp [wCoeff]
  have h2 : ((X ^ 2 * P.derivative).coeff b).coeff a =
      if 1 ≤ b then wCoeff P a (b - 1) * ((b - 1 : ℕ) : C₀) else 0 := by
    match b with
    | 0 => simp
    | 1 => simp [coeff_X_pow_mul']
    | b' + 2 =>
      rw [coeff_X_pow_mul', if_pos (by omega), show b' + 2 - 2 = b' by omega, coeff_derivative,
        show ((b' : Polynomial C₀) + 1) = C ((b' + 1 : ℕ) : C₀) by push_cast; simp, coeff_mul_C]
      simp [wCoeff]
  have h3 : ((C (n : Polynomial C₀) * X * P).coeff b).coeff a =
      if 1 ≤ b then (n : C₀) * wCoeff P a (b - 1) else 0 := by
    rw [mul_assoc, coeff_C_mul]
    cases b with
    | zero => simp
    | succ b' =>
      rw [coeff_X_mul,
        show (n : Polynomial C₀) * P.coeff b' = C (n : C₀) * P.coeff b' by simp, coeff_C_mul]
      simp [wCoeff]
  rw [h1, h2, h3]

private lemma wPart_opL_zero (n : ℕ) (P : Polynomial (Polynomial C₀)) :
    wPart 0 (opL n P) = 0 := by
  apply wPart_ext; intro a b
  rw [wCoeff_wPart]
  simp only [wCoeff, coeff_zero]
  split_ifs with h
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    change wCoeff (opL n P) 0 0 = 0
    rw [wCoeff_opL]; simp
  · rfl

private lemma wPart_opL_succ (n m : ℕ) (P : Polynomial (Polynomial C₀)) :
    wPart (m + 1) (opL n P) = opL n (wPart m P) := by
  apply wPart_ext; intro a b
  rw [wCoeff_wPart, wCoeff_opL, wCoeff_opL]
  by_cases h : 2 * a + b = m + 1
  · rw [if_pos h]
    by_cases ha : 1 ≤ a <;> by_cases hb : 1 ≤ b
    · simp only [ha, hb, ite_true, wCoeff_wPart,
        show 2 * (a - 1) + (b + 1) = m by omega, show 2 * a + (b - 1) = m by omega]
    · simp only [ha, hb, ite_true, ite_false, wCoeff_wPart,
        show 2 * (a - 1) + (b + 1) = m by omega]
    · simp only [ha, hb, ite_true, ite_false, wCoeff_wPart,
        show 2 * a + (b - 1) = m by omega]
    · simp only [ha, hb, ite_false]
  · rw [if_neg h]
    by_cases ha : 1 ≤ a <;> by_cases hb : 1 ≤ b
    · have h1 : ¬ 2 * (a - 1) + (b + 1) = m := by omega
      have h2 : ¬ 2 * a + (b - 1) = m := by omega
      simp only [ha, hb, ite_true, wCoeff_wPart, h1, h2, ite_false]; ring
    · have h1 : ¬ 2 * (a - 1) + (b + 1) = m := by omega
      simp only [ha, hb, ite_true, ite_false, wCoeff_wPart, h1]; ring
    · have h2 : ¬ 2 * a + (b - 1) = m := by omega
      simp only [ha, hb, ite_true, ite_false, wCoeff_wPart, h2]; ring
    · simp only [ha, hb, ite_false]; ring

private lemma wPart_derivX (m : ℕ) (P : Polynomial (Polynomial C₀)) :
    wPart m (derivX P) = derivX (wPart (m + 2) P) := by
  apply wPart_ext; intro a b
  rw [wCoeff_wPart, wCoeff_derivX, wCoeff_derivX, wCoeff_wPart]
  split_ifs with h1 h2 h3
  · rfl
  · omega
  · omega
  · simp

private lemma wPart_eq_zero_of_gt {M m : ℕ} {P : Polynomial (Polynomial C₀)}
    (hM : ∀ a b, wCoeff P a b ≠ 0 → 2 * a + b ≤ M) (hm : M < m) :
    wPart m P = 0 := by
  apply wPart_ext; intro a b
  rw [wCoeff_wPart]
  simp only [wCoeff, coeff_zero]
  split_ifs with h
  · by_contra hne
    have := hM a b hne
    omega
  · rfl

private lemma natDegree_wPart_le (m : ℕ) (P : Polynomial (Polynomial C₀)) :
    (wPart m P).natDegree ≤ P.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun b hb => ?_
  ext a
  change wCoeff (wPart m P) a b = 0
  rw [wCoeff_wPart]
  split_ifs with h
  · simp [wCoeff, coeff_eq_zero_of_natDegree_lt hb]
  · rfl

private lemma no_riccati_poly [CharZero C₀] (Q : Polynomial (Polynomial C₀)) (hQne : Q ≠ 0)
    (hn : 1 ≤ Q.natDegree) (q : Polynomial C₀)
    (hid : derivX Q + (C X - X ^ 2) * Q.derivative +
      C (Q.natDegree : Polynomial C₀) * X * Q = C q * Q) : False := by
  classical
  have hid' : opL Q.natDegree Q = C q * Q - derivX Q := by
    simp only [opL]; linear_combination hid
  let pairs : Finset (ℕ × ℕ) := Q.support.biUnion fun b =>
    (Q.coeff b).support.image fun a => (a, b)
  have hpairs_ne : pairs.Nonempty := by
    rcases support_nonempty.mpr hQne with ⟨b, hb⟩
    rcases support_nonempty.mpr (mem_support_iff.mp hb) with ⟨a, ha⟩
    exact ⟨(a, b), Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩⟩
  let M : ℕ := pairs.sup' hpairs_ne fun ab => 2 * ab.1 + ab.2
  have hM_le : ∀ a b, wCoeff Q a b ≠ 0 → 2 * a + b ≤ M := by
    intro a b hab
    have hm : (a, b) ∈ pairs := by
      refine Finset.mem_biUnion.mpr ⟨b, ?_, Finset.mem_image.mpr ⟨a, ?_, rfl⟩⟩
      · rw [mem_support_iff]; intro h0; apply hab; simp [wCoeff, h0]
      · exact mem_support_iff.mpr hab
    exact Finset.le_sup' (fun ab : ℕ × ℕ => 2 * ab.1 + ab.2) hm
  have hQM_ne : wPart M Q ≠ 0 := by
    rcases Finset.exists_mem_eq_sup' hpairs_ne (fun ab : ℕ × ℕ => 2 * ab.1 + ab.2) with
      ⟨⟨a₀, b₀⟩, hmem, hEq⟩
    intro hz
    have hc := congrArg (fun R : Polynomial (Polynomial C₀) => wCoeff R a₀ b₀) hz
    rw [wCoeff_wPart, if_pos hEq.symm] at hc
    rcases Finset.mem_biUnion.mp hmem with ⟨b', _, himg⟩
    rcases Finset.mem_image.mp himg with ⟨a', ha', hpair⟩
    cases hpair
    exact mem_support_iff.mp ha' hc
  -- Step 1: q is constant
  have hqdeg : q.natDegree = 0 := by
    by_contra hqpos
    have hqne : q ≠ 0 := fun h => hqpos (by simp [h])
    rcases Finset.exists_mem_eq_sup' hpairs_ne (fun ab : ℕ × ℕ => 2 * ab.1 + ab.2) with
      ⟨⟨a₀, b₀⟩, hmem, hEq⟩
    rcases Finset.mem_biUnion.mp hmem with ⟨b', _, himg⟩
    rcases Finset.mem_image.mp himg with ⟨a', ha', hpair⟩
    cases hpair
    have hq_c : wCoeff (C q * Q) (q.natDegree + a₀) b₀ =
        q.leadingCoeff * wCoeff Q a₀ b₀ := by
      change ((C q * Q).coeff b₀).coeff (q.natDegree + a₀) = q.leadingCoeff * (Q.coeff b₀).coeff a₀
      rw [coeff_C_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => q.coeff i * (Q.coeff b₀).coeff j)]
      rw [Finset.sum_eq_single q.natDegree]
      · rw [Nat.add_sub_cancel_left, ← leadingCoeff]
      · intro i _ hne
        by_cases hgt : q.natDegree < i
        · rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
        · have hlt : i < q.natDegree := by omega
          have hqz : (Q.coeff b₀).coeff (q.natDegree + a₀ - i) = 0 := by
            by_contra hnz; exact absurd (hM_le _ _ hnz) (by omega)
          rw [hqz, mul_zero]
      · intro hab; exfalso; exact hab (Finset.mem_range.mpr (by omega))
    have hcq_ne : wCoeff (C q * Q) (q.natDegree + a₀) b₀ ≠ 0 := by
      rw [hq_c]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hqne) (mem_support_iff.mp ha')
    have hlhs0 : wCoeff (opL Q.natDegree Q + derivX Q) (q.natDegree + a₀) b₀ = 0 := by
      rw [wCoeff_add, wCoeff_opL, wCoeff_derivX]
      have hz1 : ∀ a b, M < 2 * a + b → wCoeff Q a b = 0 := fun a b h => by
        by_contra hnz; exact absurd (hM_le a b hnz) (by omega)
      have ha1 : wCoeff Q (q.natDegree + a₀ + 1) b₀ = 0 := hz1 _ _ (by omega)
      rw [ha1, zero_mul, add_zero]
      split_ifs with h1 h2
      · rw [hz1 _ _ (by omega), hz1 _ _ (by omega)]; ring
      · rw [hz1 _ _ (by omega)]; ring
      · rw [hz1 _ _ (by omega)]; ring
      · ring
    have heq0 : C q * Q = opL Q.natDegree Q + derivX Q := by linear_combination -hid'
    exact hcq_ne (by rw [heq0]; exact hlhs0)
  let q₀ : C₀ := q.coeff 0
  have hqeq : q = C q₀ := eq_C_of_natDegree_eq_zero hqdeg
  rw [hqeq] at hid'
  -- Step 2: Top homogeneous part gives n = 2*k and wPart M Q = C (monomial r c) * (X^2 - C X)^k
  have htop : opL Q.natDegree (wPart M Q) = 0 := by
    rw [← wPart_opL_succ, hid', sub_eq_add_neg, wPart_add, wPart_neg, wPart_C_C,
      wPart_eq_zero_of_gt hM_le (by omega : M < M + 1), wPart_derivX,
      wPart_eq_zero_of_gt hM_le (by omega : M < M + 1 + 2), derivX_zero, mul_zero, neg_zero,
      add_zero]
  rcases opL_eq_zero_form Q.natDegree (wPart M Q) hQM_ne htop with ⟨k, hnk, h, hhne, hQM_eq⟩
  have hkpos : 1 ≤ k := by omega
  have hcoeff_2k : (wPart M Q).coeff (2 * k) = h := by
    rw [hQM_eq, coeff_C_mul]
    have hpm : ((X ^ 2 - C X : Polynomial (Polynomial C₀)) ^ k).Monic := quad_monic.pow k
    have hpd : ((X ^ 2 - C X : Polynomial (Polynomial C₀)) ^ k).natDegree = 2 * k := by
      rw [quad_monic.natDegree_pow, quad_natDegree]; ring
    rw [← hpd, ← leadingCoeff, hpm.leadingCoeff, mul_one]
  rcases support_nonempty.mpr hhne with ⟨r, hr⟩
  have hM_eq : M = 2 * r + 2 * k := by
    have hnz : wCoeff (wPart M Q) r (2 * k) ≠ 0 := by
      change ((wPart M Q).coeff (2 * k)).coeff r ≠ 0
      rw [hcoeff_2k]; exact mem_support_iff.mp hr
    rw [wCoeff_wPart] at hnz
    split_ifs at hnz with hEq
    · exact hEq.symm
    · exact absurd rfl hnz
  let c : C₀ := h.coeff r
  have hcne : c ≠ 0 := mem_support_iff.mp hr
  have hheq : h = monomial r c := by
    ext a
    rw [coeff_monomial]
    by_cases ha : a = r
    · subst ha; simp [c]
    · rw [if_neg (Ne.symm ha)]
      by_contra hnz
      have hnz' : wCoeff (wPart M Q) a (2 * k) ≠ 0 := by
        change ((wPart M Q).coeff (2 * k)).coeff a ≠ 0
        rw [hcoeff_2k]; exact hnz
      rw [wCoeff_wPart] at hnz'
      split_ifs at hnz' with hEq
      · exact ha (by omega)
      · exact hnz' rfl
  -- Step 3: q₀ = 0
  have hq0_zero : q₀ = 0 := by
    have hM1 : M = (M - 1) + 1 := by omega
    have hstep3 : opL (2 * k) (wPart (M - 1) Q) = C (C q₀) * wPart M Q := by
      rw [← hnk, ← wPart_opL_succ, ← hM1, hid', sub_eq_add_neg, wPart_add, wPart_neg,
        wPart_C_C, wPart_derivX, wPart_eq_zero_of_gt hM_le (by omega : M < M + 2),
        derivX_zero, neg_zero, add_zero]
    rw [hQM_eq] at hstep3
    have hstep3' : opL (2 * k) (wPart (M - 1) Q) =
        (X ^ 2 - C X) ^ k * (C (C q₀) * C h) := by
      rw [hstep3]; ring
    have hdvd := quad_pow_dvd_of_opL k k le_rfl (wPart (M - 1) Q) (C (C q₀) * C h) hstep3'
    have hw0 : wPart (M - 1) Q = 0 := by
      by_contra hne
      have hle1 : (wPart (M - 1) Q).natDegree ≤ 2 * k := by
        rw [← hnk]; exact natDegree_wPart_le (M - 1) Q
      have hle2 : 2 * k ≤ (wPart (M - 1) Q).natDegree := by
        have hpd : ((X ^ 2 - C X : Polynomial (Polynomial C₀)) ^ k).natDegree = 2 * k := by
          rw [quad_monic.natDegree_pow, quad_natDegree]; ring
        rw [← hpd]; exact natDegree_le_of_dvd hdvd hne
      have hdeg_eq : (wPart (M - 1) Q).natDegree = 2 * k := le_antisymm hle1 hle2
      have hlc_ne : (wPart (M - 1) Q).coeff (2 * k) ≠ 0 := by
        rw [← hdeg_eq]; exact leadingCoeff_ne_zero.mpr hne
      rcases support_nonempty.mpr hlc_ne with ⟨a, ha⟩
      have hnz : wCoeff (wPart (M - 1) Q) a (2 * k) ≠ 0 := mem_support_iff.mp ha
      rw [wCoeff_wPart] at hnz
      split_ifs at hnz with hEq
      · omega
      · exact hnz rfl
    rw [hw0] at hstep3
    have hop0 : opL (2 * k) (0 : Polynomial (Polynomial C₀)) = 0 := by simp [opL]
    rw [hop0] at hstep3
    have hprod0 : C (C q₀) * (C h * (X ^ 2 - C X) ^ k) = 0 := hstep3.symm
    have hpow_ne : (X ^ 2 - C X : Polynomial (Polynomial C₀)) ^ k ≠ 0 :=
      pow_ne_zero k quad_ne_zero
    have hCh_ne : C h ≠ (0 : Polynomial (Polynomial C₀)) := fun hz => hhne (C_eq_zero.mp hz)
    have h1 := (mul_eq_zero.mp hprod0).resolve_right (mul_ne_zero hCh_ne hpow_ne)
    exact C_eq_zero.mp (C_eq_zero.mp h1)
  rw [hq0_zero, map_zero, map_zero, zero_mul, zero_sub] at hid'
  -- Step 4: Weight M - 2 gives (k + 2 * r) * c = 0
  have hdx_top : derivX (wPart M Q) =
      (X ^ 2 - C X) ^ (k - 1) * (C h.derivative * (X ^ 2 - C X) -
        C ((k : Polynomial C₀) * h)) := by
    rw [hQM_eq, derivX_mul, derivX_C, derivX_pow, derivX_sub, derivX_C, derivative_X,
      show derivX (X ^ 2 : Polynomial (Polynomial C₀)) = 0 by
        rw [derivX_pow, derivX_X, mul_zero],
      zero_sub, C_1,
      show (k : Polynomial (Polynomial C₀)) = C (k : Polynomial C₀) by simp,
      map_mul]
    conv_lhs =>
      lhs; rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  by_cases hM2 : M = 2
  · have hr0 : r = 0 := by omega
    have hk1 : k = 1 := by omega
    have h0 := congrArg (wPart 0) hid'
    rw [wPart_opL_zero, wPart_neg, wPart_derivX, show 0 + 2 = M by omega, hdx_top, hk1,
      show 1 - 1 = 0 by omega, pow_zero, one_mul, hheq, hr0, monomial_zero_left, derivative_C,
      map_zero, zero_mul, zero_sub, neg_neg, Nat.cast_one, one_mul] at h0
    have := C_eq_zero.mp (C_eq_zero.mp h0.symm)
    exact hcne this
  · have hMge3 : 3 ≤ M := by omega
    have hstep4 := congrArg (wPart (M - 2)) hid'
    rw [show M - 2 = (M - 3) + 1 by omega, wPart_opL_succ, hnk, wPart_neg, wPart_derivX,
      show M - 3 + 1 + 2 = M by omega, hdx_top] at hstep4
    have hstep4' : opL (2 * k) (wPart (M - 3) Q) =
        (X ^ 2 - C X) ^ (k - 1) *
          (C ((k : Polynomial C₀) * h) - C h.derivative * (X ^ 2 - C X)) := by
      rw [hstep4]; ring
    rcases quad_pow_dvd_of_opL k (k - 1) (by omega) _ _ hstep4' with ⟨S, hSeq⟩
    have heq2k : 2 * k = 2 + 2 * (k - 1) := by omega
    rw [hSeq, heq2k, opL_mul_quad_pow] at hstep4'
    have hSop : opL 2 S = C ((k : Polynomial C₀) * h) - C h.derivative * (X ^ 2 - C X) :=
      mul_left_cancel₀ (pow_ne_zero (k - 1) quad_ne_zero) hstep4'
    have hSdeg : S.natDegree ≤ 1 := by
      by_cases hS0 : S = 0
      · simp [hS0]
      · have hpm : ((X ^ 2 - C X : Polynomial (Polynomial C₀)) ^ (k - 1)).Monic :=
          quad_monic.pow (k - 1)
        have hpd : ((X ^ 2 - C X : Polynomial (Polynomial C₀)) ^ (k - 1)).natDegree =
            2 * (k - 1) := by
          rw [quad_monic.natDegree_pow, quad_natDegree]; ring
        have hsum : (wPart (M - 3) Q).natDegree = 2 * (k - 1) + S.natDegree := by
          rw [hSeq, hpm.natDegree_mul' hS0, hpd]
        have hle : (wPart (M - 3) Q).natDegree ≤ 2 * k := by
          rw [← hnk]; exact natDegree_wPart_le (M - 3) Q
        have hne2 : S.natDegree ≠ 2 := by
          intro hs2
          have hdeg2k : (wPart (M - 3) Q).natDegree = 2 * k := by omega
          have hlc : (wPart (M - 3) Q).coeff (2 * k) ≠ 0 := by
            rw [← hdeg2k]; exact leadingCoeff_ne_zero.mpr (by
              rw [hSeq]; exact mul_ne_zero (pow_ne_zero _ quad_ne_zero) hS0)
          rcases support_nonempty.mpr hlc with ⟨a, ha⟩
          have hnz : wCoeff (wPart (M - 3) Q) a (2 * k) ≠ 0 := mem_support_iff.mp ha
          rw [wCoeff_wPart] at hnz
          split_ifs at hnz with hEq
          · omega
          · exact hnz rfl
        omega
    let s0 : Polynomial C₀ := S.coeff 0
    let s1 : Polynomial C₀ := S.coeff 1
    have hSform : S = C s0 + C s1 * X := by
      ext j
      match j with
      | 0 => simp [s0]
      | 1 => simp [s1]
      | j + 2 =>
        rw [coeff_eq_zero_of_natDegree_lt (by omega : S.natDegree < j + 2)]
        simp
    rw [hSform] at hSop
    have hlhs_simp : opL 2 (C s0 + C s1 * X) =
        C (X * s1) + C (2 * s0) * X + C s1 * X ^ 2 := by
      simp only [opL, derivative_add, derivative_mul, derivative_C, derivative_X, zero_add,
        zero_mul, mul_one, Nat.cast_ofNat, map_mul, map_ofNat]
      ring
    have hrhs_simp : C ((k : Polynomial C₀) * h) - C h.derivative * (X ^ 2 - C X) =
        C ((k : Polynomial C₀) * h + X * h.derivative) + C (-h.derivative) * X ^ 2 := by
      simp only [map_add, map_mul, map_neg]; ring
    rw [hlhs_simp, hrhs_simp] at hSop
    have hc2 := congrArg (fun P : Polynomial (Polynomial C₀) => P.coeff 2) hSop
    have hc0 := congrArg (fun P : Polynomial (Polynomial C₀) => P.coeff 0) hSop
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow,
      show (2 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 by omega,
      show (0 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 0 by omega,
      ite_true, ite_false, zero_add, add_zero, mul_zero, mul_one] at hc2 hc0
    have hrel : (k : Polynomial C₀) * h + 2 * X * h.derivative = 0 := by
      linear_combination -hc0 + X * hc2
    have hXh : X * h.derivative = (r : Polynomial C₀) * h := by
      rw [hheq, derivative_monomial]
      cases r with
      | zero => simp
      | succ r' =>
        rw [show r' + 1 - 1 = r' by omega]
        ext a
        rw [show ((r' + 1 : ℕ) : Polynomial C₀) * monomial (r' + 1) c =
            C ((r' + 1 : ℕ) : C₀) * monomial (r' + 1) c by simp, coeff_C_mul, coeff_monomial]
        cases a with
        | zero => simp
        | succ a' =>
          rw [coeff_X_mul, coeff_monomial]
          simp only [Nat.succ.injEq]
          split_ifs with h'
          · subst h'; push_cast; ring
          · simp
    have hfin : ((k + 2 * r : ℕ) : C₀) * c = 0 := by
      have hr' := congrArg (fun p : Polynomial C₀ => p.coeff r) hrel
      rw [show 2 * X * h.derivative = 2 * (X * h.derivative) by ring, hXh] at hr'
      have hcomb : (k : Polynomial C₀) * h + 2 * ((r : Polynomial C₀) * h) =
          C ((k + 2 * r : ℕ) : C₀) * h := by
        rw [map_natCast]; push_cast; ring
      rw [hcomb, coeff_C_mul, coeff_zero] at hr'
      exact hr'
    exact hcne ((mul_eq_zero.mp hfin).resolve_left (Nat.cast_ne_zero.mpr (by omega)))

private lemma prim_dvd_mul {p a : Polynomial C₀} {Q : Polynomial (Polynomial C₀)}
    (hprim : ∀ π : Polynomial C₀, Irreducible π → ¬ ∀ j, π ∣ Q.coeff j)
    (hdvd : ∀ j, p ∣ a * Q.coeff j) : p ∣ a := by
  classical
  have hmain : ∀ n : ℕ, ∀ p a : Polynomial C₀, p.natDegree = n →
      (∀ j, p ∣ a * Q.coeff j) → p ∣ a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p a hpn hdv
      by_cases hp0 : p = 0
      · subst hp0
        have hQne : ∃ j, Q.coeff j ≠ 0 := by
          by_contra hall
          push Not at hall
          have hX : Irreducible (X : Polynomial C₀) := Polynomial.irreducible_X
          exact hprim X hX fun j => by rw [hall j]; exact dvd_zero X
        rcases hQne with ⟨j, hj⟩
        have h0 := zero_dvd_iff.mp (hdv j)
        rw [(mul_eq_zero.mp h0).resolve_right hj]
      · by_cases hpu : IsUnit p
        · exact hpu.dvd
        · rcases WfDvdMonoid.exists_irreducible_factor hpu hp0 with ⟨π, hπirr, hπdvd⟩
          rcases hπdvd with ⟨p', rfl⟩
          have hπpr : Prime π := by
            refine ⟨hπirr.ne_zero, hπirr.not_isUnit, fun u v huv => ?_⟩
            by_cases hpu' : π ∣ u
            · exact Or.inl hpu'
            · right
              have hgu : IsUnit (EuclideanDomain.gcd π u) := by
                rcases hπirr.isUnit_or_isUnit
                  (show π = EuclideanDomain.gcd π u * (π / EuclideanDomain.gcd π u) from
                    (EuclideanDomain.mul_div_cancel' (fun hz => hπirr.ne_zero
                      (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left π u)))
                      (EuclideanDomain.gcd_dvd_left π u)).symm) with h1 | h2
                · exact h1
                · exfalso
                  rcases h2.exists_left_inv with ⟨w, hw⟩
                  have hd1 : π ∣ EuclideanDomain.gcd π u := ⟨w, by
                    have hmul := EuclideanDomain.mul_div_cancel' (fun hz => hπirr.ne_zero
                      (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left π u)))
                      (EuclideanDomain.gcd_dvd_left π u)
                    calc EuclideanDomain.gcd π u
                        = EuclideanDomain.gcd π u * (w * (π / EuclideanDomain.gcd π u)) := by
                            rw [hw, mul_one]
                      _ = (EuclideanDomain.gcd π u * (π / EuclideanDomain.gcd π u)) * w := by ring
                      _ = π * w := by rw [hmul]⟩
                  exact hpu' (hd1.trans (EuclideanDomain.gcd_dvd_right π u))
              rcases hgu.exists_left_inv with ⟨w, hw⟩
              have hbez := EuclideanDomain.gcd_eq_gcd_ab π u
              rcases huv with ⟨t, ht⟩
              refine ⟨w * (EuclideanDomain.gcdA π u * v + EuclideanDomain.gcdB π u * t), ?_⟩
              linear_combination -v * hw + w * v * hbez +
                w * EuclideanDomain.gcdB π u * ht
          have hnotall := hprim π hπirr
          push Not at hnotall
          rcases hnotall with ⟨j₀, hj₀⟩
          have hπa : π ∣ a := (hπpr.dvd_or_dvd ((dvd_mul_right π p').trans (hdv j₀))).resolve_right
            hj₀
          rcases hπa with ⟨a', rfl⟩
          have hp'ne : p' ≠ 0 := fun h => hp0 (by rw [h, mul_zero])
          have hπne : π ≠ 0 := hπirr.ne_zero
          have hπdeg : 1 ≤ π.natDegree := by
            by_contra hlt
            have h0 : π.natDegree = 0 := by omega
            have hcne : π.coeff 0 ≠ 0 := fun h => hπne (by
              rw [eq_C_of_natDegree_eq_zero h0, h, map_zero])
            have hu : IsUnit π := by
              rw [eq_C_of_natDegree_eq_zero h0]
              exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcne)
            exact hπirr.not_isUnit hu
          have hp'lt : p'.natDegree < n := by
            rw [← hpn, natDegree_mul hπne hp'ne]; omega
          have hdv' : ∀ j, p' ∣ a' * Q.coeff j := by
            intro j
            rcases hdv j with ⟨t, ht⟩
            refine ⟨t, ?_⟩
            apply mul_left_cancel₀ hπne
            linear_combination ht
          rcases ih p'.natDegree hp'lt p' a' rfl hdv' with ⟨u, rfl⟩
          exact ⟨u, by ring⟩
  exact hmain p.natDegree p a rfl hdvd

private lemma deriv_eval_bivar {K : Type*} [Field K] (L₀ : Subfield K) (x : K)
    (d : FieldDerivation K) (hL₀ : ∀ a ∈ L₀, d.toFun a = 0) (hx : d.toFun x = 1)
    (P : Polynomial (Polynomial L₀)) (v : K) :
    d.toFun ((P.map (evalSub L₀ x)).eval v) =
      ((derivX P).map (evalSub L₀ x)).eval v +
        (P.derivative.map (evalSub L₀ x)).eval v * d.toFun v := by
  have hd_sub : ∀ p : Polynomial L₀, d.toFun (evalSub L₀ x p) = evalSub L₀ x p.derivative := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp only [map_add, d.map_add, h₁, h₂]
    | monomial m a =>
      induction m with
      | zero =>
        simp only [evalSub, coe_eval₂RingHom, eval₂_monomial, Subfield.coe_subtype, pow_zero,
          mul_one, derivative_monomial, Nat.cast_zero, mul_zero, map_zero]
        exact hL₀ a.1 a.2
      | succ k ih =>
        have hstep : evalSub L₀ x (monomial (k + 1) a) = evalSub L₀ x (monomial k a) * x := by
          simp only [evalSub, coe_eval₂RingHom, eval₂_monomial, pow_succ]; ring
        rw [hstep, d.map_mul, hx, mul_one, ih]
        simp only [evalSub, coe_eval₂RingHom, eval₂_monomial, Subfield.coe_subtype,
          derivative_monomial, show k + 1 - 1 = k by omega]
        cases k with
        | zero => simp
        | succ r =>
          simp only [show r + 1 - 1 = r by omega, pow_succ]
          push_cast; ring
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    simp only [Polynomial.map_add, eval_add, derivX_add, derivative_add, d.map_add, h₁, h₂]; ring
  | monomial j p =>
    induction j with
    | zero =>
      simp only [map_monomial, eval_monomial, derivX_monomial, derivative_monomial, pow_zero,
        mul_one, Nat.cast_zero, mul_zero, map_zero]
      rw [Polynomial.map_zero, eval_zero, zero_mul, add_zero]
      exact hd_sub p
    | succ k ih =>
      have hstep : ((monomial (k + 1) p).map (evalSub L₀ x)).eval v =
          ((monomial k p).map (evalSub L₀ x)).eval v * v := by
        simp only [map_monomial, eval_monomial, pow_succ]; ring
      rw [hstep, d.map_mul, ih]
      simp only [map_monomial, eval_monomial, derivX_monomial, derivative_monomial,
        show k + 1 - 1 = k by omega]
      cases k with
      | zero =>
        simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, map_zero, zero_mul,
          add_zero, zero_add, pow_one, Nat.cast_one]
        ring
      | succ r =>
        simp only [show r + 1 - 1 = r by omega, pow_succ, map_mul, map_natCast]
        push_cast; ring

private lemma no_naively_diff_closed_trans {K : Type*} [Field K] [CharZero K]
    (x : K) (hx : ∀ p : Polynomial ℚ, p.eval₂ (Rat.castHom K) x = 0 → p = 0)
    (hndc : IsNaivelyDiffClosed K) : False := by
  classical
  rcases exists_full_deriv x hx with ⟨L₀, d, ht, hL₀, hdx, halg⟩
  rcases riccati_of_isDClosed d (hndc d) x with ⟨v, hric⟩
  have hcharL₀ : CharZero L₀ :=
    ⟨fun a b hab => by
      have h1 : (a : K) = (b : K) := by
        have h2 := congrArg L₀.subtype hab
        simpa only [map_natCast] using h2
      exact Nat.cast_injective h1⟩
  let Pdeg : ℕ → Prop := fun n =>
    ∃ Q : Polynomial (Polynomial L₀), Q ≠ 0 ∧ (Q.map (evalSub L₀ x)).eval v = 0 ∧ Q.natDegree = n
  have hex : ∃ n, Pdeg n :=
    let ⟨Q, hQne, hQev⟩ := halg v; ⟨Q.natDegree, Q, hQne, hQev, rfl⟩
  let n := Nat.find hex
  have hmin_n : ∀ Q : Polynomial (Polynomial L₀), Q ≠ 0 →
      (Q.map (evalSub L₀ x)).eval v = 0 → n ≤ Q.natDegree :=
    fun Q hQne hQev => Nat.find_min' hex ⟨Q, hQne, hQev, rfl⟩
  let Pldeg : ℕ → Prop := fun m =>
    ∃ Q : Polynomial (Polynomial L₀), Q ≠ 0 ∧ (Q.map (evalSub L₀ x)).eval v = 0 ∧
      Q.natDegree = n ∧ Q.leadingCoeff.natDegree = m
  have hex_l : ∃ m, Pldeg m :=
    let ⟨Q, hQne, hQev, hQn⟩ := Nat.find_spec hex
    ⟨Q.leadingCoeff.natDegree, Q, hQne, hQev, hQn, rfl⟩
  rcases Nat.find_spec hex_l with ⟨Q, hQne, hQev, hQn, hQl⟩
  have hmin_l : ∀ Q' : Polynomial (Polynomial L₀), Q' ≠ 0 →
      (Q'.map (evalSub L₀ x)).eval v = 0 → Q'.natDegree = n →
      Q.leadingCoeff.natDegree ≤ Q'.leadingCoeff.natDegree := by
    intro Q' hQ'ne hQ'ev hQ'n
    rw [hQl]
    exact Nat.find_min' hex_l ⟨Q', hQ'ne, hQ'ev, hQ'n, rfl⟩
  have hn_pos : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    rw [hn0] at hQn
    rw [eq_C_of_natDegree_eq_zero hQn] at hQne hQev
    simp only [map_C, eval_C] at hQev
    exact hQne (by rw [isTransOver_inj L₀ x ht _ hQev, map_zero])
  have hprim : ∀ π : Polynomial L₀, Irreducible π → ¬ ∀ j, π ∣ Q.coeff j := by
    intro π hπ hall
    let Q' : Polynomial (Polynomial L₀) :=
      ∑ j ∈ Q.support, monomial j (Classical.choose (hall j))
    have hQQ' : Q = C π * Q' := by
      ext j
      rw [coeff_C_mul, finsetSum_coeff]
      by_cases hj : j ∈ Q.support
      · rw [Finset.sum_eq_single j]
        · simp [← Classical.choose_spec (hall j)]
        · intro k _ hk; simp [coeff_monomial, hk]
        · intro hab; exact absurd hj hab
      · rw [Finset.sum_eq_zero]
        · simp only [mem_support_iff, not_not] at hj; simp [hj]
        · intro k hk; simp [coeff_monomial, show k ≠ j from fun h => hj (h ▸ hk)]
    have hQ'ne : Q' ≠ 0 := fun hz => hQne (by rw [hQQ', hz, mul_zero])
    have hπne : π ≠ 0 := hπ.ne_zero
    have hπev_ne : evalSub L₀ x π ≠ 0 := fun hz => hπne (isTransOver_inj L₀ x ht _ hz)
    have hQ'ev : (Q'.map (evalSub L₀ x)).eval v = 0 := by
      have he := congrArg (fun R : Polynomial (Polynomial L₀) => (R.map (evalSub L₀ x)).eval v) hQQ'
      simp only [Polynomial.map_mul, map_C, eval_mul, eval_C, hQev] at he
      exact (mul_eq_zero.mp he.symm).resolve_left hπev_ne
    have hQ'n : Q'.natDegree = n := by
      rw [← hQn, hQQ', natDegree_C_mul hπne]
    have hlc : Q.leadingCoeff = π * Q'.leadingCoeff := by
      rw [leadingCoeff, hQn, ← hQ'n, hQQ', coeff_C_mul, ← leadingCoeff]
    have hπdeg : 1 ≤ π.natDegree := by
      by_contra hlt
      have h0 : π.natDegree = 0 := by omega
      have hcne : π.coeff 0 ≠ 0 := fun h => hπne (by
        rw [eq_C_of_natDegree_eq_zero h0, h, map_zero])
      exact hπ.not_isUnit (by
        rw [eq_C_of_natDegree_eq_zero h0]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcne))
    have hlt := hmin_l Q' hQ'ne hQ'ev hQ'n
    rw [hlc, natDegree_mul hπne (leadingCoeff_ne_zero.mpr hQ'ne)] at hlt
    omega
  let R : Polynomial (Polynomial L₀) :=
    derivX Q + (C X - X ^ 2) * Q.derivative + C (n : Polynomial L₀) * X * Q
  have hRev : (R.map (evalSub L₀ x)).eval v = 0 := by
    have hd0 := congrArg d.toFun hQev
    rw [deriv_zero, deriv_eval_bivar L₀ x d hL₀ hdx Q v] at hd0
    have hdv : d.toFun v = x - v ^ 2 := by linear_combination hric
    rw [hdv] at hd0
    simp only [R, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_C, map_X,
      Polynomial.map_pow, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_pow, evalSub_X,
      hQev, mul_zero, add_zero]
    linear_combination hd0
  have hRdeg : R.natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    have hdx_j : (derivX Q).coeff j = 0 := by
      rw [coeff_derivX, coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j),
        derivative_zero]
    have hXQ_j : (C X * Q.derivative).coeff j = 0 := by
      rw [coeff_C_mul, coeff_derivative,
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j + 1), zero_mul, mul_zero]
    by_cases hj1 : j = n + 1
    · subst hj1
      simp only [R, sub_mul, coeff_add, coeff_sub, hdx_j, hXQ_j, zero_add, zero_sub]
      rw [coeff_X_pow_mul', if_pos (by omega), show n + 1 - 2 = n - 1 by omega,
        coeff_derivative, show n - 1 + 1 = n by omega,
        show (((n - 1 : ℕ) : Polynomial L₀) + 1) = (n : Polynomial L₀) by
          rw [← Nat.cast_succ]; exact congrArg (Nat.cast : ℕ → Polynomial L₀) (by omega),
        mul_assoc, coeff_C_mul, coeff_X_mul]
      ring
    · have hgt : n + 1 < j := by omega
      simp only [R, sub_mul, coeff_add, coeff_sub, hdx_j, hXQ_j, zero_add, zero_sub]
      have h1 : (X ^ 2 * Q.derivative).coeff j = 0 := by
        rw [coeff_X_pow_mul', if_pos (by omega), coeff_derivative,
          coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j - 2 + 1), zero_mul]
      have h2 : (C (n : Polynomial L₀) * X * Q).coeff j = 0 := by
        rw [mul_assoc, coeff_C_mul, show j = (j - 1) + 1 by omega, coeff_X_mul,
          coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j - 1), mul_zero]
      rw [h1, h2, neg_zero, add_zero]
  let cₙ : Polynomial L₀ := Q.leadingCoeff
  let a : Polynomial L₀ := R.coeff n
  let S : Polynomial (Polynomial L₀) := C cₙ * R - C a * Q
  have hSev : (S.map (evalSub L₀ x)).eval v = 0 := by
    simp only [S, Polynomial.map_sub, Polynomial.map_mul, map_C, eval_sub, eval_mul, eval_C,
      hRev, hQev, mul_zero, sub_zero]
  have hS0 : S = 0 := by
    by_contra hSne
    have hSlt : S.natDegree < n := by
      have hSle : S.natDegree ≤ n := by
        refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
        simp only [S, coeff_sub, coeff_C_mul]
        rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < j),
          coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j), mul_zero, mul_zero, sub_zero]
      have hSne_n : S.natDegree ≠ n := by
        intro hSn
        have hc : S.coeff n = 0 := by
          simp only [S, coeff_sub, coeff_C_mul, a, cₙ, leadingCoeff, hQn]
          ring
        exact leadingCoeff_ne_zero.mpr hSne (by rw [leadingCoeff, hSn, hc])
      omega
    exact absurd (hmin_n S hSne hSev) (by omega)
  have hrel : C cₙ * R = C a * Q := sub_eq_zero.mp hS0
  have hdvd : cₙ ∣ a := prim_dvd_mul hprim fun j => ⟨R.coeff j, by
    have hc := congrArg (fun P : Polynomial (Polynomial L₀) => P.coeff j) hrel
    simp only [coeff_C_mul] at hc
    exact hc.symm⟩
  rcases hdvd with ⟨q, hq⟩
  have hcn_ne : C cₙ ≠ (0 : Polynomial (Polynomial L₀)) :=
    fun hz => leadingCoeff_ne_zero.mpr hQne (C_eq_zero.mp hz)
  have hid : R = C q * Q := by
    apply mul_left_cancel₀ hcn_ne
    rw [hrel, hq, map_mul, mul_assoc]
  have hid' : derivX Q + (C X - X ^ 2) * Q.derivative +
      C (Q.natDegree : Polynomial L₀) * X * Q = C q * Q := by
    rw [hQn]; exact hid
  rw [← hQn] at hn_pos
  exact @no_riccati_poly L₀ _ hcharL₀ Q hQne hn_pos q hid'

end AiryNoAlg

private lemma not_main.{u, v} : ¬ (type_of% @OMA.S_mo_229807.main.{u, v}) := by
  intro h
  let F0 := FractionRing (Polynomial ℚ)
  let F := ULift.{u} F0
  have hcharF0 : CharZero F0 := ⟨fun a b hab => by
    have h1 : algebraMap (Polynomial ℚ) F0 (a : Polynomial ℚ) =
        algebraMap (Polynomial ℚ) F0 (b : Polynomial ℚ) := by simpa only [map_natCast] using hab
    exact Nat.cast_injective (IsFractionRing.injective (Polynomial ℚ) F0 h1)⟩
  have hcharF : CharZero F := ⟨fun a b hab => by
    have h1 : (a : F0) = (b : F0) := congrArg ULift.down hab
    exact hcharF0.cast_injective h1⟩
  have hres := @h F inferInstance hcharF
  rcases hres with ⟨K, hFK, ⟨φ⟩, hndc⟩
  let ι : Polynomial ℚ →+* F0 := algebraMap (Polynomial ℚ) F0
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℚ) F0
  let x₀ : F := ULift.up (ι X)
  let x : K := φ x₀
  have hcharK : CharZero K := by
    refine ⟨fun a b hab => ?_⟩
    have h1 : φ (a : F) = φ (b : F) := by rw [map_natCast, map_natCast]; exact hab
    exact hcharF.cast_injective (φ.injective h1)
  have hx : ∀ p : Polynomial ℚ, p.eval₂ (Rat.castHom K) x = 0 → p = 0 := by
    intro p hp
    have hhom : φ.comp (RingHom.comp (ULift.ringEquiv.symm.toRingHom) ι) =
        Polynomial.eval₂RingHom (Rat.castHom K) x := by
      ext1
      · ext q; simp
      · change φ (ULift.up (ι X)) = Polynomial.eval₂ (Rat.castHom K) x X
        rw [eval₂_X]
    have h0 : φ (ULift.up (ι p)) = 0 := by
      change (φ.comp (RingHom.comp ULift.ringEquiv.symm.toRingHom ι)) p = 0
      rw [hhom]
      exact hp
    have h1 : ULift.up (ι p) = (0 : F) := φ.injective (by rw [h0, map_zero])
    have h2 : ι p = 0 := congrArg ULift.down h1
    exact hι_inj (by rw [h2, map_zero])
  exact @no_naively_diff_closed_trans K hFK hcharK x hx hndc

end MO229807Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229807.main) :=
  MO229807Proof.not_main
