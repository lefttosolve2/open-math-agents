import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3_H2_R1

-- Credit: @Cameron64
-- The source comments below credit the previously verified sieve and Mertens estimates.

/-! # A sharp upper bound for primes in shifted intervals

The shift is an arbitrary natural number. The length threshold depends only on the positive
slack above the constant two. The sifted progressions estimate and its Selberg foundations
below are reused from the cited Lean proof. The final theorems adapt its cumulative argument.
-/

-- Credit: @ennui2342, HilbertDB and Steven Enamakel (@senamakel), as recorded in the source.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/86a447fb90aaa53bfb1ac825dc2c21107802a467/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L4-L1175 (via LTS Wiki)
namespace LegendreWorkflow.ShiftedBT

section

open scoped Classical
open Finset

namespace HilbertDB.BrunTitchmarsh

variable {ι : Type*} [DecidableEq ι]
/-- The Selberg function `h(p) = g(p)/(1 - g(p))` attached to a local density `g`. -/
noncomputable def hFun (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

/-- Selberg's normaliser `G = Σ_{S ∈ D} Π_{p ∈ S} h(p)` for a support family `D`. -/
noncomputable def selbergG (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

/-- The optimal Selberg weights
`λ_S = (-1)^{|S|} (Π_{p∈S} g(p)⁻¹) G⁻¹ Σ_{T ∈ D, S ⊆ T} Π_{p∈T} h(p)`. -/
noncomputable def selbergWeight (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

/-- Inclusion-exclusion over an interval `[U, T]` of the subset lattice. -/
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset, mem_coe] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun p hp => hFun_pos hg0 hg1 (hS hp)

/-- `G ≥ 1`, since the empty set contributes `1`. -/
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D := by
  unfold selbergG
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (prod_hFun_pos hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold selbergWeight
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / selbergG g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

/-- The diagonalising variables `y_U = Σ_{S ∈ D, U ⊆ S} λ_S g(S)` of the Selberg weights. -/
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0 := by
  set G := selbergG g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have e1 : ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, selbergWeight_mul_prod hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, sum_interval_neg_one_pow hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (hFun g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold hFun; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

/-- The Selberg quadratic form evaluated at the optimal weights equals `1 / G`. -/
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D := by
  set G := selbergG g D with hG
  set a : Finset ι → ℝ := fun S => selbergWeight g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [prod_union_eq hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w] <;> ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0 :=
    selbergY hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, hFun g p) / G ^ 2 else 0 := by
    intro U hU
    split_ifs with hUD
    · have hpos := prod_hFun_pos hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

/-- The optimal Selberg weights satisfy `|λ_S| ≤ 1`. -/
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1 := by
  set G := selbergG g D with hG
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (prod_hFun_pos hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have habs : |selbergWeight g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold selbergWeight
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G),
      abs_of_nonneg (sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1))]
    ring
  rw [habs, div_le_one (by linarith)]
  have key : ∀ T ∈ D.filter (fun T => S ⊆ T),
      (∏ p ∈ S, (g p)⁻¹) * hp T = ∑ W ∈ S.powerset, hp (W ∪ (T \ S)) := by
    intro T hT
    have hST := (mem_filter.mp hT).2
    have h1 : hp T = hp S * hp (T \ S) := by
      simp only [hp]; rw [mul_comm, prod_sdiff hST]
    have h2 : (∏ p ∈ S, (g p)⁻¹) * hp S = ∏ p ∈ S, (1 + hFun g p) := by
      simp only [hp]; rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have a := hg0 p (hSQ h); have b := hg1 p (hSQ h)
      have c : 1 - g p ≠ 0 := by linarith
      unfold hFun; field_simp; ring
    rw [h1, ← mul_assoc, h2, prod_one_add, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    simp only [hp]
    rw [prod_union]
    exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
  rw [mul_sum, sum_congr rfl key, sum_comm, ← sum_product']
  rw [← sum_image (s := S.powerset ×ˢ D.filter (fun T => S ⊆ T)) (g := fun x => x.1 ∪ (x.2 \ S))
    (f := hp)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro U hU
      simp only [mem_image, mem_product, mem_powerset, mem_filter] at hU
      obtain ⟨⟨W, T⟩, ⟨hW, hT, _⟩, rfl⟩ := hU
      exact hdown T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
    · intro U hU _
      exact hnn U (hDQ U hU)
  · intro x hx y hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter] at hx hy
    simp only at hxy
    have e1 : x.1 = (x.1 ∪ (x.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hx.1]
    have e2 : y.1 = (y.1 ∪ (y.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hy.1]
    have f1 : x.2 = S ∪ (x.1 ∪ (x.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hx.1, union_sdiff_of_subset hx.2.2]
    have f2 : y.2 = S ∪ (y.1 ∪ (y.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hy.1, union_sdiff_of_subset hy.2.2]
    exact Prod.ext (by rw [e1, e2, hxy]) (by rw [f1, f2, hxy])

theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1 := by
  have hG1 : 1 ≤ selbergG g D := one_le_selbergG hg0 hg1 hDQ hemp
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / selbergG g D * selbergG g D = 1
  field_simp

/-- **Selberg's upper-bound sieve, abstract form.**

`A` is a finite family of objects, `E a` is the set of primes dividing `a`, `Q` is the finite
set of sieving primes, and `D` is any down-closed family of subsets of `Q` containing `∅` (the
support of the Selberg weights; for the classical sieve, the sets of primes with product `< z`).
If for every `S ⊆ Q` the number of `a` divisible by all of `S` is `X * Π_{p∈S} g p + r S`, with
`0 < g p < 1`, then the number of `a` free of all primes of `Q` is at most
`X / G + Σ_{S₁, S₂ ∈ D} |r (S₁ ∪ S₂)|`, where `G = selbergG g D`. -/
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
  set lam := selbergWeight g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0, Ne.symm hS0]
      have e1 : lam ∅ = 1 := selbergWeight_empty hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  have step4 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂)
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have a1 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₁
    have a2 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₂
    calc lam S₁ * lam S₂ * r (S₁ ∪ S₂) ≤ |lam S₁ * lam S₂ * r (S₁ ∪ S₂)| := le_abs_self _
      _ = |lam S₁| * |lam S₂| * |r (S₁ ∪ S₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r (S₁ ∪ S₂)| := by gcongr
      _ = _ := by ring
  rw [selberg_mainTerm hg0 hg1 hDQ hdown hemp] at step3
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
      rw [mul_one_div]; linarith

end Abstract
/-! ## Counting residue conditions -/


theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

/-- Counting a periodic set in an initial segment: if `P` is `m`-periodic with `K` solutions
in `[0, m)`, then the number of solutions in `[0, N)` is `N K / m` up to an error of at most `K`. -/
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, count_periodic_mul P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]


theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

/-- Chinese remainder count: if each condition `C p` is `p`-periodic, the number of residues
modulo `Π_{p∈S} p` satisfying all of them is `Π_{p∈S} ω(p)`. -/
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, 0 < q := fun q hq => hS q (mem_insert_of_mem hq)
    have hSc' : (S : Set ℕ).Pairwise Nat.Coprime := hSc.mono (by simp)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => hS' q hq
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      hSc (by simp) (by simp [hq]) (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, card_filter_range_mul (fun r => ∀ q ∈ insert p S, C q r) hp, ← ih hS' hSc']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert card_filter_range_shift (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2 <;> (ext; simp)
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

/-- The number `ω(p)` of residues `r ∈ [0, p)` that are removed by the local condition `C p`. -/
noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

/-- The classical Selberg support: sets of primes from `Q` whose product is `< z`. -/
noncomputable def levelFamily (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

/-- The number of `n < N` meeting every condition `C p`, `p ∈ S`, is `N Π_{p∈S} ω(p)/p` up to an
error of at most `Π_{p∈S} ω(p)`. -/
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => hS p hp
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := card_filter_range_periodic (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := card_filter_range_prod C hper S hS hSc
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

/-- **Selberg's sieve for residue conditions.** For each prime `p ∈ Q` let `C p` be a
`p`-periodic condition on `ℕ` holding for `ω(p)` residues, with `0 < ω(p) < p`. Then the number
of `n < N` satisfying no condition `C p`, `p ∈ Q`, is at most
`N / G + Σ_{S₁,S₂ ∈ D} Π_{p ∈ S₁ ∪ S₂} ω(p)`, with `G = selbergG (ω/p) D`, for any down-closed
support family `D ∋ ∅` of subsets of `Q`. -/
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omega C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast hQ p hp)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast hQ p hp
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := selberg_sieve_abstract (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n
      simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := card_residue_error C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp))
      (hQc.mono (by exact_mod_cast hSQ)) N
    simp only [r]; rw [hc]
    exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n
    simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  exact k2

theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q :=
  fun S hS => mem_powerset.mp (mem_filter.mp hS).1

theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z := by
  intro S hS T hT
  simp only [levelFamily, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => hQ p (hS.1 hp)

theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z := by
  simp only [levelFamily, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

/-- Distinct subsets of a pairwise coprime family of numbers `≥ 2` have distinct products. -/
theorem prod_injOn {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ Q) (h : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T := by
  have key : ∀ {S T : Finset ℕ}, S ⊆ Q → T ⊆ Q → ∏ p ∈ S, p = ∏ p ∈ T, p → S ⊆ T := by
    intro S T hS hT h p hp
    by_contra hpT
    have hdvd : p ∣ ∏ q ∈ T, q := h ▸ dvd_prod_of_mem (fun i : ℕ => i) hp
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
      hQc (hS hp) (hT hq) (fun e => hpT (e ▸ hq))
    have := Nat.Coprime.eq_one_of_dvd hcop hdvd
    have := hQ2 p (hS hp)
    omega
  exact Subset.antisymm (key hS hT h) (key hT hS h.symm)

theorem card_levelFamily_le {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime) (z : ℕ) :
    (levelFamily Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := levelFamily Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS hT
      exact prod_injOn hQ2 hQc hS.1 hT.1 h)
  simpa using this

/-- `selbergG` only depends on `g` on the primes of `Q`. -/
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D := by
  unfold selbergG hFun
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]

/-! ## Selberg's G ≥ log z for the one-dimensional prime sieve -/

theorem hFun_inv_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold hFun
  apply div_nonneg (by positivity)
  rw [sub_nonneg, div_le_one (by linarith)]; linarith

/-- Truncated geometric series: `Σ_{1 ≤ k < K} p^{-k} ≤ 1/(p-1) = h(p)`. -/
theorem geom_le_hFun {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Ico 1 K, (1 / (p : ℝ)) ^ k ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have := geom_sum_Ico_le_of_lt_one (m := 1) (n := K) (x := 1 / (p : ℝ)) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith)
  simpa [hFun] using this

/-- For a set `S` of primes, the `m < z` with prime support exactly `S` contribute at most
`Π_{p∈S} 1/(p-1)` to the harmonic sum. -/
theorem sum_fiber_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    ∑ m ∈ (Ico 1 z).filter (fun m => m.primeFactors = S), 1 / (m : ℝ)
      ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  set F := (Ico 1 z).filter (fun m => m.primeFactors = S)
  set φ : ℕ → ((a : ℕ) → a ∈ S → ℕ) := fun m => fun p _ => m.factorization p
  have hF : ∀ m ∈ F, m ≠ 0 ∧ m < z ∧ m.primeFactors = S := by
    intro m hm
    simp only [F, mem_filter, mem_Ico] at hm
    exact ⟨by omega, hm.1.2, hm.2⟩
  have hinj : Set.InjOn φ F := by
    intro m hm m' hm' h
    obtain ⟨h0, -, hpf⟩ := hF m hm
    obtain ⟨h0', -, hpf'⟩ := hF m' hm'
    refine Nat.eq_of_factorization_eq h0 h0' fun p => ?_
    by_cases hp : p ∈ S
    · exact congrFun (congrFun h p) hp
    · have a : p ∉ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
      have b : p ∉ m'.factorization.support := by rw [Nat.support_factorization, hpf']; exact hp
      rw [Finsupp.notMem_support_iff.mp a, Finsupp.notMem_support_iff.mp b]
  have himg : F.image φ ⊆ S.pi (fun _ => Ico 1 z) := by
    intro f hf
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hf
    obtain ⟨h0, hz, hpf⟩ := hF m hm
    rw [mem_pi]
    intro p hp
    simp only [φ, mem_Ico]
    have hp' : p ∈ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp'),
      (Nat.factorization_lt p h0).trans hz⟩
  have hterm : ∀ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) = 1 / (m : ℝ) := by
    intro m hm
    obtain ⟨h0, -, hpf⟩ := hF m hm
    simp only [φ]
    rw [prod_attach S (fun p => (1 / (p : ℝ)) ^ m.factorization p)]
    have e : (m : ℝ) = ∏ p ∈ S, (p : ℝ) ^ m.factorization p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization h0]
      rw [hpf]; push_cast; rfl
    rw [e]; simp only [div_pow, one_pow]; rw [prod_div_distrib, prod_const_one]
  have hnn : ∀ f ∈ S.pi (fun _ => Ico 1 z),
      0 ≤ ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) := fun f _ =>
    prod_nonneg fun x _ => by positivity
  calc ∑ m ∈ F, 1 / (m : ℝ)
      = ∑ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) :=
        (sum_congr rfl hterm).symm
    _ = ∑ f ∈ F.image φ, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        (sum_image (f := fun f => ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2)) hinj).symm
    _ ≤ ∑ f ∈ S.pi (fun _ => Ico 1 z), ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        sum_le_sum_of_subset_of_nonneg himg fun f hf _ => hnn f hf
    _ = ∏ p ∈ S, ∑ k ∈ Ico 1 z, (1 / (p : ℝ)) ^ k :=
        (prod_sum S (fun _ => Ico 1 z) (fun p k => (1 / (p : ℝ)) ^ k)).symm
    _ ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p :=
        prod_le_prod (fun p _ => sum_nonneg fun k _ => by positivity)
          (fun p hp => geom_le_hFun (hS p hp).two_le z)

/-- **Selberg's `G` dominates the harmonic sum** (one-dimensional prime case). If `Q` is a set
of primes containing every prime `< z`, then with `g(p) = 1/p`,
`Σ_{1 ≤ m < z} 1/m ≤ G = Σ_{S ⊆ Q, Π S < z} Π_{p∈S} 1/(p-1)`. -/
theorem harmonic_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    ∑ m ∈ Ico 1 z, 1 / (m : ℝ) ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) := by
  have hmaps : ∀ m ∈ Ico 1 z, m.primeFactors ∈ levelFamily Q z := by
    intro m hm
    rw [mem_Ico] at hm
    have h0 : m ≠ 0 := by omega
    simp only [levelFamily, mem_filter, mem_powerset]
    refine ⟨fun p hp => ?_, ?_⟩
    · have hpp := Nat.prime_of_mem_primeFactors hp
      exact hQz p hpp (lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        hm.2)
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)) hm.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  unfold selbergG
  refine sum_le_sum fun S hS => ?_
  have hSQ : S ⊆ Q := mem_powerset.mp (mem_filter.mp hS).1
  exact sum_fiber_le_prod S (fun p hp => hQ p (hSQ hp)) z

/-- `log z ≤ Σ_{1 ≤ m < z} 1/m` for `z ≥ 1`. -/
theorem log_le_sum_Ico_inv (z : ℕ) (hz : 1 ≤ z) :
    Real.log z ≤ ∑ m ∈ Ico 1 z, 1 / (m : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, z = n + 1 := ⟨z - 1, by omega⟩
  have h := log_add_one_le_harmonic n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have e : Ico 1 (n + 1) = Icc 1 n := by ext; simp [mem_Ico, mem_Icc]
  rw [e]; simpa using h

/-- **`G ≥ log z`** for the one-dimensional prime sieve: `Q` a set of primes containing all
primes `< z`, `g(p) = 1/p`, support `levelFamily Q z`. -/
theorem log_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hz : 1 ≤ z) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    Real.log z ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
  (log_le_sum_Ico_inv z hz).trans (harmonic_le_selbergG Q hQ z hQz)

/-! ## Removing the primes dividing `q` from `G` -/

theorem selbergG_le_prod_mul (z q : ℕ) (hq : q ≠ 0) :
    selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily ((range z).filter Nat.Prime) z)
      ≤ (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) := by
  set g : ℕ → ℝ := fun p : ℕ => 1 / (p : ℝ)
  set P := q.primeFactors
  set LF := levelFamily ((range z).filter Nat.Prime) z
  set LFq := levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z
  set H : Finset ℕ → ℝ := fun S => ∏ p ∈ S, hFun g p
  have hH : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 0 ≤ H S := fun S hS =>
    prod_nonneg fun p hp => hFun_inv_nonneg (hS p hp).two_le
  set ψ : Finset ℕ → Finset ℕ × Finset ℕ := fun S => (S ∩ P, S \ P)
  have hinj : Set.InjOn ψ LF := by
    intro S _ T _ h
    simp only [ψ, Prod.mk.injEq] at h
    rw [← sdiff_union_inter S P, ← sdiff_union_inter T P, h.1, h.2]
  have himg : LF.image ψ ⊆ P.powerset ×ˢ LFq := by
    intro x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    simp only [LF, levelFamily, mem_filter, mem_powerset] at hS
    simp only [ψ, mem_product, mem_powerset, LFq, levelFamily, mem_filter]
    refine ⟨inter_subset_right, ?_, ?_⟩
    · intro p hp
      rw [mem_sdiff] at hp
      have h1 := hS.1 hp.1
      rw [mem_filter] at h1 ⊢
      exact ⟨h1.1, h1.2, fun hd => hp.2 (Nat.mem_primeFactors.mpr ⟨h1.2, hd, hq⟩)⟩
    · refine lt_of_le_of_lt ?_ hS.2
      exact prod_le_prod_of_subset_of_one_le' sdiff_subset
        fun p hp _ => (mem_filter.mp (hS.1 hp)).2.one_lt.le
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hLFq : ∀ S ∈ LFq, ∀ p ∈ S, p.Prime := fun S hS p hp => by
    simp only [LFq, levelFamily, mem_filter, mem_powerset] at hS
    exact (mem_filter.mp (hS.1 hp)).2.1
  calc selbergG g LF = ∑ S ∈ LF, H (ψ S).1 * H (ψ S).2 := by
        unfold selbergG; refine sum_congr rfl fun S _ => ?_
        simp only [H, ψ]; rw [prod_inter_mul_prod_sdiff]
    _ = ∑ x ∈ LF.image ψ, H x.1 * H x.2 :=
        (sum_image (f := fun x => H x.1 * H x.2) hinj).symm
    _ ≤ ∑ x ∈ P.powerset ×ˢ LFq, H x.1 * H x.2 :=
        sum_le_sum_of_subset_of_nonneg himg fun x hx _ =>
          mul_nonneg (hH _ fun p hp => hPp p (mem_powerset.mp (mem_product.mp hx).1 hp))
            (hH _ (hLFq _ (mem_product.mp hx).2))
    _ = (∑ A ∈ P.powerset, H A) * ∑ B ∈ LFq, H B := by rw [sum_product, sum_mul_sum]
    _ = _ := by rw [prod_one_add]; rfl

/-- `φ(q)/q = Π_{p ∣ q} (1 - 1/p)` and `Π_{p∣q} (1 + h(p)) · φ(q)/q = 1` for `h(p) = 1/(p-1)`. -/
theorem prod_one_add_hFun_mul_totient (q : ℕ) (hq : q ≠ 0) :
    (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) * ((Nat.totient q : ℝ) / q) = 1 := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [h, mul_div_cancel_left₀ _ hq0, ← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  unfold hFun
  field_simp
  ring

/-- **Selberg's `G` for primes not dividing `q`:** `(φ(q)/q) log z ≤ G_q`, where
`G_q = Σ_{S ⊆ {p < z prime, p ∤ q}, Π S < z} Π_{p∈S} 1/(p-1)`. -/
theorem totient_mul_log_le_selbergG (z q : ℕ) (hz : 1 ≤ z) (hq : q ≠ 0) :
    (Nat.totient q : ℝ) / q * Real.log z
      ≤ selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) := by
  have hG := log_le_selbergG ((range z).filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2) z hz
    (fun p hp hpz => mem_filter.mpr ⟨mem_range.mpr hpz, hp⟩)
  have hsplit := selbergG_le_prod_mul z q hq
  have hone := prod_one_add_hFun_mul_totient q hq
  have hr : 0 ≤ (Nat.totient q : ℝ) / q := by positivity
  calc (Nat.totient q : ℝ) / q * Real.log z
      ≤ (Nat.totient q : ℝ) / q * selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter Nat.Prime) z) := mul_le_mul_of_nonneg_left hG hr
    _ ≤ (Nat.totient q : ℝ) / q * ((∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)) :=
        mul_le_mul_of_nonneg_left hsplit hr
    _ = _ := by rw [← mul_assoc, mul_comm ((Nat.totient q : ℝ) / q), hone, one_mul]

end HilbertDB.BrunTitchmarsh

end

section BTSharp

open scoped Classical
open Finset HilbertDB.BrunTitchmarsh

namespace BTSharp

/-- Selberg's sieve at level `z` with one excluded class per prime: remainder `≤ z²`. -/
theorem selberg_residue_level_one (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω : ∀ p ∈ Q, omega C p = 1) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 2 := by
  have hQ : ∀ p ∈ Q, 0 < p := fun p hp => by have := hQ2 p hp; omega
  have hω0 : ∀ p ∈ Q, 0 < omega C p := fun p hp => by rw [hω p hp]; omega
  have hω1 : ∀ p ∈ Q, omega C p < p := fun p hp => by rw [hω p hp]; have := hQ2 p hp; omega
  have key := selberg_residue N Q hQ hQc C hper hω0 hω1 (levelFamily Q z) levelFamily_subset
    (levelFamily_down hQ) (empty_mem_levelFamily hz)
  refine key.trans (add_le_add le_rfl ?_)
  have hterm : ∀ S₁ ∈ levelFamily Q z, ∀ S₂ ∈ levelFamily Q z,
      ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) = 1 := by
    intro S₁ h₁ S₂ h₂
    apply prod_eq_one
    intro p hp
    have hpQ : p ∈ Q := union_subset (levelFamily_subset S₁ h₁) (levelFamily_subset S₂ h₂) hp
    rw [hω p hpQ]; simp
  calc ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
      = ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, (1 : ℝ) :=
        sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
    _ = ((levelFamily Q z).card : ℝ) ^ 2 := by simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 := by
        have h1 : ((levelFamily Q z).card : ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ2 hQc z
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2

/-- Selberg sieve on `r + q j` with remainder `z²`. -/
theorem sifted_count_sharp (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ N / selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) + (z : ℝ) ^ 2 := by
  set Q := (range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)
  have hQ2 : ∀ p ∈ Q, 2 ≤ p := fun p hp => (mem_filter.mp hp).2.1.two_le
  have hQc : (Q : Set ℕ).Pairwise Nat.Coprime := fun p hp p' hp' hne =>
    (Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hp').2.1).mpr hne
  set C : ℕ → ℕ → Prop := fun ℓ j => ℓ ∣ r + q * j
  have hper : ∀ ℓ n, C ℓ n ↔ C ℓ (n % ℓ) := by
    intro ℓ n
    simp only [C]
    have e : r + q * n = (r + q * (n % ℓ)) + ℓ * (q * (n / ℓ)) := by
      conv_lhs => rw [← Nat.mod_add_div n ℓ]
      ring
    rw [e]
    exact Nat.dvd_add_left (dvd_mul_right _ _)
  have hω : ∀ ℓ ∈ Q, omega C ℓ = 1 := by
    intro ℓ hℓ
    have hℓp := (mem_filter.mp hℓ).2.1
    have hcop : Nat.Coprime q ℓ :=
      ((Nat.Prime.coprime_iff_not_dvd hℓp).mpr (mem_filter.mp hℓ).2.2).symm
    have hP : ∀ n, ℓ ∣ n ↔ ℓ ∣ n % ℓ := fun n => (Nat.dvd_mod_iff (dvd_refl ℓ)).symm
    have := card_filter_range_shift (fun t => ℓ ∣ t) hℓp.pos hcop hP r
    unfold omega
    simp only [C]
    rw [this]
    have e : (range ℓ).filter (fun t => ℓ ∣ t) = {0} := by
      ext t
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact Nat.eq_zero_of_dvd_of_lt h2 h1
      · rintro rfl; exact ⟨hℓp.pos, dvd_zero ℓ⟩
    rw [e, card_singleton]
  have key := selberg_residue_level_one N z hz Q hQ2 hQc C hper hω
  have hG : selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z)
      = selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
    selbergG_congr levelFamily_subset fun p hp => by rw [hω p hp]; simp
  rw [hG] at key
  refine le_trans ?_ key
  have hsub : (range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)
      ⊆ (range N).filter (fun n => ∀ p ∈ Q, ¬ C p n) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨hj.1, fun ℓ hℓ hd => ?_⟩
    have hℓp := (mem_filter.mp hℓ).2.1
    have hℓz := mem_range.mp (mem_filter.mp hℓ).1
    rcases hj.2.1.eq_one_or_self_of_dvd ℓ hd with h | h
    · exact hℓp.one_lt.ne' h
    · omega
  have hcR : (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  refine le_of_le_of_eq hcR ?_
  congr 2
  ext n; simp only [mem_filter]

/-- **Interval Brun–Titchmarsh (sieve form).** Primes `p ≡ a (mod q)` in `(X, X + Y]`. -/
theorem primes_AP_interval (X Y q a z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((Ioc X (X + Y)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ z + ((Y / q : ℕ) + 2 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z) + (z : ℝ) ^ 2 := by
  set r := a % q + q * (X / q)
  set A := (Ioc X (X + Y)).filter (fun p => p.Prime ∧ p % q = a % q)
  set B := (range (Y / q + 2)).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)
  have hsub : A ⊆ (range z).filter Nat.Prime ∪ B.image (fun j => r + q * j) := by
    intro p hp
    simp only [A, mem_filter, mem_Ioc] at hp
    rw [mem_union]
    by_cases hpz : p < z
    · left; exact mem_filter.mpr ⟨mem_range.mpr hpz, hp.2.1⟩
    · right
      have hpq : a % q + q * (p / q) = p := by rw [← hp.2.2]; exact Nat.mod_add_div p q
      have hXp : X / q ≤ p / q := Nat.div_le_div_right hp.1.1.le
      have hpY : p / q ≤ X / q + Y / q + 1 := by
        have := Nat.add_div_le_div_add_div_add_one X Y q
        exact (Nat.div_le_div_right hp.1.2).trans (by omega)
      have e : r + q * (p / q - X / q) = p := by
        have h2 : q * (X / q) + q * (p / q - X / q) = q * (p / q) := by
          rw [← mul_add, Nat.add_sub_cancel' hXp]
        simp only [r]; rw [add_assoc, h2, hpq]
      refine mem_image.mpr ⟨p / q - X / q, ?_, e⟩
      simp only [B, mem_filter, mem_range, e]
      exact ⟨by omega, hp.2.1, by omega⟩
  have hcard : (A.card : ℝ) ≤ z + B.card := by
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : ((range z).filter Nat.Prime).card ≤ z := (card_filter_le _ _).trans (card_range z).le
    have h3 := card_image_le (s := B) (f := fun j => r + q * j)
    have : A.card ≤ z + B.card := by omega
    exact_mod_cast this
  have hB := sifted_count_sharp r q (Y / q + 2) z hq hz
  have hGq := totient_mul_log_le_selbergG z q (by omega) (by omega)
  have hlog : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  have hpos : 0 < (Nat.totient q : ℝ) / q * Real.log z := by
    have : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have hdiv : ((Y / q + 2 : ℕ) : ℝ) / selbergG (fun p : ℕ => 1 / (p : ℝ))
        (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)
      ≤ ((Y / q : ℕ) + 2 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z) := by
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) hpos hGq
  linarith
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/86a447fb90aaa53bfb1ac825dc2c21107802a467/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L1197-L1230 (via LTS Wiki)
/-- Real-variable core of the cumulative bound. -/
theorem bt_core (θ η s q φ Lz Ls N z : ℝ) (hθ : 0 < θ) (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hηθ : η ≤ θ / 48) (hs : 24 / θ ≤ s) (hs2 : 2 ≤ s) (hLs : 0 < Ls) (hφ : 0 < φ) (hφq : φ ≤ q)
    (hLz : (1 / 2 - 2 * η) * Ls ≤ Lz) (hN : N ≤ s) (hN0 : 0 ≤ N)
    (hsmall : z + z ^ 2 ≤ θ / 3 * s / Ls) :
    z + (N + 2) / (φ / q * Lz) + z ^ 2 ≤ (2 + θ) * (s * q) / (φ * Ls) := by
  have hq0 : 0 < q := lt_of_lt_of_le hφ hφq
  have hc : 0 < 1 / 2 - 2 * η := by linarith
  have hd : 0 < φ / q * ((1 / 2 - 2 * η) * Ls) := by positivity
  have hne : 1 / 2 - 2 * η ≠ 0 := hc.ne'
  have hne' : 1 - η * 4 ≠ 0 := by intro h; linarith
  have hne'' : 1 - 4 * η ≠ 0 := by intro h; linarith
  have h1 : (N + 2) / (φ / q * Lz) ≤ (s + 2) / (φ / q * ((1 / 2 - 2 * η) * Ls)) :=
    div_le_div₀ (by linarith) (by linarith) hd (mul_le_mul_of_nonneg_left hLz (by positivity))
  have key : s + 2 ≤ (2 + 2 * θ / 3) * s * (1 / 2 - 2 * η) := by
    have : 1 + θ / 12 ≤ (2 + 2 * θ / 3) * (1 / 2 - 2 * η) := by nlinarith
    have h24 : 2 ≤ θ / 12 * s := by
      have := (div_le_iff₀ hθ).mp hs; linarith
    nlinarith
  have h2 : (s + 2) / (φ / q * ((1 / 2 - 2 * η) * Ls)) ≤ (2 + 2 * θ / 3) * (s * q) / (φ * Ls) := by
    rw [div_le_div_iff₀ hd (by positivity)]
    have hqq : q * (φ / q) = φ := by field_simp
    have e : (2 + 2 * θ / 3) * (s * q) * (φ / q * ((1 / 2 - 2 * η) * Ls)) =
        ((2 + 2 * θ / 3) * s * (1 / 2 - 2 * η)) * Ls * (q * (φ / q)) := by ring
    rw [e, hqq]
    have := mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ φ * Ls)
    nlinarith [this]
  have h3 : θ / 3 * s / Ls ≤ θ / 3 * (s * q) / (φ * Ls) := by
    have e : θ / 3 * (s * q) / (φ * Ls) = θ / 3 * s / Ls * (q / φ) := by field_simp; try ring
    rw [e]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hφ).mpr hφq)
  have e3 : (2 + θ) * (s * q) / (φ * Ls) =
      θ / 3 * (s * q) / (φ * Ls) + (2 + 2 * θ / 3) * (s * q) / (φ * Ls) := by ring
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/86a447fb90aaa53bfb1ac825dc2c21107802a467/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L1232-L1307 (via LTS Wiki)
-- Adapted by adding an arbitrary shift to the sieve interval.
/-- Uniform Brun–Titchmarsh bound on primes in a shifted arithmetic progression. -/
theorem primes_AP_interval_eventually (θ : ℝ) (hθ : 0 < θ) :
    ∃ S₀ : ℝ, 1 < S₀ ∧ ∀ q b : ℕ, 1 ≤ q → ∀ t : ℝ, S₀ ≤ t / q → ∀ X : ℕ,
      ((((Ioc X (X + ⌊t⌋₊)).filter (fun p => p.Prime ∧ p % q = b % q)).card : ℕ) : ℝ)
        ≤ (2 + θ) * t / ((Nat.totient q : ℝ) * Real.log (t / q)) := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / 8) (θ / 48) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min (by norm_num) (by linarith)
  have hη8 : η ≤ 1 / 8 := by rw [hη]; exact min_le_left _ _
  have hηθ : η ≤ θ / 48 := by rw [hη]; exact min_le_right _ _
  have hA : 0 < 1 / 2 - η := by linarith
  have e1 : ∀ᶠ s : ℝ in Filter.atTop, Real.log s ≤ θ / 6 * s ^ (2 * η) := by
    have := (isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < 2 * η)).def
      (by linarith : (0 : ℝ) < θ / 6)
    filter_upwards [this, Filter.eventually_ge_atTop (1 : ℝ)] with s hs hs1
    have h0 : 0 ≤ Real.log s := Real.log_nonneg hs1
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hs
    exact hs
  have e2 : ∀ᶠ s : ℝ in Filter.atTop, Real.log 2 ≤ η * Real.log s := by
    have := Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2 / η)
    filter_upwards [this] with s hs
    rw [div_le_iff₀ hη0] at hs; linarith
  have e3 : ∀ᶠ s : ℝ in Filter.atTop, (3 : ℝ) ≤ s ^ (1 / 2 - η) :=
    (tendsto_rpow_atTop hA).eventually_ge_atTop 3
  obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp ((((e1.and e2).and e3).and
    (Filter.eventually_ge_atTop (24 / θ))).and (Filter.eventually_ge_atTop 2))
  refine ⟨max S₁ 2, by have := le_max_right S₁ 2; linarith, fun q b hq t ht X => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = t / q := ⟨_, rfl⟩
  rw [← hs] at ht ⊢
  obtain ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩ := hS₁ s (le_trans (le_max_left _ _) ht)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hs0 : 0 < s := by linarith
  have hts : t = s * q := by rw [hs]; field_simp
  have ht0 : 0 < t := by rw [hts]; positivity
  have hls : 0 < Real.log s := Real.log_pos (by linarith)
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  -- the level `z`
  obtain ⟨x, hx⟩ : ∃ x, x = s ^ (1 / 2 - η) := ⟨_, rfl⟩
  rw [← hx] at f3
  obtain ⟨z, hz⟩ : ∃ z, z = ⌊x⌋₊ := ⟨_, rfl⟩
  have hz3 : (3 : ℝ) ≤ z := by
    have := Nat.le_floor (show ((3 : ℕ) : ℝ) ≤ x by norm_num; linarith)
    rw [hz]; exact_mod_cast this
  have hz2 : 2 ≤ z := by exact_mod_cast (show (2 : ℝ) ≤ z by linarith)
  have hzx : (z : ℝ) ≤ x := by rw [hz]; exact Nat.floor_le (by linarith)
  have hxz : x / 2 ≤ z := by
    have := Nat.lt_floor_add_one x
    rw [hz]; linarith
  have hlz : (1 / 2 - 2 * η) * Real.log s ≤ Real.log z := by
    have h1 : Real.log (x / 2) ≤ Real.log z := Real.log_le_log (by linarith) hxz
    rw [Real.log_div (by linarith) (by norm_num), hx, Real.log_rpow hs0] at h1
    nlinarith
  -- the sieve bound
  have hBT := primes_AP_interval X ⌊t⌋₊ q b z hq hz2
  have hdivs : ((⌊t⌋₊ / q : ℕ) : ℝ) ≤ s := by
    calc ((⌊t⌋₊ / q : ℕ) : ℝ) ≤ (⌊t⌋₊ : ℝ) / q := Nat.cast_div_le
      _ ≤ t / q := by gcongr; exact Nat.floor_le ht0.le
      _ = s := hs.symm
  have hz2x : (z : ℝ) ^ 2 ≤ s ^ (1 - 2 * η) := by
    calc (z : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hzx 2
      _ = s ^ (1 - 2 * η) := by
        rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num; ring_nf
  have hzz : (z : ℝ) ≤ (z : ℝ) ^ 2 := by nlinarith
  have hsmall : (z : ℝ) + (z : ℝ) ^ 2 ≤ θ / 3 * s / Real.log s := by
    have hss : s ^ (1 - 2 * η) * s ^ (2 * η) = s := by
      rw [← Real.rpow_add hs0]; simp
    have h1 : 2 * s ^ (1 - 2 * η) * Real.log s ≤ θ / 3 * s := by
      calc 2 * s ^ (1 - 2 * η) * Real.log s ≤ 2 * s ^ (1 - 2 * η) * (θ / 6 * s ^ (2 * η)) :=
            mul_le_mul_of_nonneg_left f1 (by positivity)
        _ = θ / 3 * (s ^ (1 - 2 * η) * s ^ (2 * η)) := by ring
        _ = θ / 3 * s := by rw [hss]
    rw [le_div_iff₀ hls]
    nlinarith
  have := bt_core θ η s q (Nat.totient q) (Real.log z) (Real.log s) ((⌊t⌋₊ / q : ℕ) : ℝ) z hθ
    hη0 hη8 hηθ f4 f5 hls hφ hφq hlz hdivs (Nat.cast_nonneg _) hsmall
  refine (hBT.trans this).trans (le_of_eq ?_)
  rw [hts]
end BTSharp

end BTSharp

/-- Every sufficiently long natural interval satisfies the bound for every shift. -/
theorem primes_interval_eventually (θ : ℝ) (hθ : 0 < θ) :
    ∃ S₀ : ℝ, 1 < S₀ ∧ ∀ t : ℝ, S₀ ≤ t → ∀ X : ℕ,
      ((((Finset.Ioc X (X + ⌊t⌋₊)).filter Nat.Prime).card : ℕ) : ℝ)
        ≤ (2 + θ) * t / Real.log t := by
  obtain ⟨S₀, hS₀, h⟩ := BTSharp.primes_AP_interval_eventually θ hθ
  refine ⟨S₀, hS₀, fun t ht X => ?_⟩
  simpa [Nat.mod_one] using h 1 0 (by decide) t (by simpa using ht) X

end LegendreWorkflow.ShiftedBT

namespace LegendreWorkflow.ShiftedBT

/-- A uniform bound for the cofactor prime count after dividing an interval by `p`.
The threshold depends only on the slack above two and applies to every starting point. -/
theorem quotient_interval_eventually (θ : ℝ) (hθ : 0 < θ) :
    ∃ V : ℝ, 1 < V ∧ ∀ a n p : ℕ, V ≤ (n : ℝ) / p →
      (((Finset.Ioc (a / p) ((a + n) / p)).filter Nat.Prime).card : ℝ) ≤
        (2 + θ) * ((n : ℝ) / p) / Real.log ((n : ℝ) / p) := by
  obtain ⟨S, hS, hs⟩ := primes_interval_eventually (θ / 2) (half_pos hθ)
  refine ⟨max (max S 2) ((4 + θ) / θ),
    hS.trans_le ((le_max_left S 2).trans (le_max_left _ _)), ?_⟩
  intro a n p h
  let v := (n : ℝ) / p
  change max (max S 2) ((4 + θ) / θ) ≤ v at h
  have hs' : S ≤ v := (le_max_left S 2).trans ((le_max_left _ _).trans h)
  have hv : 2 ≤ v := (le_max_right S 2).trans ((le_max_left _ _).trans h)
  have he : 4 + θ ≤ v * θ :=
    (div_le_iff₀ hθ).mp ((le_max_right _ _).trans h)
  have hfloor : ⌊v + 1⌋₊ = n / p + 1 := by
    rw [Nat.floor_add_one (by linarith : 0 ≤ v)]
    dsimp [v]
    rw [Nat.floor_div_natCast, Nat.floor_natCast]
  have hsub :
      ((Finset.Ioc (a / p) ((a + n) / p)).filter Nat.Prime) ⊆
      ((Finset.Ioc (a / p) (a / p + ⌊v + 1⌋₊)).filter Nat.Prime) := by
    intro k hk
    obtain ⟨hkI, hkP⟩ := Finset.mem_filter.mp hk
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hkI
    have hd := Nat.add_div_le_div_add_div_add_one a n p
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hl, by omega⟩, hkP⟩
  have hlog : 0 < Real.log v := Real.log_pos (by linarith)
  calc
    _ ≤ (((Finset.Ioc (a / p) (a / p + ⌊v + 1⌋₊)).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ (2 + θ / 2) * (v + 1) / Real.log (v + 1) :=
      hs (v + 1) (by linarith) _
    _ ≤ (2 + θ / 2) * (v + 1) / Real.log v :=
      div_le_div_of_nonneg_left (by positivity) hlog
        (Real.log_le_log (by linarith) (by linarith))
    _ ≤ (2 + θ) * v / Real.log v :=
      div_le_div_of_nonneg_right (by nlinarith) hlog.le

end LegendreWorkflow.ShiftedBT

namespace LegendreWorkflow.ShiftedBT
open Finset

private theorem card_primes_Ioc {a b : ℕ} (hab : a ≤ b) :
    ((Ioc a b).filter Nat.Prime).card = b.primeCounting - a.primeCounting := by
  have e : (Ioc a b).filter Nat.Prime = b.primesLE \ a.primesLE := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_sdiff, Nat.mem_primesLE]
    by_cases h : m.Prime
    · simp [h]
      omega
    · simp [h]
  have hs : a.primesLE ⊆ b.primesLE := fun _ h =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp h).1.trans hab, (Nat.mem_primesLE.mp h).2⟩
  rw [e, card_sdiff_of_subset hs, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

/-- The pointwise cofactor bound on the entire small-factor range of R3.H2. -/
theorem low_prime_window_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ p : ℕ, p ^ 10 ≤ n ^ 7 →
      (((((n ^ 2 + n) / p).primeCounting - ((n ^ 2) / p).primeCounting : ℕ)) : ℝ) ≤
        (2001 / 1000 : ℝ) * n / (p * Real.log ((n : ℝ) / p)) := by
  obtain ⟨V, _, hB⟩ := quotient_interval_eventually (1 / 1000) (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt V
  filter_upwards [Filter.eventually_ge_atTop (max 1 (K ^ 10))] with n hn
  intro p hp
  by_cases hzero : p = 0
  · subst p
    simp
  have hpos : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hnpos : 0 < n := (le_max_left 1 (K ^ 10)).trans hn
  have hpowers : (K * p) ^ 10 ≤ n ^ 10 := calc
    (K * p) ^ 10 = K ^ 10 * p ^ 10 := mul_pow _ _ _
    _ ≤ n * n ^ 7 := Nat.mul_le_mul ((le_max_right _ _).trans hn) hp
    _ = n ^ 8 := by ring
    _ ≤ n ^ 10 := Nat.pow_le_pow_right hnpos (by decide)
  have hprod : K * p ≤ n := (Nat.pow_le_pow_iff_left (by decide : (10 : ℕ) ≠ 0)).mp hpowers
  have hm : (K : ℝ) * (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hprod
  have hwindow := hB (n ^ 2) n p (hK.le.trans ((le_div_iff₀ hpos).mpr hm))
  rw [card_primes_Ioc (Nat.div_le_div_right (Nat.le_add_right _ _))] at hwindow
  calc
    _ ≤ _ := hwindow
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

end LegendreWorkflow.ShiftedBT

/-! # An eight-bin upper bound for the small-prime-factor contribution to Legendre R3.H2

The public estimate is `LegendreWorkflow.small_factor_grid_eventually`. It converts an
individual short-interval bound into a joint estimate with coefficient 0.3118.
The files of Left to Solve are distributed under Apache License 2.0.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/86a447fb90aaa53bfb1ac825dc2c21107802a467/proofs/Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @carterleffen. These results control reciprocal prime mass in a fixed exponent interval.

namespace Erdos687H2.Mertens
open Finset Real

lemma log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

lemma log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith

lemma summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

lemma sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

lemma sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

lemma sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

lemma primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

noncomputable def CM : ℝ := Real.log 4 + 1 + primePowerConst

lemma CM_pos : 0 < CM := by
  have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 := primePowerConst_nonneg
  unfold CM
  linarith

lemma abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ CM := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold CM; constructor <;> linarith

lemma primesLE_eq_range_filter (N : ℕ) :
    Nat.primesLE N = (Finset.range (N + 1)).filter Nat.Prime := by
  ext p
  simp [Nat.mem_primesLE]

lemma sum_Ioc_sub_prev (g : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, (g n - g (n - 1)) = g B - g A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    ring


lemma abel_error_sum_le {E f : ℕ → ℝ} {C : ℝ} {A B : ℕ} (hAB : A ≤ B)
    (hE : ∀ n, A ≤ n → n ≤ B → |E n| ≤ C)
    (hf_nn : ∀ n, A ≤ n → n ≤ B → 0 ≤ f n)
    (hf_anti : ∀ n, A ≤ n → n < B → f (n + 1) ≤ f n) :
    ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * C * f A := by
  have htel : ∀ m, A ≤ m →
      ∑ n ∈ Finset.Ioc A m, (E n - E (n - 1)) * f n =
        E m * f m - E A * f A + ∑ n ∈ Finset.Ico A m, E n * (f n - f (n + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ j hj ihj =>
      have hIoc : Finset.Ioc A (j + 1) = insert (j + 1) (Finset.Ioc A j) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hIco : Finset.Ico A (j + 1) = insert j (Finset.Ico A j) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), hIco, Finset.sum_insert (by simp), ihj]
      simp only [Nat.add_sub_cancel]
      ring
  rw [htel B hAB]
  have hsum_le : ∑ n ∈ Finset.Ico A B, E n * (f n - f (n + 1)) ≤
      ∑ n ∈ Finset.Ico A B, C * (f n - f (n + 1)) := by
    apply Finset.sum_le_sum
    intro n hn
    have hn' := mem_Ico.mp hn
    have hdiff : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hf_anti n hn'.1 hn'.2)
    have hEn : E n ≤ C := (abs_le.mp (hE n hn'.1 hn'.2.le)).2
    exact mul_le_mul_of_nonneg_right hEn hdiff
  have htelesc : ∑ n ∈ Finset.Ico A B, C * (f n - f (n + 1)) = C * (f A - f B) := by
    rw [← Finset.mul_sum]
    congr 1
    have hsub : ∀ m, A ≤ m → ∑ n ∈ Finset.Ico A m, (f n - f (n + 1)) = f A - f m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hj ihj =>
        have hIco : Finset.Ico A (j + 1) = insert j (Finset.Ico A j) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ihj]
        ring
    exact hsub B hAB
  have h1 : E B * f B ≤ C * f B :=
    mul_le_mul_of_nonneg_right (abs_le.mp (hE B hAB le_rfl)).2 (hf_nn B hAB le_rfl)
  have h2 : -E A * f A ≤ C * f A := by
    have := (abs_le.mp (hE A le_rfl hAB)).1
    have := hf_nn A le_rfl hAB
    nlinarith
  linarith

lemma sum_primes_Ioc_weighted_eq {f : ℕ → ℝ} {A B : ℕ} :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p =
      ∑ n ∈ Finset.Ioc A B,
        ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
         (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
  have hstep : Nat.primesLE n =
      if n.Prime then insert n (Nat.primesLE (n - 1)) else Nat.primesLE (n - 1) := by
    ext p
    split_ifs with hp
    · simp only [Nat.mem_primesLE, mem_insert]
      constructor
      · rintro ⟨hpn, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hpp⟩
      · rintro (rfl | ⟨hpn, hpp⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, hpp⟩
    · simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hpn, hpp⟩
        refine ⟨?_, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact absurd hpp hp
        · omega
      · rintro ⟨hpn, hpp⟩
        exact ⟨by omega, hpp⟩
  rw [hstep]
  split_ifs with hp
  · have hnot : n ∉ Nat.primesLE (n - 1) := by
      rw [Nat.mem_primesLE]; omega
    rw [Finset.sum_insert hnot, add_sub_cancel_right]
  · simp


lemma sum_inv_p_Ioc_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      Real.log (Real.log B / Real.log A) + 2 * CM / Real.log A := by
  let f : ℕ → ℝ := fun n => 1 / Real.log n
  let E : ℕ → ℝ := fun n => (∑ p ∈ Nat.primesLE n, Real.log p / p) - Real.log n
  have hrewrite : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hlp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
    dsimp [f]
    field_simp
  rw [hrewrite, sum_primes_Ioc_weighted_eq]
  have hsplit : ∑ n ∈ Finset.Ioc A B,
      ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
        (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n =
      (∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n) +
      (∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [E]
    ring
  rw [hsplit]
  have hmain : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
      Real.log (Real.log B / Real.log A) := by
    have hle : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
        ∑ n ∈ Finset.Ioc A B, (Real.log (Real.log n) - Real.log (Real.log (n - 1 : ℕ))) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnA : A < n := (mem_Ioc.mp hn).1
      have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
      have hl1 : 0 < Real.log (n - 1 : ℕ) := Real.log_pos (by linarith)
      have hl2 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hrat_pos : 0 < Real.log n / Real.log (n - 1 : ℕ) := div_pos hl2 hl1
      have h1 : 1 - (Real.log n / Real.log (n - 1 : ℕ))⁻¹ ≤
          Real.log (Real.log n / Real.log (n - 1 : ℕ)) := by
        have h := Real.add_one_le_exp (-Real.log (Real.log n / Real.log (n - 1 : ℕ)))
        rw [Real.exp_neg, Real.exp_log hrat_pos] at h
        linarith
      rw [Real.log_div hl2.ne' hl1.ne'] at h1
      dsimp [f]
      have heq : (Real.log n - Real.log (n - 1 : ℕ)) * (1 / Real.log n) =
          1 - (Real.log n / Real.log (n - 1 : ℕ))⁻¹ := by
        field_simp
      rwa [heq]
    have htel := sum_Ioc_sub_prev (fun n => Real.log (Real.log (n : ℝ))) hAB
    have hlA : 0 < Real.log A := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
    have hlB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
    rw [Real.log_div hlB.ne' hlA.ne']
    exact hle.trans_eq htel
  have herr : ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * CM / Real.log A := by
    have h1 := abel_error_sum_le (E := E) (f := f) (C := CM) hAB
      (fun n _ _ => abs_sum_log_div_sub_log_le_nat n)
      (fun n hn _ => by
        dsimp [f]
        have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        positivity)
      (fun n hn _ => by
        dsimp [f]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (hA.trans hn)
        have hl1 : 0 < Real.log n := Real.log_pos (by linarith)
        have hle : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
        exact div_le_div_of_nonneg_left zero_le_one hl1 hle)
    have heq : 2 * CM * f A = 2 * CM / Real.log A := by dsimp [f]; ring
    linarith
  linarith

lemma log_floor_rpow_ge {w u : ℝ} (hw : 4 ≤ w) (hu : 1 ≤ u) :
    u * Real.log w - 2 / w ^ u ≤ Real.log ((⌊w ^ u⌋₊ : ℕ) : ℝ) := by
  have hwpos : 0 < w := by linarith
  have hwu : 4 ≤ w ^ u := by
    calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hw (by norm_num)
      _ ≤ w ^ u := Real.rpow_le_rpow_of_exponent_le (by linarith) hu
  have hwu_pos : 0 < w ^ u := by linarith
  have hpos : 0 < 1 - (w ^ u)⁻¹ := by
    have : (w ^ u)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hwu
    linarith
  have hA_gt : w ^ u - 1 < (⌊w ^ u⌋₊ : ℝ) := Nat.sub_one_lt_floor (w ^ u)
  have hA_ge_mul : w ^ u * (1 - (w ^ u)⁻¹) ≤ (⌊w ^ u⌋₊ : ℝ) := by
    have : w ^ u * (1 - (w ^ u)⁻¹) = w ^ u - 1 := by field_simp
    linarith
  have hlog_mul : Real.log (w ^ u) + Real.log (1 - (w ^ u)⁻¹) ≤ Real.log (⌊w ^ u⌋₊ : ℝ) := by
    rw [← Real.log_mul hwu_pos.ne' hpos.ne']
    exact Real.log_le_log (mul_pos hwu_pos hpos) hA_ge_mul
  have hlog_rpow : Real.log (w ^ u) = u * Real.log w := Real.log_rpow hwpos u
  have hlog_sub : -(2 / w ^ u) ≤ Real.log (1 - (w ^ u)⁻¹) := by
    have h2 := Real.add_one_le_exp (-Real.log (1 - (w ^ u)⁻¹))
    rw [Real.exp_neg, Real.exp_log hpos] at h2
    have h3 : (1 - (w ^ u)⁻¹)⁻¹ ≤ 1 + 2 / w ^ u := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      have h4 : (1 + 2 / w ^ u) * (1 - (w ^ u)⁻¹) = 1 + (w ^ u - 2) / (w ^ u) ^ 2 := by
        field_simp; ring
      rw [h4]
      have : 0 ≤ (w ^ u - 2) / (w ^ u) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
      linarith
    linarith
  linarith


lemma sum_inv_p_e_le {w u₁ u₂ : ℝ} (hw : 4 ≤ w) (hu₁ : 1 ≤ u₁) (hu12 : u₁ ≤ u₂)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ u₁ < Real.log p / Real.log w ∧ Real.log p / Real.log w ≤ u₂) :
    ∑ p ∈ S, (p : ℝ)⁻¹ ≤
      (u₂ - u₁) / u₁ + (4 * CM + 2) / (u₁ * Real.log w) := by
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlw1 : 1 ≤ Real.log w := by
    have h1 : Real.exp 1 ≤ w := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hwpos : 0 < w := by linarith
  have hwu1 : 4 ≤ w ^ u₁ := by
    calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hw (by norm_num)
      _ ≤ w ^ u₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) hu₁
  let A : ℕ := ⌊w ^ u₁⌋₊
  let B : ℕ := ⌊w ^ u₂⌋₊
  have hA3 : 3 ≤ A := by have : 4 ≤ A := Nat.le_floor hwu1; omega
  have hAB : A ≤ B := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) hu12)
  have hsub : S ⊆ (Finset.Ioc A B).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := hS p hp
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hgt : w ^ u₁ < (p : ℝ) := by
      rw [← Real.exp_log hppos, Real.rpow_def_of_pos hwpos]
      apply Real.exp_lt_exp.mpr
      have := (lt_div_iff₀ hlw).mp hlo
      linarith
    have hle : (p : ℝ) ≤ w ^ u₂ := by
      rw [← Real.exp_log hppos, Real.rpow_def_of_pos hwpos]
      apply Real.exp_le_exp.mpr
      have := (div_le_iff₀ hlw).mp hhi
      linarith
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hgt, Nat.le_floor hle⟩, hpp⟩
  have hsum_le : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hm := sum_inv_p_Ioc_le (by omega : 2 ≤ A) hAB
  have hlogA_ge : u₁ * Real.log w - 2 / w ^ u₁ ≤ Real.log (A : ℝ) := log_floor_rpow_ge hw hu₁
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlogA_half : u₁ * Real.log w / 2 ≤ Real.log (A : ℝ) := by
    have : 2 / w ^ u₁ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hlogB_le : Real.log (B : ℝ) ≤ u₂ * Real.log w := by
    have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    have hBle : (B : ℝ) ≤ w ^ u₂ := Nat.floor_le (by positivity)
    calc Real.log (B : ℝ) ≤ Real.log (w ^ u₂) := Real.log_le_log hBpos hBle
      _ = u₂ * Real.log w := Real.log_rpow hwpos u₂
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hu2_pos : 0 < u₂ := by linarith
  have hlog_term : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
      (u₂ - u₁) / u₁ + 2 / (u₁ * Real.log w) := by
    have hrat_pos : 0 < Real.log (B : ℝ) / Real.log (A : ℝ) := div_pos hlogB_pos hlogA_pos
    have hle1 : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
        Real.log (u₂ / u₁) + Real.log (u₁ * Real.log w / Real.log (A : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log hrat_pos
      have heq : u₂ / u₁ * (u₁ * Real.log w / Real.log (A : ℝ)) = u₂ * Real.log w / Real.log (A : ℝ) := by
        have : u₁ ≠ 0 := by linarith
        field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right hlogB_le hlogA_pos.le
    have hlog_u : Real.log (u₂ / u₁) ≤ (u₂ - u₁) / u₁ := by
      have h := Real.log_le_sub_one_of_pos (show 0 < u₂ / u₁ by positivity)
      have heq : u₂ / u₁ - 1 = (u₂ - u₁) / u₁ := by
        have : u₁ ≠ 0 := by linarith
        field_simp
      linarith
    have hlog_err : Real.log (u₁ * Real.log w / Real.log (A : ℝ)) ≤ 2 / (u₁ * Real.log w) := by
      have h := Real.log_le_sub_one_of_pos (show 0 < u₁ * Real.log w / Real.log (A : ℝ) by positivity)
      have heq : u₁ * Real.log w / Real.log (A : ℝ) - 1 =
          (u₁ * Real.log w - Real.log (A : ℝ)) / Real.log (A : ℝ) := by
        field_simp
      rw [heq] at h
      have hbd : (u₁ * Real.log w - Real.log (A : ℝ)) / Real.log (A : ℝ) ≤ 2 / (u₁ * Real.log w) := by
        by_cases hnn : 0 ≤ u₁ * Real.log w - Real.log (A : ℝ)
        · calc (u₁ * Real.log w - Real.log (A : ℝ)) / Real.log (A : ℝ)
              ≤ (2 / w ^ u₁) / Real.log (A : ℝ) := div_le_div_of_nonneg_right (by linarith) hlogA_pos.le
            _ ≤ (2 / w ^ u₁) / (u₁ * Real.log w / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hlogA_half
            _ = 4 / (w ^ u₁ * (u₁ * Real.log w)) := by field_simp; ring
            _ ≤ 4 / (4 * (u₁ * Real.log w)) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
            _ = 1 / (u₁ * Real.log w) := by ring
            _ ≤ 2 / (u₁ * Real.log w) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnn) hlogA_pos.le).trans (by positivity)
      linarith
    linarith
  have herr_term : 2 * CM / Real.log (A : ℝ) ≤ 4 * CM / (u₁ * Real.log w) := by
    have hpos_cm : 0 ≤ CM := CM_pos.le
    calc 2 * CM / Real.log (A : ℝ)
        ≤ 2 * CM / (u₁ * Real.log w / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogA_half
      _ = 4 * CM / (u₁ * Real.log w) := by ring
  have hadd : (4 * CM + 2) / (u₁ * Real.log w) =
      2 / (u₁ * Real.log w) + 4 * CM / (u₁ * Real.log w) := by ring
  linarith

end Erdos687H2.Mertens


namespace LegendreWorkflow
open Finset Real

private lemma eight_bin_constant :
    ∑ i ∈ range 8, (2001/1000 : ℝ) * 240 / (79 - i) * ((1001/1000) / (160 + i))
      ≤ 3118/10000 := by
  norm_num [sum_range_succ]

/-- The eight-bin estimate is uniform in the sparse subset of admissible primes.
The variable F can be specialized to the R3 prime-counting difference. -/
theorem small_factor_grid {n : ℕ} (hn : 3 ≤ n)
    (hw : 4 ≤ exp (log n / 240))
    (hM : 1000 * (4 * Erdos687H2.Mertens.CM + 2) ≤ log n / 240)
    (S : Finset ℕ) (F : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime ∧ n ^ 2 < p ^ 3 ∧ p ^ 10 ≤ n ^ 7)
    (hBT : ∀ p ∈ S, F p ≤ (2001/1000 : ℝ) * n / (p * log ((n : ℝ) / p))) :
    ∑ p ∈ S, F p ≤ (3118/10000 : ℝ) * (n / log n) := by
  classical
  let w := exp (log n / 240)
  let e (p : ℕ) := log p / log w
  let idx (p : ℕ) := ⌈e p⌉₊ - 161
  let bins (i : ℕ) := S.filter (fun p => idx p = i)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnlog : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
  have hwlog : log w = log n / 240 := Real.log_exp _
  have hlw : 0 < log w := by rw [hwlog]; positivity
  have hnorm : 0 ≤ (n:ℝ) / log n := by positivity
  have exp_range {p : ℕ} (hp : p ∈ S) : 160 < e p ∧ e p ≤ 168 := by
    obtain ⟨hprime, hlo, hhi⟩ := hS p hp
    have hppos : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
    have l : log ((n:ℝ)^2) < log ((p:ℝ)^3) := log_lt_log (by positivity) (by exact_mod_cast hlo)
    have r : log ((p:ℝ)^10) ≤ log ((n:ℝ)^7) := log_le_log (by positivity) (by exact_mod_cast hhi)
    simp only [Real.log_pow] at l r
    norm_num at l r
    exact ⟨(lt_div_iff₀ hlw).mpr (by linarith), (div_le_iff₀ hlw).mpr (by linarith)⟩
  have hidx (p : ℕ) (hp : p ∈ S) : idx p ∈ range 8 := by
    have : ⌈e p⌉₊ ≤ 168 := Nat.ceil_le.mpr (by simpa using (exp_range hp).2)
    simp only [idx, mem_range]
    omega
  have exp_bin {i p : ℕ} (hp : p ∈ bins i) :
      (160 : ℝ) + i < e p ∧ e p ≤ 161 + i := by
    obtain ⟨hps, hi⟩ := mem_filter.mp hp
    have lo : 160 < ⌈e p⌉₊ := Nat.lt_ceil.mpr (by simpa using (exp_range hps).1)
    change ⌈e p⌉₊ - 161 = i at hi
    have eq : ⌈e p⌉₊ = 161 + i := by omega
    have hl : (160 + i : ℕ) < ⌈e p⌉₊ := by omega
    constructor
    · exact_mod_cast Nat.lt_ceil.mp hl
    · simpa only [eq, Nat.cast_add, Nat.cast_ofNat] using Nat.le_ceil (e p)
  have per_bin (i : ℕ) (hi : i ∈ range 8) :
      ∑ p ∈ bins i, F p ≤ (n / log n) *
        ((2001/1000 : ℝ) * 240 / (79 - i) * ((1001/1000) / (160 + i))) := by
    have hi7 : (i:ℝ) ≤ 7 := by exact_mod_cast (by have := mem_range.mp hi; omega : i ≤ 7)
    have hl : 0 < 160 + (i:ℝ) := by positivity
    have hr : 0 < 79 - (i:ℝ) := by linarith
    have mass := Erdos687H2.Mertens.sum_inv_p_e_le (w := w)
      (u₁ := 160 + i) (u₂ := 161 + i) hw (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith) (bins i)
      (fun p hp => ⟨(hS p (mem_filter.mp hp).1).1, exp_bin hp⟩)
    have hm : ∑ p ∈ bins i, (p:ℝ)⁻¹ ≤ (1001/1000) / (160 + i) := by
      apply mass.trans
      rw [show (161 + (i:ℝ)) - (160 + i) = 1 by ring]
      rw [hwlog] at *
      field_simp [hl.ne', hnlog.ne']
      nlinarith
    let K := (n / log n) * ((2001/1000 : ℝ) * 240 / (79 - i))
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have majorant (p : ℕ) (hp : p ∈ bins i) : F p ≤ K * (p:ℝ)⁻¹ := by
      have hps := (mem_filter.mp hp).1
      have hppos : 0 < (p:ℝ) := by exact_mod_cast (hS p hps).1.pos
      have hu := (div_le_iff₀ hlw).mp (exp_bin hp).2
      have hy : (79 - (i:ℝ)) / 240 * log n ≤ log ((n:ℝ) / p) := by
        rw [Real.log_div hnpos.ne' hppos.ne']
        rw [hwlog] at hu
        linarith
      apply (hBT p hps).trans
      calc
        _ ≤ (2001/1000 : ℝ) * n / (p * ((79 - (i:ℝ)) / 240 * log n)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hy hppos.le)
        _ = _ := by simp only [K, div_eq_mul_inv, mul_inv_rev]; ring
    calc
      _ ≤ ∑ p ∈ bins i, K * (p:ℝ)⁻¹ := sum_le_sum majorant
      _ = K * ∑ p ∈ bins i, (p:ℝ)⁻¹ := (mul_sum _ _ _).symm
      _ ≤ K * ((1001/1000) / (160 + i)) := mul_le_mul_of_nonneg_left hm hK
      _ = _ := by dsimp [K]; ring
  rw [← sum_fiberwise_of_maps_to hidx F]
  calc
    _ ≤ ∑ i ∈ range 8, (n / log n) *
        ((2001/1000 : ℝ) * 240 / (79 - i) * ((1001/1000) / (160 + i))) :=
      sum_le_sum per_bin
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ _ := by rw [mul_comm (3118/10000 : ℝ)]; exact mul_le_mul_of_nonneg_left eight_bin_constant hnorm

open Filter in
/-- The size conditions are uniform in S and F. Only the ordinary linear-sieve
bound on individual quotient windows remains as an input to this inequality. -/
theorem small_factor_grid_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ (S : Finset ℕ) (F : ℕ → ℝ),
      (∀ p ∈ S, p.Prime ∧ n ^ 2 < p ^ 3 ∧ p ^ 10 ≤ n ^ 7) →
      (∀ p ∈ S, F p ≤ (2001/1000 : ℝ) * n / (p * log ((n : ℝ) / p))) →
      ∑ p ∈ S, F p ≤ (3118/10000 : ℝ) * (n / log n) := by
  have hl : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, hl.eventually_ge_atTop (240 * log 4),
    hl.eventually_ge_atTop (240 * (1000 * (4 * Erdos687H2.Mertens.CM + 2)))] with n hn hw hm
  intro S F hS hBT
  apply small_factor_grid hn _ _ S F hS hBT
  · rw [← Real.exp_log (by norm_num : (0:ℝ) < 4)]
    exact Real.exp_le_exp.mpr (by linarith)
  · linarith

end LegendreWorkflow

namespace LegendreWorkflow
open Filter Real
open scoped Topology

/-- Passage from the real asymptotic estimate in the small-factor range to
the natural-number threshold used by the desk. -/
theorem small_factor_rounding :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℕ,
      (w : ℝ) ≤ (3118 / 10000 : ℝ) * (n / log n) →
      20 * w ≤ 9 * (n / Nat.log 2 n) := by
  have rate : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [rate.eventually_lt_const (by norm_num : (0 : ℝ) < 1/10000),
    eventually_ge_atTop (3 : ℕ)] with n hrate hn
  intro w hw
  have hlog : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht := (div_lt_iff₀ hnpos).mp hrate
  have hbig : (10000 : ℝ) < n / log n := (lt_div_iff₀ hlog).mpr (by linarith)
  let T := n / Nat.log 2 n
  have hf : (n : ℝ) < (Nat.log 2 n : ℝ) * ((T : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ n (Nat.log_pos (by decide : 1 < 2) (by omega))
  have hcast := Real.natLog_le_logb n 2
  have hnat : (Nat.log 2 n : ℝ) ≤ log n / log 2 := by
    simpa [Real.logb] using hcast
  have hf' := hf.trans_le (mul_le_mul_of_nonneg_right hnat
    (show 0 ≤ (T : ℝ) + 1 by positivity))
  have htwo := Real.log_two_gt_d9
  have hpos : 0 < log (2 : ℝ) := by linarith
  have hcross : (n : ℝ) * log 2 < ((T : ℝ) + 1) * log n := by
    apply (lt_div_iff₀ hpos).mp
    convert hf' using 1 <;> ring
  have hr : ((n : ℝ) / log n) * log 2 < (T : ℝ) + 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlog]
    exact hcross
  have margin : (0.6931 : ℝ) * (n / log n) ≤ (n / log n) * log 2 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  change 20 * w ≤ 9 * T
  have bound : (20 : ℝ) * w ≤ 9 * (T : ℝ) := by linarith
  exact_mod_cast bound

end LegendreWorkflow

open Finset Filter

theorem OMA.solution :
    OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3_H2_R1.H1 := by
  filter_upwards [LegendreWorkflow.small_factor_grid_eventually,
    LegendreWorkflow.ShiftedBT.low_prime_window_eventually,
    LegendreWorkflow.small_factor_rounding] with n grid window rounding
  let S := ((n - n.sqrt).primesLE.filter (fun p => n ^ 2 + n < p ^ 3)).filter
    (fun p => p ^ 10 ≤ n ^ 7)
  let W (p : ℕ) := ((n ^ 2 + n) / p).primeCounting - ((n ^ 2) / p).primeCounting
  have slice : ∀ p ∈ S, p.Prime ∧ n ^ 2 < p ^ 3 ∧ p ^ 10 ≤ n ^ 7 := by
    intro p hp
    obtain ⟨hm, hpow⟩ := mem_filter.mp hp
    obtain ⟨hprime, hcube⟩ := mem_filter.mp hm
    exact ⟨(Nat.mem_primesLE.mp hprime).2, by omega, hpow⟩
  have hreal := grid S (fun p => (W p : ℝ)) slice
    (fun p hp => window p (slice p hp).2.2)
  change 20 * (∑ p ∈ S, W p) ≤ 9 * (n / Nat.log 2 n)
  apply rounding
  simpa only [Nat.cast_sum] using hreal
