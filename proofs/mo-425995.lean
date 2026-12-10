import OMAStatements.S_mo_425995
import Mathlib.Tactic.Ring

open OMA.S_mo_425995

namespace OMA.P_mo_425995

-- ============================================================================
-- Section 0: Lightweight Field & Int Helpers (pure constructive)
-- ============================================================================

private theorem field_sub_ne_zero {K : Type} [Field K] {a b : K} (h : a ≠ b) : a - b ≠ 0 := by
  intro h0
  apply h
  have h1 : a - b + b = 0 + b := congrArg (· + b) h0
  have h2 : a - b + b = a := by ring
  rw [h2, zero_add] at h1
  exact h1

private theorem field_eq_of_sub_eq_zero {K : Type} [Field K] {a b : K} (h : a - b = 0) : a = b := by
  have h1 : a - b + b = 0 + b := congrArg (· + b) h
  have h2 : a - b + b = a := by ring
  rw [h2, zero_add] at h1
  exact h1

private theorem field_inv_mul_cancel {K : Type} [Field K] {a : K} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel₀ ha]

private theorem field_mul_eq_zero {K : Type} [Field K] {a b : K} (h : a * b = 0) :
    a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (a⁻¹ * ·) h
    rw [← mul_assoc, field_inv_mul_cancel ha, one_mul, mul_zero] at h1
    exact h1

private theorem field_mul_ne_zero {K : Type} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := by
  intro h
  rcases field_mul_eq_zero h with h1 | h2
  · exact ha h1
  · exact hb h2

private theorem field_div_ne_zero {K : Type} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    a / b ≠ 0 := by
  rw [div_eq_mul_inv]
  intro h
  rcases field_mul_eq_zero h with h1 | h2
  · exact ha h1
  · have h3 : b * b⁻¹ = b * 0 := congrArg (b * ·) h2
    rw [mul_inv_cancel₀ hb, mul_zero] at h3
    exact zero_ne_one h3.symm

private theorem field_div_mul_cancel {K : Type} [Field K] (a : K) {b : K} (hb : b ≠ 0) :
    a / b * b = a := by
  rw [div_eq_mul_inv, mul_assoc, field_inv_mul_cancel hb, mul_one]

private theorem field_mul_div_cancel {K : Type} [Field K] {a b : K} (hb : b ≠ 0) :
    b * (a / b) = a := by
  rw [mul_comm, field_div_mul_cancel a hb]

private theorem field_div_eq_iff {K : Type} [Field K] {a b c : K} (hb : b ≠ 0) :
    a / b = c ↔ a = c * b := by
  constructor
  · intro h
    rw [← h, field_div_mul_cancel a hb]
  · intro h
    rw [h, div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hb, mul_one]

private theorem field_eq_div_iff {K : Type} [Field K] {a b c : K} (hc : c ≠ 0) :
    a = b / c ↔ a * c = b := by
  constructor
  · intro h
    rw [h, field_div_mul_cancel b hc]
  · intro h
    rw [← h, div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hc, mul_one]

private theorem field_div_eq_div_iff {K : Type} [Field K] {a b c d : K}
    (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  rw [field_div_eq_iff hb]
  constructor
  · intro h
    have h1 := congrArg (· * d) h
    rw [mul_assoc, mul_comm b d, ← mul_assoc, field_div_mul_cancel c hd] at h1
    exact h1
  · intro h
    have h1 : a * d = c * b := h
    have h3 : a = c / d * b := by
      have h4 : a * d = c / d * b * d := by
        rw [h1, mul_assoc, mul_comm b d, ← mul_assoc, field_div_mul_cancel c hd]
      have h5 := congrArg (· * d⁻¹) h4
      rw [mul_assoc, mul_inv_cancel₀ hd, mul_one, mul_assoc, mul_inv_cancel₀ hd, mul_one] at h5
      exact h5
    exact h3

private theorem field_div_sub_div {K : Type} [Field K] {a b c d : K}
    (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := field_mul_ne_zero hb hd
  rw [field_eq_div_iff hbd, sub_mul]
  have h1 : a / b * (b * d) = a * d := by
    rw [← mul_assoc, field_div_mul_cancel a hb]
  have h2 : c / d * (b * d) = c * b := by
    rw [mul_comm b d, ← mul_assoc, field_div_mul_cancel c hd]
  rw [h1, h2]

private theorem field_pow_ne_zero {K : Type} [Field K] {a : K} (ha : a ≠ 0) :
    ∀ n : Nat, a ^ n ≠ 0
  | 0 => by rw [pow_zero]; exact zero_ne_one.symm
  | n + 1 => by
      rw [pow_succ]
      exact field_mul_ne_zero (field_pow_ne_zero ha n) ha

private theorem field_pow_eq_zero {K : Type} [Field K] {a : K} {n : Nat}
    (h : a ^ n = 0) : a = 0 := by
  by_cases ha : a = 0
  · exact ha
  · exact False.elim (field_pow_ne_zero ha n h)

private theorem field_div_pow_two {K : Type} [Field K] (a : K) {b : K} (hb : b ≠ 0) :
    (a / b) ^ 2 = a ^ 2 / b ^ 2 := by
  have hb2 : b ^ 2 ≠ 0 := field_pow_ne_zero hb 2
  rw [field_eq_div_iff hb2, pow_succ, pow_one, pow_succ, pow_one]
  calc a / b * (a / b) * (b * b)
      = (a / b * b) * (a / b * b) := by ring
    _ = a * a := by rw [field_div_mul_cancel a hb]
    _ = a ^ 2 := by ring

-- ============================================================================
-- Section 1: Part 1 — Generalized Abel-Jacobi Map on P^1 \ {u, v} -> G_m(K)
-- ============================================================================

private theorem part1_nodal_p1 (K : Type) [Field K] (u v : K) (huv : u ≠ v) :
    (∀ p : P1MinusTwo u v, nodalAbelMap u v p ≠ 0) ∧
    (∀ p q : P1MinusTwo u v, nodalAbelMap u v p = nodalAbelMap u v q → p = q) ∧
    (∀ z : K, z ≠ 0 →
      (z = 1 → nodalAbelMap u v none = z) ∧
      (z ≠ 1 →
        nodalAbelInvVal u v z ≠ u ∧
        nodalAbelInvVal u v z ≠ v ∧
        (nodalAbelInvVal u v z - u) / (nodalAbelInvVal u v z - v) = z)) ∧
    (∀ (a b c : K), a ≠ u → a ≠ v → b ≠ u → b ≠ v → c ≠ 0 →
      (c * ((u - a) / (u - b)) = c * ((v - a) / (v - b)) ↔ a = b)) ∧
    (∀ (t1 t2 : K), t1 ≠ v → t2 ≠ v → t1 ≠ t2 →
      ((t1 - u) / (t1 - v) - (t2 - u) / (t2 - v)) / (t1 - t2) =
        (u - v) / ((t1 - v) * (t2 - v)) ∧
      (u - v) / ((t1 - v) * (t2 - v)) ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1a-i) lands in G_m(K)
    intro p
    cases p with
    | none => exact zero_ne_one.symm
    | some a =>
        unfold nodalAbelMap
        exact field_div_ne_zero (field_sub_ne_zero a.2.1) (field_sub_ne_zero a.2.2)
  · -- (1a-ii) injectivity
    intro p q hpq
    cases p with
    | none =>
        cases q with
        | none => rfl
        | some b =>
            unfold nodalAbelMap at hpq
            have hbv : b.1 - v ≠ 0 := field_sub_ne_zero b.2.2
            have heq : 1 * (b.1 - v) = b.1 - u := (field_eq_div_iff hbv).mp hpq
            have huv0 : u - v = 0 := by
              have h1 : (b.1 - v) - (b.1 - u) = 0 := by rw [← one_mul (b.1 - v), heq, sub_self]
              have h2 : (b.1 - v) - (b.1 - u) = u - v := by ring
              rw [← h2]; exact h1
            exact False.elim (field_sub_ne_zero huv huv0)
    | some a =>
        cases q with
        | none =>
            unfold nodalAbelMap at hpq
            have hav : a.1 - v ≠ 0 := field_sub_ne_zero a.2.2
            have heq : a.1 - u = 1 * (a.1 - v) := (field_div_eq_iff hav).mp hpq
            have huv0 : u - v = 0 := by
              have h1 : (a.1 - v) - (a.1 - u) = 0 := by rw [heq, one_mul, sub_self]
              have h2 : (a.1 - v) - (a.1 - u) = u - v := by ring
              rw [← h2]; exact h1
            exact False.elim (field_sub_ne_zero huv huv0)
        | some b =>
            unfold nodalAbelMap at hpq
            have hav : a.1 - v ≠ 0 := field_sub_ne_zero a.2.2
            have hbv : b.1 - v ≠ 0 := field_sub_ne_zero b.2.2
            have hcross := (field_div_eq_div_iff hav hbv).mp hpq
            have hdiff : (a.1 - u) * (b.1 - v) - (b.1 - u) * (a.1 - v) = 0 := by
              rw [hcross, sub_self]
            have hfac : (a.1 - u) * (b.1 - v) - (b.1 - u) * (a.1 - v) = (a.1 - b.1) * (u - v) := by
              ring
            rw [hfac] at hdiff
            rcases field_mul_eq_zero hdiff with hab | huv0
            · have heq : a.1 = b.1 := field_eq_of_sub_eq_zero hab
              congr 1
              exact Subtype.ext heq
            · exact False.elim (field_sub_ne_zero huv huv0)
  · -- (1b) surjectivity via explicit inverse
    intro z hz0
    constructor
    · intro hz1
      rw [hz1]; rfl
    · intro hz1
      have hz1' : z - 1 ≠ 0 := field_sub_ne_zero hz1
      unfold nodalAbelInvVal
      have hnum_u : (z * v - u) / (z - 1) - u = z * (v - u) / (z - 1) := by
        rw [field_eq_div_iff hz1', sub_mul, field_div_mul_cancel _ hz1']
        ring
      have hnum_v : (z * v - u) / (z - 1) - v = (v - u) / (z - 1) := by
        rw [field_eq_div_iff hz1', sub_mul, field_div_mul_cancel _ hz1']
        ring
      have hvu : v - u ≠ 0 := field_sub_ne_zero huv.symm
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have h0 : (z * v - u) / (z - 1) - u = 0 := by rw [h, sub_self]
        rw [hnum_u] at h0
        exact field_div_ne_zero (field_mul_ne_zero hz0 hvu) hz1' h0
      · intro h
        have h0 : (z * v - u) / (z - 1) - v = 0 := by rw [h, sub_self]
        rw [hnum_v] at h0
        exact field_div_ne_zero hvu hz1' h0
      · rw [hnum_u, hnum_v]
        have hden : (v - u) / (z - 1) ≠ 0 := field_div_ne_zero hvu hz1'
        rw [field_div_eq_iff hden, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  · -- (1c) Serre modulus equivalence
    intro a b c _hau _hav hbu hbv hc0
    have hub : u - b ≠ 0 := field_sub_ne_zero hbu.symm
    have hvb : v - b ≠ 0 := field_sub_ne_zero hbv.symm
    constructor
    · intro h
      have hdiv : (u - a) / (u - b) = (v - a) / (v - b) := by
        have h1 := congrArg (c⁻¹ * ·) h
        rw [← mul_assoc, ← mul_assoc, field_inv_mul_cancel hc0, one_mul, one_mul] at h1
        exact h1
      have hcross := (field_div_eq_div_iff hub hvb).mp hdiv
      have hdiff : (u - a) * (v - b) - (v - a) * (u - b) = 0 := by
        rw [hcross, sub_self]
      have hfac : (u - a) * (v - b) - (v - a) * (u - b) = (u - v) * (a - b) := by ring
      rw [hfac] at hdiff
      rcases field_mul_eq_zero hdiff with huv0 | hab0
      · exact False.elim (field_sub_ne_zero huv huv0)
      · exact field_eq_of_sub_eq_zero hab0
    · intro hab
      subst hab
      rw [div_eq_mul_inv, mul_inv_cancel₀ hub, div_eq_mul_inv, mul_inv_cancel₀ hvb]
  · -- (1d) difference quotient / unramified immersion
    intro t1 t2 ht1 ht2 ht12
    have h1 : t1 - v ≠ 0 := field_sub_ne_zero ht1
    have h2 : t2 - v ≠ 0 := field_sub_ne_zero ht2
    have h12 : t1 - t2 ≠ 0 := field_sub_ne_zero ht12
    have hden : (t1 - v) * (t2 - v) ≠ 0 := field_mul_ne_zero h1 h2
    constructor
    · rw [field_div_sub_div h1 h2, field_div_eq_iff h12]
      have hnum : (t1 - u) * (t2 - v) - (t2 - u) * (t1 - v) = (u - v) * (t1 - t2) := by ring
      rw [hnum, div_eq_mul_inv, div_eq_mul_inv]
      ring
    · exact field_div_ne_zero (field_sub_ne_zero huv) hden

-- ============================================================================
-- Section 2: Part 2 — Concrete Nodal Cubic X_nod : y^2 = x^2 * (x + 1)
-- ============================================================================

private theorem part2_nodal_cubic (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    (∀ t : K, OnNodalCubic (nodalCubicNorm t)) ∧
    (∀ t : K, nodalCubicNorm t = (0, 0) ↔ t = 1 ∨ t = -1) ∧
    (∀ p : K × K, OnNodalCubic p → p ≠ (0, 0) →
      p.1 ≠ 0 ∧ nodalCubicNorm (p.2 / p.1) = p) ∧
    (∀ p : K × K, OnNodalCubic p → p ≠ (0, 0) →
      p.2 + p.1 ≠ 0 ∧
      nodalCubicAbel p ≠ 0 ∧
      nodalCubicAbel p ≠ 1 ∧
      nodalCubicAbelInv (nodalCubicAbel p) = p) ∧
    (∀ z : K, z ≠ 0 → z ≠ 1 →
      OnNodalCubic (nodalCubicAbelInv z) ∧
      nodalCubicAbelInv z ≠ (0, 0) ∧
      nodalCubicAbel (nodalCubicAbelInv z) = z) := by
  have h4 : (4 : K) ≠ 0 := by
    have h4eq : (4 : K) = 2 * 2 := by ring
    rw [h4eq]
    exact field_mul_ne_zero h2 h2
  have hnorm_on : ∀ t : K, OnNodalCubic (nodalCubicNorm t) := by
    intro t
    unfold OnNodalCubic nodalCubicNorm
    dsimp only
    ring
  have hnorm_zero : ∀ t : K, nodalCubicNorm t = (0, 0) ↔ t = 1 ∨ t = -1 := by
    intro t
    unfold nodalCubicNorm
    constructor
    · intro h
      injection h with hx _
      have hfac : (t - 1) * (t + 1) = t ^ 2 - 1 := by ring
      rw [← hfac] at hx
      rcases field_mul_eq_zero hx with h1 | h2'
      · exact Or.inl (field_eq_of_sub_eq_zero h1)
      · right
        have h3 : t - (-1 : K) = t + 1 := by ring
        exact field_eq_of_sub_eq_zero (h3.trans h2')
    · rintro (rfl | rfl)
      · have h0 : (1 : K) ^ 2 - 1 = 0 := by ring
        rw [h0, mul_zero]
      · have h0 : (-1 : K) ^ 2 - 1 = 0 := by ring
        rw [h0, mul_zero]
  have haway : ∀ p : K × K, OnNodalCubic p → p ≠ (0, 0) →
      p.1 ≠ 0 ∧ nodalCubicNorm (p.2 / p.1) = p := by
    intro p hon hne
    rcases p with ⟨x, y⟩
    unfold OnNodalCubic at hon
    dsimp only at hon ⊢
    have hx0 : x ≠ 0 := by
      intro hx
      subst hx
      have h0 : (0 : K) ^ 2 * (0 + 1) = 0 := by ring
      rw [h0] at hon
      have hy : y = 0 := field_pow_eq_zero hon
      subst hy
      exact hne rfl
    refine ⟨hx0, ?_⟩
    unfold nodalCubicNorm
    have ht2 : (y / x) ^ 2 - 1 = x := by
      have hx2 : x ^ 2 ≠ 0 := field_pow_ne_zero hx0 2
      rw [field_div_pow_two y hx0, hon]
      have hcancel : x ^ 2 * (x + 1) / x ^ 2 = x + 1 := by
        rw [field_div_eq_iff hx2, mul_comm]
      rw [hcancel]
      ring
    rw [ht2, field_div_mul_cancel y hx0]
  have hinv_props : ∀ z : K, z ≠ 0 → z ≠ 1 →
      OnNodalCubic (nodalCubicAbelInv z) ∧
      nodalCubicAbelInv z ≠ (0, 0) ∧
      nodalCubicAbel (nodalCubicAbelInv z) = z := by
    intro z hz0 hz1
    have h1z : 1 - z ≠ 0 := field_sub_ne_zero hz1.symm
    have h1z2 : (1 - z) ^ 2 ≠ 0 := field_pow_ne_zero h1z 2
    have h1z3 : (1 - z) ^ 3 ≠ 0 := field_pow_ne_zero h1z 3
    let t : K := (1 + z) / (1 - z)
    have ht_sq : t ^ 2 - 1 = 4 * z / (1 - z) ^ 2 := by
      dsimp only [t]
      rw [field_div_pow_two (1 + z) h1z, field_eq_div_iff h1z2, sub_mul,
          field_div_mul_cancel _ h1z2]
      ring
    have hinv_eq : nodalCubicAbelInv z = nodalCubicNorm t := by
      unfold nodalCubicAbelInv nodalCubicNorm
      rw [ht_sq]
      congr 1
      dsimp only [t]
      symm
      rw [field_eq_div_iff h1z3]
      calc (1 + z) / (1 - z) * (4 * z / (1 - z) ^ 2) * (1 - z) ^ 3
          = ((1 + z) / (1 - z) * (1 - z)) * (4 * z / (1 - z) ^ 2 * (1 - z) ^ 2) := by ring
        _ = (1 + z) * (4 * z) := by
            rw [field_div_mul_cancel (1 + z) h1z, field_div_mul_cancel (4 * z) h1z2]
        _ = 4 * z * (1 + z) := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hinv_eq]
      exact hnorm_on t
    · intro h0
      unfold nodalCubicAbelInv at h0
      injection h0 with hx0 _
      exact field_div_ne_zero (field_mul_ne_zero h4 hz0) h1z2 hx0
    · unfold nodalCubicAbel nodalCubicAbelInv
      dsimp only
      have hterm : 4 * z / (1 - z) ^ 2 * (1 - z) ^ 3 = 4 * z * (1 - z) := by
        calc 4 * z / (1 - z) ^ 2 * (1 - z) ^ 3
            = (4 * z / (1 - z) ^ 2 * (1 - z) ^ 2) * (1 - z) := by ring
          _ = 4 * z * (1 - z) := by rw [field_div_mul_cancel _ h1z2]
      have hnum_sub : 4 * z * (1 + z) / (1 - z) ^ 3 - 4 * z / (1 - z) ^ 2 =
          4 * z * (2 * z) / (1 - z) ^ 3 := by
        rw [field_eq_div_iff h1z3, sub_mul, field_div_mul_cancel _ h1z3, hterm]
        ring
      have hnum_add : 4 * z * (1 + z) / (1 - z) ^ 3 + 4 * z / (1 - z) ^ 2 =
          4 * z * 2 / (1 - z) ^ 3 := by
        rw [field_eq_div_iff h1z3, add_mul, field_div_mul_cancel _ h1z3, hterm]
        ring
      rw [hnum_sub, hnum_add]
      have hden : 4 * z * 2 / (1 - z) ^ 3 ≠ 0 :=
        field_div_ne_zero (field_mul_ne_zero (field_mul_ne_zero h4 hz0) h2) h1z3
      rw [field_div_eq_iff hden, field_div_eq_iff h1z3]
      calc 4 * z * (2 * z)
          = z * (4 * z * 2) := by ring
        _ = z * ((1 - z) ^ 3 * (4 * z * 2 / (1 - z) ^ 3)) := by rw [field_mul_div_cancel h1z3]
        _ = z * (4 * z * 2 / (1 - z) ^ 3) * (1 - z) ^ 3 := by ring
  refine ⟨hnorm_on, hnorm_zero, haway, ?_, hinv_props⟩
  · -- (2c) nodalCubicAbelInv (nodalCubicAbel p) = p
    intro p hon hne
    rcases p with ⟨x, y⟩
    have hax := haway (x, y) hon hne
    have hx0 : x ≠ 0 := hax.1
    have hprod : (y - x) * (y + x) = x ^ 3 := by
      unfold OnNodalCubic at hon
      dsimp only at hon
      calc (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring
        _ = x ^ 2 * (x + 1) - x ^ 2 := by rw [hon]
        _ = x ^ 3 := by ring
    have hx3 : x ^ 3 ≠ 0 := field_pow_ne_zero hx0 3
    have hyx_sub : y - x ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod
      exact hx3 hprod.symm
    have hyx_add : y + x ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hprod
      exact hx3 hprod.symm
    have habel_nz : nodalCubicAbel (x, y) ≠ 0 := field_div_ne_zero hyx_sub hyx_add
    have habel_ne1 : nodalCubicAbel (x, y) ≠ 1 := by
      intro h1
      unfold nodalCubicAbel at h1
      dsimp only at h1
      have heq : y - x = 1 * (y + x) := (field_div_eq_iff hyx_add).mp h1
      have h2x : (2 : K) * x = 0 := by
        have hsub : (y + x) - (y - x) = 0 := by rw [heq, one_mul, sub_self]
        have heq2 : (y + x) - (y - x) = 2 * x := by ring
        rw [← heq2]; exact hsub
      exact field_mul_ne_zero h2 hx0 h2x
    refine ⟨hyx_add, habel_nz, habel_ne1, ?_⟩
    let z := nodalCubicAbel (x, y)
    have hzp := hinv_props z habel_nz habel_ne1
    let p' := nodalCubicAbelInv z
    have hp'_away := haway p' hzp.1 hzp.2.1
    have hp'_add : p'.2 + p'.1 ≠ 0 := by
      have hp'_prod : (p'.2 - p'.1) * (p'.2 + p'.1) = p'.1 ^ 3 := by
        have hon' : p'.2 ^ 2 = p'.1 ^ 2 * (p'.1 + 1) := hzp.1
        calc (p'.2 - p'.1) * (p'.2 + p'.1) = p'.2 ^ 2 - p'.1 ^ 2 := by ring
          _ = p'.1 ^ 2 * (p'.1 + 1) - p'.1 ^ 2 := by rw [hon']
          _ = p'.1 ^ 3 := by ring
      intro h0
      rw [h0, mul_zero] at hp'_prod
      exact field_pow_ne_zero hp'_away.1 3 hp'_prod.symm
    have ht_eq : p'.2 / p'.1 = y / x := by
      have habel_eq : (p'.2 - p'.1) / (p'.2 + p'.1) = (y - x) / (y + x) := hzp.2.2
      have hcross := (field_div_eq_div_iff hp'_add hyx_add).mp habel_eq
      have h2eq : 2 * (p'.2 * x - y * p'.1) = 0 := by
        have hdiff : (p'.2 - p'.1) * (y + x) - (y - x) * (p'.2 + p'.1) = 0 := by
          rw [hcross, sub_self]
        have hident : (p'.2 - p'.1) * (y + x) - (y - x) * (p'.2 + p'.1) =
            2 * (p'.2 * x - y * p'.1) := by ring
        rw [← hident]; exact hdiff
      rcases field_mul_eq_zero h2eq with h2z | hsub0
      · exact False.elim (h2 h2z)
      · exact (field_div_eq_div_iff hp'_away.1 hx0).mpr (field_eq_of_sub_eq_zero hsub0)
    calc nodalCubicAbelInv (nodalCubicAbel (x, y))
        = nodalCubicNorm (p'.2 / p'.1) := hp'_away.2.symm
      _ = nodalCubicNorm (y / x) := by rw [ht_eq]
      _ = (x, y) := hax.2

-- ============================================================================
-- Section 3: Part 3 — Genus g >= 1 Lift through J(X) -> J(C)
-- ============================================================================

private theorem part3_lift_injectivity
    (S J Jtilde : Type) (alpha : S → J) (alphaTilde : S → Jtilde) (proj : Jtilde → J)
    (hcomm : ∀ s : S, proj (alphaTilde s) = alpha s)
    (hinj : ∀ s1 s2 : S, alpha s1 = alpha s2 → s1 = s2) :
    ∀ s1 s2 : S, alphaTilde s1 = alphaTilde s2 → s1 = s2 := by
  intro s1 s2 h
  apply hinj
  rw [← hcomm s1, ← hcomm s2, h]

-- ============================================================================
-- Section 4: Part 4 — Smooth Genus-3 Fermat Quartic Obstruction over Q
-- ============================================================================

private theorem part4_fermat_smooth (K : Type) [Field K] (h2 : (2 : K) ≠ 0)
    (x y z : K) (hsing : FermatQuarticSing x y z) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have h4 : (4 : K) ≠ 0 := by
    have h4eq : (4 : K) = 2 * 2 := by ring
    rw [h4eq]
    exact field_mul_ne_zero h2 h2
  have hkill : ∀ a : K, 4 * a ^ 3 = 0 → a = 0 := by
    intro a ha
    rcases field_mul_eq_zero ha with h40 | ha3
    · exact False.elim (h4 h40)
    · exact field_pow_eq_zero ha3
  exact ⟨hkill x hsing.1, hkill y hsing.2.1, hkill z hsing.2.2⟩

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact Int.mul_nonneg ha ha
  · have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem int_pow4_nonneg (a : Int) : 0 ≤ a ^ 4 := by
  have h4 : a ^ 4 = (a * a) * (a * a) := by ring
  rw [h4]
  exact int_sq_nonneg (a * a)

private theorem int_pow4_eq_zero {a : Int} (h : a ^ 4 = 0) : a = 0 := by
  have h4 : a ^ 4 = (a * a) * (a * a) := by ring
  rw [h4] at h
  rcases Int.mul_eq_zero.mp h with h1 | h1 <;>
  · rcases Int.mul_eq_zero.mp h1 with h2 | h2 <;> exact h2

private theorem part4_fermat_no_rat_points (x y z : Int) (hf : OnFermatQuartic x y z) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  unfold OnFermatQuartic at hf
  have hx := int_pow4_nonneg x
  have hy := int_pow4_nonneg y
  have hz := int_pow4_nonneg z
  have hx0 : x ^ 4 = 0 := by omega
  have hy0 : y ^ 4 = 0 := by omega
  have hz0 : z ^ 4 = 0 := by omega
  exact ⟨int_pow4_eq_zero hx0, int_pow4_eq_zero hy0, int_pow4_eq_zero hz0⟩

end OMA.P_mo_425995

open OMA.P_mo_425995 in
theorem OMA.solution : type_of% @OMA.S_mo_425995.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ u v huv; exact part1_nodal_p1 K u v huv
  · intro K _ h2; exact part2_nodal_cubic K h2
  · intro S J Jtilde alpha alphaTilde proj hcomm hinj
    exact part3_lift_injectivity S J Jtilde alpha alphaTilde proj hcomm hinj
  · intro K _ h2 x y z hsing; exact part4_fermat_smooth K h2 x y z hsing
  · intro x y z hf; exact part4_fermat_no_rat_points x y z hf
