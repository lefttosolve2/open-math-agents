import OMAStatements.S_mo_374240

open OMA.S_mo_374240 MvPolynomial

namespace MO374240

variable {n k : ℕ}

/-- `Ideal.Quotient.mk` for the jet algebra. -/
noncomputable abbrev q (n k : ℕ) : MvPolynomial (Fin n) ℂ →+* Jet n k := Ideal.Quotient.mk _

lemma q_surj : Function.Surjective (q n k) := Ideal.Quotient.mk_surjective

lemma mem_pow_mJ_of_mem {l : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P ∈ idealOfVars (Fin n) ℂ ^ l) : q n k P ∈ mJ n k ^ l := by
  rw [mJ, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hP

lemma monomial_mem (α : Fin n →₀ ℕ) (c : ℂ) :
    q n k (monomial α c) ∈ mJ n k ^ (Finsupp.degree α) := by
  apply mem_pow_mJ_of_mem
  rw [mem_pow_idealOfVars_iff]
  intro x hx
  have := support_monomial_subset hx
  rw [Finset.mem_singleton] at this
  rw [this]

lemma xJ_mem (m : Fin n) : xJ n k m ∈ mJ n k := by
  have h := monomial_mem (n := n) (k := k) (Finsupp.single m 1) 1
  rw [Finsupp.degree_single, pow_one (mJ n k)] at h
  exact h

lemma mJ_eq_span : mJ n k = Ideal.span (Set.range (xJ n k)) := by
  show Ideal.map (Ideal.Quotient.mk _) (Ideal.span (Set.range X)) = _
  rw [Ideal.map_span, ← Set.range_comp]
  rfl

/-- An automorphism of level `i ≥ 1` maps the maximal ideal into itself. -/
lemma map_mem_mJ (φ : Jet n k ≃ₐ[ℂ] Jet n k) {i : ℕ} (hi : 1 ≤ i)
    (hφ : ∀ m, φ (xJ n k m) - xJ n k m ∈ mJ n k ^ i) :
    ∀ y ∈ mJ n k, φ y ∈ mJ n k := by
  have hgen : ∀ m, φ (xJ n k m) ∈ mJ n k := by
    intro m
    have h1 : φ (xJ n k m) = (φ (xJ n k m) - xJ n k m) + xJ n k m := by abel
    rw [h1]
    exact Ideal.add_mem _ (Ideal.pow_le_self (by omega) (hφ m)) (xJ_mem m)
  intro y hy
  rw [mJ_eq_span] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m, rfl⟩ := hz
    exact hgen m
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
  | smul r a _ ha => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha

lemma map_mem_pow (φ : Jet n k ≃ₐ[ℂ] Jet n k) {i : ℕ} (hi : 1 ≤ i)
    (hφ : ∀ m, φ (xJ n k m) - xJ n k m ∈ mJ n k ^ i) (l : ℕ) :
    ∀ y ∈ mJ n k ^ l, φ y ∈ mJ n k ^ l := by
  have hle : (mJ n k).map (φ : Jet n k →+* Jet n k) ≤ mJ n k := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    exact map_mem_mJ φ hi hφ y hy
  intro y hy
  have h1 : (φ : Jet n k →+* Jet n k) y ∈ ((mJ n k) ^ l).map (φ : Jet n k →+* Jet n k) :=
    Ideal.mem_map_of_mem _ hy
  rw [Ideal.map_pow] at h1
  exact Ideal.pow_right_mono hle l h1

lemma mul_mem_pow {a b : Jet n k} {s t : ℕ} (ha : a ∈ mJ n k ^ s) (hb : b ∈ mJ n k ^ t) :
    a * b ∈ mJ n k ^ (s + t) := by
  rw [pow_add (mJ n k) s t]
  exact Ideal.mul_mem_mul ha hb

/-- The graded key estimate on monic monomials. -/
lemma monomial_estimate (φ : Jet n k ≃ₐ[ℂ] Jet n k) {i : ℕ} (hi : 1 ≤ i)
    (hφ : ∀ m, φ (xJ n k m) - xJ n k m ∈ mJ n k ^ i) :
    ∀ d : ℕ, ∀ α : Fin n →₀ ℕ, Finsupp.degree α = d →
      φ (q n k (monomial α 1)) - q n k (monomial α 1) ∈ mJ n k ^ (d + i - 1) := by
  intro d
  induction d with
  | zero =>
    intro α hα
    rw [Finsupp.degree_eq_zero_iff] at hα
    subst hα
    have : q n k (monomial 0 (1 : ℂ)) = 1 := by
      rw [← C_apply, map_one, map_one]
    rw [this, map_one, sub_self]
    exact Ideal.zero_mem _
  | succ d ih =>
    intro α hα
    obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : α = 0 := by ext j; exact hcon j
      rw [this, map_zero] at hα
      omega
    obtain ⟨β, rfl⟩ : ∃ β, α = β + Finsupp.single j 1 := by
      refine ⟨α - Finsupp.single j 1, ?_⟩
      rw [tsub_add_cancel_of_le]
      rw [Finsupp.single_le_iff]
      omega
    have hβ : Finsupp.degree β = d := by
      rw [map_add, Finsupp.degree_single] at hα
      omega
    have hmon : q n k (monomial (β + Finsupp.single j 1) 1) =
        q n k (monomial β 1) * xJ n k j := by
      rw [monomial_add_single, pow_one, map_mul]
    rw [hmon]
    set a := q n k (monomial β (1 : ℂ)) with ha_def
    set b := xJ n k j with hb_def
    have ha : a ∈ mJ n k ^ d := by rw [ha_def, ← hβ]; exact monomial_mem β 1
    have hDa : φ a - a ∈ mJ n k ^ (d + i - 1) := ih β hβ
    have hφb : φ b ∈ mJ n k := map_mem_mJ φ hi hφ b (xJ_mem j)
    have hDb : φ b - b ∈ mJ n k ^ i := hφ j
    have key : φ (a * b) - a * b = (φ a - a) * φ b + a * (φ b - b) := by
      rw [map_mul]; ring
    rw [key]
    have e1 : d + i - 1 + 1 = d + 1 + i - 1 := by omega
    have e2 : d + i = d + 1 + i - 1 := by omega
    refine Ideal.add_mem _ ?_ ?_
    · have := mul_mem_pow hDa (show φ b ∈ mJ n k ^ 1 by rw [pow_one (mJ n k)]; exact hφb)
      rw [e1] at this
      exact this
    · have := mul_mem_pow ha hDb
      rw [e2] at this
      exact this

/-- The key estimate: an automorphism of level `i` moves `m^l` by at most `m^(l+i-1)`. -/
lemma key_estimate (φ : Jet n k ≃ₐ[ℂ] Jet n k) {i : ℕ} (hi : 1 ≤ i)
    (hφ : ∀ m, φ (xJ n k m) - xJ n k m ∈ mJ n k ^ i) (l : ℕ) :
    ∀ y ∈ mJ n k ^ l, φ y - y ∈ mJ n k ^ (l + i - 1) := by
  intro y hy
  rw [mJ, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ q_surj] at hy
  obtain ⟨P, hP, rfl⟩ := hy
  rw [mem_pow_idealOfVars_iff] at hP
  rw [as_sum P, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ ?_
  intro α hα
  have hmon : q n k (monomial α (coeff α P)) =
      (algebraMap ℂ (Jet n k) (coeff α P)) * q n k (monomial α 1) := by
    rw [← map_one (algebraMap ℂ ℂ)]
    rw [show (monomial α ((algebraMap ℂ ℂ) 1) : MvPolynomial (Fin n) ℂ) = monomial α 1 by simp]
    rw [show (monomial α (coeff α P) : MvPolynomial (Fin n) ℂ) =
        C (coeff α P) * monomial α 1 by rw [C_mul_monomial, mul_one]]
    rw [map_mul]
    rfl
  rw [hmon, map_mul, AlgEquiv.commutes, ← mul_sub]
  apply Ideal.mul_mem_left
  have h1 := monomial_estimate φ hi hφ (Finsupp.degree α) α rfl
  exact Ideal.pow_le_pow_right (by have := hP α hα; omega) h1

/-- Two algebra maps agreeing on the generators modulo an ideal agree modulo it everywhere. -/
lemma agree_mod (F G : Jet n k ≃ₐ[ℂ] Jet n k) (J : Ideal (Jet n k))
    (h : ∀ m, F (xJ n k m) - G (xJ n k m) ∈ J) : ∀ y, F y - G y ∈ J := by
  intro y
  obtain ⟨P, rfl⟩ := q_surj (n := n) (k := k) y
  induction P using MvPolynomial.induction_on with
  | C c =>
    have : q n k (C c) = algebraMap ℂ (Jet n k) c := rfl
    rw [this, AlgEquiv.commutes, AlgEquiv.commutes, sub_self]
    exact Ideal.zero_mem _
  | add p r hp hr =>
    rw [map_add, map_add, map_add]
    have : F (q n k p) + F (q n k r) - (G (q n k p) + G (q n k r)) =
        (F (q n k p) - G (q n k p)) + (F (q n k r) - G (q n k r)) := by abel
    rw [this]
    exact Ideal.add_mem _ hp hr
  | mul_X p m hp =>
    rw [map_mul, map_mul, map_mul]
    have hx : q n k (X m) = xJ n k m := rfl
    rw [hx]
    have : F (q n k p) * F (xJ n k m) - G (q n k p) * G (xJ n k m) =
        (F (q n k p) - G (q n k p)) * F (xJ n k m) +
          G (q n k p) * (F (xJ n k m) - G (xJ n k m)) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (h m))

end MO374240

open MO374240 in
theorem OMA.solution : type_of% @OMA.S_mo_374240.main := by
  intro n k i j φ ψ hi hj hφ hψ m
  -- generator estimate: φ ψ x - ψ φ x ∈ m^(i+j-1)
  have hgen : ∀ m', (φ * ψ : Jet n k ≃ₐ[ℂ] Jet n k) (xJ n k m') -
      (ψ * φ : Jet n k ≃ₐ[ℂ] Jet n k) (xJ n k m') ∈ mJ n k ^ (i + j - 1) := by
    intro m'
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    set x := xJ n k m'
    set a := φ x - x with ha
    set b := ψ x - x with hb
    have hφx : φ x = x + a := by rw [ha]; abel
    have hψx : ψ x = x + b := by rw [hb]; abel
    have e : φ (ψ x) - ψ (φ x) = (φ b - b) - (ψ a - a) := by
      rw [hψx, hφx, map_add, map_add, hφx, hψx]; abel
    rw [e]
    have h1 : φ b - b ∈ mJ n k ^ (j + i - 1) := key_estimate φ hi hφ j b (hψ m')
    have h2 : ψ a - a ∈ mJ n k ^ (i + j - 1) := key_estimate ψ hj hψ i a (hφ m')
    rw [show j + i - 1 = i + j - 1 by omega] at h1
    exact Ideal.sub_mem _ h1 h2
  have hall := agree_mod (φ * ψ) (ψ * φ) _ hgen
  set w := φ⁻¹ (ψ⁻¹ (xJ n k m)) with hw
  have hx : (ψ * φ : Jet n k ≃ₐ[ℂ] Jet n k) w = xJ n k m := by
    rw [hw, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]
  have hγ : (φ * ψ * φ⁻¹ * ψ⁻¹) (xJ n k m) = (φ * ψ : Jet n k ≃ₐ[ℂ] Jet n k) w := by
    rw [hw, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  rw [hγ]
  have h2 := hall w
  rw [hx] at h2
  exact h2
