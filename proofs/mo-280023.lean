import OMAStatements.S_mo_280023
import Mathlib

namespace OMA.S_mo_280023

open Polynomial

section HomPoly

variable {k : Type} [Field k]

private noncomputable def homPoly (n : ℕ) (P U V : Polynomial k) : Polynomial k :=
  ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * U ^ i * V ^ (n - i)

private noncomputable def homEval {n : ℕ} (p : Fin (n + 1) → k) (U V : Polynomial k) : Polynomial k :=
  ∑ i : Fin (n + 1), C (p i) * U ^ (i : ℕ) * V ^ (n - (i : ℕ))

private lemma homPoly_add (n : ℕ) (P Q U V : Polynomial k) :
    homPoly n (P + Q) U V = homPoly n P U V + homPoly n Q U V := by
  simp only [homPoly, coeff_add, map_add, add_mul, Finset.sum_add_distrib]

private lemma homPoly_C_mul (n : ℕ) (r : k) (P U V : Polynomial k) :
    homPoly n (C r * P) U V = C r * homPoly n P U V := by
  simp only [homPoly, coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]

private lemma homPoly_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → Polynomial k)
    (U V : Polynomial k) :
    homPoly n (∑ i ∈ s, f i) U V = ∑ i ∈ s, homPoly n (f i) U V := by
  classical
  induction s using Finset.induction with
  | empty => simp [homPoly]
  | insert a s ha ih => rw [Finset.sum_insert ha, homPoly_add, ih, Finset.sum_insert ha]

private lemma homPoly_monomial (n i : ℕ) (hi : i ≤ n) (r : k) (U V : Polynomial k) :
    homPoly n (C r * X ^ i) U V = C r * U ^ i * V ^ (n - i) := by
  unfold homPoly
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi'
    exfalso
    exact hi' (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

private lemma poly_eq_sum_range {P : Polynomial k} {n : ℕ} (h : P.natDegree ≤ n) :
    P = ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * X ^ i := by
  have hs := Polynomial.as_sum_range' P (n + 1) (Nat.lt_succ_of_le h)
  simp_rw [← C_mul_X_pow_eq_monomial] at hs
  exact hs

private lemma homPoly_mul (n₁ n₂ : ℕ) (P₁ P₂ U V : Polynomial k)
    (h₁ : P₁.natDegree ≤ n₁) (h₂ : P₂.natDegree ≤ n₂) :
    homPoly (n₁ + n₂) (P₁ * P₂) U V = homPoly n₁ P₁ U V * homPoly n₂ P₂ U V := by
  conv_lhs => rw [poly_eq_sum_range h₁, poly_eq_sum_range h₂]
  rw [Finset.sum_mul, homPoly_sum]
  simp_rw [Finset.mul_sum, homPoly_sum]
  rw [homPoly, homPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' : i ≤ n₁ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hj' : j ≤ n₂ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hprod : (C (P₁.coeff i) * X ^ i) * (C (P₂.coeff j) * X ^ j) =
      C (P₁.coeff i * P₂.coeff j) * X ^ (i + j) := by
    rw [map_mul, pow_add]; ring
  rw [hprod, homPoly_monomial (n₁ + n₂) (i + j) (by omega)]
  have hexp : n₁ + n₂ - (i + j) = (n₁ - i) + (n₂ - j) := by omega
  rw [hexp, pow_add, pow_add, map_mul]
  ring

private lemma natDegree_linear_le (a b : k) : (C a * X + C b).natDegree ≤ 1 := by
  refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
  exact le_trans (natDegree_C_mul_le _ _) (by simp)

private lemma natDegree_linear_pow_le (m : ℕ) (a b : k) :
    ((C a * X + C b) ^ m).natDegree ≤ m := by
  refine le_trans natDegree_pow_le ?_
  simpa using Nat.mul_le_mul_left m (natDegree_linear_le a b)

private lemma homPoly_linear (a b : k) (U V : Polynomial k) :
    homPoly 1 (C a * X + C b) U V = C a * U + C b * V := by
  have h1 : C a * X + C b = C a * X ^ 1 + C b * X ^ 0 := by simp
  rw [h1, homPoly_add, homPoly_monomial 1 1 (by omega), homPoly_monomial 1 0 (by omega)]
  simp

private lemma homPoly_linear_pow (m : ℕ) (a b : k) (U V : Polynomial k) :
    homPoly m ((C a * X + C b) ^ m) U V = (C a * U + C b * V) ^ m := by
  induction m with
  | zero => simp [homPoly]
  | succ m ih =>
    rw [pow_succ, pow_succ, homPoly_mul m 1 _ _ U V
      (natDegree_linear_pow_le m a b) (natDegree_linear_le a b), ih, homPoly_linear]

private lemma homPoly_homEval {n : ℕ} (p : Fin (n + 1) → k) (a b c d : k) (U V : Polynomial k) :
    homPoly n (homEval p (C a * X + C b) (C c * X + C d)) U V =
      homEval p (C a * U + C b * V) (C c * U + C d * V) := by
  unfold homEval
  rw [homPoly_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  set m : ℕ := i.1
  have hm : m ≤ n := Nat.le_of_lt_succ i.2
  have hsum : m + (n - m) = n := Nat.add_sub_of_le hm
  rw [mul_assoc, homPoly_C_mul]
  have hmul : homPoly n ((C a * X + C b) ^ m * (C c * X + C d) ^ (n - m)) U V =
      (C a * U + C b * V) ^ m * (C c * U + C d * V) ^ (n - m) := by
    have h0 : homPoly n ((C a * X + C b) ^ m * (C c * X + C d) ^ (n - m)) U V =
        homPoly (m + (n - m)) ((C a * X + C b) ^ m * (C c * X + C d) ^ (n - m)) U V := by
      rw [hsum]
    rw [h0, homPoly_mul m (n - m) _ _ U V
      (natDegree_linear_pow_le m a b) (natDegree_linear_pow_le (n - m) c d),
      homPoly_linear_pow, homPoly_linear_pow]
  rw [hmul, mul_assoc]

private lemma homPoly_fin_sum {n : ℕ} (p : Fin (n + 1) → k) (U V : Polynomial k) :
    homPoly n (∑ i : Fin (n + 1), C (p i) * X ^ (i : ℕ)) U V = homEval p U V := by
  rw [homPoly_sum]
  unfold homEval
  refine Finset.sum_congr rfl fun i _ => ?_
  exact homPoly_monomial n (i : ℕ) (Nat.le_of_lt_succ i.2) (p i) U V

private lemma homPoly_Hpoly (h : Fin 4 → k) (U V : Polynomial k) :
    homPoly 3 (Hpoly h) U V = homEval h U V := homPoly_fin_sum h U V

private lemma homPoly_Fpoly (f : Fin 7 → k) (U V : Polynomial k) :
    homPoly 6 (Fpoly f) U V = homEval f U V := homPoly_fin_sum f U V

private lemma homPoly_mul_six (P₁ P₂ U V : Polynomial k)
    (h₁ : P₁.natDegree ≤ 3) (h₂ : P₂.natDegree ≤ 3) :
    homPoly 6 (P₁ * P₂) U V = homPoly 3 P₁ U V * homPoly 3 P₂ U V :=
  homPoly_mul 3 3 P₁ P₂ U V h₁ h₂

private lemma homPoly_sq_six (P U V : Polynomial k) (h : P.natDegree ≤ 3) :
    homPoly 6 (P ^ 2) U V = homPoly 3 P U V ^ 2 := by
  rw [pow_two, homPoly_mul_six P P U V h h, ← pow_two]

private lemma natDegree_fin_sum_le {n : ℕ} (p : Fin (n + 1) → k) :
    (∑ i : Fin (n + 1), C (p i) * X ^ (i : ℕ)).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    le_trans (natDegree_C_mul_le (p i) _) (by simp [Nat.le_of_lt_succ i.2])

private lemma natDegree_homEval_le {n : ℕ} (p : Fin (n + 1) → k) (a b c d : k) :
    (homEval p (C a * X + C b) (C c * X + C d)).natDegree ≤ n := by
  unfold homEval
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  have h1 := natDegree_linear_pow_le (i : ℕ) a b
  have h2 := natDegree_linear_pow_le (n - (i : ℕ)) c d
  have h3 := le_trans natDegree_mul_le (add_le_add h1 h2)
  have h4 := le_trans (natDegree_C_mul_le (p i) _) h3
  rw [mul_assoc]
  exact le_trans h4 (by omega)

private lemma homEval_scale {n : ℕ} (p : Fin (n + 1) → k) (r : k) :
    homEval p (C r * X) (C r) = C (r ^ n) * ∑ i : Fin (n + 1), C (p i) * X ^ (i : ℕ) := by
  unfold homEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsum : (i : ℕ) + (n - (i : ℕ)) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)
  rw [mul_pow, ← map_pow, ← map_pow]
  have hmul : C (r ^ (i : ℕ)) * C (r ^ (n - (i : ℕ))) = C (r ^ n) := by
    rw [← map_mul, ← pow_add, hsum]
  calc C (p i) * (C (r ^ (i : ℕ)) * X ^ (i : ℕ)) * C (r ^ (n - (i : ℕ)))
      = (C (r ^ (i : ℕ)) * C (r ^ (n - (i : ℕ)))) * (C (p i) * X ^ (i : ℕ)) := by ring
    _ = C (r ^ n) * (C (p i) * X ^ (i : ℕ)) := by rw [hmul]

private lemma poly_eq_Hpoly {P : Polynomial k} (hP : P.natDegree ≤ 3) :
    ∃ t : Fin 4 → k, Hpoly t = P := by
  refine ⟨fun i => P.coeff (i : ℕ), ?_⟩
  unfold Hpoly
  rw [Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i) 4]
  exact (poly_eq_sum_range hP).symm

private def h₀ : Fin 4 → k := ![1, 0, 0, 0]
private def f₀ (α : k) : Fin 7 → k := ![0, 0, 0, α, 0, 1, 0]

private lemma Hpoly_h₀ : Hpoly (h₀ (k := k)) = 1 := by
  unfold Hpoly h₀
  simp [Fin.sum_univ_four]

private lemma Fpoly_f₀ (α : k) : Fpoly (f₀ α) = C α * X ^ 3 + X ^ 5 := by
  unfold Fpoly f₀
  simp [Fin.sum_univ_succ]

private lemma Hpoly_h₀_rev : Hpoly (fun i => h₀ (k := k) i.rev) = X ^ 3 := by
  unfold Hpoly h₀
  simp [Fin.sum_univ_four, Fin.rev]

private lemma Fpoly_f₀_rev (α : k) : Fpoly (fun i => f₀ α i.rev) = X + C α * X ^ 3 := by
  unfold Fpoly f₀
  simp [Fin.sum_univ_succ, Fin.rev]

end HomPoly

section CharTwo

variable {k : Type} [Field k] [CharP k 2]

private lemma two_eq_zero_k : (2 : k) = 0 := by
  simpa using (CharP.cast_eq_zero k 2)

private lemma two_eq_zero_poly : (2 : Polynomial k) = 0 := by
  have h : (2 : Polynomial k) = C (2 : k) := (map_ofNat C 2).symm
  rw [h, two_eq_zero_k, map_zero]

private lemma add_self_poly (P : Polynomial k) : P + P = 0 := by
  have : (2 : Polynomial k) * P = 0 := by rw [two_eq_zero_poly, zero_mul]
  rwa [two_mul] at this

private lemma neg_eq_self_poly (P : Polynomial k) : -P = P :=
  neg_eq_of_add_eq_zero_left (add_self_poly P)

private lemma sub_eq_add_poly (P Q : Polynomial k) : P - Q = P + Q := by
  rw [sub_eq_add_neg, neg_eq_self_poly]

private lemma add_sq_poly (P Q : Polynomial k) : (P + Q) ^ 2 = P ^ 2 + Q ^ 2 := by
  calc (P + Q) ^ 2 = P ^ 2 + 2 * (P * Q) + Q ^ 2 := by ring
    _ = P ^ 2 + Q ^ 2 := by rw [two_eq_zero_poly]; ring

private lemma isIso_iff_char2 (h₁ : Fin 4 → k) (f₁ : Fin 7 → k) (h₂ : Fin 4 → k) (f₂ : Fin 7 → k) :
    IsIso h₁ f₁ h₂ f₂ ↔
      ∃ a b c d e : k, ∃ t : Fin 4 → k, a * d - b * c ≠ 0 ∧ e ≠ 0 ∧
        C e * Hpoly h₂ = homEval h₁ (C a * X + C b) (C c * X + C d) ∧
        C e ^ 2 * Fpoly f₂ =
          homEval f₁ (C a * X + C b) (C c * X + C d) + Hpoly t ^ 2 +
            (C e * Hpoly h₂) * Hpoly t := by
  constructor
  · rintro ⟨a, b, c, d, e, t, hdet, he, hh, hf⟩
    rw [two_eq_zero_poly, zero_mul, zero_add] at hh
    rw [sub_eq_add_poly, sub_eq_add_poly, ← hh] at hf
    exact ⟨a, b, c, d, e, t, hdet, he, hh, hf⟩
  · rintro ⟨a, b, c, d, e, t, hdet, he, hh, hf⟩
    unfold homEval at hh hf
    refine ⟨a, b, c, d, e, t, hdet, he, ?_, ?_⟩
    · rw [two_eq_zero_poly, zero_mul, zero_add]; exact hh
    · rw [sub_eq_add_poly, sub_eq_add_poly, ← hh]; exact hf

private lemma isIso_symm {h₁ : Fin 4 → k} {f₁ : Fin 7 → k} {h₂ : Fin 4 → k} {f₂ : Fin 7 → k}
    (h : IsIso h₁ f₁ h₂ f₂) : IsIso h₂ f₂ h₁ f₁ := by
  rw [isIso_iff_char2] at h ⊢
  obtain ⟨a, b, c, d, e, t, hdet, he, hh, hf⟩ := h
  set Δ := a * d - b * c
  have hΔ : Δ ≠ 0 := hdet
  set U := C d * X + C (-b)
  set V := C (-c) * X + C a
  have hU : C a * U + C b * V = C Δ * X := by
    simp only [U, V, Δ, map_sub, map_mul, map_neg]; ring
  have hV : C c * U + C d * V = C Δ := by
    simp only [U, V, Δ, map_sub, map_mul, map_neg]; ring
  have hh' : C e * homEval h₂ U V = C (Δ ^ 3) * Hpoly h₁ := by
    have h1 := congrArg (fun P => homPoly 3 P U V) hh
    rw [homPoly_C_mul, homPoly_Hpoly, homPoly_homEval, hU, hV, homEval_scale] at h1
    exact h1
  have hT_deg : (homEval t U V).natDegree ≤ 3 := natDegree_homEval_le t d (-b) (-c) a
  obtain ⟨t', ht'⟩ := poly_eq_Hpoly (P := C e⁻¹ * homEval t U V)
    (le_trans (natDegree_C_mul_le _ _) hT_deg)
  refine ⟨d, -b, -c, a, Δ ^ 3 / e, t', ?_, ?_, ?_, ?_⟩
  · have : d * a - (-b) * (-c) = Δ := by simp [Δ]; ring
    rw [this]; exact hΔ
  · exact div_ne_zero (pow_ne_zero 3 hΔ) he
  · have hce : C e ≠ (0 : Polynomial k) := by rwa [ne_eq, C_eq_zero]
    apply mul_left_cancel₀ hce
    calc C e * (C (Δ ^ 3 / e) * Hpoly h₁)
        = C (e * (Δ ^ 3 / e)) * Hpoly h₁ := by rw [← mul_assoc, ← map_mul]
      _ = C (Δ ^ 3) * Hpoly h₁ := by rw [mul_div_cancel₀ _ he]
      _ = C e * homEval h₂ U V := hh'.symm
  · have hf' := congrArg (fun P => homPoly 6 P U V) hf
    have hdeg_eH : (C e * Hpoly h₂).natDegree ≤ 3 :=
      le_trans (natDegree_C_mul_le _ _) (natDegree_fin_sum_le h₂)
    have hdeg_t : (Hpoly t).natDegree ≤ 3 := natDegree_fin_sum_le t
    rw [← map_pow, homPoly_C_mul, homPoly_Fpoly, homPoly_add, homPoly_add,
        homPoly_homEval, hU, hV, homEval_scale,
        homPoly_sq_six _ U V hdeg_t,
        homPoly_mul_six _ _ U V hdeg_eH hdeg_t,
        homPoly_C_mul, homPoly_Hpoly, homPoly_Hpoly] at hf'
    have hce2 : C (e ^ 2) ≠ (0 : Polynomial k) := by
      rw [ne_eq, C_eq_zero]; exact pow_ne_zero 2 he
    apply mul_left_cancel₀ hce2
    have h1 : C (e ^ 2) * (C (Δ ^ 3 / e) ^ 2 * Fpoly f₁) = C (Δ ^ 6) * Fpoly f₁ := by
      rw [← map_pow, ← mul_assoc, ← map_mul]
      congr 1; congr 1
      field_simp [he]
    have h2 : C (e ^ 2) * (C e⁻¹ * homEval t U V) ^ 2 = homEval t U V ^ 2 := by
      rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul]
      have : e ^ 2 * (e⁻¹) ^ 2 = 1 := by field_simp [he]
      rw [this, map_one, one_mul]
    have h3 : C (e ^ 2) * (C (Δ ^ 3 / e) * Hpoly h₁ * (C e⁻¹ * homEval t U V)) =
        C e * homEval h₂ U V * homEval t U V := by
      rw [hh']
      calc C (e ^ 2) * (C (Δ ^ 3 / e) * Hpoly h₁ * (C e⁻¹ * homEval t U V))
          = C (e ^ 2 * (Δ ^ 3 / e) * e⁻¹) * (Hpoly h₁ * homEval t U V) := by
            simp only [map_mul]; ring
        _ = C (Δ ^ 3) * (Hpoly h₁ * homEval t U V) := by
            congr 1; congr 1; field_simp [he]
        _ = C (Δ ^ 3) * Hpoly h₁ * homEval t U V := by ring
    rw [h1, ht', mul_add, mul_add, h2, h3]
    have h4 : C (e ^ 2) * homEval f₂ U V + (homEval t U V ^ 2 + C e * homEval h₂ U V * homEval t U V) =
        C (Δ ^ 6) * Fpoly f₁ := by
      rw [hf']
      calc C (Δ ^ 6) * Fpoly f₁ + homEval t U V ^ 2 + C e * homEval h₂ U V * homEval t U V +
            (homEval t U V ^ 2 + C e * homEval h₂ U V * homEval t U V)
          = C (Δ ^ 6) * Fpoly f₁ +
            ((homEval t U V ^ 2 + C e * homEval h₂ U V * homEval t U V) +
             (homEval t U V ^ 2 + C e * homEval h₂ U V * homEval t U V)) := by ring
        _ = C (Δ ^ 6) * Fpoly f₁ := by rw [add_self_poly, add_zero]
    rw [← h4]; ring

private lemma isIso_trans {h₁ : Fin 4 → k} {f₁ : Fin 7 → k} {h₂ : Fin 4 → k} {f₂ : Fin 7 → k}
    {h₃ : Fin 4 → k} {f₃ : Fin 7 → k}
    (h12 : IsIso h₁ f₁ h₂ f₂) (h23 : IsIso h₂ f₂ h₃ f₃) : IsIso h₁ f₁ h₃ f₃ := by
  rw [isIso_iff_char2] at h12 h23 ⊢
  obtain ⟨a₁, b₁, c₁, d₁, e₁, t₁, hdet₁, he₁, hh₁, hf₁⟩ := h12
  obtain ⟨a₂, b₂, c₂, d₂, e₂, t₂, hdet₂, he₂, hh₂, hf₂⟩ := h23
  set U₂ := C a₂ * X + C b₂
  set V₂ := C c₂ * X + C d₂
  set a₃ := a₁ * a₂ + b₁ * c₂
  set b₃ := a₁ * b₂ + b₁ * d₂
  set c₃ := c₁ * a₂ + d₁ * c₂
  set d₃ := c₁ * b₂ + d₁ * d₂
  have hU3 : C a₁ * U₂ + C b₁ * V₂ = C a₃ * X + C b₃ := by
    simp only [U₂, V₂, a₃, b₃, map_add, map_mul]; ring
  have hV3 : C c₁ * U₂ + C d₁ * V₂ = C c₃ * X + C d₃ := by
    simp only [U₂, V₂, c₃, d₃, map_add, map_mul]; ring
  have hdet₃ : a₃ * d₃ - b₃ * c₃ ≠ 0 := by
    have : a₃ * d₃ - b₃ * c₃ = (a₁ * d₁ - b₁ * c₁) * (a₂ * d₂ - b₂ * c₂) := by
      simp only [a₃, b₃, c₃, d₃]; ring
    rw [this]; exact mul_ne_zero hdet₁ hdet₂
  have hh₁' := congrArg (fun P => homPoly 3 P U₂ V₂) hh₁
  rw [homPoly_C_mul, homPoly_Hpoly, homPoly_homEval, hU3, hV3] at hh₁'
  have hh₃ : C (e₁ * e₂) * Hpoly h₃ = homEval h₁ (C a₃ * X + C b₃) (C c₃ * X + C d₃) := by
    rw [map_mul, mul_assoc, hh₂, hh₁']
  have hT_deg : (C e₁ * Hpoly t₂ + homEval t₁ U₂ V₂).natDegree ≤ 3 :=
    le_trans (natDegree_add_le _ _) (max_le
      (le_trans (natDegree_C_mul_le _ _) (natDegree_fin_sum_le t₂))
      (natDegree_homEval_le t₁ a₂ b₂ c₂ d₂))
  obtain ⟨t₃, ht₃⟩ := poly_eq_Hpoly hT_deg
  refine ⟨a₃, b₃, c₃, d₃, e₁ * e₂, t₃, hdet₃, mul_ne_zero he₁ he₂, hh₃, ?_⟩
  have hf₁' := congrArg (fun P => homPoly 6 P U₂ V₂) hf₁
  have hdeg_eH : (C e₁ * Hpoly h₂).natDegree ≤ 3 :=
    le_trans (natDegree_C_mul_le _ _) (natDegree_fin_sum_le h₂)
  have hdeg_t₁ : (Hpoly t₁).natDegree ≤ 3 := natDegree_fin_sum_le t₁
  rw [← map_pow, homPoly_C_mul, homPoly_Fpoly, homPoly_add, homPoly_add,
      homPoly_homEval, hU3, hV3,
      homPoly_sq_six _ U₂ V₂ hdeg_t₁,
      homPoly_mul_six _ _ U₂ V₂ hdeg_eH hdeg_t₁,
      homPoly_C_mul, homPoly_Hpoly, homPoly_Hpoly] at hf₁'
  have hf₂_mul := congrArg (fun P => C e₁ ^ 2 * P) hf₂
  rw [ht₃, add_sq_poly, map_mul, mul_pow]
  have hkey : C e₁ ^ 2 * (C e₂ ^ 2 * Fpoly f₃) =
      C e₁ ^ 2 * homEval f₂ U₂ V₂ + (C e₁ * Hpoly t₂) ^ 2 +
        (C e₁ * (C e₂ * Hpoly h₃)) * (C e₁ * Hpoly t₂) := by
    rw [hf₂_mul]; ring
  rw [mul_assoc, hkey, ← map_pow, hf₁', ← hh₂]
  ring

private lemma isSmooth_h₀_f₀ (α : k) : IsSmooth (h₀ (k := k)) (f₀ α) := by
  constructor
  · intro x y ⟨_, h2, _⟩
    rw [Hpoly_h₀, eval_one, two_eq_zero_k, zero_mul, zero_add] at h2
    exact one_ne_zero h2
  · intro x y ⟨_, h2, h3⟩
    rw [Hpoly_h₀_rev] at h2 h3
    rw [Fpoly_f₀_rev] at h3
    rw [eval_pow, eval_X, two_eq_zero_k, zero_mul, zero_add] at h2
    have hx : x = 0 := eq_zero_of_pow_eq_zero h2
    subst hx
    simp only [derivative_pow, derivative_X, derivative_add, derivative_mul, derivative_C,
      zero_mul, zero_add, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one] at h3
    norm_num at h3

omit [CharP k 2] in
private lemma isSupersingular_h₀_f₀ (α : k) : IsSupersingular 2 (h₀ (k := k)) (f₀ α) := by
  unfold IsSupersingular
  simp only [↓reduceIte]
  have hempty : IsEmpty {x : k // (Hpoly (h₀ (k := k))).eval x = 0} := by
    refine ⟨fun ⟨x, hx⟩ => ?_⟩
    rw [Hpoly_h₀, eval_one] at hx
    exact one_ne_zero hx
  have : Fintype {x : k // (Hpoly (h₀ (k := k))).eval x = 0} := Fintype.ofIsEmpty
  have hcard : Nat.card {x : k // (Hpoly (h₀ (k := k))).eval x = 0} = 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  have hh3 : h₀ (k := k) 3 = 0 := rfl
  rw [hcard, hh3]
  simp

private lemma isIso_f₀_eq_pow5 {α β : k} (h : IsIso (h₀ (k := k)) (f₀ α) h₀ (f₀ β)) :
    α ^ 5 = β ^ 5 := by
  rw [isIso_iff_char2] at h
  obtain ⟨a, b, c, d, e, t, hdet, he, hh, hf⟩ := h
  rw [Hpoly_h₀, mul_one] at hh
  have hhom_h₀ : homEval (h₀ (k := k)) (C a * X + C b) (C c * X + C d) = (C c * X + C d) ^ 3 := by
    unfold homEval h₀
    simp [Fin.sum_univ_four]
  rw [hhom_h₀] at hh
  have hc : c = 0 := by
    have h3 := congrArg (fun P => P.coeff 3) hh
    have hcub : (C c * X + C d) ^ 3 =
        C (c ^ 3) * X ^ 3 + C (c ^ 2 * d) * X ^ 2 + C (c * d ^ 2) * X + C (d ^ 3) := by
      have hsq : (C c * X + C d) ^ 2 = C (c ^ 2) * X ^ 2 + C (d ^ 2) := by
        rw [add_sq_poly]; simp only [mul_pow, ← map_pow]
      calc (C c * X + C d) ^ 3 = (C c * X + C d) ^ 2 * (C c * X + C d) := by ring
        _ = (C (c ^ 2) * X ^ 2 + C (d ^ 2)) * (C c * X + C d) := by rw [hsq]
        _ = C (c ^ 3) * X ^ 3 + C (c ^ 2 * d) * X ^ 2 + C (c * d ^ 2) * X + C (d ^ 3) := by
          simp only [map_mul, map_pow]; ring
    rw [hcub] at h3
    simp only [coeff_C, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X] at h3
    norm_num at h3
    exact eq_zero_of_pow_eq_zero h3.symm
  subst hc
  simp only [map_zero, zero_mul, zero_add] at hh
  have hed : e = d ^ 3 := by
    have h0 := congrArg (fun P => P.coeff 0) hh
    simp [← map_pow] at h0
    exact h0
  have hd : d ≠ 0 := by
    intro hd0; subst hd0; simp at hdet
  have hhom_f₀ : homEval (f₀ α) (C a * X + C b) (C (0 : k) * X + C d) =
      C α * (C a * X + C b) ^ 3 * C (d ^ 3) + (C a * X + C b) ^ 5 * C d := by
    unfold homEval f₀
    simp [Fin.sum_univ_succ, ← map_pow]
  rw [Fpoly_f₀, hhom_f₀, Hpoly_h₀, mul_one] at hf
  have hsq_ab : (C a * X + C b) ^ 2 = C (a ^ 2) * X ^ 2 + C (b ^ 2) := by
    rw [add_sq_poly]; simp only [mul_pow, ← map_pow]
  have hcub_ab : (C a * X + C b) ^ 3 =
      C (a ^ 3) * X ^ 3 + C (a ^ 2 * b) * X ^ 2 + C (a * b ^ 2) * X + C (b ^ 3) := by
    calc (C a * X + C b) ^ 3 = (C a * X + C b) ^ 2 * (C a * X + C b) := by ring
      _ = (C (a ^ 2) * X ^ 2 + C (b ^ 2)) * (C a * X + C b) := by rw [hsq_ab]
      _ = C (a ^ 3) * X ^ 3 + C (a ^ 2 * b) * X ^ 2 + C (a * b ^ 2) * X + C (b ^ 3) := by
        simp only [map_mul, map_pow]; ring
  have hpow5_ab : (C a * X + C b) ^ 5 =
      C (a ^ 5) * X ^ 5 + C (a ^ 4 * b) * X ^ 4 + C (a * b ^ 4) * X + C (b ^ 5) := by
    have h4 : (C a * X + C b) ^ 4 = C (a ^ 4) * X ^ 4 + C (b ^ 4) := by
      calc (C a * X + C b) ^ 4 = ((C a * X + C b) ^ 2) ^ 2 := by ring
        _ = (C (a ^ 2) * X ^ 2 + C (b ^ 2)) ^ 2 := by rw [hsq_ab]
        _ = (C (a ^ 2) * X ^ 2) ^ 2 + (C (b ^ 2)) ^ 2 := add_sq_poly _ _
        _ = C (a ^ 4) * X ^ 4 + C (b ^ 4) := by simp only [mul_pow, ← map_pow]; ring
    calc (C a * X + C b) ^ 5 = (C a * X + C b) ^ 4 * (C a * X + C b) := by ring
      _ = (C (a ^ 4) * X ^ 4 + C (b ^ 4)) * (C a * X + C b) := by rw [h4]
      _ = C (a ^ 5) * X ^ 5 + C (a ^ 4 * b) * X ^ 4 + C (a * b ^ 4) * X + C (b ^ 5) := by
        simp only [map_mul, map_pow]; ring
  have hT_sq : Hpoly t ^ 2 =
      C (t 0 ^ 2) + C (t 1 ^ 2) * X ^ 2 + C (t 2 ^ 2) * X ^ 4 + C (t 3 ^ 2) * X ^ 6 := by
    have hH : Hpoly t = (C (t 0) + C (t 1) * X) + (C (t 2) * X ^ 2 + C (t 3) * X ^ 3) := by
      unfold Hpoly; simp [Fin.sum_univ_four]; ring
    rw [hH, add_sq_poly, add_sq_poly, add_sq_poly]
    simp only [mul_pow, ← map_pow]
    ring
  have hT : Hpoly t = C (t 0) + C (t 1) * X + C (t 2) * X ^ 2 + C (t 3) * X ^ 3 := by
    unfold Hpoly; simp [Fin.sum_univ_four]
  rw [hcub_ab, hpow5_ab, hT_sq, hT] at hf
  have ht3 : t 3 = 0 := by
    have h6 := congrArg (fun P => P.coeff 6) hf
    simp only [coeff_add, coeff_C_mul, coeff_mul_C, ← map_pow, coeff_X_pow, coeff_X, coeff_C,
      mul_add, add_mul] at h6
    norm_num at h6
    exact eq_zero_of_pow_eq_zero h6.symm
  have ha5 : a ^ 5 = d ^ 5 := by
    have h5 := congrArg (fun P => P.coeff 5) hf
    simp only [coeff_add, coeff_C_mul, coeff_mul_C, ← map_pow, coeff_X_pow, coeff_X, coeff_C,
      mul_add, add_mul] at h5
    norm_num at h5
    rw [hed] at h5
    have : d * d ^ 5 = d * a ^ 5 := by linear_combination h5
    exact (mul_left_cancel₀ hd this).symm
  have hcoeff3 : d ^ 6 * β = α * a ^ 3 * d ^ 3 := by
    have h3 := congrArg (fun P => P.coeff 3) hf
    simp only [coeff_add, coeff_C_mul, coeff_mul_C, ← map_pow, coeff_X_pow, coeff_X, coeff_C,
      mul_add, add_mul] at h3
    norm_num at h3
    rw [hed, ht3] at h3
    linear_combination h3
  have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd
  have hβd : d ^ 3 * β = α * a ^ 3 := by
    apply mul_left_cancel₀ hd3
    linear_combination hcoeff3
  have hpow : (d ^ 3 * β) ^ 5 = (α * a ^ 3) ^ 5 := congrArg (· ^ 5) hβd
  have hd15 : d ^ 15 ≠ 0 := pow_ne_zero 15 hd
  apply mul_left_cancel₀ hd15
  calc d ^ 15 * α ^ 5 = (d ^ 5) ^ 3 * α ^ 5 := by ring
    _ = (a ^ 5) ^ 3 * α ^ 5 := by rw [ha5]
    _ = (α * a ^ 3) ^ 5 := by ring
    _ = (d ^ 3 * β) ^ 5 := hpow.symm
    _ = d ^ 15 * β ^ 5 := by ring

end CharTwo

theorem w_disproof :
    ¬ (∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k],
        ∃ R : Finset ((Fin 4 → k) × (Fin 7 → k)),
          ∀ c : (Fin 4 → k) × (Fin 7 → k),
            IsSmooth c.1 c.2 → IsSupersingular p c.1 c.2 →
              ∃ c' ∈ R, IsIso c'.1 c'.2 c.1 c.2) := by
  classical
  intro H
  let k := AlgebraicClosure (ZMod 2)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨R, hR⟩ := H 2 k
  have hfin_fiber : ∀ c' : (Fin 4 → k) × (Fin 7 → k),
      {α : k | IsIso c'.1 c'.2 (h₀ (k := k)) (f₀ α)}.Finite := by
    intro c'
    by_cases hne : ∃ α₀ : k, IsIso c'.1 c'.2 h₀ (f₀ α₀)
    · obtain ⟨α₀, hα₀⟩ := hne
      have hsub : {α : k | IsIso c'.1 c'.2 h₀ (f₀ α)} ⊆
          ((X ^ 5 - C (α₀ ^ 5) : Polynomial k).roots.toFinset : Set k) := by
        intro α hα
        have hiso : IsIso (h₀ (k := k)) (f₀ α₀) h₀ (f₀ α) :=
          isIso_trans (isIso_symm hα₀) hα
        have hp5 : α₀ ^ 5 = α ^ 5 := isIso_f₀_eq_pow5 hiso
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots]
        · simp [hp5]
        · intro h0
          have h5 := congrArg (fun P => P.coeff 5) h0
          simp only [coeff_sub, coeff_X_pow, coeff_C, coeff_zero] at h5
          norm_num at h5
      exact (Finset.finite_toSet _).subset hsub
    · push Not at hne
      have : {α : k | IsIso c'.1 c'.2 h₀ (f₀ α)} = ∅ := Set.eq_empty_of_forall_notMem hne
      rw [this]
      exact Set.finite_empty
  have huniv : (Set.univ : Set k) ⊆
      ⋃ c' ∈ (R : Set ((Fin 4 → k) × (Fin 7 → k))), {α : k | IsIso c'.1 c'.2 h₀ (f₀ α)} := by
    intro α _
    obtain ⟨c', hc'R, hiso⟩ := hR (h₀, f₀ α) (isSmooth_h₀_f₀ α) (isSupersingular_h₀_f₀ α)
    exact Set.mem_biUnion hc'R hiso
  have hfin_univ : (Set.univ : Set k).Finite :=
    ((Finset.finite_toSet R).biUnion fun c' _ => hfin_fiber c').subset huniv
  have : Finite k := Set.finite_univ_iff.1 hfin_univ
  exact not_finite k

end OMA.S_mo_280023

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280023.main) := OMA.S_mo_280023.w_disproof
