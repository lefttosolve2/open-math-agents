import OMAStatements.S_oeis_a080894
import Mathlib

-- Problem: A080894: Expansion of the exponential series exp( x M(x) ) = exp( (1-sqrt(1-2x-3x^2))/(2x) ), where M(x) is the ordinary generating series
-- Upstream: formal-conjectures statements/oeis-a080894.lean:0 (declaration OMA.S_oeis_a080894.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: the site lists this entry as a known result. The recurrence
-- (R. J. Mathar, 2020, in the OEIS entry) is of the kind that follows mechanically from the
-- closure properties of D-finite power series: the exponential of an algebraic series satisfies a
-- linear differential equation with polynomial coefficients. This file is a Lean formalization of
-- such a derivation; it is not claimed as a first proof.
--
-- Proof idea. Put G = X * M, F = exp(G), H = G * F. From G = X + X G + X G^2 one gets
--   X (1 - 2X - 3X^2) G' = 2X - (1 - X) G,
-- hence the first order system
--   X (1 - 2X - 3X^2) F' = 2X F - (1 - X) H,      X^2 (1 - 3X) H' = X F + (2X - 1) H.
-- Reading off coefficients (with the convention that coefficients of negative index are 0) gives
-- two recurrences A_m, B_m valid for every integer m. With R_m the left side of the recurrence
-- to be proved, written for f_m = a(m)/m!, one has the identity
--   (m-3) R_m = 3 (m-2) R_(m-1) - (m-3)(2m-3) A_m - (m-4)(m-2)(2m-3) A_(m-1)
--               + 3 (m-3)(m-2)(2m-3) A_(m-2) + (m-3)(2m-3) B_m - (m-2)(2m-3) B_(m-1),
-- so R_m = 0 follows by induction from R_3 = 0, which is a linear consequence of
-- A_0..A_3 and B_0..B_3.

namespace A080894

open PowerSeries

/-- Coefficient with an integer index, zero for negative indices. -/
noncomputable def cz (P : PowerSeries ℚ) (m : ℤ) : ℚ := if 0 ≤ m then coeff m.toNat P else 0

lemma cz_nat (P : PowerSeries ℚ) (k : ℕ) : cz P (k : ℤ) = coeff k P := by
  simp [cz]

lemma cz_neg (P : PowerSeries ℚ) (m : ℤ) (h : m < 0) : cz P m = 0 := by
  simp [cz, not_le.mpr h]

lemma cz_add (P Q : PowerSeries ℚ) (m : ℤ) : cz (P + Q) m = cz P m + cz Q m := by
  unfold cz
  split_ifs <;> simp

lemma cz_sub (P Q : PowerSeries ℚ) (m : ℤ) : cz (P - Q) m = cz P m - cz Q m := by
  unfold cz
  split_ifs <;> simp

lemma cz_X_mul (P : PowerSeries ℚ) (m : ℤ) : cz (X * P) m = cz P (m - 1) := by
  rcases lt_trichotomy m 0 with h | h | h
  · rw [cz_neg _ _ h, cz_neg _ _ (by omega)]
  · subst h
    rw [cz_neg P (0 - 1) (by omega)]
    simp [cz]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
    have e1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((k : ℤ) + 1 - 1) = (k : ℤ) := by ring
    rw [e2, e1, cz_nat, cz_nat, coeff_succ_X_mul]

lemma cz_theta (P : PowerSeries ℚ) (m : ℤ) :
    cz (X * derivative ℚ P) m = (m : ℚ) * cz P m := by
  rcases lt_trichotomy m 0 with h | h | h
  · rw [cz_neg _ _ h, cz_neg _ _ h, mul_zero]
  · subst h
    simp [cz]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
    have e1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, cz_nat, cz_nat, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- The two first order relations between `F = exp (X * M)` and `H = X * M * F`. -/
lemma odes (M : PowerSeries ℚ) (hM : M = 1 + X * M + X ^ 2 * M ^ 2) :
    ∃ F H : PowerSeries ℚ, F = (exp ℚ).subst (X * M) ∧
      X * ((1 - 2 * X - 3 * X ^ 2) * derivative ℚ F) = 2 * X * F - (1 - X) * H ∧
      X ^ 2 * ((1 - 3 * X) * derivative ℚ H) = X * F + (2 * X - 1) * H := by
  obtain ⟨G, hGdef⟩ : ∃ G : PowerSeries ℚ, G = X * M := ⟨_, rfl⟩
  have hG : G = X + X * G + X * (G * G) := by
    rw [hGdef]
    linear_combination X * hM
  have hsub : HasSubst G := by
    rw [hGdef]
    exact HasSubst.of_constantCoeff_zero' (by simp)
  obtain ⟨F, hFdef⟩ : ∃ F : PowerSeries ℚ, F = (exp ℚ).subst G := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : PowerSeries ℚ, g1 = derivative ℚ G := ⟨_, rfl⟩
  have hdF : derivative ℚ F = F * g1 := by
    rw [hFdef, derivative_subst hsub, derivative_exp, hg1]
  have E1 : g1 = 1 + (X * g1 + G * 1) + (X * (G * g1 + G * g1) + (G * G) * 1) := by
    have h := congrArg (derivative ℚ) hG
    rw [map_add, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      derivative_X, ← hg1] at h
    simpa [smul_eq_mul] using h
  have iii : X * (1 - 2 * X - 3 * X ^ 2) * g1 = 2 * X - (1 - X) * G := by
    linear_combination (X * (1 - X - 2 * X * G)) * E1
      + (4 * X ^ 2 * g1 + 2 - (1 - X - 2 * X * G)) * hG
  refine ⟨F, G * F, by rw [hFdef, hGdef], ?_, ?_⟩
  · rw [hdF]
    linear_combination F * iii
  · have hdH : derivative ℚ (G * F) = G * (F * g1) + F * g1 := by
      rw [Derivation.leibniz, hdF, ← hg1]
      simp [smul_eq_mul]
    have h1X : (1 + X : PowerSeries ℚ) ≠ 0 := by
      intro h
      have h2 := congrArg (constantCoeff (R := ℚ)) h
      simp at h2
    apply mul_left_cancel₀ h1X
    rw [hdH]
    linear_combination X * (1 + G) * F * iii + (1 - X) * F * hG

lemma A_all (F H : PowerSeries ℚ)
    (hA : X * ((1 - 2 * X - 3 * X ^ 2) * derivative ℚ F) = 2 * X * F - (1 - X) * H) (m : ℤ) :
    (m : ℚ) * cz F m - 2 * m * cz F (m - 1) - 3 * (m - 2) * cz F (m - 2)
      + cz H m - cz H (m - 1) = 0 := by
  obtain ⟨T, hT⟩ : ∃ T : PowerSeries ℚ, T = X * derivative ℚ F := ⟨_, rfl⟩
  have hTc : ∀ j : ℤ, cz T j = (j : ℚ) * cz F j := by
    intro j
    rw [hT, cz_theta]
  have hA' : T - (X * T + X * T) - (X * (X * T) + X * (X * T) + X * (X * T))
      = (X * F + X * F) - H + X * H := by
    rw [hT]
    linear_combination hA
  have h := congrArg (fun P => cz P m) hA'
  simp only [cz_add, cz_sub, cz_X_mul, hTc] at h
  have e1 : m - 1 - 1 = m - 2 := by ring
  rw [e1] at h
  push_cast at h
  linear_combination h

lemma B_all (F H : PowerSeries ℚ)
    (hB : X ^ 2 * ((1 - 3 * X) * derivative ℚ H) = X * F + (2 * X - 1) * H) (m : ℤ) :
    cz H m + ((m : ℚ) - 3) * cz H (m - 1) - 3 * (m - 2) * cz H (m - 2) - cz F (m - 1) = 0 := by
  obtain ⟨U, hU⟩ : ∃ U : PowerSeries ℚ, U = X * derivative ℚ H := ⟨_, rfl⟩
  have hUc : ∀ j : ℤ, cz U j = (j : ℚ) * cz H j := by
    intro j
    rw [hU, cz_theta]
  have hB' : X * U - (X * (X * U) + X * (X * U) + X * (X * U))
      = X * F + (X * H + X * H) - H := by
    rw [hU]
    linear_combination hB
  have h := congrArg (fun P => cz P m) hB'
  simp only [cz_add, cz_sub, cz_X_mul, hUc] at h
  have e1 : m - 1 - 1 = m - 2 := by ring
  rw [e1] at h
  push_cast at h
  linear_combination h

lemma rec_all (F H : PowerSeries ℚ)
    (hA : ∀ m : ℤ, (m : ℚ) * cz F m - 2 * m * cz F (m - 1) - 3 * (m - 2) * cz F (m - 2)
      + cz H m - cz H (m - 1) = 0)
    (hB : ∀ m : ℤ, cz H m + ((m : ℚ) - 3) * cz H (m - 1) - 3 * (m - 2) * cz H (m - 2)
      - cz F (m - 1) = 0) :
    ∀ (k : ℕ) (m : ℤ), m = (k : ℤ) + 3 →
      (m : ℚ) * (3 - 2 * m) * cz F m + (-2 * (m : ℚ) ^ 3 + 9 * m ^ 2 - 9 * m + 1) * cz F (m - 1)
        + ((m : ℚ) - 2) * (4 * m ^ 2 - 2 * m - 3) * cz F (m - 2)
        + 3 * ((m : ℚ) - 3) * (2 * m - 1) * (m - 2) * cz F (m - 3) = 0 := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm3 : m = 3 := by simpa using hm
    subst hm3
    have A0 := hA 0
    have A1 := hA 1
    have A2 := hA 2
    have A3 := hA 3
    have B0 := hB 0
    have B1 := hB 1
    have B2 := hB 2
    have B3 := hB 3
    have n1 := cz_neg F (-1) (by norm_num)
    have n2 := cz_neg F (-2) (by norm_num)
    have n3 := cz_neg H (-1) (by norm_num)
    have n4 := cz_neg H (-2) (by norm_num)
    norm_num at A0 A1 A2 A3 B0 B1 B2 B3 ⊢
    rw [n1, n2, n3, n4] at *
    linarith
  | succ k ih =>
    intro m hm
    have R1 := ih (m - 1) (by push_cast at hm; linarith)
    have A0 := hA m
    have A1 := hA (m - 1)
    have A2 := hA (m - 2)
    have B0 := hB m
    have B1 := hB (m - 1)
    have e1 : m - 1 - 1 = m - 2 := by ring
    have e2 : m - 1 - 2 = m - 3 := by ring
    have e3 : m - 1 - 3 = m - 4 := by ring
    have e4 : m - 2 - 1 = m - 3 := by ring
    have e5 : m - 2 - 2 = m - 4 := by ring
    simp only [e1, e2, e3, e4, e5] at R1 A1 A2 B1
    push_cast at R1 A1 A2 B1
    have hne : (m : ℚ) - 3 ≠ 0 := by
      have h1 : (m : ℚ) = (k : ℚ) + 1 + 3 := by
        rw [hm]
        push_cast
        ring
      have h2 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
      rw [h1]
      linarith
    have key : ((m : ℚ) - 3) * ((m : ℚ) * (3 - 2 * m) * cz F m
        + (-2 * (m : ℚ) ^ 3 + 9 * m ^ 2 - 9 * m + 1) * cz F (m - 1)
        + ((m : ℚ) - 2) * (4 * m ^ 2 - 2 * m - 3) * cz F (m - 2)
        + 3 * ((m : ℚ) - 3) * (2 * m - 1) * (m - 2) * cz F (m - 3)) = 0 := by
      linear_combination 3 * ((m : ℚ) - 2) * R1 - ((m : ℚ) - 3) * (2 * m - 3) * A0
        - ((m : ℚ) - 4) * (m - 2) * (2 * m - 3) * A1
        + 3 * ((m : ℚ) - 3) * (m - 2) * (2 * m - 3) * A2
        + ((m : ℚ) - 3) * (2 * m - 3) * B0 - ((m : ℚ) - 2) * (2 * m - 3) * B1
    exact (mul_eq_zero.mp key).resolve_left hne

end A080894

theorem OMA.solution : type_of% @OMA.S_oeis_a080894.main := by
  intro M hM n hn
  obtain ⟨F, H, hF, hA, hB⟩ := A080894.odes M hM
  have key := A080894.rec_all F H (A080894.A_all F H hA) (A080894.B_all F H hB)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have h := key k ((k : ℤ) + 3) rfl
  have e0 : ((k : ℤ) + 3) = ((k + 3 : ℕ) : ℤ) := by push_cast; ring
  have e1 : ((k : ℤ) + 3 - 1) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((k : ℤ) + 3 - 2) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  have e3 : ((k : ℤ) + 3 - 3) = ((k : ℕ) : ℤ) := by ring
  rw [e1, e2, e3, e0, A080894.cz_nat, A080894.cz_nat, A080894.cz_nat, A080894.cz_nat] at h
  unfold OMA.S_oeis_a080894.a
  rw [← hF]
  have s1 : k + 3 - 1 = k + 2 := rfl
  have s2 : k + 3 - 2 = k + 1 := rfl
  have s3 : k + 3 - 3 = k := by omega
  rw [s1, s2, s3]
  have f1 : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * k.factorial := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have f2 : ((k + 2).factorial : ℚ) = ((k : ℚ) + 2) * (((k : ℚ) + 1) * k.factorial) := by
    rw [Nat.factorial_succ, Nat.cast_mul, f1]
    push_cast
    ring
  have f3 : ((k + 3).factorial : ℚ)
      = ((k : ℚ) + 3) * (((k : ℚ) + 2) * (((k : ℚ) + 1) * k.factorial)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, f2]
    push_cast
    ring
  rw [f3, f2, f1]
  push_cast at h ⊢
  linear_combination ((k : ℚ) + 1) * (k + 2) * k.factorial * h
