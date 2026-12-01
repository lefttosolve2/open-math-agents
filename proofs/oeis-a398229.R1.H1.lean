import OMAReductions.R_oeis_a398229_R1
import Mathlib

open Polynomial

namespace MesirovSweet

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> (first | (left; rfl) | (right; rfl))

private lemma zmod2_sq (x : ZMod 2) : x ^ 2 = x := by
  rcases zmod2_cases x with rfl | rfl <;> decide

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

private lemma two_poly_zero : (2 : (ZMod 2)[X]) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← Polynomial.C_ofNat, h, Polynomial.C_0]

private lemma poly_add_self (p : (ZMod 2)[X]) : p + p = 0 := by
  ext n
  simp [zmod2_add_self]

private lemma poly_add_sq (p q : (ZMod 2)[X]) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  have h : (p + q) ^ 2 = p ^ 2 + q ^ 2 + 2 * (p * q) := by ring
  rw [h, two_poly_zero, zero_mul, add_zero]

private lemma sum_sq_zmod2 {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, poly_add_sq, ih]

private lemma monic_of_ne_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) : f.Monic := by
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  rcases zmod2_cases f.leadingCoeff with h0 | h1
  · exact absurd h0 hlc
  · exact h1

private lemma coeff_sq_even (p : (ZMod 2)[X]) (k : ℕ) :
    (p ^ 2).coeff (2 * k) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [poly_add_sq, coeff_add, coeff_add, hp, hq]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, mul_pow, ← C_pow, zmod2_sq, ← pow_mul, mul_comm m 2]
    simp only [coeff_C_mul, coeff_X_pow]
    by_cases hmk : m = k
    · subst hmk; simp
    · have hne : 2 * k ≠ 2 * m := by omega
      have hkm : k ≠ m := by omega
      rw [if_neg hne, mul_zero, if_neg hkm, mul_zero]

private lemma coeff_sq_odd (p : (ZMod 2)[X]) (k : ℕ) :
    (p ^ 2).coeff (2 * k + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [poly_add_sq, coeff_add, hp, hq, add_zero]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, mul_pow, ← C_pow, zmod2_sq, ← pow_mul,
      coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]

private lemma coeff_X_mul_sq_even (p : (ZMod 2)[X]) (k : ℕ) :
    (X * p ^ 2).coeff (2 * k) = 0 := by
  rcases k with _ | k
  · simp
  · have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h, coeff_X_mul, coeff_sq_odd]

private lemma zmod2_linear_alt {V : Type*} [AddCommMonoid V]
    (n : ℕ) (L : V → Fin n → ZMod 2) (φ : V → ZMod 2)
    (hL : ∀ x y i, L (x + y) i = L x i + L y i)
    (hφ : ∀ x y, φ (x + y) = φ x + φ y) :
    (∃ v : V, φ v = 1 ∧ ∀ i, L v i = 0) ∨
    (∃ u : Fin n → ZMod 2, ∀ v : V, φ v = ∑ i : Fin n, u i * L v i) := by
  revert L φ hL hφ
  induction n with
  | zero =>
    intro L φ _ _
    by_cases hex : ∃ v : V, φ v = 1
    · rcases hex with ⟨v, hv⟩
      exact Or.inl ⟨v, hv, fun i => Fin.elim0 i⟩
    · refine Or.inr ⟨0, fun v => ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rcases zmod2_cases (φ v) with h0 | h1
      · exact h0
      · exact absurd ⟨v, h1⟩ hex
  | succ n ih =>
    intro L φ hL hφ
    let L' : V → Fin n → ZMod 2 := fun v i => L v i.succ
    rcases ih L' φ (fun x y i => hL x y i.succ) hφ with ⟨v0, hv0, hL'0⟩ | ⟨u', hu'⟩
    · rcases zmod2_cases (L v0 0) with hv00 | hv01
      · exact Or.inl ⟨v0, hv0, fun i => Fin.cases hv00 (fun j => hL'0 j) i⟩
      · let φ1 : V → ZMod 2 := fun v => φ v + L v 0
        have hφ1 : ∀ x y, φ1 (x + y) = φ1 x + φ1 y := fun x y => by
          dsimp [φ1]; rw [hφ, hL]; ring
        rcases ih L' φ1 (fun x y i => hL x y i.succ) hφ1 with ⟨w, hw1, hL'w⟩ | ⟨u', hu'⟩
        · rcases zmod2_cases (L w 0) with hw0 | hw10
          · have hφw : φ w = 1 := by
              dsimp [φ1] at hw1; rw [hw0, add_zero] at hw1; exact hw1
            exact Or.inl ⟨w, hφw, fun i => Fin.cases hw0 (fun j => hL'w j) i⟩
          · refine Or.inl ⟨w + v0, ?_, ?_⟩
            · dsimp [φ1] at hw1
              rw [hw10] at hw1
              rw [hφ, hv0, hw1]
            · refine fun i => Fin.cases ?_ (fun j => ?_) i
              · rw [hL, hw10, hv01, zmod2_add_self]
              · dsimp [L'] at hL'w hL'0
                rw [hL, hL'w j, hL'0 j, add_zero]
        · refine Or.inr ⟨Fin.cons 1 u', fun v => ?_⟩
          rw [Fin.sum_univ_succ, Fin.cons_zero, one_mul]
          simp only [Fin.cons_succ]
          have h := hu' v
          dsimp [φ1, L'] at h
          rw [← h, add_comm (L v 0), add_assoc, zmod2_add_self, add_zero]
    · refine Or.inr ⟨Fin.cons 0 u', fun v => ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero, zero_mul, zero_add]
      simp only [Fin.cons_succ]
      exact hu' v

private lemma add_divByMonic_eq {g : (ZMod 2)[X]} (hg : g.Monic) (p₁ p₂ : (ZMod 2)[X]) :
    (p₁ + p₂) /ₘ g = p₁ /ₘ g + p₂ /ₘ g := by
  refine (div_modByMonic_unique (p₁ /ₘ g + p₂ /ₘ g) (p₁ %ₘ g + p₂ %ₘ g) hg ⟨?_, ?_⟩).1
  · linear_combination modByMonic_add_div p₁ g + modByMonic_add_div p₂ g
  · exact (degree_add_le _ _).trans_lt
      (max_lt (degree_modByMonic_lt _ hg) (degree_modByMonic_lt _ hg))

private lemma C_mul_modByMonic (g : (ZMod 2)[X]) (a : ZMod 2) (p : (ZMod 2)[X]) :
    (C a * p) %ₘ g = C a * (p %ₘ g) := by
  rcases zmod2_cases a with rfl | rfl <;> simp

private lemma sum_modByMonic {ι : Type*} (g : (ZMod 2)[X]) (s : Finset ι) (f : ι → (ZMod 2)[X]) :
    (∑ i ∈ s, f i) %ₘ g = ∑ i ∈ s, (f i) %ₘ g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_modByMonic, ih]

private noncomputable def cCoeff (g : (ZMod 2)[X]) (i : ℕ) (r : (ZMod 2)[X]) : ZMod 2 :=
  ((r * X ^ (i - 1)) %ₘ g).coeff (g.natDegree - 1)

private lemma cCoeff_add (g : (ZMod 2)[X]) (i : ℕ) (r₁ r₂ : (ZMod 2)[X]) :
    cCoeff g i (r₁ + r₂) = cCoeff g i r₁ + cCoeff g i r₂ := by
  simp only [cCoeff, add_mul, add_modByMonic, coeff_add]

private lemma divByMonic_X_pow_coeff {g : (ZMod 2)[X]} (hg : g.Monic) (hd : 1 ≤ g.natDegree)
    (r : (ZMod 2)[X]) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * g.natDegree) :
    ((r * X ^ (2 * g.natDegree)) /ₘ g).coeff (2 * g.natDegree - i) = cCoeff g i r := by
  have hg1 : g ≠ 1 := by
    intro h1; rw [h1, natDegree_one] at hd; omega
  set d := g.natDegree
  set m := 2 * d - i
  have hm_eq : i - 1 + (m + 1) = 2 * d := by omega
  let Q := (r * X ^ (i - 1)) /ₘ g
  let R := (r * X ^ (i - 1)) %ₘ g
  have hQR : R + g * Q = r * X ^ (i - 1) := modByMonic_add_div _ _
  have hsplit : r * X ^ (2 * d) = g * (Q * X ^ (m + 1)) + R * X ^ (m + 1) := by
    calc r * X ^ (2 * d)
        = r * X ^ (i - 1 + (m + 1)) := by rw [hm_eq]
      _ = r * X ^ (i - 1) * X ^ (m + 1) := by rw [pow_add, mul_assoc]
      _ = (R + g * Q) * X ^ (m + 1) := by rw [hQR]
      _ = g * (Q * X ^ (m + 1)) + R * X ^ (m + 1) := by ring
  have hdiv : (r * X ^ (2 * d)) /ₘ g = Q * X ^ (m + 1) + (R * X ^ (m + 1)) /ₘ g := by
    rw [hsplit, add_divByMonic_eq hg, mul_divByMonic_cancel_left _ hg]
  have hQm : (Q * X ^ (m + 1)).coeff m = 0 := by
    rw [coeff_mul_X_pow', if_neg (by omega)]
  rw [hdiv, coeff_add, hQm, zero_add]
  let q' := (R * X ^ (m + 1)) /ₘ g
  let r' := (R * X ^ (m + 1)) %ₘ g
  change q'.coeff m = R.coeff (d - 1)
  have hr'q' : r' + g * q' = R * X ^ (m + 1) := modByMonic_add_div _ _
  have hR_lt : R.natDegree < d := natDegree_modByMonic_lt _ hg hg1
  have hr'_lt : r'.natDegree < d := natDegree_modByMonic_lt _ hg hg1
  have hq'_le : q'.natDegree ≤ m := by
    rw [show q' = (R * X ^ (m + 1)) /ₘ g from rfl, natDegree_divByMonic _ hg]
    have hRX : (R * X ^ (m + 1)).natDegree ≤ m + d := by
      calc (R * X ^ (m + 1)).natDegree
          ≤ R.natDegree + (X ^ (m + 1) : (ZMod 2)[X]).natDegree := natDegree_mul_le
        _ ≤ (d - 1) + (m + 1) := Nat.add_le_add (by omega) (natDegree_X_pow_le (m + 1))
        _ = m + d := by omega
    omega
  have hcoeff := congr_arg (fun p : (ZMod 2)[X] => p.coeff (m + d)) hr'q'
  have hr'_zero : r'.coeff (m + d) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hRX_coeff : (R * X ^ (m + 1)).coeff (m + d) = R.coeff (d - 1) := by
    have hmd : m + d = (d - 1) + (m + 1) := by omega
    rw [hmd, coeff_mul_X_pow]
  have hgq'_coeff : (g * q').coeff (m + d) = q'.coeff m := by
    rw [coeff_mul, Finset.sum_eq_single (d, m)]
    · have hgd : g.coeff d = 1 := hg
      rw [hgd, one_mul]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases hp1 : d < p.1
      · rw [coeff_eq_zero_of_natDegree_lt hp1, zero_mul]
      · have hp2 : m < p.2 := by
          by_contra hle
          apply hne
          ext <;> (dsimp; omega)
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq'_le hp2), mul_zero]
    · intro hnot
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_comm d m)) hnot
  rw [coeff_add, hr'_zero, zero_add, hgq'_coeff, hRX_coeff] at hcoeff
  exact hcoeff

private noncomputable def P (g r : (ZMod 2)[X]) : (ZMod 2)[X] :=
  g ^ 2 + (X + 1) * g * r + r ^ 2

private lemma P_even_zero_of_cCoeff {g r : (ZMod 2)[X]} (hg : g.Monic) (hd : 1 ≤ g.natDegree)
    (hr_bound : ∀ j ≥ g.natDegree, r.coeff j = 0)
    (hc1 : cCoeff g 1 r = 1)
    (hc : ∀ i, 1 ≤ i → i ≤ g.natDegree - 1 →
      cCoeff g i r + cCoeff g (2 * i) r + cCoeff g (2 * i + 1) r = 0) :
    ∀ k ≥ 1, (P g r).coeff (2 * k) = 0 := by
  have hg1 : g ≠ 1 := by
    intro h1; rw [h1, natDegree_one] at hd; omega
  set d := g.natDegree
  let S := (r * X ^ (2 * d)) /ₘ g
  let R := (r * X ^ (2 * d)) %ₘ g
  have hS_zero : ∀ j ≥ 2 * d, S.coeff j = 0 := by
    intro j hj
    by_cases hr0 : r = 0
    · dsimp [S]; rw [hr0, zero_mul, zero_divByMonic, coeff_zero]
    · have hrdeg : r.natDegree < d := by
        by_contra hge
        exact Polynomial.leadingCoeff_ne_zero.mpr hr0 (hr_bound r.natDegree (not_lt.mp hge))
      have hSdeg : S.natDegree < 2 * d := by
        rw [show S = (r * X ^ (2 * d)) /ₘ g from rfl, natDegree_divByMonic _ hg]
        have hrX : (r * X ^ (2 * d)).natDegree ≤ (d - 1) + 2 * d := by
          calc (r * X ^ (2 * d)).natDegree
              ≤ r.natDegree + (X ^ (2 * d) : (ZMod 2)[X]).natDegree := natDegree_mul_le
            _ ≤ (d - 1) + 2 * d := Nat.add_le_add (by omega) (natDegree_X_pow_le (2 * d))
        omega
      exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hSdeg hj)
  let T := X ^ (4 * d) + (X + 1) * X ^ (2 * d) * S + S ^ 2
  have hT_even : ∀ m ≥ d + 1, T.coeff (2 * m) = 0 := by
    intro m hm
    have hT_rw : T = X ^ (4 * d) + S * X ^ (2 * d + 1) + S * X ^ (2 * d) + S ^ 2 := by
      dsimp [T]; ring
    rw [hT_rw, coeff_add, coeff_add, coeff_add, coeff_sq_even]
    rcases lt_trichotomy m (2 * d) with hlt | rfl | hgt
    · set i := 2 * d - m
      have hi1 : 1 ≤ i := by omega
      have hi2 : i ≤ d - 1 := by omega
      have hX4 : (X ^ (4 * d) : (ZMod 2)[X]).coeff (2 * m) = 0 := by
        rw [coeff_X_pow, if_neg (by omega)]
      have hS1 : (S * X ^ (2 * d + 1)).coeff (2 * m) = cCoeff g (2 * i + 1) r := by
        rw [coeff_mul_X_pow', if_pos (by omega)]
        have idx_eq : 2 * m - (2 * d + 1) = 2 * d - (2 * i + 1) := by omega
        rw [idx_eq]
        exact divByMonic_X_pow_coeff hg hd r (by omega) (by omega)
      have hS0 : (S * X ^ (2 * d)).coeff (2 * m) = cCoeff g (2 * i) r := by
        rw [coeff_mul_X_pow', if_pos (by omega)]
        have idx_eq : 2 * m - 2 * d = 2 * d - 2 * i := by omega
        rw [idx_eq]
        exact divByMonic_X_pow_coeff hg hd r (by omega) (by omega)
      have hSm : S.coeff m = cCoeff g i r := by
        have idx_eq : m = 2 * d - i := by omega
        rw [idx_eq]
        exact divByMonic_X_pow_coeff hg hd r hi1 (by omega)
      rw [hX4, hS1, hS0, hSm, zero_add]
      have hrel := hc i hi1 hi2
      linear_combination hrel
    · have hX4 : (X ^ (4 * d) : (ZMod 2)[X]).coeff (2 * (2 * d)) = 1 := by
        have h4 : 2 * (2 * d) = 4 * d := by ring
        rw [h4, coeff_X_pow_self]
      have hS1 : (S * X ^ (2 * d + 1)).coeff (2 * (2 * d)) = 1 := by
        rw [coeff_mul_X_pow', if_pos (by omega)]
        have idx_eq : 2 * (2 * d) - (2 * d + 1) = 2 * d - 1 := by omega
        rw [idx_eq, divByMonic_X_pow_coeff hg hd r le_rfl (by omega), hc1]
      have hS0 : (S * X ^ (2 * d)).coeff (2 * (2 * d)) = 0 := by
        rw [coeff_mul_X_pow', if_pos (by omega)]
        have idx_eq : 2 * (2 * d) - 2 * d = 2 * d := by omega
        rw [idx_eq, hS_zero (2 * d) le_rfl]
      rw [hX4, hS1, hS0, hS_zero (2 * d) le_rfl, zmod2_add_self, add_zero, add_zero]
    · have hX4 : (X ^ (4 * d) : (ZMod 2)[X]).coeff (2 * m) = 0 := by
        rw [coeff_X_pow, if_neg (by omega)]
      have hS1 : (S * X ^ (2 * d + 1)).coeff (2 * m) = 0 := by
        rw [coeff_mul_X_pow', if_pos (by omega)]
        exact hS_zero _ (by omega)
      have hS0 : (S * X ^ (2 * d)).coeff (2 * m) = 0 := by
        rw [coeff_mul_X_pow', if_pos (by omega)]
        exact hS_zero _ (by omega)
      rw [hX4, hS1, hS0, hS_zero m (by omega)]
      simp
  intro k hk
  have hrX : r * X ^ (2 * d) = R + g * S := (modByMonic_add_div _ _).symm
  have hrX2 : (r * X ^ (2 * d)) ^ 2 = R ^ 2 + g ^ 2 * S ^ 2 := by
    rw [hrX, poly_add_sq, mul_pow]
  have hP_id : P g r * X ^ (4 * d) = g ^ 2 * T + ((X + 1) * g * R * X ^ (2 * d) + R ^ 2) := by
    have h1 : P g r * X ^ (4 * d) =
        g ^ 2 * X ^ (4 * d) + (X + 1) * g * (r * X ^ (2 * d)) * X ^ (2 * d) +
        (r * X ^ (2 * d)) ^ 2 := by
      dsimp [P]; ring
    rw [h1, hrX2, hrX]
    dsimp [T]
    ring
  have hR_lt : R.natDegree < d := natDegree_modByMonic_lt _ hg hg1
  have hX1_deg : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 := by
    calc (X + 1 : (ZMod 2)[X]).natDegree
        ≤ max (X : (ZMod 2)[X]).natDegree (1 : (ZMod 2)[X]).natDegree := natDegree_add_le _ _
      _ ≤ max 1 0 := max_le_max natDegree_X_le (by simp)
      _ = 1 := by omega
  have hE1_deg : ((X + 1) * g * R * X ^ (2 * d)).natDegree ≤ 4 * d := by
    calc ((X + 1) * g * R * X ^ (2 * d)).natDegree
        ≤ ((X + 1) * g * R).natDegree + (X ^ (2 * d) : (ZMod 2)[X]).natDegree := natDegree_mul_le
      _ ≤ ((X + 1) * g).natDegree + R.natDegree + 2 * d :=
          Nat.add_le_add natDegree_mul_le (natDegree_X_pow_le _)
      _ ≤ (X + 1).natDegree + d + (d - 1) + 2 * d := by
          have := @natDegree_mul_le _ _ (X + 1) g
          omega
      _ ≤ 4 * d := by omega
  have hE2_deg : (R ^ 2).natDegree ≤ 4 * d := by
    have := Polynomial.natDegree_pow_le (p := R) (n := 2)
    omega
  have hE_zero : ((X + 1) * g * R * X ^ (2 * d) + R ^ 2).coeff (2 * k + 4 * d) = 0 := by
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
  have hgT_zero : (g ^ 2 * T).coeff (2 * k + 4 * d) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases Nat.even_or_odd' p.1 with ⟨j, hp1 | hp1⟩
    · rw [hp1, coeff_sq_even]
      by_cases hjd : d < j
      · rw [coeff_eq_zero_of_natDegree_lt hjd, zero_mul]
      · have hp2 : p.2 = 2 * (2 * d + k - j) := by omega
        rw [hp2, hT_even (2 * d + k - j) (by omega), mul_zero]
    · rw [hp1, coeff_sq_odd, zero_mul]
  have hlhs : (P g r * X ^ (4 * d)).coeff (2 * k + 4 * d) = (P g r).coeff (2 * k) :=
    coeff_mul_X_pow _ _ _
  rw [← hlhs, hP_id, coeff_add, hgT_zero, hE_zero, add_zero]

private lemma dvd_of_mod_coeff_zero {g U : (ZMod 2)[X]} (hg : g.Monic) (hd : 1 ≤ g.natDegree)
    (h : ∀ m < g.natDegree, ((X ^ m * U) %ₘ g).coeff (g.natDegree - 1) = 0) :
    g ∣ U := by
  rw [← modByMonic_eq_zero_iff_dvd hg]
  by_contra hR0
  have hg1 : g ≠ 1 := by
    intro h1; rw [h1, natDegree_one] at hd; omega
  set d := g.natDegree
  set R := U %ₘ g
  have hR_lt : R.natDegree < d := natDegree_modByMonic_lt _ hg hg1
  set k := R.natDegree
  set m := d - 1 - k
  have hm_lt : m < d := by omega
  have hmul_eq : X ^ m * U = X ^ m * R + g * (X ^ m * (U /ₘ g)) := by
    have h1 := congr_arg (fun p : (ZMod 2)[X] => X ^ m * p) (modByMonic_add_div U g).symm
    calc X ^ m * U = X ^ m * (R + g * (U /ₘ g)) := h1
      _ = X ^ m * R + g * (X ^ m * (U /ₘ g)) := by ring
  have hXR_deg : (X ^ m * R).degree < g.degree := by
    have hX0 : (X ^ m : (ZMod 2)[X]) ≠ 0 := pow_ne_zero m X_ne_zero
    refine Polynomial.degree_lt_degree ?_
    rw [Polynomial.natDegree_mul hX0 hR0, Polynomial.natDegree_X_pow]
    omega
  have hmod_eq : (X ^ m * U) %ₘ g = X ^ m * R := by
    rw [hmul_eq, add_modByMonic, self_mul_modByMonic hg, add_zero,
      (modByMonic_eq_self_iff hg).mpr hXR_deg]
  have hcoeff1 : (X ^ m * R).coeff (d - 1) = 1 := by
    have hdm : d - 1 = k + m := by omega
    rw [mul_comm, hdm, coeff_mul_X_pow]
    exact monic_of_ne_zero hR0
  have h0 := h m hm_lt
  rw [hmod_eq, hcoeff1] at h0
  exact one_ne_zero h0

private noncomputable def vecToPoly {d : ℕ} (v : Fin d → ZMod 2) : (ZMod 2)[X] :=
  ∑ j : Fin d, C (v j) * X ^ j.1

private lemma vecToPoly_add {d : ℕ} (v w : Fin d → ZMod 2) :
    vecToPoly (v + w) = vecToPoly v + vecToPoly w := by
  simp only [vecToPoly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private lemma vecToPoly_bound {d : ℕ} (v : Fin d → ZMod 2) {j : ℕ} (hj : d ≤ j) :
    (vecToPoly v).coeff j = 0 := by
  simp only [vecToPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg (by omega), mul_zero]

private lemma vecToPoly_single {d : ℕ} (m : Fin d) :
    vecToPoly (Pi.single m 1) = X ^ m.1 := by
  dsimp [vecToPoly]
  rw [Finset.sum_eq_single m]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hm; exact absurd (Finset.mem_univ m) hm

private noncomputable def polyA {n : ℕ} (u : Fin n → ZMod 2) : (ZMod 2)[X] :=
  ∑ idx : Fin n, C (u idx) * X ^ idx.1

private lemma polyA_sq {n : ℕ} (u : Fin n → ZMod 2) :
    (polyA u) ^ 2 = ∑ idx : Fin n, C (u idx) * X ^ (2 * idx.1) := by
  unfold polyA
  rw [sum_sq_zmod2]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [mul_pow, ← C_pow, zmod2_sq, ← pow_mul, mul_comm idx.1 2]

private lemma mul_polyU_expand {n : ℕ} (u : Fin n → ZMod 2) (r : (ZMod 2)[X]) :
    r * (1 + polyA u + (X + X ^ 2) * (polyA u) ^ 2) = r * X ^ 0 +
      ∑ idx : Fin n, C (u idx) *
        (r * X ^ idx.1 + r * X ^ (2 * idx.1 + 1) + r * X ^ (2 * idx.1 + 2)) := by
  rw [mul_add, mul_add, mul_one, polyA_sq]
  unfold polyA
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · rw [pow_zero, mul_one]
  · refine Finset.sum_congr rfl fun idx _ => ?_
    ring

private lemma polyA_natDegree_le {d : ℕ} (hd4 : 4 ≤ d) (u : Fin (d - 1) → ZMod 2) :
    (polyA u).natDegree ≤ d - 2 := by
  by_contra hgt
  have hle := not_le.mp hgt
  have hA0 : polyA u ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hle; omega
  have hcoeff0 : (polyA u).coeff (polyA u).natDegree = 0 := by
    set k := (polyA u).natDegree
    have hk_gt : d - 2 < k := hle
    unfold polyA
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun idx _ => ?_
    have hidx_lt : idx.1 < d - 1 := idx.2
    have hne : k ≠ idx.1 := by omega
    rw [if_neg hne, mul_zero]
  exact Polynomial.leadingCoeff_ne_zero.mpr hA0 hcoeff0

private lemma polyU_factor (A : (ZMod 2)[X]) :
    X * (X + 1) * (1 + A + (X + X ^ 2) * A ^ 2) =
      (X * ((X + 1) * A + 1)) * ((X + 1) * (X * A + 1)) := by
  let Y : (ZMod 2)[X] := X * (X + 1) * A + X
  have hY1 : X * ((X + 1) * A + 1) = Y := by dsimp [Y]; ring
  have hY2 : (X + 1) * (X * A + 1) = Y + 1 := by dsimp [Y]; ring
  have hYsq : Y ^ 2 = X ^ 2 * (X ^ 2 + 1) * A ^ 2 + X ^ 2 := by
    dsimp [Y]
    rw [poly_add_sq, mul_pow, mul_pow, poly_add_sq, one_pow]
  have hX12 : (X + 1) * (X + X ^ 2 : (ZMod 2)[X]) = X * (X ^ 2 + 1) := by
    rw [show (X + X ^ 2 : (ZMod 2)[X]) = X * (X + 1) by ring,
      ← mul_assoc, mul_comm (X + 1) X, mul_assoc, ← sq, poly_add_sq, one_pow]
  rw [hY1, hY2, show Y * (Y + 1) = Y ^ 2 + Y by ring, hYsq]
  dsimp [Y]
  calc X * (X + 1) * (1 + A + (X + X ^ 2) * A ^ 2)
      = X * (X + 1) + X * (X + 1) * A + X * ((X + 1) * (X + X ^ 2)) * A ^ 2 := by ring
    _ = X * (X + 1) + X * (X + 1) * A + X * (X * (X ^ 2 + 1)) * A ^ 2 := by rw [hX12]
    _ = X ^ 2 * (X ^ 2 + 1) * A ^ 2 + X ^ 2 + (X * (X + 1) * A + X) := by ring

private lemma exists_r_for_irred {g : (ZMod 2)[X]} (hg : g.Monic) (hd4 : 4 ≤ g.natDegree)
    (hirr : Irreducible g) :
    ∃ r : (ZMod 2)[X], (∀ j ≥ g.natDegree, r.coeff j = 0) ∧
      (∀ k ≥ 1, (P g r).coeff (2 * k) = 0) := by
  set d := g.natDegree
  let L : (Fin d → ZMod 2) → Fin (d - 1) → ZMod 2 := fun v idx =>
    cCoeff g (idx.1 + 1) (vecToPoly v) +
    cCoeff g (2 * (idx.1 + 1)) (vecToPoly v) +
    cCoeff g (2 * (idx.1 + 1) + 1) (vecToPoly v)
  let φ : (Fin d → ZMod 2) → ZMod 2 := fun v => cCoeff g 1 (vecToPoly v)
  have hL : ∀ x y i, L (x + y) i = L x i + L y i := by
    intro x y i; dsimp [L]; simp only [vecToPoly_add, cCoeff_add]; ring
  have hφ : ∀ x y, φ (x + y) = φ x + φ y := by
    intro x y; dsimp [φ]; rw [vecToPoly_add, cCoeff_add]
  rcases zmod2_linear_alt (d - 1) L φ hL hφ with ⟨v, hv1, hLv⟩ | ⟨u, hu⟩
  · refine ⟨vecToPoly v, fun j hj => vecToPoly_bound v hj, ?_⟩
    refine P_even_zero_of_cCoeff hg (by omega) (fun j hj => vecToPoly_bound v hj) hv1 ?_
    intro i hi1 hi2
    have hidx := hLv ⟨i - 1, by omega⟩
    dsimp [L] at hidx
    have heq1 : i - 1 + 1 = i := by omega
    rw [heq1] at hidx
    exact hidx
  · exfalso
    have hdvdU : g ∣ (1 + polyA u + (X + X ^ 2) * (polyA u) ^ 2) := by
      refine dvd_of_mod_coeff_zero hg (by omega) fun m hm => ?_
      have hv_eq : vecToPoly (Pi.single ⟨m, hm⟩ 1) = X ^ m := vecToPoly_single ⟨m, hm⟩
      rw [mul_polyU_expand u (X ^ m), add_modByMonic, sum_modByMonic, coeff_add, finsetSum_coeff]
      have hterm0 : ((X ^ m * X ^ 0) %ₘ g).coeff (d - 1) = φ (Pi.single ⟨m, hm⟩ 1) := by
        dsimp [φ, cCoeff]
        rw [hv_eq]
      have hterms : (∑ idx : Fin (d - 1),
          ((C (u idx) * (X ^ m * X ^ idx.1 + X ^ m * X ^ (2 * idx.1 + 1) +
            X ^ m * X ^ (2 * idx.1 + 2))) %ₘ g).coeff (d - 1)) =
          ∑ idx : Fin (d - 1), u idx * L (Pi.single ⟨m, hm⟩ 1) idx := by
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [C_mul_modByMonic, coeff_C_mul, add_modByMonic, add_modByMonic, coeff_add, coeff_add]
        dsimp [L, cCoeff]
        rw [hv_eq]
        have e2 : 2 * (idx.1 + 1) - 1 = 2 * idx.1 + 1 := by omega
        have e3 : 2 * (idx.1 + 1) = 2 * idx.1 + 2 := by omega
        rw [e2, e3]
      rw [hterm0, hterms, hu (Pi.single ⟨m, hm⟩ 1), zmod2_add_self]
    have hA_deg : (polyA u).natDegree ≤ d - 2 := polyA_natDegree_le hd4 u
    have hX1_deg : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 := by
      calc (X + 1 : (ZMod 2)[X]).natDegree
          ≤ max (X : (ZMod 2)[X]).natDegree (1 : (ZMod 2)[X]).natDegree := natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max natDegree_X_le (by simp)
        _ = 1 := by omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hprime : Prime g := irreducible_iff_prime.mp hirr
    have hdvd_prod : g ∣ (X * ((X + 1) * polyA u + 1)) * ((X + 1) * (X * polyA u + 1)) :=
      polyU_factor (polyA u) ▸ dvd_mul_of_dvd_right hdvdU (X * (X + 1))
    rcases hprime.dvd_or_dvd hdvd_prod with hdvd1 | hdvd2
    · rcases hprime.dvd_or_dvd hdvd1 with hgX | hgF1
      · have hle := Polynomial.natDegree_le_of_dvd hgX X_ne_zero
        rw [natDegree_X] at hle
        omega
      · have hF1_ne : (X + 1) * polyA u + 1 ≠ 0 := by
          intro h0
          have hev := congr_arg (Polynomial.eval (1 : ZMod 2)) h0
          simp [zmod2_add_self] at hev
        have hF1_deg : ((X + 1) * polyA u + 1).natDegree ≤ d - 1 := by
          calc ((X + 1) * polyA u + 1).natDegree
              ≤ max ((X + 1) * polyA u).natDegree (1 : (ZMod 2)[X]).natDegree := natDegree_add_le _ _
            _ ≤ max ((X + 1).natDegree + (polyA u).natDegree) 0 :=
                max_le_max natDegree_mul_le (by simp)
            _ ≤ d - 1 := by omega
        have hle := Polynomial.natDegree_le_of_dvd hgF1 hF1_ne
        omega
    · rcases hprime.dvd_or_dvd hdvd2 with hgX1 | hgF2
      · have hX1_ne : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
          intro h0
          have hc := congr_arg (fun p : (ZMod 2)[X] => p.coeff 1) h0
          simp [Polynomial.coeff_one] at hc
        have hle := Polynomial.natDegree_le_of_dvd hgX1 hX1_ne
        omega
      · have hF2_ne : X * polyA u + 1 ≠ 0 := by
          intro h0
          have hc := congr_arg (fun p : (ZMod 2)[X] => p.coeff 0) h0
          simp at hc
        have hF2_deg : (X * polyA u + 1).natDegree ≤ d - 1 := by
          calc (X * polyA u + 1).natDegree
              ≤ max (X * polyA u).natDegree (1 : (ZMod 2)[X]).natDegree := natDegree_add_le _ _
            _ ≤ max ((X : (ZMod 2)[X]).natDegree + (polyA u).natDegree) 0 :=
                max_le_max natDegree_mul_le (by simp)
            _ ≤ max (1 + (d - 2)) 0 := max_le_max (Nat.add_le_add natDegree_X_le hA_deg) le_rfl
            _ ≤ d - 1 := by omega
        have hle := Polynomial.natDegree_le_of_dvd hgF2 hF2_ne
        omega

private lemma deg_r_of_P_even_zero {g r : (ZMod 2)[X]} {d : ℕ}
    (hg : g.Monic) (hgd : g.natDegree = d) (hd1 : 1 ≤ d)
    (hr_bound : ∀ j ≥ d, r.coeff j = 0)
    (hP : ∀ k ≥ 1, (P g r).coeff (2 * k) = 0) :
    r.Monic ∧ r.natDegree = d - 1 := by
  have hPd := hP d hd1
  have hP_rw : P g r = g ^ 2 + g * r * X + g * r + r ^ 2 := by
    dsimp [P]; ring
  rw [hP_rw, coeff_add, coeff_add, coeff_add, coeff_sq_even, coeff_sq_even] at hPd
  have hgd_coeff : g.coeff d = 1 := by rw [← hgd]; exact hg
  have hrd_coeff : r.coeff d = 0 := hr_bound d le_rfl
  have hgr_2d : (g * r).coeff (2 * d) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp1 : d < p.1
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · rw [hr_bound p.2 (by omega), mul_zero]
  have hgrX_2d : (g * r * X).coeff (2 * d) = r.coeff (d - 1) := by
    have h2d : 2 * d = (2 * d - 1) + 1 := by omega
    rw [h2d, ← pow_one X, coeff_mul_X_pow, coeff_mul, Finset.sum_eq_single (d, d - 1)]
    · rw [hgd_coeff, one_mul]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases hp1 : d < p.1
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      · have hp2 : d ≤ p.2 := by
          by_contra hlt
          apply hne
          ext <;> (dsimp; omega)
        rw [hr_bound p.2 hp2, mul_zero]
    · intro hnot
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega)) hnot
  rw [hgd_coeff, hgrX_2d, hgr_2d, hrd_coeff, add_zero, add_zero] at hPd
  have hrd1 : r.coeff (d - 1) = 1 := by
    rcases zmod2_cases (r.coeff (d - 1)) with h0 | h1
    · rw [h0, add_zero] at hPd; exact absurd hPd one_ne_zero
    · exact h1
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hrd1; exact zero_ne_one hrd1
  have hr_ge : d - 1 ≤ r.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hrd1]; exact one_ne_zero)
  have hr_le : r.natDegree ≤ d - 1 := by
    by_contra hgt
    have hge : d ≤ r.natDegree := by omega
    exact Polynomial.leadingCoeff_ne_zero.mpr hr0 (hr_bound r.natDegree hge)
  exact ⟨monic_of_ne_zero hr0, le_antisymm hr_le hr_ge⟩

private lemma P_step (g r : (ZMod 2)[X]) (ε : ZMod 2) :
    P r (g + (X + C ε) * r) = P g r + C (ε + 1) * (X * r ^ 2) := by
  rcases zmod2_cases ε with rfl | rfl
  · simp only [map_zero, add_zero, zero_add, map_one, one_mul]
    dsimp [P]
    rw [poly_add_sq, mul_pow]
    calc r ^ 2 + (X + 1) * r * (g + X * r) + (g ^ 2 + X ^ 2 * r ^ 2)
        = (g ^ 2 + (X + 1) * g * r + r ^ 2 + X * r ^ 2) + (X ^ 2 * r ^ 2 + X ^ 2 * r ^ 2) := by ring
      _ = g ^ 2 + (X + 1) * g * r + r ^ 2 + X * r ^ 2 := by rw [poly_add_self, add_zero]
  · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h11, map_zero, zero_mul, add_zero, map_one]
    dsimp [P]
    rw [poly_add_sq, mul_pow]
    calc r ^ 2 + (X + 1) * r * (g + (X + 1) * r) + (g ^ 2 + (X + 1) ^ 2 * r ^ 2)
        = (g ^ 2 + (X + 1) * g * r + r ^ 2) + ((X + 1) ^ 2 * r ^ 2 + (X + 1) ^ 2 * r ^ 2) := by ring
      _ = g ^ 2 + (X + 1) * g * r + r ^ 2 := by rw [poly_add_self, add_zero]

private lemma monic_deg_one_eq {q : (ZMod 2)[X]} (hqm : q.Monic) (hqd : q.natDegree = 1) :
    q = X + C (q.coeff 0) := by
  ext n
  rcases n with _ | _ | n
  · simp
  · have h1 : q.coeff 1 = 1 := by rw [← hqd]; exact hqm
    simp [h1]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_add, coeff_X,
      if_neg (by omega), coeff_C, if_neg (by omega), add_zero]

private lemma euclid_aux :
    ∀ (d : ℕ), 1 ≤ d → ∀ (g r : (ZMod 2)[X]),
      g.Monic → g.natDegree = d →
      (∀ j ≥ d, r.coeff j = 0) →
      (∀ k ≥ 1, (P g r).coeff (2 * k) = 0) →
      ∃ l : List (ZMod 2)[X], (∀ q ∈ l, q.natDegree = 1) ∧ OMA.S_oeis_a398229.aux l = (g, r) := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ m ih =>
    intro _ g r hg hgd hr_bound hP
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · rcases deg_r_of_P_even_zero hg hgd le_rfl hr_bound hP with ⟨hrm, hrd⟩
      have hr1 : r = 1 := Polynomial.eq_one_of_monic_natDegree_zero hrm hrd
      refine ⟨[g], by simp [hgd], ?_⟩
      simp [OMA.S_oeis_a398229.aux, hr1]
    · rcases deg_r_of_P_even_zero hg hgd (by omega) hr_bound hP with ⟨hrm, hrd⟩
      have hrd' : r.natDegree = m := by omega
      let q := g /ₘ r
      let r' := g %ₘ r
      have hqd : q.natDegree = 1 := by
        rw [show q = g /ₘ r from rfl, natDegree_divByMonic g hrm, hgd, hrd']
        omega
      have hq0 : q ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hqd; omega
      have hqm : q.Monic := monic_of_ne_zero hq0
      have hq_form : q = X + C (q.coeff 0) := monic_deg_one_eq hqm hqd
      have hmod_div : r' + r * q = g := modByMonic_add_div g r
      have hr'_eq : r' = g + q * r := by
        calc r' = r' + (q * r + q * r) := by rw [poly_add_self, add_zero]
          _ = (r' + r * q) + q * r := by ring
          _ = g + q * r := by rw [hmod_div]
      have hr_ne_one : r ≠ 1 := by
        intro h1; rw [h1, natDegree_one] at hrd'; omega
      have hr'_lt : r'.natDegree < m := by
        rw [← hrd']
        exact natDegree_modByMonic_lt g hrm hr_ne_one
      have hr'_bound : ∀ j ≥ m, r'.coeff j = 0 := fun j hj =>
        coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hr'_lt hj)
      have hP' : ∀ k ≥ 1, (P r r').coeff (2 * k) = 0 := by
        intro k hk
        rw [hr'_eq, hq_form, P_step, coeff_add, hP k hk, coeff_C_mul,
          coeff_X_mul_sq_even, mul_zero, add_zero]
      rcases ih hm_pos r r' hrm hrd' hr'_bound hP' with ⟨l', hl'1, hl'aux⟩
      refine ⟨q :: l', ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hqd
        · exact hl'1 p hp'
      · dsimp [OMA.S_oeis_a398229.aux]
        rw [hl'aux]
        dsimp
        have hqr : q * r + r' = g := by linear_combination hmod_div
        rw [hqr]

end MesirovSweet

theorem OMA.solution : OMA.R_oeis_a398229_R1.H1 := by
  intro g hgm hg4 hirr
  rcases MesirovSweet.exists_r_for_irred hgm hg4 hirr with ⟨r, hr_bound, hP⟩
  rcases MesirovSweet.euclid_aux g.natDegree (by omega) g r hgm rfl hr_bound hP with
    ⟨l, hl1, hlaux⟩
  refine ⟨l, fun q hq => Or.inl (hl1 q hq), ?_⟩
  rw [OMA.S_oeis_a398229.cont, hlaux]
