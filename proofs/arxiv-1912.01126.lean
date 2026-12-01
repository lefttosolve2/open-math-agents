import OMAStatements.S_arxiv_1912_01126
import Mathlib

namespace OMA.P1912
open PowerSeries OMA.S_arxiv_1912_01126

variable {K : Type*} [Field K]

theorem cat_eq : OMA.S_arxiv_1912_01126.catalanSeries K = 1 + X * (OMA.S_arxiv_1912_01126.catalanSeries K) ^ 2 := by
  ext n
  rcases n with _ | n
  · simp [OMA.S_arxiv_1912_01126.catalanSeries]
  · rw [map_add, coeff_succ_X_mul, pow_two, coeff_mul]
    simp only [OMA.S_arxiv_1912_01126.catalanSeries, coeff_mk, map_one]
    rw [catalan_succ']
    simp [Nat.succ_ne_zero]

theorem den_unit (a c : K) : (den a c) * (den a c)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [den]

theorem inv_sq (a c : K) : ((den a c) ^ 2)⁻¹ = ((den a c)⁻¹) ^ 2 := by
  have h := den_unit a c
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp [den])]
  calc (den a c)⁻¹ ^ 2 * den a c ^ 2 = ((den a c) * (den a c)⁻¹) ^ 2 := by ring
    _ = 1 := by rw [h]; simp

theorem hasSubst_arg (a b c d : K) : HasSubst (arg a b c d) := by
  apply HasSubst.of_constantCoeff_zero'
  simp [arg]

theorem cat_sub (a b c d : K) :
    (OMA.S_arxiv_1912_01126.catalanSeries K).subst (arg a b c d) =
      1 + arg a b c d * ((OMA.S_arxiv_1912_01126.catalanSeries K).subst (arg a b c d)) ^ 2 := by
  have h := hasSubst_arg a b c d
  conv_lhs => rw [cat_eq (K := K)]
  rw [subst_add h, subst_mul h, subst_pow h, subst_X h]
  have : (1 : PowerSeries K).subst (arg a b c d) = 1 := by
    rw [← coe_substAlgHom h]; exact map_one _
  rw [this]

/-- the key equation for G -/
theorem G_eq (a b c d : K) :
    rG a b c d = (1 + X) + (C a + C c * X) * rF a b c d
      + (C b + C d * X) * (rF a b c d) ^ 2 := by
  have hu := den_unit a c
  have hcat := cat_sub a b c d
  have hi := inv_sq a c
  set u := (den a c)⁻¹ with hu_def
  set Cat := (OMA.S_arxiv_1912_01126.catalanSeries K).subst (arg a b c d) with hCat
  have hw : arg a b c d = X ^ 2 * (1 + X) * (C b + C d * X) * u ^ 2 := by
    simp only [arg]; rw [hi]
  have hG : rG a b c d = (1 + X) * u * Cat := rfl
  have hD : den a c = 1 - C a * X - C c * X ^ 2 := rfl
  have key : rG a b c d * den a c = (1 + X) + (C b + C d * X) * X ^ 2 * (rG a b c d) ^ 2 := by
    rw [hG]
    rw [hw] at hcat
    linear_combination (1 + X) * hcat + (1 + X) * Cat * hu
  simp only [rF]
  rw [hD] at key
  linear_combination key

theorem F_eq (a b c d : K) (j : ℕ) :
    (rF a b c d) ^ (j + 1) = (X + X ^ 2) * (rF a b c d) ^ j
      + (C a * X + C c * X ^ 2) * (rF a b c d) ^ (j + 1)
      + (C b * X + C d * X ^ 2) * (rF a b c d) ^ (j + 2) := by
  have h := G_eq a b c d
  simp only [rF] at h ⊢
  linear_combination (X * (X * rG a b c d) ^ j) * h

theorem lin2 (u v : K) (P : PowerSeries K) (m : ℕ) :
    coeff (m + 2) ((C u * X + C v * X ^ 2) * P) = u * coeff (m + 1) P + v * coeff m P := by
  have : (C u * X + C v * X ^ 2) * P = X * (C u * P) + X * (X * (C v * P)) := by ring
  rw [this, map_add, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_C_mul, coeff_C_mul]

theorem F_const (a b c d : K) : constantCoeff (rF a b c d) = 0 := by
  simp [rF]

theorem phi_zero_succ (a b c d : K) (j : ℕ) : coeff 0 ((rF a b c d) ^ (j + 1)) = 0 := by
  rw [coeff_zero_eq_constantCoeff, map_pow, F_const]; simp

theorem phi_lt (a b c d : K) (m j : ℕ) (h : m < j) : coeff m ((rF a b c d) ^ j) = 0 := by
  have : (rF a b c d) ^ j = X ^ j * (rG a b c d) ^ j := by
    simp only [rF]; ring
  rw [this, coeff_X_pow_mul']
  simp [Nat.not_le.mpr h]

theorem phi_rec (a b c d : K) (m j : ℕ) :
    coeff (m + 2) ((rF a b c d) ^ (j + 1)) =
      coeff (m + 1) ((rF a b c d) ^ j) + coeff m ((rF a b c d) ^ j)
      + a * coeff (m + 1) ((rF a b c d) ^ (j + 1)) + c * coeff m ((rF a b c d) ^ (j + 1))
      + b * coeff (m + 1) ((rF a b c d) ^ (j + 2)) + d * coeff m ((rF a b c d) ^ (j + 2)) := by
  have h := congrArg (coeff (m + 2)) (F_eq a b c d j)
  have e : X + X ^ 2 = (C (1 : K)) * X + C (1 : K) * X ^ 2 := by simp
  rw [e, map_add, map_add, lin2, lin2, lin2] at h
  simpa [add_assoc] using h

theorem psi_link (a b c d : K) (m j : ℕ) :
    coeff m (rG a b c d * (rF a b c d) ^ j) = coeff (m + 1) ((rF a b c d) ^ (j + 1)) := by
  have : (rF a b c d) ^ (j + 1) = X * (rG a b c d * (rF a b c d) ^ j) := by
    rw [pow_succ]; simp only [rF]; ring
  rw [this, coeff_succ_X_mul]

theorem G_const (a b c d : K) : coeff 0 (rG a b c d) = 1 := by
  have h := congrArg (coeff 0) (G_eq a b c d)
  rw [coeff_zero_eq_constantCoeff] at h
  simp [map_add, map_mul, F_const] at h
  simpa [coeff_zero_eq_constantCoeff] using h

noncomputable def Tz (a b c d : K) (n k : ℤ) : K :=
  if 0 ≤ n ∧ 0 ≤ k then coeff n.toNat (rG a b c d * (rF a b c d) ^ k.toNat) else 0

theorem Tz_nat (a b c d : K) (n k : ℕ) :
    Tz a b c d n k = coeff n (rG a b c d * (rF a b c d) ^ k) := by
  simp [Tz]

theorem Tz_negn (a b c d : K) (n k : ℤ) (h : n < 0) : Tz a b c d n k = 0 := by
  simp only [Tz]; rw [if_neg]; omega

theorem Tz_negk (a b c d : K) (n k : ℤ) (h : k < 0) : Tz a b c d n k = 0 := by
  simp only [Tz]; rw [if_neg]; omega

theorem Tz_zero (a b c d : K) (n k : ℤ) (h : k < 0 ∨ n < k) : Tz a b c d n k = 0 := by
  rcases h with h | h
  · exact Tz_negk a b c d n k h
  · by_cases hn : n < 0
    · exact Tz_negn a b c d n k hn
    · lift n to ℕ using (by omega)
      lift k to ℕ using (by omega)
      rw [Tz_nat, psi_link]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hlt : (n : ℕ) < k' + 1 := by exact_mod_cast h
      exact phi_lt a b c d _ _ (by omega)

theorem Tz_00 (a b c d : K) : Tz a b c d 0 0 = 1 := by
  have := Tz_nat a b c d 0 0
  simp only [Nat.cast_zero] at this
  rw [this]; simpa using G_const a b c d

theorem Tz_10 (a b c d : K) : Tz a b c d 1 0 = a + 1 := by
  have h1 := Tz_nat a b c d 1 0
  simp only [Nat.cast_one, Nat.cast_zero] at h1
  rw [h1, psi_link]
  show coeff (0 + 2) ((rF a b c d) ^ (0 + 1)) = a + 1
  have l0 := psi_link a b c d 0 0
  have z1 : coeff 0 ((rF a b c d) ^ (0 + 1)) = 0 := phi_zero_succ a b c d 0
  have z2 : coeff 0 ((rF a b c d) ^ (0 + 2)) = 0 := phi_zero_succ a b c d 1
  have z3 : coeff (0 + 1) ((rF a b c d) ^ (0 + 2)) = 0 := phi_lt a b c d 1 2 (by omega)
  have g0 := G_const a b c d
  have o1 : coeff (0 + 1) ((rF a b c d) ^ 0) = 0 := by rw [pow_zero, coeff_one]; simp
  have o2 : coeff 0 ((rF a b c d) ^ 0) = 1 := by simp
  have o3 : coeff (0 + 1) ((rF a b c d) ^ (0 + 1)) = 1 := by
    rw [← psi_link a b c d 0 0, pow_zero, mul_one]; exact g0
  rw [phi_rec, o1, o2, o3, z1, z2, z3]
  ring

theorem Tz_of (a b c d : K) (n k : ℤ) (p q : ℕ) (hp : n = p) (hq : k = q) :
    Tz a b c d n k = coeff p (rG a b c d * (rF a b c d) ^ q) := by
  subst hp hq; exact Tz_nat a b c d p q

theorem Tz_rec (a b c d : K) (n k : ℤ) (hn : 1 ≤ n) (hk : 0 ≤ k) (hne : (n, k) ≠ (1, 0)) :
    Tz a b c d n k = Tz a b c d (n - 1) (k - 1) + a * Tz a b c d (n - 1) k
      + b * Tz a b c d (n - 1) (k + 1) + Tz a b c d (n - 2) (k - 1)
      + c * Tz a b c d (n - 2) k + d * Tz a b c d (n - 2) (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) := ⟨k.toNat, by omega⟩
  have hne' : ¬ (m = 0 ∧ j = 0) := by
    rintro ⟨h1, h2⟩
    apply hne
    simp [h1, h2]
  have e0 : Tz a b c d ((m : ℤ) + 1) j = coeff (m + 1) (rG a b c d * (rF a b c d) ^ j) :=
    Tz_of a b c d _ _ (m + 1) j (by push_cast; ring) rfl
  have e3 : Tz a b c d ((m : ℤ) + 1 - 1) j = coeff m (rG a b c d * (rF a b c d) ^ j) :=
    Tz_of a b c d _ _ m j (by omega) rfl
  have e4 : Tz a b c d ((m : ℤ) + 1 - 1) ((j : ℤ) + 1)
      = coeff m (rG a b c d * (rF a b c d) ^ (j + 1)) :=
    Tz_of a b c d _ _ m (j + 1) (by omega) (by push_cast; ring)
  have L1 := psi_link a b c d (m + 1) j
  have L3 := psi_link a b c d m j
  have L4 := psi_link a b c d m (j + 1)
  have r := phi_rec a b c d m j
  rw [e0, e3, e4, L1, L3, L4]
  rcases Nat.eq_zero_or_pos m with hm | hm <;> rcases Nat.eq_zero_or_pos j with hj | hj
  · exact absurd ⟨hm, hj⟩ hne'
  · -- m = 0, j >= 1
    have e2 : Tz a b c d ((m : ℤ) + 1 - 1) ((j : ℤ) - 1)
        = coeff m (rG a b c d * (rF a b c d) ^ (j - 1)) :=
      Tz_of a b c d _ _ m (j - 1) (by omega) (by omega)
    have e5 : Tz a b c d ((m : ℤ) + 1 - 2) ((j : ℤ) - 1) = 0 := Tz_negn a b c d _ _ (by omega)
    have e6 : Tz a b c d ((m : ℤ) + 1 - 2) (j : ℤ) = 0 := Tz_negn a b c d _ _ (by omega)
    have e7 : Tz a b c d ((m : ℤ) + 1 - 2) ((j : ℤ) + 1) = 0 := Tz_negn a b c d _ _ (by omega)
    have L2 := psi_link a b c d m (j - 1)
    rw [Nat.sub_add_cancel hj] at L2
    have z1 : coeff m ((rF a b c d) ^ j) = 0 := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hm]; exact phi_zero_succ a b c d i
    have z2 : coeff m ((rF a b c d) ^ (j + 1)) = 0 := by rw [hm]; exact phi_zero_succ a b c d j
    have z3 : coeff m ((rF a b c d) ^ (j + 2)) = 0 := by rw [hm]; exact phi_zero_succ a b c d (j + 1)
    rw [e2, e5, e6, e7, L2, r, z1, z2, z3]
    ring
  · -- m >= 1, j = 0
    have e2 : Tz a b c d ((m : ℤ) + 1 - 1) ((j : ℤ) - 1) = 0 := Tz_negk a b c d _ _ (by omega)
    have e5 : Tz a b c d ((m : ℤ) + 1 - 2) ((j : ℤ) - 1) = 0 := Tz_negk a b c d _ _ (by omega)
    have e6 : Tz a b c d ((m : ℤ) + 1 - 2) (j : ℤ)
        = coeff (m - 1) (rG a b c d * (rF a b c d) ^ j) :=
      Tz_of a b c d _ _ (m - 1) j (by omega) rfl
    have e7 : Tz a b c d ((m : ℤ) + 1 - 2) ((j : ℤ) + 1)
        = coeff (m - 1) (rG a b c d * (rF a b c d) ^ (j + 1)) :=
      Tz_of a b c d _ _ (m - 1) (j + 1) (by omega) (by push_cast; ring)
    have L6 := psi_link a b c d (m - 1) j
    have L7 := psi_link a b c d (m - 1) (j + 1)
    rw [Nat.sub_add_cancel hm] at L6 L7
    have z1 : coeff (m + 1) ((rF a b c d) ^ j) = 0 := by rw [hj]; simp
    have z2 : coeff m ((rF a b c d) ^ j) = 0 := by
      rw [hj, pow_zero, coeff_one]; simp; omega
    rw [e2, e5, e6, e7, L6, L7, r, z1, z2]
    ring
  · -- m >= 1, j >= 1
    have e2 : Tz a b c d ((m : ℤ) + 1 - 1) ((j : ℤ) - 1)
        = coeff m (rG a b c d * (rF a b c d) ^ (j - 1)) :=
      Tz_of a b c d _ _ m (j - 1) (by omega) (by omega)
    have e5 : Tz a b c d ((m : ℤ) + 1 - 2) ((j : ℤ) - 1)
        = coeff (m - 1) (rG a b c d * (rF a b c d) ^ (j - 1)) :=
      Tz_of a b c d _ _ (m - 1) (j - 1) (by omega) (by omega)
    have e6 : Tz a b c d ((m : ℤ) + 1 - 2) (j : ℤ)
        = coeff (m - 1) (rG a b c d * (rF a b c d) ^ j) :=
      Tz_of a b c d _ _ (m - 1) j (by omega) rfl
    have e7 : Tz a b c d ((m : ℤ) + 1 - 2) ((j : ℤ) + 1)
        = coeff (m - 1) (rG a b c d * (rF a b c d) ^ (j + 1)) :=
      Tz_of a b c d _ _ (m - 1) (j + 1) (by omega) (by push_cast; ring)
    have L2 := psi_link a b c d m (j - 1)
    have L5 := psi_link a b c d (m - 1) (j - 1)
    have L6 := psi_link a b c d (m - 1) j
    have L7 := psi_link a b c d (m - 1) (j + 1)
    rw [Nat.sub_add_cancel hj] at L2 L5
    rw [Nat.sub_add_cancel hm] at L5 L6 L7
    rw [e2, e5, e6, e7, L2, L5, L6, L7, r]
    ring

theorem main_proof {K : Type*} [Field K] (a b c d : K) (t : ℤ → ℤ → K)
    (h00 : t 0 0 = 1) (h10 : t 1 0 = a + 1)
    (hz : ∀ n k : ℤ, (k < 0 ∨ n < k) → t n k = 0)
    (hrec : ∀ n k : ℤ, 1 ≤ n → 0 ≤ k → (n, k) ≠ (1, 0) →
      t n k = t (n - 1) (k - 1) + a * t (n - 1) k + b * t (n - 1) (k + 1)
        + t (n - 2) (k - 1) + c * t (n - 2) k + d * t (n - 2) (k + 1)) :
    ∀ n k : ℕ, t n k = PowerSeries.coeff n (rG a b c d * rF a b c d ^ k) := by
  have key : ∀ s : ℕ, ∀ n : ℤ, n < s → ∀ k : ℤ, t n k = Tz a b c d n k := by
    intro s
    induction s with
    | zero =>
      intro n hn k
      rw [hz n k (by omega), Tz_negn a b c d n k (by omega)]
    | succ s ih =>
      intro n hn k
      by_cases hlt : n < s
      · exact ih n hlt k
      · have hn' : n = s := by omega
        subst hn'
        by_cases hk : 0 ≤ k
        · by_cases hs0 : (s : ℤ) = 0 ∧ k = 0
          · obtain ⟨h1, h2⟩ := hs0
            rw [h1, h2, h00, Tz_00]
          · by_cases hs1 : (s : ℤ) = 1 ∧ k = 0
            · obtain ⟨h1, h2⟩ := hs1
              rw [h1, h2, h10, Tz_10]
            · by_cases hn1 : 1 ≤ (s : ℤ)
              · have hne : ((s : ℤ), k) ≠ (1, 0) := by
                  intro h
                  simp only [Prod.mk.injEq] at h
                  exact hs1 h
                have i1 : (s : ℤ) - 1 < s := by omega
                have i2 : (s : ℤ) - 2 < s := by omega
                rw [hrec _ _ hn1 hk hne, Tz_rec a b c d _ _ hn1 hk hne,
                  ih ((s : ℤ) - 1) i1 (k - 1), ih ((s : ℤ) - 1) i1 k, ih ((s : ℤ) - 1) i1 (k + 1),
                  ih ((s : ℤ) - 2) i2 (k - 1), ih ((s : ℤ) - 2) i2 k, ih ((s : ℤ) - 2) i2 (k + 1)]
              · have h0 : (s : ℤ) = 0 := by omega
                have hk0 : k ≠ 0 := fun h => hs0 ⟨h0, h⟩
                rw [hz _ _ (Or.inr (by omega)), Tz_zero a b c d _ _ (Or.inr (by omega))]
        · rw [hz _ _ (Or.inl (by omega)), Tz_negk a b c d _ _ (by omega)]
  intro n k
  rw [key (n + 1) (n : ℤ) (by push_cast; omega) (k : ℤ), Tz_nat]

end OMA.P1912

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_01126.main := by
  intro K _ a b c d t h00 h10 hz hrec
  exact OMA.P1912.main_proof a b c d t h00 h10 hz hrec
