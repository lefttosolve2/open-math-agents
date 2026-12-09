import OMAStatements.S_mo_317311
import Mathlib

/-!
# Proof of `OMA.S_mo_317311.main`

The matrix `H` is imported from the statement file.  We use the positive weight
`wt k = N + 2 - (1/(N+1))^(k / N)` and prove the weighted-row-sum inequality;
the general criterion (`eigen_bound`, `spectralRadius_lt_one`) then gives that
every eigenvalue has modulus `< 1`, hence the spectral radius is `< 1`.
-/

namespace OMA.P_mo_317311

open Matrix
open OMA.S_mo_317311

noncomputable def wt {p N : ℕ} (k : Fin (p*N)) : ℝ :=
  ((N : ℝ) + 2) - ((1 : ℝ) / ((N : ℝ) + 1)) ^ (k.val / N)

variable {p N : ℕ}

lemma wt_pos (hN : 1 ≤ N) (k : Fin (p*N)) : 0 < wt k := by
  have hN' : (0:ℝ) < (N:ℝ) + 1 := by positivity
  have hc0 : 0 ≤ (1:ℝ) / ((N:ℝ) + 1) := by positivity
  have hc1 : (1:ℝ) / ((N:ℝ) + 1) ≤ 1 := by
    rw [div_le_one hN']; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hp : ((1:ℝ) / ((N:ℝ) + 1)) ^ (k.val / N) ≤ 1 := pow_le_one₀ hc0 hc1
  simp only [wt]
  have : (1:ℝ) ≤ (N:ℝ) + 2 := by
    have := Nat.cast_nonneg (α := ℝ) N; linarith
  linarith

lemma wt_at_S (hN : 0 < N) (k : Fin (p*N)) (h : k.val / N + 1 < p) :
    wt (⟨(k.val / N + 1) * N, Nat.mul_lt_mul_of_pos_right h hN⟩ : Fin (p*N))
      = ((N : ℝ) + 2) - ((1 : ℝ) / ((N : ℝ) + 1)) ^ (k.val / N + 1) := by
  simp only [wt]
  rw [Nat.mul_div_cancel (k.val / N + 1) hN]

lemma wt_at_L (hN : 0 < N) (k : Fin (p*N)) (h : 0 < k.val / N) :
    wt (⟨(k.val / N) * N - 1, by
      have hi : k.val / N < p := by
        rw [Nat.div_lt_iff_lt_mul hN]; exact k.isLt
      have h1 : k.val / N ≤ p - 1 := Nat.le_sub_one_of_lt hi
      have h2 : (k.val / N) * N ≤ (p - 1) * N := Nat.mul_le_mul_right N h1
      have h3 : (p - 1) * N < p * N :=
        Nat.mul_lt_mul_of_pos_right (Nat.sub_one_lt (by omega)) hN
      have h4 : (k.val / N) * N - 1 < (k.val / N) * N :=
        Nat.sub_one_lt (Nat.mul_pos h hN).ne'
      omega⟩ : Fin (p*N))
      = ((N : ℝ) + 2) - ((1 : ℝ) / ((N : ℝ) + 1)) ^ (k.val / N - 1) := by
  simp only [wt]
  have hm : (k.val / N - 1) * N + N = (k.val / N) * N := by
    have hi : k.val / N - 1 + 1 = k.val / N := Nat.sub_one_add_one (by omega)
    calc (k.val / N - 1) * N + N = ((k.val / N - 1) + 1) * N := by rw [Nat.succ_mul]
      _ = (k.val / N) * N := by rw [hi]
  have hdiv : ((k.val / N) * N - 1) / N = k.val / N - 1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · have e : (k.val / N - 1 + 1) * N = (k.val / N) * N := by
        rw [Nat.sub_one_add_one (by omega)]
      rw [e]
      exact Nat.sub_one_lt (Nat.mul_pos h hN).ne'
  rw [hdiv]

lemma H_at_S (hN : 0 < N) (k : Fin (p*N)) (h : k.val / N + 1 < p) :
    H p N k ⟨(k.val / N + 1) * N, Nat.mul_lt_mul_of_pos_right h hN⟩
      = ((((k.val % N : ℕ)) : ℂ) + 1) / ((N : ℂ) + 1) := by
  have hne : (k.val / N + 1) * N ≠ (k.val / N) * N - 1 := by
    have e : (k.val / N + 1) * N = (k.val / N) * N + N := Nat.succ_mul _ _
    omega
  simp only [H]
  rw [if_pos (by simp [h]), if_neg (by rintro ⟨-, hh⟩; exact hne hh)]
  simp

lemma H_at_L (hN : 0 < N) (hp : 0 < p) (k : Fin (p*N)) (h : 0 < k.val / N) :
    H p N k ⟨(k.val / N) * N - 1, by
      have hi : k.val / N < p := by
        rw [Nat.div_lt_iff_lt_mul hN]; exact k.isLt
      have h1 : k.val / N ≤ p - 1 := Nat.le_sub_one_of_lt hi
      have h2 : (k.val / N) * N ≤ (p - 1) * N := Nat.mul_le_mul_right N h1
      have h3 : (p - 1) * N < p * N :=
        Nat.mul_lt_mul_of_pos_right (Nat.sub_one_lt (by omega)) hN
      have h4 : (k.val / N) * N - 1 < (k.val / N) * N :=
        Nat.sub_one_lt (Nat.mul_pos h hN).ne'
      omega⟩
      = ((N : ℂ) - (((k.val % N : ℕ)) : ℂ)) / ((N : ℂ) + 1) := by
  have hne : (k.val / N) * N - 1 ≠ (k.val / N + 1) * N := by
    have e : (k.val / N + 1) * N = (k.val / N) * N + N := Nat.succ_mul _ _
    omega
  simp only [H]
  rw [if_neg (by rintro ⟨-, hh⟩; exact hne hh), if_pos (by simp [h])]
  simp

lemma H_eq_zero (hN : 0 < N) (k l : Fin (p*N))
    (hS : l.val ≠ (k.val / N + 1) * N) (hL : l.val ≠ (k.val / N) * N - 1) :
    H p N k l = 0 := by
  simp only [H]
  rw [if_neg (by rintro ⟨-, hh⟩; exact hS hh), if_neg (by rintro ⟨-, hh⟩; exact hL hh)]
  simp

lemma norm_H_at_S (hN : 0 < N) (k : Fin (p*N)) (h : k.val / N + 1 < p) :
    ‖H p N k ⟨(k.val / N + 1) * N, Nat.mul_lt_mul_of_pos_right h hN⟩‖
      = (((k.val % N : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) := by
  rw [H_at_S hN k h, norm_div]
  have e1 : (((k.val % N : ℕ) : ℂ) + 1) = (((k.val % N + 1 : ℕ)) : ℂ) := by push_cast; ring
  have e2 : ((N : ℂ) + 1) = (((N + 1 : ℕ)) : ℂ) := by push_cast; ring
  rw [e1, e2, Complex.norm_natCast, Complex.norm_natCast]
  push_cast
  ring

lemma norm_H_at_L (hN : 0 < N) (hp : 0 < p) (k : Fin (p*N)) (h : 0 < k.val / N) :
    ‖H p N k ⟨(k.val / N) * N - 1, by
      have hi : k.val / N < p := by
        rw [Nat.div_lt_iff_lt_mul hN]; exact k.isLt
      have h1 : k.val / N ≤ p - 1 := Nat.le_sub_one_of_lt hi
      have h2 : (k.val / N) * N ≤ (p - 1) * N := Nat.mul_le_mul_right N h1
      have h3 : (p - 1) * N < p * N :=
        Nat.mul_lt_mul_of_pos_right (Nat.sub_one_lt (by omega)) hN
      have h4 : (k.val / N) * N - 1 < (k.val / N) * N :=
        Nat.sub_one_lt (Nat.mul_pos h hN).ne'
      omega⟩‖
      = ((N : ℝ) - (((k.val % N : ℕ)) : ℝ)) / ((N : ℝ) + 1) := by
  rw [H_at_L hN hp k h, norm_div]
  have ha : k.val % N < N := Nat.mod_lt _ hN
  have e1 : ((N : ℂ) - (((k.val % N : ℕ)) : ℂ)) = (((N - k.val % N : ℕ)) : ℂ) := by
    push_cast
    rw [Nat.cast_sub (le_of_lt ha)]
  have e2 : ((N : ℂ) + 1) = (((N + 1 : ℕ)) : ℂ) := by push_cast; ring
  rw [e1, e2, Complex.norm_natCast, Complex.norm_natCast]
  have hcast : ((N - k.val % N : ℕ) : ℝ) = (N : ℝ) - (((k.val % N : ℕ)) : ℝ) := by
    rw [Nat.cast_sub (le_of_lt ha)]
  rw [hcast]
  push_cast
  ring

lemma arith_interior (N i a : ℕ) (hN : 1 ≤ N) (hi : 1 ≤ i) (ha : a < N) :
    let c : ℝ := 1 / ((N:ℝ) + 1)
    ((a:ℝ)+1)/((N:ℝ)+1) * (((N:ℝ)+2) - c^(i+1))
      + ((N:ℝ)-(a:ℝ))/((N:ℝ)+1) * (((N:ℝ)+2) - c^(i-1))
      < ((N:ℝ)+2) - c^i := by
  intro c
  have hNpos : (0:ℝ) < (N:ℝ)+1 := by positivity
  have hcpos : 0 < c := by simp only [c]; positivity
  have hcN : c * ((N:ℝ)+1) = 1 := by simp only [c]; field_simp
  have hci : c^i = c^(i-1) * c := by
    have hi' : i - 1 + 1 = i := Nat.sub_one_add_one (by omega)
    conv_lhs => rw [← hi']
    rw [pow_succ]
  have hci1 : c^(i+1) = c^(i-1) * c^2 := by
    have hi' : i - 1 + 2 = i + 1 := by omega
    rw [← hi', pow_add]
  have hu : 0 < c^(i-1) := pow_pos hcpos _
  have haR : (a:ℝ) + 1 ≤ (N:ℝ) := by
    have : a + 1 ≤ N := by omega
    exact_mod_cast this
  have ha1 : ((a:ℝ)+1)/((N:ℝ)+1) = ((a:ℝ)+1)*c := by simp only [c]; field_simp
  have hb1 : ((N:ℝ)-(a:ℝ))/((N:ℝ)+1) = ((N:ℝ)-(a:ℝ))*c := by simp only [c]; field_simp
  rw [ha1, hb1, hci, hci1]
  have key : 1 < ((a:ℝ)+1)*c^2 + ((N:ℝ)-(a:ℝ)) := by nlinarith [haR, hcpos]
  have hk2 : c^(i-1)*c*1 < c^(i-1)*c*(((a:ℝ)+1)*c^2 + ((N:ℝ)-(a:ℝ))) :=
    mul_lt_mul_of_pos_left key (mul_pos hu hcpos)
  nlinarith [hk2, hcN, hu, hcpos, haR, key]

lemma arith_first (N a : ℕ) (hN : 1 ≤ N) (ha : a < N) :
    let c : ℝ := 1 / ((N:ℝ) + 1)
    ((a:ℝ)+1)/((N:ℝ)+1) * (((N:ℝ)+2) - c^1) < ((N:ℝ)+2) - c^0 := by
  intro c
  have haR : (a:ℝ)+1 ≤ (N:ℝ) := by
    have : a + 1 ≤ N := by omega
    exact_mod_cast this
  simp only [c, pow_one, pow_zero]
  field_simp
  nlinarith [haR, Nat.cast_nonneg (α := ℝ) N]

lemma arith_last (N i a : ℕ) (hN : 1 ≤ N) (hi : 1 ≤ i) (ha : a < N) :
    let c : ℝ := 1 / ((N:ℝ) + 1)
    ((N:ℝ)-(a:ℝ))/((N:ℝ)+1) * (((N:ℝ)+2) - c^(i-1)) < ((N:ℝ)+2) - c^i := by
  intro c
  have hNpos : (0:ℝ) < (N:ℝ)+1 := by positivity
  have hcpos : 0 < c := by simp only [c]; positivity
  have hcN : c * ((N:ℝ)+1) = 1 := by simp only [c]; field_simp
  have hci : c^i = c^(i-1) * c := by
    have hi' : i - 1 + 1 = i := Nat.sub_one_add_one (by omega)
    conv_lhs => rw [← hi']
    rw [pow_succ]
  have hu : 0 < c^(i-1) := pow_pos hcpos _
  have hu1 : c^(i-1) ≤ 1 := by
    apply pow_le_one₀ (le_of_lt hcpos)
    nlinarith [hcN, hcpos, Nat.cast_nonneg (α := ℝ) N]
  have haR : (a:ℝ) + 1 ≤ (N:ℝ) := by
    have : a + 1 ≤ N := by omega
    exact_mod_cast this
  have hb1 : ((N:ℝ)-(a:ℝ))/((N:ℝ)+1) = ((N:ℝ)-(a:ℝ))*c := by simp only [c]; field_simp
  rw [hb1, hci]
  set u := c^(i-1) with hu_def
  have hid : c*((N:ℝ)+2-u) = 1 + c*(1-u) := by nlinarith [hcN]
  have hNa : 0 ≤ (N:ℝ)-(a:ℝ) := by linarith
  have hstep : ((N:ℝ)-(a:ℝ))*c*((N:ℝ)+2-u) ≤ ((N:ℝ)-(a:ℝ)) + ((N:ℝ)-(a:ℝ))*c := by
    have h1 : 0 ≤ 1 - u := by linarith
    calc ((N:ℝ)-(a:ℝ))*c*((N:ℝ)+2-u)
        = ((N:ℝ)-(a:ℝ)) * (c*((N:ℝ)+2-u)) := by ring
      _ = ((N:ℝ)-(a:ℝ)) * (1 + c*(1-u)) := by rw [hid]
      _ ≤ ((N:ℝ)-(a:ℝ)) * (1 + c) := by
          apply mul_le_mul_of_nonneg_left _ hNa
          nlinarith [h1, le_of_lt hcpos]
      _ = ((N:ℝ)-(a:ℝ)) + ((N:ℝ)-(a:ℝ))*c := by ring
  have hbound : ((N:ℝ)-(a:ℝ)) + ((N:ℝ)-(a:ℝ))*c < (N:ℝ)+2 - u*c := by
    have hle : ((N:ℝ)-(a:ℝ)) + u ≤ (N:ℝ)+1 := by
      linarith [hu1, Nat.cast_nonneg (α := ℝ) a]
    have hcle : c*(((N:ℝ)-(a:ℝ)) + u) ≤ 1 := by
      calc c*(((N:ℝ)-(a:ℝ)) + u) ≤ c*((N:ℝ)+1) := by gcongr
        _ = 1 := hcN
    nlinarith [hcle]
  linarith


lemma row_ineq (hN : 1 ≤ N) (hp : 1 ≤ p) (k : Fin (p*N)) :
    ∑ l, ‖H p N k l‖ * wt l < wt k := by
  have hNpos : 0 < N := by omega
  have hppos : 0 < p := by omega
  by_cases h1 : k.val / N + 1 < p
  · by_cases h0 : 0 < k.val / N
    · -- interior
      let lS : Fin (p*N) := ⟨(k.val / N + 1) * N, Nat.mul_lt_mul_of_pos_right h1 hNpos⟩
      let lL : Fin (p*N) := ⟨(k.val / N) * N - 1, by
        have hi : k.val / N < p := by
          rw [Nat.div_lt_iff_lt_mul hNpos]; exact k.isLt
        have h1' : k.val / N ≤ p - 1 := Nat.le_sub_one_of_lt hi
        have h2 : (k.val / N) * N ≤ (p - 1) * N := Nat.mul_le_mul_right N h1'
        have h3 : (p - 1) * N < p * N :=
          Nat.mul_lt_mul_of_pos_right (Nat.sub_one_lt (by omega)) hNpos
        have h4 : (k.val / N) * N - 1 < (k.val / N) * N :=
          Nat.sub_one_lt (Nat.mul_pos h0 hNpos).ne'
        omega⟩
      have hSval : lS.val = (k.val / N + 1) * N := rfl
      have hLval : lL.val = (k.val / N) * N - 1 := rfl
      have hSL : lS ≠ lL := by
        intro h
        have e : (k.val / N + 1) * N = (k.val / N) * N - 1 := by
          rw [← hSval, ← hLval]
          exact congrArg Fin.val h
        have e2 : (k.val / N + 1) * N = (k.val / N) * N + N := Nat.succ_mul _ _
        omega
      have hsum : ∑ l, ‖H p N k l‖ * wt l
          = ‖H p N k lS‖ * wt lS + ‖H p N k lL‖ * wt lL := by
        have hsub : ({lS, lL} : Finset (Fin (p*N))) ⊆ Finset.univ := by simp
        have hzero : ∀ x ∈ (Finset.univ : Finset (Fin (p*N))),
            x ∉ ({lS, lL} : Finset (Fin (p*N))) → ‖H p N k x‖ * wt x = 0 := by
          intro x hx hxnot
          have hxS : x ≠ lS := by intro h; exact hxnot (by simp [h])
          have hxL : x ≠ lL := by intro h; exact hxnot (by simp [h])
          have hS : x.val ≠ (k.val / N + 1) * N := by
            intro hv; exact hxS (Fin.ext (by rw [hv, hSval]))
          have hL : x.val ≠ (k.val / N) * N - 1 := by
            intro hv; exact hxL (Fin.ext (by rw [hv, hLval]))
          rw [H_eq_zero hNpos k x hS hL, norm_zero, zero_mul]
        have hs := Finset.sum_subset hsub hzero
        rw [← hs, Finset.sum_pair hSL]
      rw [hsum, norm_H_at_S hNpos k h1, wt_at_S hNpos k h1,
        norm_H_at_L hNpos hppos k h0, wt_at_L hNpos k h0]
      exact arith_interior N (k.val / N) (k.val % N) hN h0 (Nat.mod_lt _ hNpos)
    · -- first block
      let lS : Fin (p*N) := ⟨(k.val / N + 1) * N, Nat.mul_lt_mul_of_pos_right h1 hNpos⟩
      have hSval : lS.val = (k.val / N + 1) * N := rfl
      have hsum : ∑ l, ‖H p N k l‖ * wt l = ‖H p N k lS‖ * wt lS := by
        have hsub : ({lS} : Finset (Fin (p*N))) ⊆ Finset.univ := by simp
        have hzero : ∀ x ∈ (Finset.univ : Finset (Fin (p*N))),
            x ∉ ({lS} : Finset (Fin (p*N))) → ‖H p N k x‖ * wt x = 0 := by
          intro x hx hxnot
          have hxS : x ≠ lS := by intro h; exact hxnot (by simp [h])
          have hS : x.val ≠ (k.val / N + 1) * N := by
            intro hv; exact hxS (Fin.ext (by rw [hv, hSval]))
          have hz : H p N k x = 0 := by
            simp only [H]
            rw [if_neg (by rintro ⟨-, hh⟩; exact hS hh),
              if_neg (by rintro ⟨hh, -⟩; exact h0 hh)]
            simp
          rw [hz, norm_zero, zero_mul]
        have hs := Finset.sum_subset hsub hzero
        rw [← hs, Finset.sum_singleton]
      rw [hsum, norm_H_at_S hNpos k h1, wt_at_S hNpos k h1]
      have hi0 : k.val / N = 0 := Nat.eq_zero_of_not_pos h0
      have hlt : k.val < N := (Nat.div_eq_zero_iff_lt hNpos).mp hi0
      rw [hi0, Nat.mod_eq_of_lt hlt, wt, hi0]
      simp only [pow_zero, pow_one, zero_add]
      simpa using arith_first N k.val hN hlt
  · by_cases h0 : 0 < k.val / N
    · -- last block
      let lL : Fin (p*N) := ⟨(k.val / N) * N - 1, by
        have hi : k.val / N < p := by
          rw [Nat.div_lt_iff_lt_mul hNpos]; exact k.isLt
        have h1' : k.val / N ≤ p - 1 := Nat.le_sub_one_of_lt hi
        have h2 : (k.val / N) * N ≤ (p - 1) * N := Nat.mul_le_mul_right N h1'
        have h3 : (p - 1) * N < p * N :=
          Nat.mul_lt_mul_of_pos_right (Nat.sub_one_lt (by omega)) hNpos
        have h4 : (k.val / N) * N - 1 < (k.val / N) * N :=
          Nat.sub_one_lt (Nat.mul_pos h0 hNpos).ne'
        omega⟩
      have hLval : lL.val = (k.val / N) * N - 1 := rfl
      have hsum : ∑ l, ‖H p N k l‖ * wt l = ‖H p N k lL‖ * wt lL := by
        have hsub : ({lL} : Finset (Fin (p*N))) ⊆ Finset.univ := by simp
        have hzero : ∀ x ∈ (Finset.univ : Finset (Fin (p*N))),
            x ∉ ({lL} : Finset (Fin (p*N))) → ‖H p N k x‖ * wt x = 0 := by
          intro x hx hxnot
          have hxL : x ≠ lL := by intro h; exact hxnot (by simp [h])
          have hL : x.val ≠ (k.val / N) * N - 1 := by
            intro hv; exact hxL (Fin.ext (by rw [hv, hLval]))
          have hz : H p N k x = 0 := by
            simp only [H]
            rw [if_neg (by rintro ⟨hh, -⟩; exact h1 hh),
              if_neg (by rintro ⟨-, hh⟩; exact hL hh)]
            simp
          rw [hz, norm_zero, zero_mul]
        have hs := Finset.sum_subset hsub hzero
        rw [← hs, Finset.sum_singleton]
      rw [hsum, norm_H_at_L hNpos hppos k h0, wt_at_L hNpos k h0]
      exact arith_last N (k.val / N) (k.val % N) hN h0 (Nat.mod_lt _ hNpos)
    · -- p = 1
      have hz : H p N k = 0 := by
        funext l
        simp only [H]
        rw [if_neg (by rintro ⟨hh, -⟩; omega), if_neg (by rintro ⟨hh, -⟩; exact h0 hh)]
        simp
      rw [hz]
      simp only [Pi.zero_apply, norm_zero, zero_mul, Finset.sum_const_zero]
      exact wt_pos hN k

lemma eigen_bound {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ}
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k)
    (hrow : ∀ k, ∑ l, ‖A k l‖ * w l < w k)
    {z : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0) (heigen : A *ᵥ v = z • v) :
    ‖z‖ < 1 := by
  classical
  let g : Fin n → ℝ := fun j => ‖v j‖ / w j
  have hg_exists : ∃ j, 0 < g j := by
    by_contra h
    push_neg at h
    apply hv
    funext j
    have hgj : g j ≤ 0 := h j
    have hwj : 0 < w j := hw j
    have : ‖v j‖ / w j ≤ 0 := hgj
    have hvj : ‖v j‖ = 0 := by
      by_contra hne
      have hp : 0 < ‖v j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have : 0 < ‖v j‖ / w j := div_pos hp hwj
      linarith
    exact norm_eq_zero.mp hvj
  obtain ⟨k, -, hkmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) g
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hgpos : 0 < g k := by
    obtain ⟨j, hj⟩ := hg_exists
    exact lt_of_lt_of_le hj (hkmax j (Finset.mem_univ j))
  have hnorm : ∀ j, ‖v j‖ = g j * w j := by
    intro j
    have hwj : w j ≠ 0 := ne_of_gt (hw j)
    simp only [g]
    field_simp
  have h1 : ‖z‖ * g k = ‖(A *ᵥ v) k‖ / w k := by
    rw [heigen]
    simp only [Pi.smul_apply, norm_smul, g]
    ring
  have h2 : ‖(A *ᵥ v) k‖ ≤ ∑ l, ‖A k l‖ * ‖v l‖ := by
    rw [Matrix.mulVec_apply_eq_sum]
    calc ‖∑ l, A k l * v l‖ ≤ ∑ l, ‖A k l * v l‖ := norm_sum_le _ _
      _ = ∑ l, ‖A k l‖ * ‖v l‖ := by simp
  have h3 : (∑ l, ‖A k l‖ * ‖v l‖) / w k
      ≤ (∑ l, ‖A k l‖ * w l / w k) * g k := by
    rw [Finset.sum_div]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l hl
    rw [hnorm l]
    have hwl : 0 < w l := hw l
    have hwk : 0 < w k := hw k
    have hgle : g l ≤ g k := hkmax l (Finset.mem_univ l)
    have hAl : 0 ≤ ‖A k l‖ := norm_nonneg _
    have : ‖A k l‖ * (g l * w l) / w k ≤ ‖A k l‖ * (g k * w l) / w k := by
      gcongr
    calc ‖A k l‖ * (g l * w l) / w k ≤ ‖A k l‖ * (g k * w l) / w k := this
      _ = ‖A k l‖ * w l / w k * g k := by ring
  have h4 : (∑ l, ‖A k l‖ * w l / w k) * g k < 1 * g k := by
    have hwk : 0 < w k := hw k
    have hsum : (∑ l, ‖A k l‖ * w l / w k) < 1 := by
      rw [← Finset.sum_div]
      rw [div_lt_one hwk]
      exact hrow k
    exact mul_lt_mul_of_pos_right hsum hgpos
  have : ‖z‖ * g k < g k := by
    calc ‖z‖ * g k = ‖(A *ᵥ v) k‖ / w k := h1
      _ ≤ (∑ l, ‖A k l‖ * ‖v l‖) / w k := by
          exact div_le_div_of_nonneg_right h2 (le_of_lt (hw k))
      _ ≤ (∑ l, ‖A k l‖ * w l / w k) * g k := h3
      _ < 1 * g k := h4
      _ = g k := one_mul _
  nlinarith [hgpos]

lemma spectralRadius_lt_one {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℝ) (hw : ∀ k, 0 < w k)
    (hrow : ∀ k, ∑ l, ‖A k l‖ * w l < w k) :
    spectralRadius ℂ A < 1 := by
  letI : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine spectrum.spectralRadius_lt_of_forall_lt (a := A) (r := 1) ?_
  intro z hz
  have hz' : z ∈ spectrum ℂ A.toLin' := by simpa using hz
  have hev : Module.End.HasEigenvalue A.toLin' z :=
    (Module.End.hasEigenvalue_iff_mem_spectrum (f := A.toLin') (μ := z)).mpr hz'
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hev
  have hvmul : A *ᵥ v = z • v := by
    rw [← Matrix.toLin'_apply]
    exact Module.End.HasEigenvector.apply_eq_smul hv
  have hzlt : ‖z‖ < 1 := eigen_bound hn hw hrow hv.2 hvmul
  exact_mod_cast hzlt

end OMA.P_mo_317311

open OMA.S_mo_317311 in
theorem OMA.solution : type_of% @OMA.S_mo_317311.main := by
  intro p N hp hN
  have hn : 0 < p * N := Nat.mul_pos (by omega) (by omega)
  exact OMA.P_mo_317311.spectralRadius_lt_one hn (H p N) (OMA.P_mo_317311.wt (p := p) (N := N))
    (OMA.P_mo_317311.wt_pos hN) (OMA.P_mo_317311.row_ineq hN hp)
