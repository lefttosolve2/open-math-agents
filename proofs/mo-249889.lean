import OMAStatements.S_mo_249889
import Mathlib

open OMA.S_mo_249889

theorem OMA.pascal249889 (p : ℝ) (N : ℕ) : ∀ n : ℕ, n ≤ N →
    ∑ j ∈ Finset.range (n + 1), ((N + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (N + 1 - j)
      = ∑ j ∈ Finset.range (n + 1), (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)
        - p * ((N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n)) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      mul_one, one_mul, Nat.sub_zero]
    ring
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ, ih', Finset.sum_range_succ _ (n + 1)]
    have e1 : N + 1 - (n + 1) = N - n := by omega
    have e2 : N - n = (N - (n + 1)) + 1 := by omega
    rw [e1, Nat.choose_succ_succ, Nat.cast_add, e2]
    ring

theorem OMA.tail249889 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) : ∀ e e' : ℕ, e ≤ e' →
    ∑ j ∈ Finset.range (n + 1), ((n + e').choose j : ℝ) * p ^ j * (1 - p) ^ (n + e' - j)
      ≤ ∑ j ∈ Finset.range (n + 1), ((n + e).choose j : ℝ) * p ^ j * (1 - p) ^ (n + e - j) := by
  intro e e' hee
  induction e', hee using Nat.le_induction with
  | base => exact le_rfl
  | succ e' _ ih =>
    refine le_trans ?_ ih
    have h := OMA.pascal249889 p (n + e') n (by omega)
    rw [show n + (e' + 1) = n + e' + 1 from rfl, h]
    have hq : 0 ≤ 1 - p := by linarith
    have hnn : 0 ≤ p * (((n + e').choose n : ℝ) * p ^ n * (1 - p) ^ (n + e' - n)) := by
      positivity
    linarith

theorem OMA.refl249889 (p : ℝ) (n e : ℕ) :
    ∑ i ∈ Finset.Icc e (n + e), ((n + e).choose i : ℝ) * (1 - p) ^ i * p ^ (n + e - i)
      = ∑ j ∈ Finset.range (n + 1), ((n + e).choose j : ℝ) * p ^ j * (1 - p) ^ (n + e - j) := by
  apply Finset.sum_nbij' (fun i => n + e - i) (fun j => n + e - j)
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    show n + e - (n + e - i) = i
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    show n + e - (n + e - j) = j
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    show ((n + e).choose i : ℝ) * (1 - p) ^ i * p ^ (n + e - i)
      = ((n + e).choose (n + e - i) : ℝ) * p ^ (n + e - i) * (1 - p) ^ (n + e - (n + e - i))
    have h1 : n + e - (n + e - i) = i := by omega
    rw [h1, Nat.choose_symm hi.2]
    ring

theorem OMA.chnn249889 (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n e : ℕ) : 0 ≤ charge a b p n e := by
  unfold charge
  have hq : 0 ≤ 1 - p := by linarith
  refine div_nonneg (mul_nonneg hb.le (Finset.sum_nonneg fun i _ => ?_)) (by positivity)
  positivity

theorem OMA.chanti249889 (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n e e' : ℕ) (hpos : 0 < e + n) (hee : e ≤ e') :
    charge a b p n e' ≤ charge a b p n e := by
  unfold charge
  rw [OMA.refl249889, OMA.refl249889]
  have hq : 0 ≤ 1 - p := by linarith
  have hG := OMA.tail249889 p hp0 hp1 n e e' hee
  have hG0 : 0 ≤ ∑ j ∈ Finset.range (n + 1),
      ((n + e').choose j : ℝ) * p ^ j * (1 - p) ^ (n + e' - j) :=
    Finset.sum_nonneg fun j _ => by positivity
  have hcast : (e : ℝ) ≤ (e' : ℝ) := by exact_mod_cast hee
  have hen : (0 : ℝ) < (e : ℝ) + (n : ℝ) := by exact_mod_cast hpos
  have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have hD : 0 < ((e : ℝ) + a) * ((e : ℝ) + (n : ℝ)) := mul_pos (by linarith) hen
  have hD' : 0 < ((e' : ℝ) + a) * ((e' : ℝ) + (n : ℝ)) := mul_pos (by linarith) (by linarith)
  have hDD : ((e : ℝ) + a) * ((e : ℝ) + (n : ℝ)) ≤ ((e' : ℝ) + a) * ((e' : ℝ) + (n : ℝ)) :=
    mul_le_mul (by linarith) (by linarith) hen.le (by linarith)
  rw [div_le_div_iff₀ hD' hD]
  have hN : b * ∑ j ∈ Finset.range (n + 1),
        ((n + e').choose j : ℝ) * p ^ j * (1 - p) ^ (n + e' - j)
      ≤ b * ∑ j ∈ Finset.range (n + 1),
        ((n + e).choose j : ℝ) * p ^ j * (1 - p) ^ (n + e - j) :=
    mul_le_mul_of_nonneg_left hG hb.le
  exact mul_le_mul hN hDD hD.le (le_trans (mul_nonneg hb.le hG0) hN)

theorem OMA.ceil249889 (k m P : ℕ) (hP : 0 < P) (h1 : P * k ≤ m) (h2 : m < P * (2 * k)) :
    (m + P - 1) / P ≤ 2 * k + 1 ∧ m ≤ P * ((m + P - 1) / P) ∧
      k * (P * ((m + P - 1) / P)) ≤ (k + 1) * m := by
  have hdm := Nat.div_add_mod (m + P - 1) P
  have hmod := Nat.mod_lt (m + P - 1) hP
  generalize (m + P - 1) / P = J at hdm ⊢
  generalize (m + P - 1) % P = r at hdm hmod
  have hlow : m ≤ P * J := by omega
  have hup : P * J + 1 ≤ m + P := by omega
  refine ⟨?_, hlow, ?_⟩
  · by_contra hcon
    have h3 : 2 * k + 2 ≤ J := by omega
    have h4 := Nat.mul_le_mul_left P h3
    rw [Nat.mul_add] at h4
    omega
  · have h5 := Nat.mul_le_mul_left k hup
    nlinarith [h5, h1]

theorem OMA.round249889 (k m d : ℕ) (hk : 0 < k) (hm : m < 2 ^ d) :
    ∃ i j : ℕ, i ≤ d ∧ j ≤ 2 * k + 1 ∧ m ≤ 2 ^ i * j ∧ k * (2 ^ i * j) ≤ (k + 1) * m := by
  rcases Nat.lt_or_ge m (2 * k + 2) with h | h
  · refine ⟨0, m, Nat.zero_le _, by omega, by simp, ?_⟩
    rw [pow_zero, one_mul]
    exact Nat.mul_le_mul_right m (Nat.le_succ k)
  · have hmk : m / k ≠ 0 := (Nat.div_pos (by omega) hk).ne'
    have h1 : 2 ^ Nat.log 2 (m / k) ≤ m / k := Nat.pow_log_le_self 2 hmk
    have h2 : m / k < 2 ^ (Nat.log 2 (m / k) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (m / k)
    have h1' : 2 ^ Nat.log 2 (m / k) * k ≤ m := (Nat.le_div_iff_mul_le hk).1 h1
    have h2' : m < 2 ^ (Nat.log 2 (m / k) + 1) * k := (Nat.div_lt_iff_lt_mul hk).1 h2
    have hid : Nat.log 2 (m / k) ≤ d := by
      have h3 : 2 ^ Nat.log 2 (m / k) < 2 ^ d :=
        lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_right _ hk) h1') hm
      exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 h3).le
    have hP : 0 < 2 ^ Nat.log 2 (m / k) := by positivity
    rw [pow_succ, Nat.mul_assoc] at h2'
    obtain ⟨hc1, hc2, hc3⟩ := OMA.ceil249889 k m (2 ^ Nat.log 2 (m / k)) hP h1' h2'
    exact ⟨Nat.log 2 (m / k), _, hid, hc1, hc2, hc3⟩

theorem OMA.solution : type_of% @OMA.S_mo_249889.main := by
  intro a b p s c n L k ha hb hp0 hp1 hs hLn hk
  intro F U d
  have hch0 : ∀ e, 0 ≤ charge a b p n e := fun e => OMA.chnn249889 a b p ha hb hp0 hp1 n e
  have hFdef : ∀ e : ℕ, F e = charge a b p n e + s * (e : ℝ) + c := fun e => rfl
  have h2 : ∀ e > U, F L < F e := by
    intro e he
    rw [hFdef, hFdef]
    have h3 : charge a b p n L / s < (⌊charge a b p n L / s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h4 : ((L + ⌊charge a b p n L / s⌋₊ + 1 : ℕ) : ℝ) ≤ (e : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt he
    push_cast at h4
    have h5 : charge a b p n L < ((⌊charge a b p n L / s⌋₊ : ℝ) + 1) * s := by
      rwa [div_lt_iff₀ hs] at h3
    nlinarith [hch0 e, mul_le_mul_of_nonneg_left h4 hs.le]
  have hLU : L ≤ U := Nat.le_add_right _ _
  obtain ⟨m, hmI, hmmin⟩ := Finset.exists_min_image (Finset.Icc L U) F
    ⟨L, Finset.mem_Icc.2 ⟨le_rfl, hLU⟩⟩
  have hmall : ∀ e ≥ L, F m ≤ F e := by
    intro e he
    rcases Nat.lt_or_ge U e with h | h
    · exact (hmmin L (Finset.mem_Icc.2 ⟨le_rfl, hLU⟩)).trans (h2 e h).le
    · exact hmmin e (Finset.mem_Icc.2 ⟨he, h⟩)
  refine ⟨⟨m, hmI, hmall⟩, h2, ?_, ?_⟩
  · unfold grid
    calc (Finset.image (fun ij : ℕ × ℕ => 2 ^ ij.1 * ij.2)
            ((Finset.range (d + 1)) ×ˢ (Finset.range (2 * k + 2)))).card
        ≤ ((Finset.range (d + 1)) ×ˢ (Finset.range (2 * k + 2))).card := Finset.card_image_le
      _ = (d + 1) * (2 * k + 2) := by
        rw [Finset.card_product, Finset.card_range, Finset.card_range]
  · rw [Finset.mem_Icc] at hmI
    have hmd : m < 2 ^ d :=
      lt_of_le_of_lt hmI.2 (Nat.lt_pow_succ_log_self (by norm_num) U)
    obtain ⟨i, j, hi, hj, hmr, hkr⟩ := OMA.round249889 k m d hk hmd
    refine ⟨2 ^ i * j, ?_, le_trans hmI.1 hmr, ?_⟩
    · unfold grid
      rw [Finset.mem_image]
      exact ⟨(i, j), Finset.mem_product.2
        ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩, rfl⟩
    · intro e he
      have hFm := hmall e he
      rw [hFdef m] at hFm
      rw [hFdef (2 ^ i * j)]
      have hcr : charge a b p n (2 ^ i * j) ≤ charge a b p n m :=
        OMA.chanti249889 a b p ha hb hp0 hp1 n m (2 ^ i * j) (by omega) hmr
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hkrR : (k : ℝ) * ((2 ^ i * j : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * (m : ℝ) := by
        exact_mod_cast hkr
      have hκ : (1 : ℝ) + 1 / (k : ℝ) = ((k : ℝ) + 1) / (k : ℝ) := by
        field_simp
      have hrk : ((2 ^ i * j : ℕ) : ℝ) ≤ (1 + 1 / (k : ℝ)) * (m : ℝ) := by
        rw [hκ, div_mul_eq_mul_div, le_div_iff₀ hkpos]
        linarith
      have hκ1 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      have hm0 := hch0 m
      have hA : charge a b p n (2 ^ i * j) + s * ((2 ^ i * j : ℕ) : ℝ)
          ≤ (1 + 1 / (k : ℝ)) * (charge a b p n m + s * (m : ℝ)) := by
        nlinarith [mul_nonneg hκ1 hm0, mul_le_mul_of_nonneg_left hrk hs.le]
      have hB : (1 + 1 / (k : ℝ)) * (charge a b p n m + s * (m : ℝ))
          ≤ (1 + 1 / (k : ℝ)) * (F e - c) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
