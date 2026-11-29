import OMAStatements.S_oeis_a127054
import Mathlib

namespace OMA.A127054H
open OMA.S_oeis_a127054

lemma f_bounds (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ f k ∧ (f k - 1) * f k < 2 * k ∧ 2 * k ≤ f k * (f k + 1) := by
  set r := Nat.sqrt (8 * k - 7) with hr
  have h1 : r * r ≤ 8 * k - 7 := Nat.sqrt_le _
  have h2 : 8 * k - 7 < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
  have hfr : f k = (r + 1) / 2 := rfl
  have hr1 : 1 ≤ r := by
    rw [hr]; exact Nat.le_sqrt.2 (by omega)
  have hev : 2 ∣ ((r + 1) / 2) * ((r + 1) / 2 + 1) := by
    exact (Nat.even_mul_succ_self _).two_dvd
  rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- r = 2t, s = t
    have hs : (r + 1) / 2 = t := by omega
    rw [hfr, hs]
    rw [hs] at hev
    rw [ht] at h1 h2 hr1
    have h8 : 8 * k - 7 + 7 = 8 * k := by omega
    refine ⟨by omega, ?_, ?_⟩
    · have : (t - 1) * t + t = t * t := by
        cases t with
        | zero => simp
        | succ t => simp; ring
      nlinarith
    · obtain ⟨e, he⟩ := hev
      have h3 : 8 * k < 4 * (t * (t + 1)) + 8 := by nlinarith
      omega
  · -- r = 2t+1, s = t+1
    have hs : (r + 1) / 2 = t + 1 := by omega
    rw [hfr, hs]
    rw [ht] at h1 h2 hr1
    have h8 : 8 * k - 7 + 7 = 8 * k := by omega
    refine ⟨by omega, ?_, ?_⟩
    · simp only [Nat.add_sub_cancel]
      nlinarith
    · nlinarith

lemma f_eq (k s : ℕ) (hk : 1 ≤ k) (h1 : (s - 1) * s < 2 * k) (h2 : 2 * k ≤ s * (s + 1)) :
    f k = s := by
  obtain ⟨hf1, hf2, hf3⟩ := f_bounds k hk
  set t := f k
  rcases lt_trichotomy t s with h | h | h
  · exfalso
    have : t * (t + 1) ≤ (s - 1) * s := by
      have : t + 1 ≤ s := h
      have : t ≤ s - 1 := by omega
      exact Nat.mul_le_mul this (by omega)
    omega
  · exact h
  · exfalso
    have : s * (s + 1) ≤ (t - 1) * t := by
      exact Nat.mul_le_mul (by omega) (by omega)
    omega

lemma f_zero : f 0 = 0 := by decide


lemma f_spec (k : ℕ) (hk : 1 ≤ k) :
    ∃ u, f k = u + 1 ∧ u * (u + 1) < 2 * k ∧ 2 * k ≤ (u + 1) * (u + 2) := by
  obtain ⟨h1, h2, h3⟩ := f_bounds k hk
  refine ⟨f k - 1, by omega, ?_, ?_⟩
  · have : f k - 1 + 1 = f k := by omega
    rw [this]; exact h2
  · have : f k - 1 + 1 = f k := by omega
    rw [this, show f k - 1 + 2 = f k + 1 by omega]; exact h3

lemma f_eq' (k u : ℕ) (hk : 1 ≤ k) (h1 : u * (u + 1) < 2 * k) (h2 : 2 * k ≤ (u + 1) * (u + 2)) :
    f k = u + 1 := by
  apply f_eq k (u + 1) hk
  · simpa using h1
  · simpa [add_assoc] using h2

/-- the kept column -/
def c (k : ℕ) : ℕ := k + f k

lemma f_c (k : ℕ) (hk : 1 ≤ k) : f (c k) = f k + 1 := by
  obtain ⟨u, hu, h1, h2⟩ := f_spec k hk
  rw [c, hu]
  apply f_eq' _ _ (by omega)
  · nlinarith
  · nlinarith

lemma c_sub_f_c (k : ℕ) (hk : 1 ≤ k) : c k - f (c k) = k - 1 := by
  rw [f_c k hk, c]; omega

lemma f_pred (k : ℕ) (hk : 2 ≤ k) : f (k - 1) = f k ∨ (f (k - 1) + 1 = f k ∧ k - 1 - f (k - 1) = k - f k) := by
  obtain ⟨u, hu, h1, h2⟩ := f_spec k (by omega)
  by_cases h : u * (u + 1) < 2 * (k - 1)
  · left
    rw [hu]
    apply f_eq' _ _ (by omega) h
    omega
  · right
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · subst h0; omega
      · exact h0
    obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
    have : f (k - 1) = w + 1 := by
      have hid : w * (w + 1) + 2 * (w + 1) = (w + 1) * (w + 1 + 1) := by ring
      apply f_eq' _ _ (by omega)
      · omega
      · have := not_lt.mp h
        have e2 : (w + 1) * (w + 1 + 1) = (w + 1) * (w + 2) := by ring
        omega
    rw [this, hu]
    omega

lemma f_back (k : ℕ) (hk : 2 ≤ k) (hf : f (k - 1) = f k) :
    1 ≤ k - f k ∧ c (k - f k) = k - 1 := by
  obtain ⟨u, hu, h1, h2⟩ := f_spec k (by omega)
  obtain ⟨v, hv, h3, h4⟩ := f_spec (k - 1) (by omega)
  rw [hu] at hf ⊢
  have huv : v = u := by omega
  subst huv
  have hev : 2 ∣ v * (v + 1) := (Nat.even_mul_succ_self v).two_dvd
  obtain ⟨e, he⟩ := hev
  have hk1 : 1 ≤ k - (v + 1) := by
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · subst h0; omega
    · have : 2 * v ≤ v * (v + 1) := by nlinarith
      omega
  refine ⟨hk1, ?_⟩
  rcases Nat.eq_zero_or_pos v with h0 | h0
  · subst h0; omega
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  have : f (k - (w + 1 + 1)) = w + 1 := by
    apply f_eq' _ _ hk1
    · have : w * (w + 1) + 2 * (w + 1) = (w + 1) * (w + 1 + 1) := by ring
      omega
    · have : (w + 1) * (w + 2) + 2 * (w + 2) = (w + 1 + 1) * (w + 1 + 2) := by ring
      omega
  rw [c, this]
  omega


lemma B_zero_left (k : ℕ) : B 0 k = 1 := by rw [B]
lemma B_zero_right (n : ℕ) : B (n + 1) 0 = 0 := by rw [B]
lemma B_succ (n k : ℕ) (hk : 1 ≤ k) : B (n + 1) k = B (n + 1) (k - f k) + (n + f k) * B n k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [B]
  congr 2
  omega

lemma f_le (k : ℕ) (hk : 1 ≤ k) : f k ≤ k := by
  obtain ⟨u, hu, h1, h2⟩ := f_spec k hk
  rw [hu]
  nlinarith

lemma B_one (k : ℕ) : B 1 k = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; exact B_zero_right 0
    · rw [B_succ 0 k h, ih (k - f k) (by obtain ⟨u, hu, _⟩ := f_spec k h; omega), B_zero_left]
      have := f_le k h
      omega

lemma Q (n : ℕ) : ∀ k, 1 ≤ k → B (n + 1) k = B (n + 1) (k - 1) + B n (c k) := by
  induction n with
  | zero =>
    intro k hk
    rw [B_one, B_one, B_zero_left]; omega
  | succ n ihn =>
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro hk
      -- B(N, c k) = B(N, k-1) + (N + s) * B(n, c k), with N = n+1
      have hc1 : 1 ≤ c k := by rw [c]; omega
      have e1 : B (n + 1) (c k) = B (n + 1) (k - 1) + (n + 1 + f k) * B n (c k) := by
        rw [B_succ n (c k) hc1, c_sub_f_c k hk, f_c k hk]; ring_nf
      have e2 := ihn k hk
      have e3 : B (n + 1 + 1) k = B (n + 1 + 1) (k - f k) + (n + 1 + f k) * B (n + 1) k :=
        B_succ (n + 1) k hk
      -- reduce to: B(N+1, k-1) = B(N+1, k-s) + (N+s-1) B(N, k-1)
      have key : B (n + 1 + 1) (k - 1) = B (n + 1 + 1) (k - f k) + (n + f k) * B (n + 1) (k - 1) := by
        rcases Nat.lt_or_ge k 2 with hk2 | hk2
        · have hk1 : k = 1 := by omega
          subst hk1
          have hf1 : f 1 = 1 := by decide
          rw [hf1, B_zero_right n]; simp
        · rcases f_pred k hk2 with hf | ⟨hf1, hf2⟩
          · obtain ⟨hks, hcks⟩ := f_back k hk2 hf
            have ih' := ihk (k - f k) (by have := f_spec k hk; omega) hks
            rw [hcks] at ih'
            rw [B_succ (n + 1) (k - 1) (by omega), hf, ih']
            have : k - f k - 1 = k - 1 - f k := by omega
            rw [this]
            obtain ⟨u, hu, _⟩ := f_spec k hk
            rw [hu]; ring
          · rw [B_succ (n + 1) (k - 1) (by omega), hf2]
            rw [← hf1]; ring
      rw [e3, e1, e2]
      rw [key]
      ring


lemma tri_two (m : ℕ) : m * (m + 1) / 2 * 2 = m * (m + 1) :=
  Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd

lemma p_iff (j : ℕ) : p j ↔ ∀ m, 1 ≤ m → 2 * j ≠ m * (m + 1) := by
  unfold p
  constructor
  · intro h m hm heq
    apply h m hm
    have := tri_two m
    omega
  · intro h m hm heq
    apply h m hm
    have := tri_two m
    omega

lemma p_c (i : ℕ) : p (c i) := by
  rw [p_iff]
  intro m hm heq
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    rw [c, f_zero] at heq
    have : 1 ≤ m * (m + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  · obtain ⟨u, hu, h1, h2⟩ := f_spec i h0
    rw [c, hu] at heq
    rcases Nat.lt_or_ge m (u + 2) with hm2 | hm2
    · have : m * (m + 1) ≤ (u + 1) * (u + 2) := Nat.mul_le_mul (by omega) (by omega)
      have hid : u * (u + 1) + 2 * (u + 1) = (u + 1) * (u + 2) := by ring
      omega
    · have : (u + 2) * (u + 3) ≤ m * (m + 1) := Nat.mul_le_mul hm2 (by omega)
      nlinarith

lemma c_succ (i : ℕ) : (c (i + 1) = c i + 1) ∨ (c (i + 1) = c i + 2 ∧ ¬ p (c i + 1)) := by
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    right
    have h1 : f 1 = 1 := by decide
    refine ⟨by simp [c, h1, f_zero], ?_⟩
    rw [p_iff]; push Not
    exact ⟨1, le_rfl, by simp [c, f_zero]⟩
  · rcases f_pred (i + 1) (by omega) with hf | ⟨hf1, _⟩
    · left
      simp only [Nat.add_sub_cancel] at hf
      rw [c, c, ← hf]; ring
    · right
      simp only [Nat.add_sub_cancel] at hf1
      obtain ⟨u, hu, h1, h2⟩ := f_spec i h0
      obtain ⟨v, hv, h3, h4⟩ := f_spec (i + 1) (by omega)
      have hvu : v = u + 1 := by omega
      subst hvu
      refine ⟨by rw [c, c, hu, hv]; ring, ?_⟩
      rw [p_iff]; push Not
      refine ⟨u + 2, by omega, ?_⟩
      have hev : 2 ∣ (u + 1) * (u + 2) := (Nat.even_mul_succ_self (u + 1)).two_dvd
      obtain ⟨e, he⟩ := hev
      have h5 : 2 * i = (u + 1) * (u + 2) := by
        have : (u + 1) * (u + 1 + 1) = (u + 1) * (u + 2) := by ring
        omega
      rw [c, hu]
      have : (u + 2) * (u + 2 + 1) = (u + 1) * (u + 2) + 2 * (u + 2) := by ring
      omega

open Classical in
lemma count_c (i : ℕ) : Nat.count p (c i) = i := by
  induction i with
  | zero => simp [c, f_zero]
  | succ i ih =>
    rcases c_succ i with h | ⟨h, hn⟩
    · rw [h, Nat.count_succ, ih, if_pos (p_c i)]
    · rw [h, show c i + 2 = c i + 1 + 1 by ring, Nat.count_succ, Nat.count_succ, ih,
        if_pos (p_c i), if_neg hn]

open Classical in
lemma nth_eq (i : ℕ) : Nat.nth p i = c i := by
  have := Nat.nth_count (p := p) (p_c i)
  rwa [count_c] at this

lemma A_succ_zero (n : ℕ) : A (n + 1) 0 = A n 0 := by
  rw [A]; simp [nth_eq, c, f_zero]

lemma A_zero_col (n : ℕ) : A n 0 = 1 := by
  induction n with
  | zero => rw [A]
  | succ n ih => rw [A_succ_zero, ih]

lemma A_succ_succ (n k : ℕ) : A (n + 1) (k + 1) = A (n + 1) k + A n (c (k + 1)) := by
  rw [A, A, Finset.sum_range_succ, nth_eq]

lemma A_one (k : ℕ) : A 1 k = k + 1 := by
  rw [A]; simp [A]

lemma main_aux (n : ℕ) : ∀ k, A (n + 1) k = A n k + B (n + 1) k := by
  induction n with
  | zero => intro k; rw [A_one, B_one]; rw [A]; ring
  | succ n ihn =>
    intro k
    induction k with
    | zero => rw [A_zero_col, A_zero_col, B_zero_right]
    | succ k ihk =>
      rw [A_succ_succ, A_succ_succ, ihk, ihn (c (k + 1)), Q (n + 1) (k + 1) (by omega)]
      simp only [Nat.add_sub_cancel]
      ring

end OMA.A127054H

open OMA.A127054H in
theorem OMA.solution : type_of% @OMA.S_oeis_a127054.main := by
  intro n k hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact main_aux m k
