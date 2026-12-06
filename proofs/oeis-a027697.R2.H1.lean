import OMAReductions.R_oeis_a027697_R2
import Mathlib

open OMA.S_oeis_a027697

theorem h1aux_s2_step (n : ℕ) (hn : 0 < n) : s2 n = s2 (n / 2) + n % 2 := by
  have h := Nat.digits_def' (b := 2) (by norm_num) hn
  unfold s2
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · rw [h2]; simp
  · rw [h2]; simp

def h1aux_bw : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else h1aux_bw f (n / 2) + n % 2

theorem h1aux_s2_eq_bw : ∀ (f n : ℕ), n < 2 ^ f → s2 n = h1aux_bw f n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have h0 : n = 0 := by
      rw [pow_zero] at hn
      omega
    subst h0
    simp [s2, h1aux_bw]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      simp [s2, h1aux_bw]
    · have hlt : n / 2 < 2 ^ f := by
        rw [pow_succ] at hn
        omega
      rw [h1aux_s2_step n (Nat.pos_of_ne_zero h0), ih (n / 2) hlt]
      simp [h1aux_bw, h0]

def h1aux_primeL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373]

def h1aux_odL : List ℕ := [2, 7, 11, 13, 19, 31, 37, 41, 47, 59, 61, 67, 73, 79, 97, 103, 107, 109, 127, 131, 137, 151, 157, 167, 173, 179, 181, 191, 193, 199]

def h1aux_evL : List ℕ := [3, 5, 17, 23, 29, 43, 53, 71, 83, 89, 101, 113, 139, 149, 163, 197, 257, 263, 269, 277, 281, 293, 311, 317, 337, 347, 349, 353, 359, 373]

set_option maxRecDepth 100000 in
theorem h1aux_prime_tab : ∀ m, m < 374 → (Nat.Prime m ↔ m ∈ h1aux_primeL) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem h1aux_comb_od : ∀ m, m < 200 →
    ((m ∈ h1aux_primeL ∧ h1aux_bw 9 m % 2 = 1) ↔ m ∈ h1aux_odL) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem h1aux_comb_ev : ∀ m, m < 374 →
    ((m ∈ h1aux_primeL ∧ h1aux_bw 9 m % 2 = 0) ↔ m ∈ h1aux_evL) := by
  decide +kernel

theorem h1aux_od_tab : ∀ m, m < 200 → ((Nat.Prime m ∧ Odd (s2 m)) ↔ m ∈ h1aux_odL) := by
  intro m hm
  rw [h1aux_prime_tab m (lt_trans hm (by norm_num)),
    h1aux_s2_eq_bw 9 m (lt_of_lt_of_le hm (by norm_num)), Nat.odd_iff]
  exact h1aux_comb_od m hm

theorem h1aux_ev_tab : ∀ m, m < 374 → ((Nat.Prime m ∧ Even (s2 m)) ↔ m ∈ h1aux_evL) := by
  intro m hm
  rw [h1aux_prime_tab m hm, h1aux_s2_eq_bw 9 m (lt_of_lt_of_le hm (by norm_num)), Nat.even_iff]
  exact h1aux_comb_ev m hm

theorem h1aux_nth_of_tab (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] (N : ℕ)
    (h : ∀ m, m < N → (p m ↔ q m)) (k v : ℕ) (hvN : v < N) (hqv : q v)
    (hc : Nat.count q v = k) : Nat.nth p k = v := by
  have hcnt : Nat.count p v = Nat.count q v := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    exact congrArg Finset.card
      (Finset.filter_congr fun x hx => h x (lt_trans (Finset.mem_range.mp hx) hvN))
  rw [← hc, ← hcnt]
  exact Nat.nth_count ((h v hvN).mpr hqv)

def h1aux_ok (n : ℕ) : Bool :=
  n == 0 || (n == 2 ||
    (decide (h1aux_odL.getD (n - 1) 0 < h1aux_evL.getD (n - 1) 0) &&
    (decide (h1aux_odL.getD (n - 1) 0 < 200) &&
    (decide (h1aux_evL.getD (n - 1) 0 < 374) &&
    (decide (h1aux_odL.getD (n - 1) 0 ∈ h1aux_odL) &&
    (decide (h1aux_evL.getD (n - 1) 0 ∈ h1aux_evL) &&
    (decide (Nat.count (fun m => m ∈ h1aux_odL) (h1aux_odL.getD (n - 1) 0) = n - 1) &&
    decide (Nat.count (fun m => m ∈ h1aux_evL) (h1aux_evL.getD (n - 1) 0) = n - 1))))))))

set_option maxRecDepth 100000 in
theorem h1aux_all_ok : ∀ n, n < 31 → h1aux_ok n = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a027697_R2.H1 := by
  intro n hn h1 h2
  have hok := h1aux_all_ok n (by omega)
  simp only [h1aux_ok, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  rcases hok with h0 | h0 | ⟨hab, ha, hb, hqa, hqb, hca, hcb⟩
  · omega
  · omega
  · have ho : Nat.nth (fun p => Nat.Prime p ∧ Odd (s2 p)) (n - 1) = h1aux_odL.getD (n - 1) 0 :=
      h1aux_nth_of_tab (fun p => Nat.Prime p ∧ Odd (s2 p)) (fun m => m ∈ h1aux_odL) 200
        h1aux_od_tab (n - 1) _ ha hqa hca
    have he : Nat.nth (fun p => Nat.Prime p ∧ Even (s2 p)) (n - 1) = h1aux_evL.getD (n - 1) 0 :=
      h1aux_nth_of_tab (fun p => Nat.Prime p ∧ Even (s2 p)) (fun m => m ∈ h1aux_evL) 374
        h1aux_ev_tab (n - 1) _ hb hqb hcb
    show Nat.nth (fun p => Nat.Prime p ∧ Odd (s2 p)) (n - 1) <
      Nat.nth (fun p => Nat.Prime p ∧ Even (s2 p)) (n - 1)
    rw [ho, he]
    exact hab
