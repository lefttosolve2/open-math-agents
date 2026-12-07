import OMAReductions.R_oeis_a380974_R1

open OMA.S_oeis_a380974

namespace OMA.Proof_oeis_a380974_R1_H1

private lemma ofDigits_replicate_mul_nine (d n : ℕ) :
    9 * Nat.ofDigits 10 (List.replicate n d) = d * (10 ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons]
    have h1 : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by decide)
    have h2 : 1 ≤ 10 * 10 ^ n := by omega
    rw [pow_succ']
    zify [h1, h2] at ih ⊢
    linarith

private lemma ofDigits_replicate_zero (n : ℕ) :
    Nat.ofDigits 10 (List.replicate n 0) = 0 := by
  have h := ofDigits_replicate_mul_nine 0 n
  omega

private lemma ofDigits_append_eq (l₁ l₂ : List ℕ) :
    Nat.ofDigits 10 (l₁ ++ l₂) = Nat.ofDigits 10 l₁ + 10 ^ l₁.length * Nat.ofDigits 10 l₂ := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    simp [Nat.ofDigits_cons, ih, pow_succ]
    ring

private lemma pow_ten_mod_three (m : ℕ) : 10 ^ m % 3 = 1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

private lemma pow_ten_mod_six (m : ℕ) (hm : 1 ≤ m) : 10 ^ m % 6 = 4 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction m' with
  | zero => decide
  | succ m' ih => rw [pow_succ]; omega

private lemma card_two_of_digits_eq {N a b : ℕ} {L : List ℕ}
    (hN : Nat.ofDigits 10 L = N)
    (hlt : ∀ d ∈ L, d < 10)
    (hlast : ∀ h : L ≠ [], L.getLast h ≠ 0)
    (hab : a ≠ b)
    (hmem : ∀ d, d ∈ L ↔ d = a ∨ d = b) :
    (Nat.digits 10 N).toFinset.card = 2 := by
  rw [← hN, Nat.digits_ofDigits 10 (by decide) L hlt hlast]
  have hset : L.toFinset = {a, b} := by
    ext d
    simp [List.mem_toFinset, hmem]
  rw [hset, Finset.card_pair hab]

private lemma case_div6 (k : ℕ) :
    P ((10 ^ (3 + k) + 2) / 6) := by
  set m := 3 + k
  set t := 10 ^ m
  set n := (t + 2) / 6
  have ht_mod : t % 6 = 4 := pow_ten_mod_six m (by omega)
  have ht_ge : 1000 ≤ t := by
    calc 1000 = 10 ^ 3 := by norm_num
      _ ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hn6 : 6 * n = t + 2 := by omega
  have hnm1 : 6 * (n - 1) = t - 4 := by omega
  set L : List ℕ := List.replicate (m - 1) 2 ++ List.replicate (m - 1) 7 ++ [2]
  have hLval : Nat.ofDigits 10 L = n * (n - 1) := by
    have h1 := ofDigits_replicate_mul_nine 2 (m - 1)
    have h2 := ofDigits_replicate_mul_nine 7 (m - 1)
    have hp : 10 * 10 ^ (m - 1) = t := by
      have : m = (m - 1) + 1 := by omega
      conv_rhs => rw [show t = 10 ^ m from rfl, this, pow_succ']
    have hge1 : 1 ≤ 10 ^ (m - 1) := Nat.one_le_pow _ 10 (by decide)
    have hof : Nat.ofDigits 10 L =
        Nat.ofDigits 10 (List.replicate (m - 1) 2) +
        10 ^ (m - 1) * Nat.ofDigits 10 (List.replicate (m - 1) 7) +
        10 ^ (2 * (m - 1)) * 2 := by
      simp only [L, ofDigits_append_eq, List.length_append, List.length_replicate,
        Nat.ofDigits_singleton]
      ring
    have h36 : 36 * Nat.ofDigits 10 L = 36 * (n * (n - 1)) := by
      have hsq : 10 ^ (2 * (m - 1)) = (10 ^ (m - 1)) ^ 2 := by rw [mul_comm, pow_mul]
      zify [hge1, show 4 ≤ t by omega, show 1 ≤ n by omega] at h1 h2 hp hn6 hnm1 hof hsq ⊢
      nlinarith
    omega
  refine card_two_of_digits_eq (a := 2) (b := 7) hLval ?_ ?_ (by decide) ?_
  · intro d hd
    simp only [L, List.mem_append, List.mem_replicate, List.mem_singleton] at hd
    rcases hd with (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl <;> decide
  · intro hne
    simp [L]
  · intro d
    simp only [L, List.mem_append, List.mem_replicate, List.mem_singleton]
    have hm1 : m - 1 ≠ 0 := by omega
    constructor
    · rintro ((⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl) <;> tauto
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨hm1, rfl⟩)

private lemma case_div3 (k : ℕ) :
    P ((10 ^ (3 + k) + 2) / 3) := by
  set m := 3 + k
  set t := 10 ^ m
  set n := (t + 2) / 3
  have ht_mod : t % 3 = 1 := pow_ten_mod_three m
  have ht_ge : 1000 ≤ t := by
    calc 1000 = 10 ^ 3 := by norm_num
      _ ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hn3 : 3 * n = t + 2 := by omega
  have hnm1 : 3 * (n - 1) = t - 1 := by omega
  set L : List ℕ := List.replicate m 2 ++ List.replicate m 1
  have hLval : Nat.ofDigits 10 L = n * (n - 1) := by
    have h1 := ofDigits_replicate_mul_nine 2 m
    have h2 := ofDigits_replicate_mul_nine 1 m
    have hof : Nat.ofDigits 10 L =
        Nat.ofDigits 10 (List.replicate m 2) +
        t * Nat.ofDigits 10 (List.replicate m 1) := by
      simp only [L, ofDigits_append_eq, List.length_replicate, t]
    have h9 : 9 * Nat.ofDigits 10 L = 9 * (n * (n - 1)) := by
      have ht_eq : 10 ^ m = t := rfl
      rw [ht_eq] at h1 h2
      zify [show 1 ≤ t by omega, show 1 ≤ n by omega] at h1 h2 hn3 hnm1 hof ⊢
      nlinarith
    omega
  refine card_two_of_digits_eq (a := 2) (b := 1) hLval ?_ ?_ (by decide) ?_
  · intro d hd
    simp only [L, List.mem_append, List.mem_replicate] at hd
    rcases hd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  · intro hne
    have hne2 : List.replicate m 1 ≠ [] := by simp [show m ≠ 0 by omega]
    dsimp only [L]
    rw [List.getLast_append_of_right_ne_nil _ _ hne2]
    rw [(List.mem_replicate.mp (List.getLast_mem hne2)).2]; decide
  · intro d
    simp only [L, List.mem_append, List.mem_replicate]
    have hm : m ≠ 0 := by omega
    tauto

private lemma case_2div3 (k : ℕ) :
    P ((2 * 10 ^ (3 + k) + 1) / 3) := by
  set m := 3 + k
  set t := 10 ^ m
  set n := (2 * t + 1) / 3
  have ht_mod : t % 3 = 1 := pow_ten_mod_three m
  have ht_ge : 1000 ≤ t := by
    calc 1000 = 10 ^ 3 := by norm_num
      _ ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hn3 : 3 * n = 2 * t + 1 := by omega
  have hnm1 : 3 * (n - 1) = 2 * t - 2 := by omega
  set L : List ℕ := List.replicate m 2 ++ List.replicate m 4
  have hLval : Nat.ofDigits 10 L = n * (n - 1) := by
    have h1 := ofDigits_replicate_mul_nine 2 m
    have h2 := ofDigits_replicate_mul_nine 4 m
    have hof : Nat.ofDigits 10 L =
        Nat.ofDigits 10 (List.replicate m 2) +
        t * Nat.ofDigits 10 (List.replicate m 4) := by
      simp only [L, ofDigits_append_eq, List.length_replicate, t]
    have h9 : 9 * Nat.ofDigits 10 L = 9 * (n * (n - 1)) := by
      have ht_eq : 10 ^ m = t := rfl
      rw [ht_eq] at h1 h2
      zify [show 1 ≤ t by omega, show 2 ≤ 2 * t by omega, show 1 ≤ n by omega] at h1 h2 hn3 hnm1 hof ⊢
      nlinarith
    omega
  refine card_two_of_digits_eq (a := 2) (b := 4) hLval ?_ ?_ (by decide) ?_
  · intro d hd
    simp only [L, List.mem_append, List.mem_replicate] at hd
    rcases hd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  · intro hne
    have hne2 : List.replicate m 4 ≠ [] := by simp [show m ≠ 0 by omega]
    dsimp only [L]
    rw [List.getLast_append_of_right_ne_nil _ _ hne2]
    rw [(List.mem_replicate.mp (List.getLast_mem hne2)).2]; decide
  · intro d
    simp only [L, List.mem_append, List.mem_replicate]
    have hm : m ≠ 0 := by omega
    tauto

private lemma case_pow (k : ℕ) :
    P (10 ^ (3 + k)) := by
  set m := 3 + k
  set t := 10 ^ m
  set L : List ℕ := List.replicate m 0 ++ List.replicate m 9
  have hLval : Nat.ofDigits 10 L = t * (t - 1) := by
    have h9 := ofDigits_replicate_mul_nine 9 m
    have h0 := ofDigits_replicate_zero m
    have hof : Nat.ofDigits 10 L =
        Nat.ofDigits 10 (List.replicate m 0) +
        t * Nat.ofDigits 10 (List.replicate m 9) := by
      simp only [L, ofDigits_append_eq, List.length_replicate, t]
    have : Nat.ofDigits 10 (List.replicate m 9) = t - 1 := by omega
    rw [hof, h0, this, zero_add]
  refine card_two_of_digits_eq (a := 0) (b := 9) hLval ?_ ?_ (by decide) ?_
  · intro d hd
    simp only [L, List.mem_append, List.mem_replicate] at hd
    rcases hd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  · intro hne
    have hne2 : List.replicate m 9 ≠ [] := by simp [show m ≠ 0 by omega]
    dsimp only [L]
    rw [List.getLast_append_of_right_ne_nil _ _ hne2]
    rw [(List.mem_replicate.mp (List.getLast_mem hne2)).2]; decide
  · intro d
    simp only [L, List.mem_append, List.mem_replicate]
    have hm : m ≠ 0 := by omega
    tauto

private lemma case_pow_succ (k : ℕ) :
    P (10 ^ (3 + k) + 1) := by
  set m := 3 + k
  set t := 10 ^ m
  set L : List ℕ := List.replicate m 0 ++ [1] ++ List.replicate (m - 1) 0 ++ [1]
  have hLval : Nat.ofDigits 10 L = (t + 1) * (t + 1 - 1) := by
    have h0a := ofDigits_replicate_zero m
    have h0b := ofDigits_replicate_zero (m - 1)
    have hlen : m + 1 + (m - 1) = 2 * m := by omega
    simp only [L, ofDigits_append_eq, List.length_append, List.length_replicate,
      List.length_singleton, Nat.ofDigits_singleton, h0a, h0b, hlen]
    rw [show 10 ^ (2 * m) = t * t by simp only [t, two_mul, pow_add]]
    simp only [Nat.add_sub_cancel, t]
    ring
  refine card_two_of_digits_eq (a := 0) (b := 1) hLval ?_ ?_ (by decide) ?_
  · intro d hd
    simp only [L, List.mem_append, List.mem_replicate, List.mem_singleton] at hd
    rcases hd with ((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl <;> decide
  · intro hne
    simp [L]
  · intro d
    simp only [L, List.mem_append, List.mem_replicate, List.mem_singleton]
    have hm : m ≠ 0 := by omega
    constructor
    · rintro (((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl) <;> tauto
    · rintro (rfl | rfl)
      · exact Or.inl (Or.inl (Or.inl ⟨hm, rfl⟩))
      · exact Or.inr rfl

end OMA.Proof_oeis_a380974_R1_H1

theorem OMA.solution : OMA.R_oeis_a380974_R1.H1 := by
  intro k
  exact ⟨OMA.Proof_oeis_a380974_R1_H1.case_div6 k,
    OMA.Proof_oeis_a380974_R1_H1.case_div3 k,
    OMA.Proof_oeis_a380974_R1_H1.case_2div3 k,
    OMA.Proof_oeis_a380974_R1_H1.case_pow k,
    OMA.Proof_oeis_a380974_R1_H1.case_pow_succ k⟩
