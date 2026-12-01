import OMAReductions.R_arxiv_1807_00908_R1_H1_R1

/-!
# Proof of `arxiv-1807.00908.R1.H1.R1.H1`

Finite symbolic stopping-time verification for all 208 residue classes modulo `8192`.
-/

def arxiv1807Step (m c : ℕ) : ℕ × ℕ :=
  if c % 2 = 0 then
    if m % 2 = 0 then (m / 2, c / 2) else (0, 0)
  else if m % 4 = 0 then
    if c % 4 = 1 then (7 * m, 7 * c + 1) else (7 * m, 7 * c - 1)
  else
    (0, 0)

lemma arxiv1807Step_spec (m c : ℕ) (h0 : (arxiv1807Step m c).1 ≠ 0) (q : ℕ) :
    OMA.S_arxiv_1807_00908.f (m * q + c) =
      (arxiv1807Step m c).1 * q + (arxiv1807Step m c).2 := by
  dsimp only [arxiv1807Step] at h0 ⊢
  by_cases hc2 : c % 2 = 0
  · rw [if_pos hc2] at h0 ⊢
    by_cases hm2 : m % 2 = 0
    · rw [if_pos hm2]
      dsimp only
      have hm_eq : 2 * (m / 2) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm2)
      have hc_eq : 2 * (c / 2) = c := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc2)
      have hx : m * q + c = 2 * ((m / 2) * q + c / 2) := by
        calc
          m * q + c = (2 * (m / 2)) * q + 2 * (c / 2) := by rw [hm_eq, hc_eq]
          _ = 2 * ((m / 2) * q + c / 2) := by ring
      rw [hx]
      generalize (m / 2) * q + c / 2 = w
      unfold OMA.S_arxiv_1807_00908.f
      split_ifs <;> omega
    · rw [if_neg hm2] at h0
      exact absurd rfl h0
  · rw [if_neg hc2] at h0 ⊢
    by_cases hm4 : m % 4 = 0
    · rw [if_pos hm4] at h0 ⊢
      rcases Nat.dvd_of_mod_eq_zero hm4 with ⟨k, rfl⟩
      have hx : (4 * k) * q + c = 4 * (k * q) + c := by ring
      have hmul7 : (7 * (4 * k)) * q = 28 * (k * q) := by ring
      by_cases hc4 : c % 4 = 1
      · rw [if_pos hc4]
        dsimp only
        rw [hx, hmul7]
        generalize k * q = u
        unfold OMA.S_arxiv_1807_00908.f
        split_ifs <;> omega
      · rw [if_neg hc4]
        dsimp only
        rw [hx, hmul7]
        generalize k * q = u
        unfold OMA.S_arxiv_1807_00908.f
        split_ifs <;> omega
    · rw [if_neg hm4] at h0
      exact absurd rfl h0

def arxiv1807Reaches : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, m, c, r =>
    match arxiv1807Step m c with
    | (m', c') =>
      if m' = 0 then
        false
      else if m' < 8192 ∧ c' < r then
        true
      else
        arxiv1807Reaches fuel m' c' r

lemma arxiv1807Reaches_sound :
    ∀ fuel m c r : ℕ,
      arxiv1807Reaches fuel m c r = true →
      ∀ q : ℕ, ∃ k : ℕ, OMA.S_arxiv_1807_00908.f^[k] (m * q + c) < 8192 * q + r
  | 0, _, _, _, h, _ => nomatch h
  | fuel + 1, m, c, r, h, q => by
    rw [arxiv1807Reaches] at h
    rcases hstep : arxiv1807Step m c with ⟨m', c'⟩
    rw [hstep] at h
    dsimp only at h
    by_cases hm0 : m' = 0
    · rw [if_pos hm0] at h
      nomatch h
    · rw [if_neg hm0] at h
      have hf : OMA.S_arxiv_1807_00908.f (m * q + c) = m' * q + c' := by
        have hspec := arxiv1807Step_spec m c (by rw [hstep]; exact hm0) q
        simpa only [hstep] using hspec
      by_cases hlt : m' < 8192 ∧ c' < r
      · refine ⟨1, ?_⟩
        change OMA.S_arxiv_1807_00908.f (m * q + c) < 8192 * q + r
        rw [hf]
        have hmul : m' * q ≤ 8192 * q := Nat.mul_le_mul_right q (by omega)
        omega
      · rw [if_neg hlt] at h
        obtain ⟨k, hk⟩ := arxiv1807Reaches_sound fuel m' c' r h q
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, hf]
        exact hk

lemma arxiv1807_all_ok :
    ([3, 27, 99, 139, 227, 339, 355, 363, 403, 475, 483, 515, 539, 587, 651, 715, 739, 771, 795, 851, 875, 899, 915, 923, 987, 1027, 1051, 1155, 1163, 1179, 1251, 1283, 1307, 1363, 1387, 1427, 1499, 1539, 1563, 1619, 1643, 1675, 1747, 1763, 1771, 1875, 1899, 1939, 2003, 2011, 2027, 2051, 2075, 2131, 2155, 2187, 2211, 2275, 2339, 2387, 2411, 2443, 2451, 2523, 2563, 2571, 2587, 2699, 2787, 2827, 2899, 2923, 2955, 2963, 3011, 3035, 3075, 3099, 3139, 3211, 3219, 3291, 3299, 3347, 3411, 3419, 3435, 3475, 3547, 3587, 3603, 3611, 3675, 3723, 3731, 3803, 3811, 3883, 3923, 3947, 3987, 4011, 4059, 4067, 4099, 4123, 4195, 4235, 4323, 4435, 4451, 4459, 4499, 4571, 4579, 4611, 4635, 4683, 4747, 4811, 4835, 4867, 4891, 4947, 4971, 4995, 5011, 5019, 5083, 5123, 5147, 5251, 5259, 5275, 5347, 5379, 5403, 5459, 5483, 5523, 5595, 5635, 5659, 5715, 5739, 5771, 5843, 5859, 5867, 5971, 5995, 6035, 6099, 6107, 6123, 6147, 6171, 6227, 6251, 6283, 6307, 6371, 6435, 6483, 6507, 6539, 6547, 6619, 6659, 6667, 6683, 6795, 6883, 6923, 6995, 7019, 7051, 7059, 7107, 7131, 7171, 7195, 7235, 7307, 7315, 7387, 7395, 7443, 7507, 7515, 7531, 7571, 7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043, 8083, 8107, 8155, 8163] : List ℕ).all
      (fun r => arxiv1807Reaches 16 8192 r r) = true := by
  decide

theorem OMA.solution : OMA.R_arxiv_1807_00908_R1_H1_R1.H1 := by
  intro n _ hmem
  have hok : arxiv1807Reaches 16 8192 (n % 8192) (n % 8192) = true :=
    (List.all_eq_true.mp arxiv1807_all_ok) (n % 8192) hmem
  obtain ⟨k, hk⟩ :=
    arxiv1807Reaches_sound 16 8192 (n % 8192) (n % 8192) hok (n / 8192)
  rw [Nat.div_add_mod n 8192] at hk
  exact ⟨k, hk⟩
