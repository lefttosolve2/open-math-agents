import OMAStatements.S_mo_184529

namespace OMA.X_mo_184529
open OMA.S_mo_184529

lemma errors_le (x y : Stream) (n : ℕ) : errors x y n ≤ n := by
  induction n with
  | zero => simp [errors]
  | succ n ih =>
    simp only [errors]
    split_ifs <;> omega

lemma errors_mono (x y : Stream) {a b : ℕ} (h : a ≤ b) : errors x y a ≤ errors x y b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    simp only [errors]
    omega

/-- No new errors on a stretch where the streams agree. -/
lemma errors_agree (x y : Stream) {a b : ℕ} (h : a ≤ b)
    (hag : ∀ i, a ≤ i → i < b → x i = y i) : errors x y b = errors x y a := by
  induction b, h using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    simp only [errors]
    rw [if_pos (hag b hb (Nat.lt_succ_self b)), ih (fun i h1 h2 => hag i h1 (Nat.lt_succ_of_lt h2))]
    rfl

/-- Every position is an error on a stretch where the streams disagree. -/
lemma errors_disagree (x y : Stream) {a b : ℕ} (h : a ≤ b)
    (hag : ∀ i, a ≤ i → i < b → x i ≠ y i) : errors x y b = errors x y a + (b - a) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    simp only [errors]
    rw [if_neg (hag b hb (Nat.lt_succ_self b)), ih (fun i h1 h2 => hag i h1 (Nat.lt_succ_of_lt h2))]
    omega

/-- Against the two constant messages the error counts are complementary. -/
lemma errors_compl (z : Stream) (n : ℕ) :
    errors (fun _ => false) z n + errors (fun _ => true) z n = n := by
  induction n with
  | zero => simp [errors]
  | succ n ih =>
    simp only [errors]
    cases hz : z n <;> simp <;> omega

/-- The received stream: on the block from `4^k` to `4^(k+1)` copy `u`, flip `u`, copy `v`
or flip `v`, according to `k` modulo four. -/
def recv (u v : Stream) : Stream := fun n =>
  if Nat.log 4 n % 4 = 0 then u n
  else if Nat.log 4 n % 4 = 1 then !(u n)
  else if Nat.log 4 n % 4 = 2 then v n
  else !(v n)

lemma log_block {k i : ℕ} (h1 : 4 ^ k ≤ i) (h2 : i < 4 ^ (k + 1)) : Nat.log 4 i = k :=
  Nat.log_eq_of_pow_le_of_lt_pow h1 h2

lemma pow_le_succ (k : ℕ) : 4 ^ k ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)

lemma lt_four_pow (N : ℕ) : N < 4 ^ N := Nat.lt_pow_self (by norm_num)

/-- If `r` copies `x` on blocks of residue `c0` and flips it on blocks of residue `c1`,
then the error density swings. -/
lemma swings_of (x r : Stream) (c0 c1 : ℕ) (h0 : c0 < 4) (h1 : c1 < 4)
    (hcopy : ∀ k i, k % 4 = c0 → 4 ^ k ≤ i → i < 4 ^ (k + 1) → x i = r i)
    (hflip : ∀ k i, k % 4 = c1 → 4 ^ k ≤ i → i < 4 ^ (k + 1) → x i ≠ r i) :
    swings x r := by
  refine ⟨1 / 8, by norm_num, ?_, ?_⟩
  · intro N
    -- block index k = 4 * N + c0
    have hk : (4 * N + c0) % 4 = c0 := by omega
    refine ⟨4 ^ (4 * N + c0 + 1), ?_, ?_⟩
    · have := lt_four_pow (4 * N + c0 + 1)
      omega
    · have he := errors_agree x r (pow_le_succ (4 * N + c0))
        (fun i hi1 hi2 => hcopy _ i hk hi1 hi2)
      have hle := errors_le x r (4 ^ (4 * N + c0))
      have hpos : 0 < 4 ^ (4 * N + c0) := Nat.pos_of_ne_zero (by positivity)
      have hpow : (4 : ℕ) ^ (4 * N + c0 + 1) = 4 * 4 ^ (4 * N + c0) := by ring
      rw [he, hpow]
      have h1' : ((errors x r (4 ^ (4 * N + c0)) : ℕ) : ℝ) ≤ ((4 ^ (4 * N + c0) : ℕ) : ℝ) := by
        exact_mod_cast hle
      have h2' : (0 : ℝ) < ((4 ^ (4 * N + c0) : ℕ) : ℝ) := by exact_mod_cast hpos
      push_cast at h1' h2' ⊢
      nlinarith
  · intro N
    have hk : (4 * N + c1) % 4 = c1 := by omega
    refine ⟨4 ^ (4 * N + c1 + 1), ?_, ?_⟩
    · have := lt_four_pow (4 * N + c1 + 1)
      omega
    · have he := errors_disagree x r (pow_le_succ (4 * N + c1))
        (fun i hi1 hi2 => hflip _ i hk hi1 hi2)
      have hpos : 0 < 4 ^ (4 * N + c1) := Nat.pos_of_ne_zero (by positivity)
      have hpow : (4 : ℕ) ^ (4 * N + c1 + 1) = 4 * 4 ^ (4 * N + c1) := by ring
      have hge : 3 * 4 ^ (4 * N + c1) ≤ errors x r (4 ^ (4 * N + c1 + 1)) := by
        rw [he, hpow]; omega
      have h1' : ((3 * 4 ^ (4 * N + c1) : ℕ) : ℝ) ≤ (errors x r (4 ^ (4 * N + c1 + 1)) : ℝ) := by
        exact_mod_cast hge
      have h2' : (0 : ℝ) < ((4 ^ (4 * N + c1) : ℕ) : ℝ) := by exact_mod_cast hpos
      have h3' : (((4 : ℕ) ^ (4 * N + c1 + 1) : ℕ) : ℝ) = 4 * ((4 ^ (4 * N + c1) : ℕ) : ℝ) := by
        exact_mod_cast hpow
      rw [h3']
      push_cast at h1' h2' ⊢
      nlinarith

lemma swings_left (u v : Stream) : swings u (recv u v) := by
  refine swings_of u (recv u v) 0 1 (by norm_num) (by norm_num) ?_ ?_
  · intro k i hk h1 h2
    simp [recv, log_block h1 h2, hk]
  · intro k i hk h1 h2
    simp [recv, log_block h1 h2, hk]

lemma swings_right (u v : Stream) : swings v (recv u v) := by
  refine swings_of v (recv u v) 2 3 (by norm_num) (by norm_num) ?_ ?_
  · intro k i hk h1 h2
    simp [recv, log_block h1 h2, hk]
  · intro k i hk h1 h2
    simp [recv, log_block h1 h2, hk]

end OMA.X_mo_184529

open OMA.X_mo_184529 OMA.S_mo_184529 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184529.main) := by
  rintro ⟨enc, dec, h⟩
  have g1 := h (fun _ => false) (recv (enc fun _ => false) (enc fun _ => true)) (swings_left _ _)
  have g2 := h (fun _ => true) (recv (enc fun _ => false) (enc fun _ => true)) (swings_right _ _)
  obtain ⟨d1, hd1, N1, hN1⟩ := g1
  obtain ⟨d2, hd2, N2, hN2⟩ := g2
  have e1 := hN1 (N1 + N2 + 1) (by omega)
  have e2 := hN2 (N1 + N2 + 1) (by omega)
  have hc := errors_compl (dec (recv (enc fun _ => false) (enc fun _ => true))) (N1 + N2 + 1)
  have hc' : ((errors (fun _ => false) (dec (recv (enc fun _ => false) (enc fun _ => true)))
      (N1 + N2 + 1) : ℕ) : ℝ) + ((errors (fun _ => true)
      (dec (recv (enc fun _ => false) (enc fun _ => true))) (N1 + N2 + 1) : ℕ) : ℝ)
      = ((N1 + N2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast hc
  have hpos : (0 : ℝ) < ((N1 + N2 + 1 : ℕ) : ℝ) := by positivity
  nlinarith
