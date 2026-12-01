import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H3_R1

private def Tstep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private def affStep (a b : ℕ) : Option (ℕ × ℕ) :=
  if a % 2 = 0 then
    if b % 2 = 0 then some (a / 2, b / 2) else some (3 * (a / 2), (3 * b + 1) / 2)
  else none

private lemma affStep_spec (a b a' b' q : ℕ) (h : affStep a b = some (a', b')) :
    Tstep (a * q + b) = a' * q + b' := by
  unfold affStep at h
  split_ifs at h with ha hb
  · injection h with hpair
    injection hpair with ha' hb'
    subst ha'; subst hb'
    have h2a : a = 2 * (a / 2) := by omega
    have h2b : b = 2 * (b / 2) := by omega
    have hsum : a * q + b = 2 * (a / 2 * q + b / 2) := by
      conv_lhs => rw [h2a, h2b]
      ring
    unfold Tstep
    rw [hsum, if_pos (by omega), Nat.mul_div_cancel_left _ (by decide)]
  · injection h with hpair
    injection hpair with ha' hb'
    subst ha'; subst hb'
    have h2a : a = 2 * (a / 2) := by omega
    have h2b : b = 2 * (b / 2) + 1 := by omega
    have hsum : a * q + b = 2 * (a / 2 * q + b / 2) + 1 := by
      conv_lhs => rw [h2a, h2b]
      ring
    have h3 : 3 * (a * q + b) + 1 = 2 * (3 * (a / 2) * q + (3 * b + 1) / 2) := by
      have h3b : 3 * b + 1 = 2 * ((3 * b + 1) / 2) := by omega
      conv_lhs => rw [h2a]
      linarith
    unfold Tstep
    rw [if_neg (by omega), h3, Nat.mul_div_cancel_left _ (by decide)]

private def drops (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    match affStep a b with
    | none => false
    | some (a', b') =>
      if a' < 16384 ∧ (b' < r ∨ (r ≤ 2048 ∧ a' + b' < 16384 + r)) then true
      else drops r fuel a' b'

private lemma drops_spec (r fuel a b q : ℕ) (hq : 2048 < 16384 * q + r)
    (h : drops r fuel a b = true) :
    ∃ k : ℕ, Tstep^[k] (a * q + b) < 16384 * q + r := by
  induction fuel generalizing a b with
  | zero => simp [drops] at h
  | succ fuel ih =>
    unfold drops at h
    cases hstep : affStep a b with
    | none => rw [hstep] at h; simp at h
    | some p =>
      rcases p with ⟨a', b'⟩
      rw [hstep] at h
      dsimp only at h
      have h1 := affStep_spec a b a' b' q hstep
      split_ifs at h with hlt
      · refine ⟨1, ?_⟩
        simp only [Function.iterate_one, h1]
        rcases hlt.2 with hbr | ⟨hr, hab⟩
        · have : a' * q ≤ 16384 * q := Nat.mul_le_mul_right q (by omega)
          omega
        · have hq1 : 1 ≤ q := by omega
          have : a' * (q - 1) ≤ 16384 * (q - 1) := Nat.mul_le_mul_right (q - 1) (by omega)
          have hqeq : q = (q - 1) + 1 := by omega
          rw [hqeq]
          nlinarith
      · obtain ⟨k, hk⟩ := ih a' b' h
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, h1]
        exact hk

private lemma all_drop :
    ([1087, 3135, 4159, 5183, 9279, 11327, 12351, 13375] : List ℕ).all
      (fun r => drops r 13 16384 r) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro n hn hmem
  have hd : drops (n % 16384) 13 16384 (n % 16384) = true :=
    List.all_eq_true.mp all_drop (n % 16384) hmem
  have hdiv : 16384 * (n / 16384) + n % 16384 = n := Nat.div_add_mod n 16384
  have hres := drops_spec (n % 16384) 13 16384 (n % 16384) (n / 16384) (by omega) hd
  rw [hdiv] at hres
  exact hres
