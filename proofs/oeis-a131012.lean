import OMAStatements.S_oeis_a131012

-- Problem: A131012: a(n) = A121295(n) - A121265(n).
-- Upstream: formal-conjectures statements/oeis-a131012.lean:0 (declaration OMA.S_oeis_a131012.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Disproof. With the definitions of the statement, descendingLeft is 10, 11, 13, 16, 20, 25, 31, ...
-- and descendingRight is 10, 11, 13, 16, 20, 30, 48, 76, 132, 420, ...; Right stays ahead for good.
-- Invariant for n >= 13: Left n <= 10 ^ F and 10 ^ G <= Right n with 1 <= F, F + 1 <= G, 5 <= G.
-- With b = n + 11 of D decimal digits: Left (n+1) <= 10 * (10 ^ F) ^ (D - 1) (digits are at most 9)
-- and Right (n+1) >= b ^ G (Right n has more than G digits and a nonzero leading digit).

namespace OMA.A131012

open OMA.S_oeis_a131012

theorem ub (c : ℕ) : ∀ ds : List ℕ, (∀ d ∈ ds, d ≤ 9) →
    Nat.ofDigits (c + 1) ds * c + 9 ≤ 9 * (c + 1) ^ ds.length := by
  intro ds
  induction ds with
  | nil => intro _; simp
  | cons d tl ih =>
    intro h
    have hd : d ≤ 9 := h d (List.mem_cons_self ..)
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ]
    have h1 := Nat.mul_le_mul_left (c + 1) ih'
    have h2 : d * c ≤ 9 * c := Nat.mul_le_mul_right c hd
    nlinarith [h1, h2]

theorem ub2 (c k x : ℕ) (hc : 9 ≤ c) (h : x * c + 9 ≤ 9 * (c + 1) ^ (k + 1)) :
    x ≤ 10 * (c + 1) ^ k := by
  by_contra hlt
  push_neg at hlt
  have h1 : (10 * (c + 1) ^ k + 1) * c ≤ x * c := Nat.mul_le_mul_right c hlt
  have h2 : (c + 1) ^ k * 9 ≤ (c + 1) ^ k * c := Nat.mul_le_mul_left _ hc
  rw [pow_succ] at h
  nlinarith [h1, h2, h]

theorem left_step (n F : ℕ) (hF : 1 ≤ F) (hL : descendingLeft n ≤ 10 ^ F) :
    descendingLeft (n + 1) ≤
      10 ^ (((Nat.digits 10 (n + 11)).length - 1) * F + 1) := by
  have hD : 1 ≤ (Nat.digits 10 (n + 11)).length := by
    have : Nat.digits 10 (n + 11) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    exact List.length_pos_iff.mpr this
  obtain ⟨k, hk⟩ : ∃ k, (Nat.digits 10 (n + 11)).length = k + 1 := ⟨_, (Nat.sub_add_cancel hD).symm⟩
  have hB : 10 ≤ 10 ^ F := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ F := Nat.pow_le_pow_right (by norm_num) hF
  obtain ⟨c, hc⟩ : ∃ c, 10 ^ F = c + 1 := ⟨10 ^ F - 1, by omega⟩
  have h1 : descendingLeft (n + 1) ≤ Nat.ofDigits (c + 1) (Nat.digits 10 (n + 11)) := by
    rw [← hc]
    exact Nat.ofDigits_monotone _ hL
  have h2 := ub c (Nat.digits 10 (n + 11))
    (fun d hd => Nat.le_of_lt_succ (Nat.digits_lt_base (by norm_num) hd))
  rw [hk] at h2
  have h3 := ub2 c k _ (by omega) h2
  rw [hk, Nat.add_sub_cancel, pow_succ, pow_mul', hc, mul_comm]
  exact h1.trans h3

theorem right_step (n G : ℕ) (hR : 10 ^ G ≤ descendingRight n) :
    (n + 11) ^ G ≤ descendingRight (n + 1) := by
  have hpos : 0 < descendingRight n := lt_of_lt_of_le (by positivity) hR
  have hne : descendingRight n ≠ 0 := hpos.ne'
  have hl : Nat.digits 10 (descendingRight n) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hne
  have hl2 := Nat.getLast_digit_ne_zero 10 hne
  have h1 := Nat.pow_length_le_mul_ofDigits (b := n + 9) hl hl2
  have h2 : descendingRight n < 10 ^ (Nat.digits 10 (descendingRight n)).length :=
    Nat.lt_base_pow_length_digits (by norm_num)
  have h3 : G < (Nat.digits 10 (descendingRight n)).length :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 10)).mp (lt_of_le_of_lt hR h2)
  have h4 : (n + 11) ^ (G + 1) ≤ (n + 11) ^ (Nat.digits 10 (descendingRight n)).length :=
    Nat.pow_le_pow_right (by omega) h3
  have h5 : (n + 11) * (n + 11) ^ G ≤ (n + 11) * descendingRight (n + 1) := by
    calc (n + 11) * (n + 11) ^ G = (n + 11) ^ (G + 1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := h4
      _ ≤ _ := h1
  exact Nat.le_of_mul_le_mul_left h5 (by omega)

theorem sixteen (G : ℕ) (hG : 5 ≤ G) : 10 ^ (G + 1) ≤ 16 ^ G := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hG
  calc 10 ^ (5 + j + 1) = 10 ^ 6 * 10 ^ j := by ring
    _ ≤ 16 ^ 5 * 16 ^ j := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) j)
    _ = 16 ^ (5 + j) := by ring

theorem base13 : descendingLeft 13 ≤ 10 ^ 3 ∧ 10 ^ 7 ≤ descendingRight 13 := by
  norm_num [descendingLeft, descendingRight, readDecimal, Nat.ofDigits]

theorem inv : ∀ n : ℕ, 13 ≤ n → ∃ F G : ℕ, 1 ≤ F ∧ descendingLeft n ≤ 10 ^ F ∧
    10 ^ G ≤ descendingRight n ∧ F + 1 ≤ G ∧ 5 ≤ G := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨3, 7, by norm_num, base13.1, base13.2, by norm_num, by norm_num⟩
  | succ n hn ih =>
    obtain ⟨F, G, hF, hL, hR, hFG, hG⟩ := ih
    have hL' := left_step n F hF hL
    have hR' := right_step n G hR
    have hlt : n + 11 < 10 ^ (Nat.digits 10 (n + 11)).length :=
      Nat.lt_base_pow_length_digits (by norm_num)
    have hD2 : 1 < (Nat.digits 10 (n + 11)).length := by
      apply (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 10)).mp
      omega
    have hle : 10 ^ (Nat.digits 10 (n + 11)).length ≤ 10 * (n + 11) :=
      Nat.base_pow_length_digits_le 10 (n + 11) (by norm_num) (by omega)
    generalize (Nat.digits 10 (n + 11)).length = D at *
    rcases Nat.lt_or_ge D 3 with h3 | h3
    · have hD : D = 2 := by omega
      subst hD
      refine ⟨F + 1, G + 1, by omega, by simpa using hL', ?_, by omega, by omega⟩
      calc 10 ^ (G + 1) ≤ 16 ^ G := sixteen G hG
        _ ≤ (n + 11) ^ G := Nat.pow_le_pow_left (by omega) G
        _ ≤ _ := hR'
    · obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
      have hb : 10 ^ k ≤ n + 11 := by
        rw [pow_succ] at hle
        omega
      refine ⟨k * F + 1, k * G, by omega, by simpa using hL', ?_, ?_, ?_⟩
      · calc 10 ^ (k * G) = (10 ^ k) ^ G := by rw [pow_mul]
          _ ≤ (n + 11) ^ G := Nat.pow_le_pow_left hb G
          _ ≤ _ := hR'
      · have hk : 2 ≤ k := by omega
        nlinarith [Nat.mul_le_mul hk hFG]
      · have hk : 2 ≤ k := by omega
        nlinarith [Nat.mul_le_mul hk hG]

end OMA.A131012

open OMA.A131012 OMA.S_oeis_a131012 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131012.main) := by
  rintro ⟨N, h⟩
  have h1 := h (max N 13) (le_max_left _ _)
  obtain ⟨F, G, _, hL, hR, hFG, _⟩ := inv (max N 13) (le_max_right _ _)
  have h2 : 10 ^ F < 10 ^ G := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h3 : descendingLeft (max N 13) < descendingRight (max N 13) := by omega
  omega
