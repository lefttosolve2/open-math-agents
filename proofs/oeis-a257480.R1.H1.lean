import OMAReductions.R_oeis_a257480_R1

open OMA.S_oeis_a257480

private def v2Odd : ℕ → ℕ → ℕ × ℕ
  | 0, m => (0, m)
  | fuel + 1, m =>
    if m % 2 = 0 then
      let r := v2Odd fuel (m / 2)
      (r.1 + 1, r.2)
    else (0, m)

private lemma v2Odd_spec : ∀ (fuel m : ℕ), 0 < m → m < 2 ^ fuel →
    m = 2 ^ (v2Odd fuel m).1 * (v2Odd fuel m).2 ∧ (v2Odd fuel m).2 % 2 = 1 := by
  intro fuel
  induction fuel with
  | zero => intro m hm hlt; omega
  | succ fuel ih =>
    intro m hm hlt
    simp only [v2Odd]
    split_ifs with heven
    · have hm2pos : 0 < m / 2 := by omega
      have hm2lt : m / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      obtain ⟨heq, hodd⟩ := ih (m / 2) hm2pos hm2lt
      refine ⟨?_, hodd⟩
      have hmul : m = 2 * (m / 2) := by omega
      calc m = 2 * (m / 2) := hmul
        _ = 2 * (2 ^ (v2Odd fuel (m / 2)).1 * (v2Odd fuel (m / 2)).2) := congrArg (2 * ·) heq
        _ = 2 ^ ((v2Odd fuel (m / 2)).1 + 1) * (v2Odd fuel (m / 2)).2 := by rw [pow_succ]; ring
    · exact ⟨by simp, by omega⟩

private lemma factorization_two_of_odd (m v u : ℕ) (hm : m = 2 ^ v * u) (hu : u % 2 = 1) :
    m.factorization 2 = v := by
  have h2ne : 2 ^ v ≠ 0 := by positivity
  have hune : u ≠ 0 := by omega
  have hnd : ¬ 2 ∣ u := by intro h; have := Nat.mod_eq_zero_of_dvd h; omega
  rw [hm, Nat.factorization_mul h2ne hune, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

private lemma v2Odd_fact (fuel m : ℕ) (hm : 0 < m) (hlt : m < 2 ^ fuel) :
    m.factorization 2 = (v2Odd fuel m).1 ∧ m / 2 ^ (m.factorization 2) = (v2Odd fuel m).2 := by
  obtain ⟨heq, hodd⟩ := v2Odd_spec fuel m hm hlt
  have hf := factorization_two_of_odd m (v2Odd fuel m).1 (v2Odd fuel m).2 heq hodd
  refine ⟨hf, ?_⟩
  rw [hf]
  calc m / 2 ^ (v2Odd fuel m).1
      = (2 ^ (v2Odd fuel m).1 * (v2Odd fuel m).2) / 2 ^ (v2Odd fuel m).1 := by rw [← heq]
    _ = (v2Odd fuel m).2 := Nat.mul_div_cancel_left _ (by positivity)

private def FB (x : ℕ) : ℕ := (v2Odd 20 (3 * x + 1)).2

private def SB (n : ℕ) : ℕ :=
  let y := 1 + FB (4 * n - 3)
  let r := v2Odd 20 y
  (3 + 3 ^ r.1 * r.2) / 6

private lemma SB_eq (n : ℕ) (hn1 : 1 ≤ n) (hnlt : n < 10000) : SB n = S n := by
  unfold SB S FB F
  dsimp only
  have h1 : 0 < 3 * (4 * n - 3) + 1 := by omega
  have h1lt : 3 * (4 * n - 3) + 1 < 2 ^ 20 := by omega
  obtain ⟨_, hF⟩ := v2Odd_fact 20 (3 * (4 * n - 3) + 1) h1 h1lt
  set y := 1 + (v2Odd 20 (3 * (4 * n - 3) + 1)).2
  have hypos : 0 < y := by omega
  have hyle : (v2Odd 20 (3 * (4 * n - 3) + 1)).2 ≤ 3 * (4 * n - 3) + 1 := by
    rw [← hF]; exact Nat.div_le_self _ _
  have hylt : y < 2 ^ 20 := by omega
  obtain ⟨hyf, hydiv⟩ := v2Odd_fact 20 y hypos hylt
  have hy_eq : 1 + (3 * (4 * n - 3) + 1) / 2 ^ (3 * (4 * n - 3) + 1).factorization 2 = y := by
    rw [hF]
  rw [hy_eq, hydiv, hyf]

private def dropsOrOne (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x = 1 ∨ (1 ≤ x ∧ x < n))
  | fuel + 1, x =>
    if x = 1 ∨ (1 ≤ x ∧ x < n) then true
    else decide (1 ≤ x ∧ x < 10000) && dropsOrOne n fuel (SB x)

private lemma dropsOrOne_sound (n : ℕ) : ∀ (fuel x : ℕ),
    dropsOrOne n fuel x = true →
    ∃ k : ℕ, S^[k] x = 1 ∨ (1 ≤ S^[k] x ∧ S^[k] x < n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h
    simp only [dropsOrOne, decide_eq_true_eq] at h
    exact ⟨0, h⟩
  | succ fl ih =>
    intro x h
    simp only [dropsOrOne] at h
    split_ifs at h with hcond
    · exact ⟨0, hcond⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hx1, hxlt⟩, hrest⟩ := h
      obtain ⟨k, hk⟩ := ih (SB x) hrest
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← SB_eq x hx1 hxlt]
      exact hk

private def checkAll : ℕ → Bool
  | 0 => true
  | n + 1 => dropsOrOne (n + 1) 18 (n + 1) && checkAll n

private lemma checkAll_sound : ∀ m : ℕ, checkAll m = true →
    ∀ n : ℕ, 1 ≤ n → n ≤ m → dropsOrOne n 18 n = true := by
  intro m
  induction m with
  | zero => intro _ n h1 h2; omega
  | succ m ih =>
    intro h n h1 h2
    simp only [checkAll, Bool.and_eq_true] at h
    by_cases hnm : n = m + 1
    · subst hnm; exact h.1
    · exact ih h.2 n h1 (by omega)

private lemma all_ok : checkAll 100 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a257480_R1.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hle h1
    have hd := checkAll_sound 100 all_ok n h1 hle
    obtain ⟨k, hres⟩ := dropsOrOne_sound n 18 n hd
    rcases hres with h1' | ⟨hpos, hdrop⟩
    · exact ⟨k, h1'⟩
    · obtain ⟨j, hj⟩ := ih (S^[k] n) hdrop (by omega) hpos
      refine ⟨j + k, ?_⟩
      rwa [Function.iterate_add_apply]
