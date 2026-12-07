import OMAStatements.S_oeis_a207384

/-!
Write I(n) = n + pi(n) for the integer terms and r(k) = k + (k + 1) / log (k + 1) for the real
terms. Then I(n + 1) is at most I(n) + 2. The function x / log x is monotone for x at least 3
(it is the inverse of log x / x, which is antitone from e on), so r is monotone on k at least 2
and r(k + 2) is at least r(k) + 2 for k at least 2. For k = 1 the same bound is an equality,
because log 4 = 2 log 2. So if m is the least index with r(m) in the interval from I(n) to
I(n + 1), then every index j at least m + 2 has r(j) at least r(m) + 2, which is at least
I(n + 1). Thus at most the two indices m and m + 1 are counted, and the gap is 1, 2 or 3.
-/

open OMA.S_oeis_a207384

private lemma oeis_a207384_G {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have h := Real.log_div_self_antitoneOn (show a ∈ {x | Real.exp 1 ≤ x} from le_trans he ha)
    (show b ∈ {x | Real.exp 1 ≤ x} from le_trans he (le_trans ha hab)) hab
  simp only at h
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at h
  rw [div_le_div_iff₀ hla hlb]
  linarith

private lemma oeis_a207384_R (i j : ℕ) (hi : 2 ≤ i) (hij : i ≤ j) : realTerm i ≤ realTerm j := by
  unfold realTerm
  have h1 : (i : ℝ) ≤ j := by exact_mod_cast hij
  have h2 : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have := oeis_a207384_G (a := (i : ℝ) + 1) (b := (j : ℝ) + 1) (by linarith) (by linarith)
  linarith

private lemma oeis_a207384_T (k : ℕ) (hk : 1 ≤ k) : realTerm k + 2 ≤ realTerm (k + 2) := by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    have e1 : realTerm 1 = 1 + 2 / Real.log 2 := by
      unfold realTerm
      norm_num
    have e2 : realTerm (1 + 2) = 3 + 4 / Real.log 4 := by
      unfold realTerm
      norm_num
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have e3 : (4 : ℝ) / (2 * Real.log 2) = 2 / Real.log 2 := by
      field_simp
      ring
    rw [e1, e2, h4, e3]
    linarith
  · have h2 : (2 : ℝ) ≤ k := by exact_mod_cast h
    have := oeis_a207384_G (a := (k : ℝ) + 1) (b := (k : ℝ) + 2 + 1) (by linarith) (by linarith)
    unfold realTerm
    push_cast
    linarith

private lemma oeis_a207384_I (n : ℕ) : integerTerm (n + 1) ≤ integerTerm n + 2 := by
  unfold integerTerm Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ Nat.Prime (n + 1)]
  split_ifs <;> omega

private lemma oeis_a207384_key (n : ℕ) (S : Finset ℕ)
    (hS : ∀ k ∈ S, 1 ≤ k ∧ (integerTerm n : ℝ) ≤ realTerm k ∧
      realTerm k < (integerTerm (n + 1) : ℝ)) : S.card ≤ 2 := by
  by_cases hem : S = ∅
  · simp [hem]
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hem
  have hm := hS (S.min' hne) (S.min'_mem hne)
  have hsub : S ⊆ Finset.Icc (S.min' hne) (S.min' hne + 1) := by
    intro j hj
    rw [Finset.mem_Icc]
    refine ⟨S.min'_le j hj, ?_⟩
    by_contra hcon
    have hj2 : S.min' hne + 2 ≤ j := by omega
    have h1 := oeis_a207384_T (S.min' hne) hm.1
    have h2 := oeis_a207384_R (S.min' hne + 2) j (by omega) hj2
    have h3 := (hS j hj).2.2
    have h4 : (integerTerm (n + 1) : ℝ) ≤ (integerTerm n : ℝ) + 2 := by
      exact_mod_cast oeis_a207384_I n
    linarith [hm.2.1]
  calc S.card ≤ (Finset.Icc (S.min' hne) (S.min' hne + 1)).card := Finset.card_le_card hsub
    _ = 2 := by
      rw [Nat.card_Icc]
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a207384.main := by
  intro n hn
  have hle : gap n ≤ 3 := by
    unfold gap
    show _ ≤ 1 + 2
    refine Nat.add_le_add_left (oeis_a207384_key n _ fun k hk => ?_) 1
    have hk' := Finset.mem_filter.1 hk
    exact ⟨(Finset.mem_Icc.1 hk'.1).1, hk'.2⟩
  have hge : 1 ≤ gap n := by
    unfold gap
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega
