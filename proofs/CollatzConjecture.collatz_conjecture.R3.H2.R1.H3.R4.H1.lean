import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4

-- Proof of CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4.H1
-- Credit: @tarnhold

/-! Mazur affine charge-to-density inequality on dyadic shells. -/

open CollatzConjecture

namespace CollatzR4H1Proof

private def syrStep (acc : ℕ × Bool) (e : ℕ) : ℕ × Bool :=
  if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
  then ((3 * acc.1 + 1) / 2 ^ e, true)
  else (0, false)

private lemma foldl_false (L : List ℕ) (x : ℕ) :
    (L.foldl syrStep (x, false)).2 = false := by
  induction L generalizing x with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons, syrStep, Bool.false_eq_true, false_and, ↓reduceIte]
    exact ih 0

private lemma collatz_div_two_pow (e y : ℕ) (hdvd : 2 ^ e ∣ y) :
    collatzStep^[e] y = y / 2 ^ e := by
  induction e generalizing y with
  | zero => simp
  | succ e ih =>
    have heven : Even y := by
      obtain ⟨q, hq⟩ := hdvd
      rw [pow_succ'] at hq
      exact ⟨2 ^ e * q, by linarith⟩
    have hstep : collatzStep y = y / 2 := by
      unfold collatzStep
      simp [heven]
    have hdvd' : 2 ^ e ∣ y / 2 := by
      obtain ⟨q, hq⟩ := hdvd
      rw [pow_succ'] at hq
      refine ⟨q, ?_⟩
      rw [hq, mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [Function.iterate_succ_apply, hstep, ih (y / 2) hdvd', Nat.div_div_eq_div_mul, ← pow_succ']

private lemma syr_trajectory_props (L : List ℕ) (m b : ℕ)
    (h : L.foldl syrStep (m, true) = (b, true)) :
    (∃ t : ℕ, collatzStep^[t] m = b) ∧ 3 ^ L.length * m ≤ 2 ^ L.sum * b := by
  induction L generalizing m with
  | nil =>
    simp only [List.foldl_nil, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨⟨0, rfl⟩, by simp⟩
  | cons e es ih =>
    simp only [List.foldl_cons] at h
    by_cases hcond : m % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * m + 1)
    · have hstep : syrStep (m, true) e = ((3 * m + 1) / 2 ^ e, true) := by
        simp [syrStep, hcond]
      rw [hstep] at h
      obtain ⟨⟨t, ht⟩, hineq⟩ := ih ((3 * m + 1) / 2 ^ e) h
      have hnot_even : ¬ Even m := by
        intro ⟨r, hr⟩; omega
      have hc1 : collatzStep m = 3 * m + 1 := by
        unfold collatzStep; simp [hnot_even]
      have hce : collatzStep^[e + 1] m = (3 * m + 1) / 2 ^ e := by
        rw [Function.iterate_succ_apply, hc1]
        exact collatz_div_two_pow e (3 * m + 1) hcond.2.2
      refine ⟨⟨t + (e + 1), ?_⟩, ?_⟩
      · rw [Function.iterate_add_apply, hce, ht]
      · have hmul : 2 ^ e * ((3 * m + 1) / 2 ^ e) = 3 * m + 1 :=
          Nat.mul_div_cancel' hcond.2.2
        simp only [List.length_cons, List.sum_cons, pow_succ', pow_add]
        have h1 : 2 ^ e * (3 ^ es.length * ((3 * m + 1) / 2 ^ e)) ≤
            2 ^ e * (2 ^ es.sum * b) := Nat.mul_le_mul_left (2 ^ e) hineq
        have h2 : 3 ^ es.length * (3 * m + 1) =
            2 ^ e * (3 ^ es.length * ((3 * m + 1) / 2 ^ e)) := by
          calc
            3 ^ es.length * (3 * m + 1) = 3 ^ es.length * (2 ^ e * ((3 * m + 1) / 2 ^ e)) := by
              rw [hmul]
            _ = 2 ^ e * (3 ^ es.length * ((3 * m + 1) / 2 ^ e)) := by ring
        have h3 : 3 * 3 ^ es.length * m ≤ 3 ^ es.length * (3 * m + 1) := by
          have : 3 * 3 ^ es.length * m = 3 ^ es.length * (3 * m) := by ring
          rw [this]
          exact Nat.mul_le_mul_left _ (by omega)
        calc
          3 * 3 ^ es.length * m ≤ 3 ^ es.length * (3 * m + 1) := h3
          _ = 2 ^ e * (3 ^ es.length * ((3 * m + 1) / 2 ^ e)) := h2
          _ ≤ 2 ^ e * (2 ^ es.sum * b) := h1
          _ = 2 ^ e * 2 ^ es.sum * b := by ring
    · have hstep : syrStep (m, true) e = (0, false) := by
        simp [syrStep, hcond]
      rw [hstep] at h
      have hf := foldl_false es 0
      rw [h] at hf
      simp at hf

end CollatzR4H1Proof

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4.H1 := by
  classical
  intro b k S w hb hk hSw
  have hsub : S ⊆ (Finset.range (2 ^ k)).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b) := by
    intro m hm
    obtain ⟨_, hlt, hfold⟩ := hSw m hm
    have hreach := (CollatzR4H1Proof.syr_trajectory_props (w m) m b hfold).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hreach⟩
  have hterm : ∀ m ∈ S,
      ((2 ^ k : ℕ) : ℚ) * (((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ)) ≤
        ((2 * b : ℕ) : ℚ) := by
    intro m hm
    obtain ⟨hmge, _, hfold⟩ := hSw m hm
    have hineq := (CollatzR4H1Proof.syr_trajectory_props (w m) m b hfold).2
    have h2k : 2 ^ k ≤ 2 * m := by
      have : k = (k - 1) + 1 := by omega
      rw [this, pow_succ']
      omega
    have hnat : 2 ^ k * 3 ^ (w m).length ≤ 2 * b * 2 ^ (w m).sum := by
      calc
        2 ^ k * 3 ^ (w m).length ≤ (2 * m) * 3 ^ (w m).length :=
          Nat.mul_le_mul_right _ h2k
        _ = 2 * (3 ^ (w m).length * m) := by ring
        _ ≤ 2 * (2 ^ (w m).sum * b) := Nat.mul_le_mul_left 2 hineq
        _ = 2 * b * 2 ^ (w m).sum := by ring
    have hpos : (0 : ℚ) < ((2 ^ (w m).sum : ℕ) : ℚ) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    exact_mod_cast hnat
  calc
    ((2 ^ k : ℕ) : ℚ) * ∑ m ∈ S, ((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ)
        = ∑ m ∈ S, ((2 ^ k : ℕ) : ℚ) * (((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ)) := by
          rw [Finset.mul_sum]
    _ ≤ ∑ _m ∈ S, ((2 * b : ℕ) : ℚ) := Finset.sum_le_sum hterm
    _ = ((2 * b : ℕ) : ℚ) * (S.card : ℚ) := by simp [mul_comm]
    _ ≤ ((2 * b : ℕ) : ℚ) *
          (((Finset.range (2 ^ k)).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b)).card : ℚ) := by
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
