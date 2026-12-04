import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4

-- Proof of CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4.H1 (Mazur Affine Charge-to-Density Theorem)
-- Credit: @Twalways

/-!
# Proof of Mazur's Affine Syracuse Charge-to-Density Inequality

For any forward Syracuse trajectory `l : List ℕ` satisfying the step predicate
`syrStepFold l (m, true) = (b, true)`:
1. **Collatz reachability**: `∃ t : ℕ, collatzStep^[t] m = b` (each step `e` applies `3n + 1` once
   and halving `e` times).
2. **Exact affine inequality**: `3 ^ l.length * m ≤ 2 ^ l.sum * b` (since `3 * cur < 3 * cur + 1 = 2 ^ e * next`
   at every step).
3. **Dyadic shell charge bound**: for every `m ∈ S ⊆ [2^(k-1), 2^k)`,
   `2^k * (3 ^ (w m).length / 2 ^ (w m).sum) ≤ 2 * b`, whence summing over `S` yields
   `2^k * ∑_{m ∈ S} 3^|w m| / 2^(∑ w m) ≤ 2 * b * S.card ≤ 2 * b * #{n < 2^k | n reaches b}`.
-/

open CollatzConjecture

private def q1 (acc : ℕ × Bool) (e : ℕ) : ℕ × Bool :=
  if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
  then ((3 * acc.1 + 1) / 2 ^ e, true)
  else (0, false)

private lemma q2 (l : List ℕ) (a : ℕ) :
    (l.foldl q1 (a, false)).2 = false := by
  induction l generalizing a with
  | nil => rfl
  | cons e es ih =>
    simp [q1]
    exact ih 0

private lemma q3 : ∀ e x : ℕ, collatzStep^[e] (2 ^ e * x) = x
  | 0, x => by simp
  | e + 1, x => by
    rw [Function.iterate_succ_apply]
    have he : Even (2 ^ (e + 1) * x) := by
      rw [pow_succ', mul_assoc]
      exact even_two_mul _
    have z0 : collatzStep (2 ^ (e + 1) * x) = 2 ^ e * x := by
      simp only [collatzStep, if_pos he]
      rw [pow_succ', mul_assoc]
      omega
    rw [z0]
    exact q3 e x

private lemma q4 (l : List ℕ) :
    ∀ m b : ℕ, l.foldl q1 (m, true) = (b, true) →
      (∃ t : ℕ, collatzStep^[t] m = b) ∧ 3 ^ l.length * m ≤ 2 ^ l.sum * b := by
  induction l with
  | nil =>
    intro m b h
    simp only [List.foldl_nil, Prod.mk.injEq, and_true] at h
    subst h
    exact ⟨⟨0, rfl⟩, by simp⟩
  | cons e es ih =>
    intro m b h
    simp only [List.foldl_cons] at h
    by_cases hcond : m % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * m + 1)
    · have z0 : q1 (m, true) e = ((3 * m + 1) / 2 ^ e, true) := by
        simp [q1, hcond]
      rw [z0] at h
      obtain ⟨⟨t2, ht2⟩, haff⟩ := ih ((3 * m + 1) / 2 ^ e) b h
      have z1 : 2 ^ e * ((3 * m + 1) / 2 ^ e) = 3 * m + 1 :=
        Nat.mul_div_cancel' hcond.2.2
      have z2 : collatzStep^[e + 1] m = (3 * m + 1) / 2 ^ e := by
        rw [Function.iterate_succ_apply]
        have ho : ¬ Even m := by rw [Nat.even_iff]; omega
        have z3 : collatzStep m = 3 * m + 1 := by simp [collatzStep, ho]
        conv_lhs => rw [z3, ← z1]
        exact q3 e _
      refine ⟨⟨t2 + (e + 1), by rw [Function.iterate_add_apply, z2, ht2]⟩, ?_⟩
      simp only [List.length_cons, List.sum_cons]
      calc 3 ^ (es.length + 1) * m
          = 3 ^ es.length * (3 * m) := by rw [pow_succ']; ring
        _ ≤ 3 ^ es.length * (2 ^ e * ((3 * m + 1) / 2 ^ e)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ e * (3 ^ es.length * ((3 * m + 1) / 2 ^ e)) := by ring
        _ ≤ 2 ^ e * (2 ^ es.sum * b) := Nat.mul_le_mul_left _ haff
        _ = 2 ^ (e + es.sum) * b := by rw [pow_add]; ring
    · have z0 : q1 (m, true) e = (0, false) := by
        simp [q1, hcond]
      rw [z0] at h
      have hf := q2 es 0
      rw [h] at hf
      simp at hf

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4.H1 := by
  classical
  intro b k S w hb hk z6
  have z2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have z9 : S ⊆ (Finset.range (2 ^ k)).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b) := by
    intro m hm
    obtain ⟨_, hmlt, hfold⟩ := z6 m hm
    have z4 := (q4 (w m) m b hfold).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmlt, z4⟩
  have z5 : ∀ m ∈ S,
      ((2 ^ k : ℕ) : ℚ) * (((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ)) ≤
        ((2 * b : ℕ) : ℚ) := by
    intro m hm
    obtain ⟨z8, _, hfold⟩ := z6 m hm
    have z7 := (q4 (w m) m b hfold).2
    have z1 : 2 ^ k * 3 ^ (w m).length ≤ 2 * b * 2 ^ (w m).sum := by
      have h1 : 2 ^ (k - 1) * 3 ^ (w m).length ≤ 3 ^ (w m).length * m := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ z8
      have h2 : 2 ^ (k - 1) * 3 ^ (w m).length ≤ 2 ^ (w m).sum * b := le_trans h1 z7
      rw [z2, mul_assoc]
      have h3 := Nat.mul_le_mul_left 2 h2
      have h4 : 2 * (2 ^ (w m).sum * b) = 2 * b * 2 ^ (w m).sum := by ring
      omega
    have z3 : ((2 ^ k : ℕ) : ℚ) * ((3 ^ (w m).length : ℕ) : ℚ) ≤
        ((2 * b : ℕ) : ℚ) * ((2 ^ (w m).sum : ℕ) : ℚ) := by
      exact_mod_cast z1
    have z0 : (0 : ℚ) < ((2 ^ (w m).sum : ℕ) : ℚ) := by positivity
    rw [mul_div_assoc', div_le_iff₀ z0]
    exact z3
  calc ((2 ^ k : ℕ) : ℚ) * ∑ m ∈ S, ((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ)
      = ∑ m ∈ S, ((2 ^ k : ℕ) : ℚ) * (((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ)) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _m ∈ S, ((2 * b : ℕ) : ℚ) := Finset.sum_le_sum z5
    _ = ((2 * b : ℕ) : ℚ) * (S.card : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ((2 * b : ℕ) : ℚ) *
          (((Finset.range (2 ^ k)).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b)).card : ℚ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast Finset.card_le_card z9
