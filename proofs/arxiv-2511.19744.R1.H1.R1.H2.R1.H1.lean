import OMAReductions.R_arxiv_2511_19744_R1_H1_R1_H2_R1

-- Credit: @longvvy
-- The two prime chains and first-missing-prime lemma are adapted from
-- @famininoo's arxiv-2511.19744.R1.H1.R2 reduction.

open OMA.S_arxiv_2511_19744

private lemma first_missing {n d : ℕ} (xs : List ℕ) (hd : d ∣ n)
    (primes : ∀ p ∈ xs, Nat.Prime p)
    (valid : (((xs.scanl (· * ·) d).zip xs).all fun (a, p) =>
      decide (Odd p ∧ a.Coprime p ∧ (p - 1) ∣ 4 * a)) = true)
    (missing : ¬ d * xs.prod ∣ n) :
    ∃ p ∈ xs, IsTodaPrime n p := by
  induction xs generalizing d with
  | nil => exact (missing (by simpa using hd)).elim
  | cons p ps ih =>
    simp only [List.scanl_cons, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨odd, coprime, divides⟩, tail⟩ := valid
    have prime := primes p (by simp)
    by_cases hp : p ∣ n
    · have hd' : d * p ∣ n := coprime.mul_dvd_of_dvd_of_dvd hd hp
      obtain ⟨q, hq, toda⟩ := ih hd' (fun q hq => primes q (List.mem_cons_of_mem p hq))
        tail (by simpa [Nat.mul_assoc] using missing)
      exact ⟨q, List.mem_cons_of_mem p hq, toda⟩
    · exact ⟨p, by simp, OMA.R_arxiv_2511_19744_R1.isTodaPrime_of prime odd
        (divides.trans (Nat.mul_dvd_mul_left 4 hd)) hp⟩

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H1_R1_H2_R1.H1 := by
  intro n hn h55 hbound
  let left : List ℕ :=
    [3, 7, 13, 29, 31, 43, 53, 59, 61, 67, 71, 79, 107, 131, 157,
     173, 211, 263, 269, 311, 317, 331, 347, 349, 367, 373, 421, 431, 463]
  let right : List ℕ :=
    [23, 47, 461, 941, 1013, 2027, 2069, 2531, 4139, 5171, 9221, 10343,
     18443, 20261, 36887, 41381, 82763]
  have leftBound : 10 ^ 60 < 55 * left.prod := by decide
  have rightBound : 10 ^ 60 < 55 * right.prod := by decide
  have leftPrime : ∀ p ∈ left, Nat.Prime p := by
    norm_num [left, List.forall_mem_cons]
  have rightPrime : ∀ p ∈ right, Nat.Prime p := by
    norm_num [right, List.forall_mem_cons]
  obtain ⟨p, hp, hpn⟩ := first_missing left h55 leftPrime (by decide)
    (fun h => (not_le_of_gt leftBound) ((Nat.le_of_dvd hn h).trans hbound))
  obtain ⟨q, hq, hqn⟩ := first_missing right h55 rightPrime (by decide)
    (fun h => (not_le_of_gt rightBound) ((Nat.le_of_dvd hn h).trans hbound))
  have separate : (left.all fun a => !right.contains a) = true := by decide
  have notMem : p ∉ right := by simpa using List.all_eq_true.mp separate p hp
  exact ⟨p, q, fun e => notMem (e ▸ hq), hpn, hqn⟩
