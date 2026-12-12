import OMAStatements.S_oeis_a026488

/- Clark Kimberling's conjecture, OEIS A026488. Statement PR #15218.
   The first Lean proof and both gap witnesses are from PR #38120.
   Based on the prefix argument in the upstream proof
   https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a026488.lean
   We work directly in strong induction, testing the two gaps together. -/

private def term (n : ℕ) := if n ≤ 2 then 2*n-1 else 3*n-5

private lemma tail {n : ℕ} (hn : 3 ≤ n) : term n = 3*n-5 :=
  if_neg (show ¬ n ≤ 2 by omega)

private lemma avoids {n i j k : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k)
    (hkn : k ≤ n) (hn : 2 ≤ n) :
    (term i : ℤ) * term j - term k ≠ term n := by
  intro hit
  have hj := hi.trans hij
  have hk := hj.trans hjk
  by_cases small : k ≤ 2
  · interval_cases k <;> interval_cases j <;> interval_cases i <;>
      norm_num [term] at hit <;> split_ifs at hit <;> omega
  -- The product cannot have residue 2, whereas the sum on the right does.
  have r (t : ℕ) (ht : 1 ≤ t) : (term t : ℤ) % 3 = if t = 2 then 0 else 1 := by
    unfold term
    split_ifs <;> omega
  have eq := Int.mul_emod (term i : ℤ) (term j : ℤ) 3
  rw [sub_eq_iff_eq_add.mp hit, Int.add_emod, r i hi, r j hj, r k hk, r n (hk.trans hkn)] at eq
  split_ifs at eq <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a026488.main := by
  intro a h
  suffices ∀ n : ℕ, 1 ≤ n → a n = term n from
    ⟨this 2 (by decide), fun n hn => (this n (by omega)).trans (tail hn)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases n with _ | m
    · omega
    by_cases hm : m = 0
    · subst m; exact h.1
    have prev (t : ℕ) (ht : 1 ≤ t) (hb : t ≤ m) := ih t (by omega) ht
    rw [h.2 m (by omega), prev m (by omega) le_rfl]
    apply IsLeast.csInf_eq
    constructor
    · constructor
      · unfold term; split_ifs <;> omega
      intro i j k hi hij hjk hkm
      dsimp only
      have atIndex (t : ℕ) (ht : 1 ≤ t) (hb : t ≤ m+1) :
          (if t = m+1 then term (m+1) else a t) = term t := by
        split
        · congr 1; omega
        · exact prev _ ht (by omega)
      rw [atIndex i hi (by omega), atIndex j (by omega) (by omega), atIndex k (by omega) hkm]
      exact avoids hi hij hjk hkm (by omega)
    rintro y ⟨hy, test⟩
    by_contra! low
    have miss (i j k : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ m) :
        (term i : ℤ) * term j - term k ≠ y := by
      have e := test i j k hi hij hjk (by omega)
      simpa only [if_neg (show i ≠ m+1 by omega), if_neg (show j ≠ m+1 by omega),
        if_neg (show k ≠ m+1 by omega), prev i hi (by omega),
        prev j (by omega) (by omega), prev k (by omega) hk] using e
    by_cases small : m ≤ 3
    · have hpos : 1 ≤ m := by omega
      interval_cases m <;> norm_num [term] at hy low
      · have : y = 2 := by omega
        subst y
        exact test 2 2 2 (by decide) le_rfl le_rfl le_rfl (by norm_num)
      · omega
      · have u := miss 2 2 3 (by decide) le_rfl (by decide) le_rfl
        have v := miss 2 2 2 (by decide) le_rfl le_rfl (by decide)
        norm_num [term] at u v
        omega
    rw [tail (by omega)] at hy low
    have u := miss 2 ((m+3)/2) (3*((m+3)/2)-m-2) (by decide) (by omega) (by omega) (by omega)
    have v := miss 3 ((m+6)/3) (4*((m+6)/3)-m-4) (by decide) (by omega) (by omega) (by omega)
    change (3 : ℤ) * _ - _ ≠ _ at u
    change (4 : ℤ) * _ - _ ≠ _ at v
    rw [tail (by omega), tail (by omega)] at u v
    omega
