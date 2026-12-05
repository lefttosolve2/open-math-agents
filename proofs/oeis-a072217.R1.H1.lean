import OMAReductions.R_oeis_a072217_R1

-- Step oeis-a072217.R1.H1: hypothesis H1 of reduction oeis-a072217.R1
-- Credit: @markgoho
-- H1 := ∀ n, 1 ≤ n → n ≤ 18 → ∃ N, (Nat.digits 10 N).length = n ∧ TakesSteps N (a n)
--
-- Method: one explicit n-digit number for each n (listed in the final theorem; the ones for
-- 8, 12, 14 and 18 digits were found by a search over the digit-pair sums). Digit reversal is
-- recomputed by a fuel-structural function proved equal to the one in the statement, and a
-- checker walks the Reverse-and-Add trajectory in the kernel: no palindrome before the last
-- step, a palindrome at the last step.

namespace OMA.A072217H1

open OMA.S_oeis_a072217

def revAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | f + 1, m, acc => if m = 0 then acc else revAux f (m / 10) (acc * 10 + m % 10)

lemma foldl_eq : ∀ (L : List ℕ) (acc : ℕ),
    L.foldl (fun a d => a * 10 + d) acc = Nat.ofDigits 10 L.reverse + acc * 10 ^ L.length
  | [], acc => by simp
  | d :: L, acc => by
    rw [List.foldl_cons, foldl_eq L, List.reverse_cons, Nat.ofDigits_append,
      Nat.ofDigits_singleton, List.length_reverse, List.length_cons]
    ring

lemma revAux_eq : ∀ f m acc : ℕ, m < 10 ^ f →
    revAux f m acc = (Nat.digits 10 m).foldl (fun a d => a * 10 + d) acc := by
  intro f
  induction f with
  | zero =>
    intro m acc hm
    have h0 : m = 0 := by simpa using hm
    subst h0
    simp [revAux]
  | succ f ih =>
    intro m acc hm
    rw [revAux]
    split_ifs with h0
    · subst h0
      simp
    · rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), List.foldl_cons]
      exact ih _ _ (by rw [pow_succ] at hm; omega)

def rev (m : ℕ) : ℕ := revAux (Nat.log2 m + 1) m 0

lemma rev_eq (m : ℕ) : rev m = Nat.ofDigits 10 (Nat.digits 10 m).reverse := by
  have hlt : m < 10 ^ (Nat.log2 m + 1) :=
    lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_left (by norm_num) _)
  unfold rev
  rw [revAux_eq _ _ _ hlt, foldl_eq]
  simp

lemma step_eq (m : ℕ) : step m = m + rev m := by
  rw [rev_eq]
  rfl

lemma not_pal (m : ℕ) (h : rev m ≠ m) : ¬ IsPal m := by
  intro hp
  apply h
  unfold IsPal at hp
  rw [rev_eq, hp, Nat.ofDigits_digits]

lemma pal_of (m : ℕ) (h : rev m = m) (h0 : m % 10 ≠ 0) : IsPal m := by
  unfold IsPal
  rw [rev_eq] at h
  have hm : 0 < m := by omega
  have hd := Nat.digits_def' (by norm_num : 1 < 10) hm
  rw [hd, List.reverse_cons] at h
  have key := Nat.digits_ofDigits 10 (by norm_num)
    ((Nat.digits 10 (m / 10)).reverse ++ [m % 10])
    (fun l hl => by
      rcases List.mem_append.mp hl with h1 | h1
      · exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp h1)
      · rw [List.mem_singleton.mp h1]
        exact Nat.mod_lt _ (by norm_num))
    (fun _ => by rw [List.getLast_concat]; exact h0)
  rw [h] at key
  conv_lhs => rw [hd, List.reverse_cons]
  exact key.symm

/-- From `m` on: `f` further non-palindromes, then a palindrome. -/
def run : ℕ → ℕ → Bool
  | 0, m => (rev m == m) && (m % 10 != 0)
  | f + 1, m => (rev m != m) && run f (m + rev m)

lemma run_sound : ∀ f m : ℕ, run f m = true →
    IsPal (step^[f] m) ∧ ∀ j : ℕ, j < f → ¬ IsPal (step^[j] m) := by
  intro f
  induction f with
  | zero =>
    intro m h
    simp only [run, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    exact ⟨pal_of m h.1 h.2, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ f ih =>
    intro m h
    rw [run] at h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h1, h2⟩ := h
    rw [← step_eq] at h2
    obtain ⟨g1, g2⟩ := ih _ h2
    refine ⟨by rw [Function.iterate_succ_apply]; exact g1, ?_⟩
    intro j hj
    cases j with
    | zero => exact not_pal m h1
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact g2 j (by omega)

lemma takes (N f : ℕ) (h : run f (N + rev N) = true) : TakesSteps N (f + 1) := by
  rw [← step_eq] at h
  obtain ⟨g1, g2⟩ := run_sound _ _ h
  refine ⟨by omega, ?_, ?_⟩
  · rw [Function.iterate_succ_apply]
    exact g1
  · intro j hj1 hj2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    exact g2 i (by omega)

lemma len_eq (N n : ℕ) (h1 : N < 10 ^ (n + 1)) (h2 : 10 ^ n ≤ N) :
    (Nat.digits 10 N).length = n + 1 := by
  have a1 := (Nat.digits_length_le_iff (by norm_num : 1 < 10) N).mpr h1
  have a2 := (Nat.lt_digits_length_iff (by norm_num : 1 < 10) N).mpr h2
  omega

lemma t1 : TakesSteps 5 (1 + 1) := takes _ _ (by decide +kernel)

lemma t2 : TakesSteps 89 (23 + 1) := takes _ _ (by decide +kernel)

lemma t3 : TakesSteps 187 (22 + 1) := takes _ _ (by decide +kernel)

lemma t4 : TakesSteps 1297 (20 + 1) := takes _ _ (by decide +kernel)

lemma t5 : TakesSteps 10911 (54 + 1) := takes _ _ (by decide +kernel)

lemma t6 : TakesSteps 150296 (63 + 1) := takes _ _ (by decide +kernel)

lemma t7 : TakesSteps 9008299 (95 + 1) := takes _ _ (by decide +kernel)

lemma t8 : TakesSteps 49595050 (95 + 1) := takes _ _ (by decide +kernel)

lemma t9 : TakesSteps 140669390 (97 + 1) := takes _ _ (by decide +kernel)

lemma t10 : TakesSteps 1005499526 (108 + 1) := takes _ _ (by decide +kernel)

lemma t11 : TakesSteps 10087799570 (148 + 1) := takes _ _ (by decide +kernel)

lemma t12 : TakesSteps 101989502000 (148 + 1) := takes _ _ (by decide +kernel)

lemma t13 : TakesSteps 1600005969190 (187 + 1) := takes _ _ (by decide +kernel)

lemma t14 : TakesSteps 15359730070000 (185 + 1) := takes _ _ (by decide +kernel)

lemma t15 : TakesSteps 100120849299260 (200 + 1) := takes _ _ (by decide +kernel)

lemma t16 : TakesSteps 1030020097997900 (196 + 1) := takes _ _ (by decide +kernel)

lemma t17 : TakesSteps 10442000392399960 (235 + 1) := takes _ _ (by decide +kernel)

lemma t18 : TakesSteps 156694969201000000 (231 + 1) := takes _ _ (by decide +kernel)

end OMA.A072217H1

open OMA.A072217H1 OMA.S_oeis_a072217

theorem OMA.solution : OMA.R_oeis_a072217_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨5, len_eq _ 0 (by norm_num) (by norm_num), t1⟩
  · exact ⟨89, len_eq _ 1 (by norm_num) (by norm_num), t2⟩
  · exact ⟨187, len_eq _ 2 (by norm_num) (by norm_num), t3⟩
  · exact ⟨1297, len_eq _ 3 (by norm_num) (by norm_num), t4⟩
  · exact ⟨10911, len_eq _ 4 (by norm_num) (by norm_num), t5⟩
  · exact ⟨150296, len_eq _ 5 (by norm_num) (by norm_num), t6⟩
  · exact ⟨9008299, len_eq _ 6 (by norm_num) (by norm_num), t7⟩
  · exact ⟨49595050, len_eq _ 7 (by norm_num) (by norm_num), t8⟩
  · exact ⟨140669390, len_eq _ 8 (by norm_num) (by norm_num), t9⟩
  · exact ⟨1005499526, len_eq _ 9 (by norm_num) (by norm_num), t10⟩
  · exact ⟨10087799570, len_eq _ 10 (by norm_num) (by norm_num), t11⟩
  · exact ⟨101989502000, len_eq _ 11 (by norm_num) (by norm_num), t12⟩
  · exact ⟨1600005969190, len_eq _ 12 (by norm_num) (by norm_num), t13⟩
  · exact ⟨15359730070000, len_eq _ 13 (by norm_num) (by norm_num), t14⟩
  · exact ⟨100120849299260, len_eq _ 14 (by norm_num) (by norm_num), t15⟩
  · exact ⟨1030020097997900, len_eq _ 15 (by norm_num) (by norm_num), t16⟩
  · exact ⟨10442000392399960, len_eq _ 16 (by norm_num) (by norm_num), t17⟩
  · exact ⟨156694969201000000, len_eq _ 17 (by norm_num) (by norm_num), t18⟩
