import OMAReductions.R_oeis_a069748_R1_H2_R1

namespace OeisA069748H1

private lemma digits_getD_eq (i : ℕ) :
    ∀ m : ℕ, (Nat.digits 10 m).getD i 0 = (m / 10 ^ i) % 10 := by
  induction i with
  | zero =>
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hm)]
      simp
  | succ i ih =>
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hm)]
      change (Nat.digits 10 (m / 10)).getD i 0 = _
      rw [ih (m / 10), Nat.div_div_eq_div_mul, ← pow_succ']

private lemma getD_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  induction l₁ generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simp at hi; omega)

private lemma getD_append_right {l₁ l₂ : List ℕ} {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i 0 = l₂.getD (i - l₁.length) 0 := by
  induction l₁ generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [List.cons_append, List.length_cons] at hi ⊢
      change (t ++ l₂).getD i 0 = l₂.getD (i + 1 - (t.length + 1)) 0
      rw [show i + 1 - (t.length + 1) = i - t.length by omega]
      exact ih (by omega)

private lemma getD_reverse (l : List ℕ) :
    ∀ j, j < l.length → l.reverse.getD j 0 = l.getD (l.length - 1 - j) 0 := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons a t ih =>
    intro j hj
    simp only [List.reverse_cons, List.length_cons] at hj ⊢
    by_cases hjt : j < t.length
    · rw [getD_append_left (by simp; omega), ih j hjt]
      have hsub : t.length + 1 - 1 - j = (t.length - 1 - j) + 1 := by omega
      rw [hsub]; rfl
    · have hjeq : j = t.length := by omega
      subst hjeq
      rw [getD_append_right (by simp)]
      simp

private lemma digits_length_eq :
    ∀ L m : ℕ, 1 ≤ L → 10 ^ (L - 1) ≤ m → m < 10 ^ L → (Nat.digits 10 m).length = L := by
  intro L
  induction L with
  | zero => intro _ h1; omega
  | succ L ih =>
    intro m _ hlo hhi
    simp only [Nat.add_sub_cancel] at hlo
    have hm0 : 0 < m := by
      have : 1 ≤ 10 ^ L := Nat.one_le_pow L 10 (by decide)
      omega
    rw [Nat.digits_def' (by decide) hm0, List.length_cons]
    cases L with
    | zero =>
      have hdiv0 : m / 10 = 0 := Nat.div_eq_of_lt (by simpa using hhi)
      rw [hdiv0]; simp
    | succ L' =>
      have hlo' : 10 ^ L' ≤ m / 10 := by rw [pow_succ] at hlo; omega
      have hhi' : m / 10 < 10 ^ (L' + 1) := by rw [pow_succ] at hhi; omega
      rw [ih (m / 10) (by omega) (by simpa using hlo') hhi']

private lemma not_pal_of_digit_ne {m L j : ℕ} (hL : 1 ≤ L)
    (hlo : 10 ^ (L - 1) ≤ m) (hhi : m < 10 ^ L) (hj : j < L)
    (hne : (m / 10 ^ j) % 10 ≠ (m / 10 ^ (L - 1 - j)) % 10) :
    ¬ OMA.S_oeis_a069748.IsPalindrome10 m := by
  intro hpal
  have hlen : (Nat.digits 10 m).length = L := digits_length_eq L m hL hlo hhi
  have hget := congrArg (fun l : List ℕ => l.getD j 0) hpal
  rw [getD_reverse (Nat.digits 10 m) j (by omega), hlen, digits_getD_eq, digits_getD_eq] at hget
  exact hne hget.symm

private lemma pal_digit_eq {k L j : ℕ} (hL : 1 ≤ L)
    (hlo : 10 ^ (L - 1) ≤ k) (hhi : k < 10 ^ L) (hj : j < L)
    (hpal : OMA.S_oeis_a069748.IsPalindrome10 k) :
    (k / 10 ^ (L - 1 - j)) % 10 = (k / 10 ^ j) % 10 := by
  have hlen : (Nat.digits 10 k).length = L := digits_length_eq L k hL hlo hhi
  have hget := congrArg (fun l : List ℕ => l.getD j 0) hpal
  rw [getD_reverse (Nat.digits 10 k) j (by omega), hlen, digits_getD_eq, digits_getD_eq] at hget
  exact hget

private def checkOneCube (k L j : ℕ) : Bool :=
  let m := k ^ 3
  decide (1 ≤ L) && decide (10 ^ (L - 1) ≤ m) && decide (m < 10 ^ L) &&
  decide (j < L) && ((m / 10 ^ j) % 10 != (m / 10 ^ (L - 1 - j)) % 10)

private lemma checkOneCube_sound {k L j : ℕ} (h : checkOneCube k L j = true) :
    ¬ OMA.S_oeis_a069748.IsPalindrome10 (k ^ 3) := by
  unfold checkOneCube at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  exact not_pal_of_digit_ne h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2

private def checkCubeList : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k, L, j) :: rest => checkOneCube k L j && checkCubeList rest

private def memNat (a : ℕ) : List ℕ → Bool
  | [] => false
  | b :: rest => (a == b) || memNat a rest

private lemma checkCubeList_sound :
    ∀ (ws : List (ℕ × ℕ × ℕ)), checkCubeList ws = true →
      ∀ k, memNat k (ws.map Prod.fst) = true → ¬ OMA.S_oeis_a069748.IsPalindrome10 (k ^ 3)
  | [], _, _, h => by simp [memNat] at h
  | (k0, L0, j0) :: rest, hchk, k, hmem => by
    simp only [checkCubeList, Bool.and_eq_true] at hchk
    simp only [List.map_cons, memNat, Bool.or_eq_true, beq_iff_eq] at hmem
    rcases hmem with rfl | htail
    · exact checkOneCube_sound hchk.1
    · exact checkCubeList_sound rest hchk.2 k htail

private def wAll : List (ℕ × ℕ × ℕ) := [(99, 6, 1), (909, 9, 0), (919, 9, 0), (929, 9, 0), (939, 9, 0), (949, 9, 0), (959, 9, 0), (969, 9, 2), (979, 9, 2), (989, 9, 2), (999, 9, 2)]
private lemma chkAll : checkCubeList wAll = true := by decide +kernel

private theorem main_H1 : OMA.R_oeis_a069748_R1_H2_R1.H1 := by
  intro k d hk10 hk1000 hend _ _ hpal
  have hmem : memNat k (wAll.map Prod.fst) = true := by
    by_cases h100 : k < 100
    · have hd1 := pal_digit_eq (k := k) (L := 2) (j := 0) (by decide) (by omega) h100 (by decide) hpal
      norm_num at hd1
      have hk99 : k = 99 := by omega
      subst hk99; decide
    · have hd2 := pal_digit_eq (k := k) (L := 3) (j := 0) (by decide) (by omega) hk1000 (by decide) hpal
      norm_num at hd2
      set b := (k / 10) % 10
      have hb : b < 10 := Nat.mod_lt _ (by decide)
      have hkeq : k = 909 + 10 * b := by omega
      rw [hkeq]
      interval_cases b <;> decide
  exact checkCubeList_sound wAll chkAll k hmem

end OeisA069748H1

theorem OMA.solution : OMA.R_oeis_a069748_R1_H2_R1.H1 := OeisA069748H1.main_H1
