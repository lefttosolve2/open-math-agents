import OMAReductions.R_oeis_a110456_R1

open OMA.S_oeis_a110456

private lemma foldl_ge (l : List ℕ) (acc : ℕ) :
    acc + l.sum ≤ l.foldl (fun a x => a * 10 ^ (Nat.digits 10 x).length + x) acc := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons]
    have hpow : 1 ≤ 10 ^ (Nat.digits 10 x).length := Nat.one_le_pow _ _ (by decide)
    have h1 : acc + x ≤ acc * 10 ^ (Nat.digits 10 x).length + x := by
      nlinarith
    have h2 := ih (acc * 10 ^ (Nat.digits 10 x).length + x)
    omega

private lemma foldl_mod3 (l : List ℕ) (acc : ℕ) :
    l.foldl (fun a x => a * 10 ^ (Nat.digits 10 x).length + x) acc % 3 = (acc + l.sum) % 3 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    have h10 : 10 ^ (Nat.digits 10 x).length % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    rw [Nat.add_mod, Nat.add_mod (acc * _), Nat.mul_mod, h10]
    omega

theorem OMA.solution : OMA.R_oeis_a110456_R1.H1 := by
  intro n _hn hcase
  unfold a
  have hempty : {q : ℕ | q.Prime ∧ ∃ l : List ℕ, l.Nodup ∧ (∀ x ∈ l, 0 < x) ∧
      l.sum = n ∧ concat l = q} = ∅ := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro hq l _ hpos hsum hcat
    rcases hcase with rfl | ⟨h3n, h3lt⟩
    · cases l with
      | nil => simp at hsum
      | cons x xs =>
        have hx : 0 < x := hpos x (List.mem_cons_self ..)
        simp only [List.sum_cons] at hsum
        have hxs : xs = [] := by
          cases xs with
          | nil => rfl
          | cons y ys =>
            have hy : 0 < y := hpos y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            simp only [List.sum_cons] at hsum
            omega
        subst hxs
        have hx1 : x = 1 := by omega
        subst hx1
        have hq1 : q = 1 := by rw [← hcat]; rfl
        exact hq.ne_one hq1
    · subst hcat
      have hge : n ≤ concat l := by
        have := foldl_ge l 0
        rw [zero_add, hsum] at this
        exact this
      have hmod : concat l % 3 = 0 := by
        have := foldl_mod3 l 0
        rw [zero_add, hsum] at this
        have hnm : n % 3 = 0 := Nat.mod_eq_zero_of_dvd h3n
        rw [concat, this, hnm]
      have h3q : 3 ∣ concat l := Nat.dvd_of_mod_eq_zero hmod
      rcases (Nat.dvd_prime hq).mp h3q with h1 | h2 <;> omega
  rw [hempty, csSup_empty]; rfl
