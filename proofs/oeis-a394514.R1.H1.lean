import OMAReductions.R_oeis_a394514_R1

open OMA.S_oeis_a394514

private theorem le_sum_of_mem {m : ℕ} {l : List ℕ} (hm : m ∈ l) : m ≤ l.sum := by
  induction l with
  | nil => simp at hm
  | cons x l ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · simp
    · have := ih hm
      simp only [List.sum_cons]
      omega

private theorem next_valid (l : List ℕ) (hq : 1 < l.getD 0 0) :
    1 < next l ∧ next l ∉ l := by
  let q := l.getD 0 0
  let p := l.getD 1 0
  let valid (m : ℕ) : Prop := 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m q
  let g := Nat.findGreatest valid (p - 1)
  have unused (m : ℕ) (hm : valid m) : 1 < m ∧ m ∉ l :=
    ⟨hm.2.2.trans_le (Nat.gcd_le_left q hm.1), hm.2.1⟩
  by_cases hg : g = 0
  · let choices := {m : ℕ | p < m ∧ m ∉ l ∧ 1 < Nat.gcd m q}
    have nonempty : choices.Nonempty := by
      let c := p + l.sum + 1
      have hc : c ≤ q * c := Nat.le_mul_of_pos_left _ (by omega)
      have hd : q ∣ Nat.gcd (q * c) q := Nat.dvd_gcd (dvd_mul_right q c) (dvd_refl q)
      refine ⟨q * c, ?_, ?_, ?_⟩
      · exact (show p < c by dsimp [c]; omega).trans_le hc
      · intro hm
        have hs : l.sum < c := by dsimp [c]; omega
        exact (not_le_of_gt (hs.trans_le hc)) (le_sum_of_mem hm)
      · exact hq.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hd)
    have hmin := Nat.sInf_mem nonempty
    have hvalid : valid (sInf choices) := ⟨by have := hmin.1; omega, hmin.2⟩
    change 1 < (if g ≠ 0 then g else sInf choices) ∧
      (if g ≠ 0 then g else sInf choices) ∉ l
    simp only [hg, ne_eq, not_true_eq_false, if_false]
    exact unused _ hvalid
  · have hvalid : valid g := Nat.findGreatest_of_ne_zero rfl hg
    have heq : next l = g := by
      change (if g ≠ 0 then g else _) = g
      exact if_pos hg
    rw [heq]
    exact unused _ hvalid

private theorem terms_length (n : ℕ) : (terms n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [terms, List.length_cons, ih]

private theorem terms_valid (n : ℕ) :
    (terms n).Nodup ∧ 1 < (terms n).getD 0 0 ∧ ∀ m ∈ terms n, 0 < m := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    have h := next_valid (terms n) ih.2.1
    change (next (terms n) :: terms n).Nodup ∧
      1 < next (terms n) ∧ ∀ m ∈ next (terms n) :: terms n, 0 < m
    refine ⟨List.nodup_cons.mpr ⟨h.2, ih.1⟩, h.1, ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · exact ih.2.2 m hm

private theorem read_in_prefix {m n : ℕ} (hmn : m ≤ n) :
    (terms n).reverse.getD (m - 1) 0 = a m := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    rfl
  | succ n ih =>
    by_cases h : m ≤ n
    · have hi : m - 1 < (terms n).reverse.length := by
        rw [List.length_reverse, terms_length]
        omega
      change (next (terms n) :: terms n).reverse.getD (m - 1) 0 = a m
      rw [List.reverse_cons, List.getD_append _ _ _ _ hi]
      exact ih h
    · have : m = n + 1 := by omega
      subst m
      rfl

theorem OMA.solution : OMA.R_oeis_a394514_R1.H1 := by
  constructor
  · intro n hn
    have hi : n - 1 < (terms n).reverse.length := by
      rw [List.length_reverse, terms_length]
      omega
    have hnmem : a n ∈ terms n := by
      rw [← List.mem_reverse]
      unfold a
      rw [List.getD_eq_getElem (terms n).reverse 0 hi]
      exact List.getElem_mem _
    exact (terms_valid n).2.2 _ hnmem
  · intro m hm n hn heq
    let k := max m n
    have hmk : m ≤ k := le_max_left _ _
    have hnk : n ≤ k := le_max_right _ _
    have len : (terms k).reverse.length = k + 2 := by rw [List.length_reverse, terms_length]
    have hmi : m - 1 < (terms k).reverse.length := by omega
    have hni : n - 1 < (terms k).reverse.length := by omega
    have hd : (terms k).reverse.getD (m - 1) 0 = (terms k).reverse.getD (n - 1) 0 := by
      rw [read_in_prefix hmk, read_in_prefix hnk, heq]
    rw [List.getD_eq_getElem (terms k).reverse 0 hmi,
      List.getD_eq_getElem (terms k).reverse 0 hni] at hd
    have nd : (terms k).reverse.Nodup := List.nodup_reverse.mpr (terms_valid k).1
    have hindices := (List.Nodup.getElem_inj_iff nd).mp hd
    change 1 ≤ m at hm
    change 1 ≤ n at hn
    omega
