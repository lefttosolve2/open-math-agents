import OMAReductions.R_oeis_a085574_R1

def OMA.noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else OMA.noDiv n f (d + 2)

def OMA.isP (n : ℕ) : Bool :=
  if n < 4 then decide (1 < n) else if n % 2 = 0 then false else OMA.noDiv n (n + 1) 3

theorem OMA.noDiv_spec (n : ℕ) : ∀ f d, OMA.noDiv n f d = true →
    ∀ j, (d + 2 * j) * (d + 2 * j) ≤ n → ¬ (d + 2 * j) ∣ n := by
  intro f
  induction f with
  | zero => intro d h; simp [OMA.noDiv] at h
  | succ f ih =>
    intro d h j hj hd
    rw [OMA.noDiv] at h
    split at h
    · have : d * d ≤ (d + 2 * j) * (d + 2 * j) := Nat.mul_le_mul (by omega) (by omega)
      omega
    split at h
    · exact Bool.noConfusion h
    · rcases j with _ | j
      · rw [Nat.mul_zero, Nat.add_zero] at hd
        have := Nat.mod_eq_zero_of_dvd hd
        omega
      · have e : d + 2 * (j + 1) = d + 2 + 2 * j := by omega
        rw [e] at hj hd
        exact ih (d + 2) h j hj hd

theorem OMA.prime_of_isP {n : ℕ} (h : OMA.isP n = true) : n.Prime := by
  unfold OMA.isP at h
  split at h
  · have h1 : 1 < n := of_decide_eq_true h
    have : n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  split at h
  · exact Bool.noConfusion h
  · rw [Nat.prime_def_le_sqrt]
    refine ⟨by omega, fun m hm hs hd => ?_⟩
    have hm2 : m * m ≤ n := Nat.le_sqrt.1 hs
    rcases Nat.even_or_odd' m with ⟨k, e | e⟩
    · have : 2 ∣ n := dvd_trans ⟨k, e⟩ hd
      have := Nat.mod_eq_zero_of_dvd this
      omega
    · have e' : m = 3 + 2 * (k - 1) := by omega
      rw [e'] at hm2 hd
      exact OMA.noDiv_spec n _ _ h _ hm2 hd

theorem OMA.of_all {p : ℕ → Bool} {s len n : ℕ} (h : (List.range' s len).all p = true)
    (h1 : s ≤ n) (h2 : n < s + len) : p n = true :=
  List.all_eq_true.1 h n (List.mem_range'_1.2 ⟨h1, h2⟩)

theorem OMA.of_any {p : ℕ → Bool} {s len : ℕ} (h : (List.range' s len).any p = true) :
    ∃ w, s ≤ w ∧ w < s + len ∧ p w = true := by
  obtain ⟨w, hw, h⟩ := List.any_eq_true.1 h
  rw [List.mem_range'_1] at hw
  exact ⟨w, hw.1, hw.2, h⟩

def OMA.noPal (n : ℕ) : Bool :=
  decide ((Nat.digits 10 (n * (n + 1) * (n + 2))).reverse ≠ Nat.digits 10 (n * (n + 1) * (n + 2))) &&
  decide ((Nat.digits 10 (n * (n + 1) * (n + 2) + 1)).reverse ≠
    Nat.digits 10 (n * (n + 1) * (n + 2) + 1))

set_option maxRecDepth 100000 in
theorem OMA.table0 : ((List.range' 109 700).all OMA.noPal) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.table1 : ((List.range' 809 700).all OMA.noPal) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.table2 : ((List.range' 1509 700).all OMA.noPal) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.table3 : ((List.range' 2209 700).all OMA.noPal) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.table4 : ((List.range' 2909 700).all OMA.noPal) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.table5 : ((List.range' 3609 700).all OMA.noPal) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.table6 : ((List.range' 4309 692).all OMA.noPal) = true := by
  decide +kernel

theorem OMA.all_noPal (n : ℕ) (h0 : 109 ≤ n) (h1 : n ≤ 5000) : OMA.noPal n = true := by
  by_cases c0 : n < 809
  · exact OMA.of_all OMA.table0 (by omega) (by omega)
  by_cases c1 : n < 1509
  · exact OMA.of_all OMA.table1 (by omega) (by omega)
  by_cases c2 : n < 2209
  · exact OMA.of_all OMA.table2 (by omega) (by omega)
  by_cases c3 : n < 2909
  · exact OMA.of_all OMA.table3 (by omega) (by omega)
  by_cases c4 : n < 3609
  · exact OMA.of_all OMA.table4 (by omega) (by omega)
  by_cases c5 : n < 4309
  · exact OMA.of_all OMA.table5 (by omega) (by omega)
  exact OMA.of_all OMA.table6 (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a085574_R1.H1 := by
  intro n h0 hn
  have t := OMA.all_noPal n (by omega) hn
  unfold OMA.noPal at t
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at t
  have big : n * (n + 1) * (n + 2) ≤ 10 ^ 12 + 1 := by
    have : n * (n + 1) * (n + 2) ≤ 5000 * 5001 * 5002 :=
      Nat.mul_le_mul (Nat.mul_le_mul hn (by omega)) (by omega)
    exact this.trans (by norm_num)
  have ne : {k : ℕ | OMA.S_oeis_a085574.IsPalindrome (n * (n + 1) * (n + 2) + k)}.Nonempty := by
    refine ⟨10 ^ 12 + 1 - n * (n + 1) * (n + 2), ?_⟩
    rw [Set.mem_setOf_eq, Nat.add_sub_cancel' big]
    unfold OMA.S_oeis_a085574.IsPalindrome
    norm_num
  have m := Nat.sInf_mem ne
  unfold OMA.S_oeis_a085574.a
  by_contra hc
  have : sInf {k : ℕ | OMA.S_oeis_a085574.IsPalindrome (n * (n + 1) * (n + 2) + k)} = 0 ∨
      sInf {k : ℕ | OMA.S_oeis_a085574.IsPalindrome (n * (n + 1) * (n + 2) + k)} = 1 := by omega
  rcases this with e | e <;> rw [e] at m
  · exact t.1 m
  · exact t.2 m
