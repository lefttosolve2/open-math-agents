import OMAReductions.R_oeis_a177801_R1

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

theorem OMA.isP_complete {n : ℕ} (hn : n.Prime) : OMA.isP n = true := by
  have h2 := hn.two_le
  unfold OMA.isP
  split
  · exact decide_eq_true (by omega)
  split
  · rcases hn.eq_two_or_odd with h | h <;> omega
  · have key : ∀ f d, 2 ≤ d → n < d + 2 * f → OMA.noDiv n (f + 1) d = true := by
      intro f
      induction f with
      | zero =>
        intro d hd h
        have : d * 1 ≤ d * d := Nat.mul_le_mul_left d (by omega)
        rw [OMA.noDiv, if_pos (by omega)]
      | succ f ih =>
        intro d hd h
        rw [OMA.noDiv]
        split
        · rfl
        split
        · rename_i h1 h0
          have hdv : d ∣ n := Nat.dvd_of_mod_eq_zero h0
          rcases (Nat.dvd_prime hn).1 hdv with e | e
          · omega
          · have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
            omega
        · exact ih (d + 2) (by omega) (by omega)
    exact key n 3 (by omega) (by omega)

theorem OMA.isP_iff (n : ℕ) : OMA.isP n = true ↔ n.Prime :=
  ⟨OMA.prime_of_isP, OMA.isP_complete⟩

theorem OMA.count_eq (n : ℕ) : Nat.count Nat.Prime n = (List.range n).countP OMA.isP := by
  unfold Nat.count
  refine List.countP_congr fun x _ => ?_
  rw [decide_eq_true_eq, OMA.isP_iff]

theorem OMA.evil_at (i q : ℕ) (h : OMA.isP q = true) (c : (List.range q).countP OMA.isP = 67 + i)
    (e : Even (Nat.digits 2 q).sum) : OMA.S_oeis_a177801.Evil (Nat.nth Nat.Prime (67 + i)) := by
  rw [← c, ← OMA.count_eq, Nat.nth_count (OMA.prime_of_isP h)]
  exact e

theorem OMA.solution : OMA.R_oeis_a177801_R1.H1 := by
  intro L hL
  refine ⟨67, fun i hi => ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact OMA.evil_at 0 337 (by decide +kernel) (by decide +kernel) (by norm_num)
  · exact OMA.evil_at 1 347 (by decide +kernel) (by decide +kernel) (by norm_num)
  · exact OMA.evil_at 2 349 (by decide +kernel) (by decide +kernel) (by norm_num)
  · exact OMA.evil_at 3 353 (by decide +kernel) (by decide +kernel) (by norm_num)
  · exact OMA.evil_at 4 359 (by decide +kernel) (by decide +kernel) (by norm_num)
