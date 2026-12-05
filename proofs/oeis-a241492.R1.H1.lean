import OMAReductions.R_oeis_a241492_R1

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

def OMA.noOne (g p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, acc => if acc = 1 then false else OMA.noOne g p f (acc * g % p)

theorem OMA.noOne_spec (g p : ℕ) : ∀ f m, OMA.noOne g p f (g ^ m % p) = true →
    ∀ j < f, g ^ (m + j) % p ≠ 1 := by
  intro f
  induction f with
  | zero => intro m _ j hj; omega
  | succ f ih =>
    intro m h j hj
    rw [OMA.noOne] at h
    split at h
    · exact Bool.noConfusion h
    · rename_i h1
      rcases j with _ | j
      · exact h1
      · have e : g ^ m % p * g % p = g ^ (m + 1) % p := by rw [pow_succ, Nat.mod_mul_mod]
        rw [e] at h
        have := ih (m + 1) h j (by omega)
        rwa [show m + 1 + j = m + (j + 1) by omega] at this

set_option maxRecDepth 100000 in
theorem OMA.table : ((List.range' 8 993).all fun p => !OMA.isP p || (List.range' 1 40).any fun k =>
    decide (k * (k + 1) < p) && OMA.noOne (k * (k + 1)) p (p - 2) (k * (k + 1) % p)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a241492_R1.H1 := by
  intro p hp pp h7
  have : Fact p.Prime := ⟨pp⟩
  have t := OMA.of_all OMA.table (n := p) (by omega) (by omega)
  rw [OMA.isP_complete pp, Bool.not_true, Bool.false_or] at t
  obtain ⟨k, h1, _, h3⟩ := OMA.of_any t
  rw [Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨hk, h⟩ := h3
  refine ⟨k, hk, ?_⟩
  have hg : 0 < k * (k + 1) := Nat.mul_pos h1 (by omega)
  have gne : ((k * (k + 1) : ℕ) : ZMod p) ≠ 0 := by
    intro e
    have := Nat.le_of_dvd hg ((ZMod.natCast_eq_zero_iff _ _).1 e)
    omega
  unfold OMA.S_oeis_a241492.IsPrimitiveRootMod
  rw [orderOf_eq_iff (by omega)]
  refine ⟨ZMod.pow_card_sub_one_eq_one gne, fun m hm m0 e => ?_⟩
  have s := OMA.noOne_spec (k * (k + 1)) p (p - 2) 1 (by rwa [pow_one]) (m - 1) (by omega)
  rw [show 1 + (m - 1) = m by omega] at s
  apply s
  have e' : (((k * (k + 1)) ^ m : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    rw [Nat.cast_pow, Nat.cast_one]
    exact e
  rw [ZMod.natCast_eq_natCast_iff'] at e'
  rwa [Nat.mod_eq_of_lt pp.one_lt] at e'
