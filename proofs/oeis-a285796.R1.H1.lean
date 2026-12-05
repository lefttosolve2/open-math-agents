import OMAReductions.R_oeis_a285796_R1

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

def OMA.muOne (a : ℕ) : Bool :=
  a == 1 || (List.range' 2 32).any fun p => a % p == 0 &&
    (OMA.isP p && (OMA.isP (a / p) && decide (p < a / p)))

theorem OMA.mu_of {a : ℕ} (h : OMA.muOne a = true) :
    0 < a ∧ ArithmeticFunction.moebius a = 1 := by
  unfold OMA.muOne at h
  rw [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact ⟨one_pos, ArithmeticFunction.moebius_apply_one⟩
  · obtain ⟨p, h1, _, h3⟩ := OMA.of_any h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
    obtain ⟨d, hp, hq, lt⟩ := h3
    have pp := OMA.prime_of_isP hp
    have pq := OMA.prime_of_isP hq
    have e : p * (a / p) = a := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero d)
    refine ⟨e ▸ Nat.mul_pos pp.pos pq.pos, ?_⟩
    have c : Nat.Coprime p (a / p) := (Nat.coprime_primes pp pq).2 (by omega)
    have m := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime c
    rw [e, ArithmeticFunction.moebius_apply_prime pp, ArithmeticFunction.moebius_apply_prime pq] at m
    rw [m]
    norm_num

set_option maxRecDepth 100000 in
theorem OMA.table : ((List.range' 83 918).all fun n => (List.range' 1 (n - 1)).any fun a =>
    OMA.muOne a && OMA.muOne (n - a)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a285796_R1.H1 := by
  intro n h0 hn
  obtain ⟨a, h1, h2, h3⟩ := OMA.of_any (OMA.of_all OMA.table (n := n) h0 (by omega))
  rw [Bool.and_eq_true] at h3
  have x := OMA.mu_of h3.1
  have y := OMA.mu_of h3.2
  exact ⟨a, n - a, x.1, y.1, by omega, x.2, y.2⟩
