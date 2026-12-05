import OMAReductions.R_oeis_a154263_R1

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

set_option maxRecDepth 100000 in
theorem OMA.table : ((List.range' 5 2996).all fun n => (List.range' 2 17).any fun i =>
    (List.range' 2 7).any fun j => decide (Nat.fib i + Nat.fib j ^ 3 < n) &&
      (OMA.isP (n - (Nat.fib i + Nat.fib j ^ 3)) && ((n - (Nat.fib i + Nat.fib j ^ 3)) % 2 == 1 &&
        (Nat.fib i % 2 == 1 || Nat.fib j % 2 == 1)))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a154263_R1.H1 := by
  intro n h0 hn
  obtain ⟨i, h1, _, h3⟩ := OMA.of_any (OMA.of_all OMA.table (n := n) h0 (by omega))
  obtain ⟨j, h4, _, h5⟩ := OMA.of_any h3
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    beq_iff_eq, beq_iff_eq, decide_eq_true_eq] at h5
  obtain ⟨a, b, c, d⟩ := h5
  unfold OMA.S_oeis_a154263.a
  have fin : {x : ℕ × ℕ × ℕ | x.1.Prime ∧ Odd x.1 ∧ 1 < x.2.1 ∧ 1 < x.2.2 ∧
      x.1 + Nat.fib x.2.1 + (Nat.fib x.2.2) ^ 3 = n ∧
      (Odd (Nat.fib x.2.1) ∨ Odd (Nat.fib x.2.2))}.Finite := by
    refine ((Set.finite_Iic n).prod ((Set.finite_Iic (n + 1)).prod
      (Set.finite_Iic (n + 1)))).subset ?_
    rintro ⟨x, y, z⟩ ⟨_, _, _, _, e, _⟩
    dsimp only at e
    have f1 := Nat.le_fib_add_one y
    have f2 := Nat.le_fib_add_one z
    have f3 : Nat.fib z ≤ Nat.fib z ^ 3 := Nat.le_self_pow (by norm_num) _
    simp only [Set.mem_prod, Set.mem_Iic]
    omega
  refine (Set.ncard_pos fin).2 ⟨(n - (Nat.fib i + Nat.fib j ^ 3), i, j), OMA.prime_of_isP b,
    Nat.odd_iff.2 c, (show 1 < i by omega), (show 1 < j by omega),
    (show n - (Nat.fib i + Nat.fib j ^ 3) + Nat.fib i + Nat.fib j ^ 3 = n by omega), ?_⟩
  rcases d with d | d
  · exact Or.inl (Nat.odd_iff.2 d)
  · exact Or.inr (Nat.odd_iff.2 d)
