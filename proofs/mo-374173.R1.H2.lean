import OMAReductions.R_mo_374173_R1

-- Step mo-374173.R1.H2: hypothesis H2 of reduction mo-374173.R1
-- Credit: @markgoho
-- Pascal rows modulo p^2 are computed in the kernel and compared with Nat.choose.

def OMA.nx (m : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | a, b :: t => ((a + b) % m) :: OMA.nx m b t

def OMA.stp (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | b :: t => b :: OMA.nx m b t

def OMA.row (m K : ℕ) : ℕ → List ℕ
  | 0 => (1 % m) :: List.replicate K 0
  | n + 1 => OMA.stp m (OMA.row m K n)

def OMA.lastD : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | _ :: b :: t => OMA.lastD (b :: t)

def OMA.go (m r : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | t + 1, l => (OMA.lastD l != r) && OMA.go m r t (OMA.stp m l)

theorem OMA.nx_spec (m n : ℕ) : ∀ len s,
    OMA.nx m (n.choose s % m) ((List.range' (s + 1) len).map (fun j => n.choose j % m)) =
      (List.range' (s + 1) len).map (fun j => (n + 1).choose j % m) := by
  intro len
  induction len with
  | zero => intro s; simp [OMA.nx]
  | succ len ih =>
    intro s
    simp only [List.range', List.map, OMA.nx]
    rw [ih (s + 1)]
    congr 1
    rw [Nat.choose_succ_succ]
    exact (Nat.add_mod _ _ _).symm

theorem OMA.base_spec (m : ℕ) : ∀ K s,
    List.replicate K 0 = (List.range' (s + 1) K).map (fun j => (0 : ℕ).choose j % m) := by
  intro K
  induction K with
  | zero => intro s; simp
  | succ K ih =>
    intro s
    simp only [List.replicate, List.range', List.map]
    rw [← ih (s + 1)]
    simp [Nat.choose]

theorem OMA.row_spec (m K : ℕ) : ∀ n,
    OMA.row m K n = (1 % m) :: (List.range' 1 K).map (fun j => n.choose j % m) := by
  intro n
  induction n with
  | zero => simp only [OMA.row]; rw [← OMA.base_spec m K 0]
  | succ n ih =>
    simp only [OMA.row]
    rw [ih]
    simp only [OMA.stp]
    have h := OMA.nx_spec m n K 0
    simp only [Nat.choose_zero_right, Nat.zero_add] at h
    rw [h]

theorem OMA.lastD_spec (g : ℕ → ℕ) : ∀ len s x,
    OMA.lastD (x :: (List.range' s len).map g) = if len = 0 then x else g (s + len - 1) := by
  intro len
  induction len with
  | zero => intro s x; simp [OMA.lastD]
  | succ len ih =>
    intro s x
    simp only [List.range', List.map, OMA.lastD]
    rw [ih (s + 1) (g s)]
    by_cases h : len = 0
    · subst h; simp
    · simp only [h, if_false, Nat.succ_ne_zero]
      congr 1
      omega

theorem OMA.last_row (m K n : ℕ) (hK : 1 ≤ K) : OMA.lastD (OMA.row m K n) = n.choose K % m := by
  rw [OMA.row_spec, OMA.lastD_spec]
  have h : K ≠ 0 := by omega
  simp only [h, if_false]
  congr 2
  omega

theorem OMA.go_sound (m r K : ℕ) : ∀ t n, OMA.go m r t (OMA.row m K n) = true →
    ∀ i, i < t → OMA.lastD (OMA.row m K (n + i)) ≠ r := by
  intro t
  induction t with
  | zero => intro n _ i hi; omega
  | succ t ih =>
    intro n h i hi
    simp only [OMA.go, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; exact h.1
    · have h2 := ih (n + 1) h.2 (i - 1) (by omega)
      have e : n + 1 + (i - 1) = n + i := by omega
      rw [e] at h2
      exact h2

theorem OMA.fin (m r K N : ℕ) (hK : 1 ≤ K) (hr : r < m)
    (h : OMA.go m r N (OMA.row m K 0) = true) :
    ∀ n, n < N → ¬ Nat.ModEq m (n.choose K) r := by
  intro n hn hmod
  have h1 := OMA.go_sound m r K N 0 h n hn
  rw [Nat.zero_add, OMA.last_row m K n hK] at h1
  apply h1
  have h2 : n.choose K % m = r % m := hmod
  rw [h2, Nat.mod_eq_of_lt hr]

set_option maxHeartbeats 400000000 in
theorem OMA.c193 : OMA.go 361 2 6859 (OMA.row 361 193 0) = true := by decide +kernel

theorem OMA.solution : OMA.R_mo_374173_R1.H2 := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨3, 2, by norm_num, by norm_num, by norm_num, ?_⟩
    have hl : Nat.log 3 7 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [hl]
    intro n hn
    exact OMA.fin 9 2 7 27 (by norm_num) (by norm_num) (by decide +kernel) n (by simpa using hn)
  · refine ⟨5, 2, by norm_num, by norm_num, by norm_num, ?_⟩
    have hl : Nat.log 5 13 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [hl]
    intro n hn
    exact OMA.fin 25 2 13 125 (by norm_num) (by norm_num) (by decide +kernel) n (by simpa using hn)
  · refine ⟨3, 2, by norm_num, by norm_num, by norm_num, ?_⟩
    have hl : Nat.log 3 25 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [hl]
    intro n hn
    exact OMA.fin 9 2 25 81 (by norm_num) (by norm_num) (by decide +kernel) n (by simpa using hn)
  · refine ⟨3, 4, by norm_num, by norm_num, by norm_num, ?_⟩
    have hl : Nat.log 3 59 = 3 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [hl]
    intro n hn
    exact OMA.fin 9 4 59 243 (by norm_num) (by norm_num) (by decide +kernel) n (by simpa using hn)
  · refine ⟨3, 4, by norm_num, by norm_num, by norm_num, ?_⟩
    have hl : Nat.log 3 61 = 3 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [hl]
    intro n hn
    exact OMA.fin 9 4 61 243 (by norm_num) (by norm_num) (by decide +kernel) n (by simpa using hn)
  · refine ⟨3, 2, by norm_num, by norm_num, by norm_num, ?_⟩
    have hl : Nat.log 3 71 = 3 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [hl]
    intro n hn
    exact OMA.fin 9 2 71 243 (by norm_num) (by norm_num) (by decide +kernel) n (by simpa using hn)
  · refine ⟨3, 2, by norm_num, by norm_num, by norm_num, ?_⟩
    have hl : Nat.log 3 191 = 4 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [hl]
    intro n hn
    exact OMA.fin 9 2 191 729 (by norm_num) (by norm_num) (by decide +kernel) n (by simpa using hn)
  · refine ⟨19, 2, by norm_num, by norm_num, by norm_num, ?_⟩
    have hl : Nat.log 19 193 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [hl]
    intro n hn
    exact OMA.fin 361 2 193 6859 (by norm_num) (by norm_num) OMA.c193 n (by simpa using hn)
