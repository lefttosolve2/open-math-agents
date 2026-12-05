import OMAReductions.R_oeis_a038664_R1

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

theorem OMA.pick {α : Type} (L : List α) (f : α → ℕ) (c : α → Bool) (s len n : ℕ)
    (h1 : L.map f = List.range' s len) (h2 : L.all c = true) (a : s ≤ n) (b : n < s + len) :
    ∃ t ∈ L, f t = n ∧ c t = true := by
  have : n ∈ L.map f := h1 ▸ List.mem_range'_1.2 ⟨a, b⟩
  obtain ⟨t, ht, e⟩ := List.mem_map.1 this
  exact ⟨t, ht, e, List.all_eq_true.1 h2 t ht⟩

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

def OMA.w0 : List (ℕ × ℕ) :=
  [(1, 3), (2, 7), (3, 23), (4, 89), (5, 139),
   (6, 199), (7, 113), (8, 1831), (9, 523), (10, 887),
   (11, 1129), (12, 1669), (13, 2477), (14, 2971), (15, 4297),
   (16, 5591), (17, 1327), (18, 9551), (19, 30593), (20, 19333),
   (21, 16141), (22, 15683), (23, 81463), (24, 28229), (25, 31907),
   (26, 19609), (27, 35617), (28, 82073), (29, 44293), (30, 43331),
   (31, 34061), (32, 89689), (33, 162143), (34, 134513), (35, 173359),
   (36, 31397), (37, 404597), (38, 212701), (39, 188029), (40, 542603)]

def OMA.w : List (ℕ × ℕ) :=
  OMA.w0

def OMA.chk (t : ℕ × ℕ) : Bool :=
  OMA.isP t.2 && (OMA.isP (t.2 + 2 * t.1) &&
    (List.range' (t.2 + 1) (2 * t.1 - 1)).all fun q => !OMA.isP q)

set_option maxRecDepth 100000 in
theorem OMA.cover : OMA.w.map (fun t => t.1) = List.range' 1 40 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.good : OMA.w.all OMA.chk = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a038664_R1.H1 := by
  intro n h0 hn
  obtain ⟨⟨m, p⟩, _, e, c⟩ := OMA.pick OMA.w _ _ 1 40 n OMA.cover OMA.good h0 (by omega)
  dsimp only at e
  subst e
  unfold OMA.chk at c
  dsimp only at c
  rw [Bool.and_eq_true, Bool.and_eq_true] at c
  refine ⟨p, OMA.prime_of_isP c.1, OMA.prime_of_isP c.2.1, fun q h1 h2 hq => ?_⟩
  have t := OMA.of_all c.2.2 (n := q) (by omega) (by omega)
  rw [OMA.isP_complete hq] at t
  exact Bool.noConfusion t
