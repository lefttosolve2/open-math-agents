import OMAStatements.S_oeis_a084391

namespace OMA.A084391Proof

/-- The closed form: `1, 2, 3, 4`, then blocks `6^j, 3*6^j, 2*6^j, 4*6^j`. -/
def c : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | 6 => 18
  | 7 => 12
  | 8 => 24
  | n + 9 => 6 * c (n + 5)

theorem c_step (n : ℕ) (hn : 4 ≤ n) : c (n + 4) = 6 * c n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rcases k with _ | k
  · rfl
  · rfl

theorem vals (t : ℕ) : c (4 * t + 4) = 4 * 6 ^ t ∧ c (4 * t + 5) = 6 * 6 ^ t ∧
    c (4 * t + 6) = 18 * 6 ^ t ∧ c (4 * t + 7) = 12 * 6 ^ t := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h4, h5, h6, h7⟩ := ih
    have e4 : 4 * (t + 1) + 4 = (4 * t + 4) + 4 := by ring
    have e5 : 4 * (t + 1) + 5 = (4 * t + 5) + 4 := by ring
    have e6 : 4 * (t + 1) + 6 = (4 * t + 6) + 4 := by ring
    have e7 : 4 * (t + 1) + 7 = (4 * t + 7) + 4 := by ring
    rw [e4, e5, e6, e7, c_step (4 * t + 4) (by omega), c_step (4 * t + 5) (by omega),
      c_step (4 * t + 6) (by omega), c_step (4 * t + 7) (by omega), h4, h5, h6, h7, pow_succ]
    refine ⟨by ring, by ring, by ring, by ring⟩

theorem div_lem (t : ℕ) : ∀ i, 1 ≤ i → i ≤ 4 * t + 3 → c i ∣ 6 * 6 ^ t := by
  induction t with
  | zero =>
    intro i h1 h2
    interval_cases i <;> decide
  | succ t ih =>
    intro i h1 h2
    obtain ⟨h4, h5, h6, h7⟩ := vals t
    have hp : 6 * 6 ^ (t + 1) = 36 * 6 ^ t := by rw [pow_succ]; ring
    rw [hp]
    by_cases hi : i ≤ 4 * t + 3
    · exact Dvd.dvd.trans (ih i h1 hi) ⟨6, by ring⟩
    · have hcases : i = 4 * t + 4 ∨ i = 4 * t + 5 ∨ i = 4 * t + 6 ∨ i = 4 * t + 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [h4]; exact ⟨9, by ring⟩
      · rw [h5]; exact ⟨6, by ring⟩
      · rw [h6]; exact ⟨2, by ring⟩
      · rw [h7]; exact ⟨3, by ring⟩

theorem bound_lem (t : ℕ) : ∀ i, 1 ≤ i → i ≤ 4 * t + 4 → c i ≤ 4 * 6 ^ t := by
  induction t with
  | zero =>
    intro i h1 h2
    interval_cases i <;> decide
  | succ t ih =>
    intro i h1 h2
    obtain ⟨h4, h5, h6, h7⟩ := vals t
    obtain ⟨h4', -, -, -⟩ := vals (t + 1)
    have hp : 6 ^ (t + 1) = 6 * 6 ^ t := by rw [pow_succ]; ring
    have hpos : 0 < 6 ^ t := by positivity
    by_cases hi : i ≤ 4 * t + 4
    · have h := ih i h1 hi
      rw [hp]; linarith
    · have hcases : i = 4 * t + 5 ∨ i = 4 * t + 6 ∨ i = 4 * t + 7 ∨ i = 4 * t + 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [h5, hp]; linarith
      · rw [h6, hp]; linarith
      · rw [h7, hp]; linarith
      · have e : 4 * t + 8 = 4 * (t + 1) + 4 := by ring
        rw [e, h4']

theorem idx_lem (t : ℕ) : ∃ i2 i3, 1 ≤ i2 ∧ i2 ≤ 4 * t + 3 ∧ 1 ≤ i3 ∧ i3 ≤ 4 * t + 3 ∧
    c i2 = 3 * 6 ^ t ∧ c i3 = 2 * 6 ^ t := by
  rcases t with _ | s
  · exact ⟨3, 2, by norm_num, by norm_num, by norm_num, by norm_num, rfl, rfl⟩
  · obtain ⟨h4, h5, h6, h7⟩ := vals s
    refine ⟨4 * s + 6, 4 * s + 7, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · rw [h6, pow_succ]; ring
    · rw [h7, pow_succ]; ring

/-- `m` is a candidate for the `n`-th term, given that the earlier terms are `c 1, ..., c (n-1)`. -/
def Good (n m : ℕ) : Prop :=
  0 < m ∧ (∀ i, 1 ≤ i → i < n → c i ≠ m) ∧
    ∃ i0, 1 ≤ i0 ∧ i0 < n ∧ ¬ c i0 ∣ m ∧ ∀ i, 1 ≤ i → i < n → i ≠ i0 → c i ∣ m

theorem good_pair {n m : ℕ} (h : Good n m) {i i' : ℕ} (hi : 1 ≤ i) (hin : i < n)
    (hi' : 1 ≤ i') (hin' : i' < n) (hne : i ≠ i') : c i ∣ m ∨ c i' ∣ m := by
  obtain ⟨-, -, i0, -, -, -, hall⟩ := h
  by_cases h0 : i = i0
  · right; exact hall i' hi' hin' (by omega)
  · left; exact hall i hi hin h0

theorem least_block (t : ℕ) :
    (Good (4 * t + 5) (c (4 * t + 5)) ∧ ∀ m, Good (4 * t + 5) m → c (4 * t + 5) ≤ m) ∧
    (Good (4 * t + 6) (c (4 * t + 6)) ∧ ∀ m, Good (4 * t + 6) m → c (4 * t + 6) ≤ m) ∧
    (Good (4 * t + 7) (c (4 * t + 7)) ∧ ∀ m, Good (4 * t + 7) m → c (4 * t + 7) ≤ m) ∧
    (Good (4 * t + 8) (c (4 * t + 8)) ∧ ∀ m, Good (4 * t + 8) m → c (4 * t + 8) ≤ m) := by
  obtain ⟨q, hqdef⟩ : ∃ q, q = 6 ^ t := ⟨_, rfl⟩
  have hq : 0 < q := by rw [hqdef]; positivity
  obtain ⟨v4, v5, v6, v7⟩ := vals t
  obtain ⟨v8, -, -, -⟩ := vals (t + 1)
  have h4 : c (4 * t + 4) = q * 4 := by rw [v4, hqdef]; ring
  have h5 : c (4 * t + 5) = q * 6 := by rw [v5, hqdef]; ring
  have h6 : c (4 * t + 6) = q * 18 := by rw [v6, hqdef]; ring
  have h7 : c (4 * t + 7) = q * 12 := by rw [v7, hqdef]; ring
  have h8 : c (4 * t + 8) = q * 24 := by
    have e : 4 * t + 8 = 4 * (t + 1) + 4 := by ring
    rw [e, v8, hqdef, pow_succ]; ring
  obtain ⟨i2, i3, hi2a, hi2b, hi3a, hi3b, hc2, hc3⟩ := idx_lem t
  have h2' : c i2 = q * 3 := by rw [hc2, hqdef]; ring
  have h3' : c i3 = q * 2 := by rw [hc3, hqdef]; ring
  have hdiv : ∀ i, 1 ≤ i → i ≤ 4 * t + 3 → c i ∣ q * 6 := by
    intro i a b
    have h := div_lem t i a b
    have e : 6 * 6 ^ t = q * 6 := by rw [hqdef]; ring
    rwa [e] at h
  have hbound : ∀ i, 1 ≤ i → i ≤ 4 * t + 4 → c i ≤ q * 4 := by
    intro i a b
    have h := bound_lem t i a b
    rw [hqdef]; linarith
  have key : ∀ d M : ℕ, q * d ∣ q * M ↔ d ∣ M := fun d M => Nat.mul_dvd_mul_iff_left hq
  have hne : ∀ d M : ℕ, q * d = q * M → d = M := fun d M h => Nat.eq_of_mul_eq_mul_left hq h
  have hlt : ∀ d M : ℕ, q * M < q * d → M < d := fun d M h => Nat.lt_of_mul_lt_mul_left h
  have hle : ∀ d M : ℕ, q * M ≤ q * d → M ≤ d := fun d M h => Nat.le_of_mul_le_mul_left h hq
  have hposM : ∀ M : ℕ, 0 < q * M → 0 < M := by
    intro M h
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0] at h; simp at h
    · exact h0
  have hdiv12 : ∀ i, 1 ≤ i → i ≤ 4 * t + 5 → c i ∣ q * 12 := by
    intro i a b
    by_cases hi : i ≤ 4 * t + 3
    · exact (hdiv i a hi).trans ((key 6 12).mpr (by decide))
    · have hcases : i = 4 * t + 4 ∨ i = 4 * t + 5 := by omega
      rcases hcases with rfl | rfl
      · rw [h4]; exact (key 4 12).mpr (by decide)
      · rw [h5]; exact (key 6 12).mpr (by decide)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  -- n = 4t+5, the term is 6q
  · rw [h5]
    refine ⟨by positivity, ?_, 4 * t + 4, by omega, by omega, ?_, ?_⟩
    · intro i a b hEq
      have h := hbound i a (by omega)
      rw [hEq] at h
      have h' := hle _ _ h
      omega
    · rw [h4, key]; decide
    · intro i a b hne0
      exact hdiv i a (by omega)
  · intro m hm
    rw [h5]
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨hpos, hnp, -⟩ := id hm
    have P1 := good_pair hm hi2a (by omega) (show 1 ≤ 4 * t + 4 by omega) (by omega) (by omega)
    have P2 := good_pair hm hi3a (by omega) (show 1 ≤ 4 * t + 4 by omega) (by omega) (by omega)
    rw [h2', h4] at P1
    rw [h3', h4] at P2
    have hqm : q ∣ m := by
      rcases P1 with h | h
      · exact (Dvd.intro _ rfl).trans h
      · exact (Dvd.intro _ rfl).trans h
    obtain ⟨M, rfl⟩ := hqm
    rw [key, key] at P1 P2
    have b1 := hlt _ _ hcon
    have b0 := hposM _ hpos
    have n4 : M ≠ 4 := fun h => hnp (4 * t + 4) (by omega) (by omega) (by rw [h4, h])
    omega
  -- n = 4t+6, the term is 18q
  · rw [h6]
    refine ⟨by positivity, ?_, 4 * t + 4, by omega, by omega, ?_, ?_⟩
    · intro i a b hEq
      by_cases hi : i ≤ 4 * t + 4
      · have h := hbound i a hi
        rw [hEq] at h
        have h' := hle _ _ h
        omega
      · obtain rfl : i = 4 * t + 5 := by omega
        rw [h5] at hEq
        have h' := hne _ _ hEq
        omega
    · rw [h4, key]; decide
    · intro i a b hne0
      by_cases hi : i ≤ 4 * t + 3
      · exact (hdiv i a hi).trans ((key 6 18).mpr (by decide))
      · obtain rfl : i = 4 * t + 5 := by omega
        rw [h5]; exact (key 6 18).mpr (by decide)
  · intro m hm
    rw [h6]
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨hpos, hnp, i0, hi0a, hi0b, hi0c, -⟩ := id hm
    have P1 := good_pair hm (show 1 ≤ 4 * t + 4 by omega) (by omega)
      (show 1 ≤ 4 * t + 5 by omega) (by omega) (by omega)
    have P2 := good_pair hm hi2a (by omega) (show 1 ≤ 4 * t + 5 by omega) (by omega) (by omega)
    rw [h4, h5] at P1
    rw [h2', h5] at P2
    have hqm : q ∣ m := by
      rcases P1 with h | h
      · exact (Dvd.intro _ rfl).trans h
      · exact (Dvd.intro _ rfl).trans h
    obtain ⟨M, rfl⟩ := hqm
    rw [key, key] at P1 P2
    have b1 := hlt _ _ hcon
    have b0 := hposM _ hpos
    have n6 : M ≠ 6 := fun h => hnp (4 * t + 5) (by omega) (by omega) (by rw [h5, h])
    have n12 : M ≠ 12 := by
      intro h
      apply hi0c
      rw [h]
      exact hdiv12 i0 hi0a (by omega)
    omega
  -- n = 4t+7, the term is 12q
  · rw [h7]
    refine ⟨by positivity, ?_, 4 * t + 6, by omega, by omega, ?_, ?_⟩
    · intro i a b hEq
      by_cases hi : i ≤ 4 * t + 4
      · have h := hbound i a hi
        rw [hEq] at h
        have h' := hle _ _ h
        omega
      · have hcases : i = 4 * t + 5 ∨ i = 4 * t + 6 := by omega
        rcases hcases with rfl | rfl
        · rw [h5] at hEq
          have h' := hne _ _ hEq
          omega
        · rw [h6] at hEq
          have h' := hne _ _ hEq
          omega
    · rw [h6, key]; decide
    · intro i a b hne0
      exact hdiv12 i a (by omega)
  · intro m hm
    rw [h7]
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨hpos, hnp, -⟩ := id hm
    have P1 := good_pair hm (show 1 ≤ 4 * t + 4 by omega) (by omega)
      (show 1 ≤ 4 * t + 6 by omega) (by omega) (by omega)
    have P2 := good_pair hm (show 1 ≤ 4 * t + 5 by omega) (by omega)
      (show 1 ≤ 4 * t + 6 by omega) (by omega) (by omega)
    rw [h4, h6] at P1
    rw [h5, h6] at P2
    have hqm : q ∣ m := by
      rcases P1 with h | h
      · exact (Dvd.intro _ rfl).trans h
      · exact (Dvd.intro _ rfl).trans h
    obtain ⟨M, rfl⟩ := hqm
    rw [key, key] at P1 P2
    have b1 := hlt _ _ hcon
    have b0 := hposM _ hpos
    omega
  -- n = 4t+8, the term is 24q
  · rw [h8]
    refine ⟨by positivity, ?_, 4 * t + 6, by omega, by omega, ?_, ?_⟩
    · intro i a b hEq
      by_cases hi : i ≤ 4 * t + 4
      · have h := hbound i a hi
        rw [hEq] at h
        have h' := hle _ _ h
        omega
      · have hcases : i = 4 * t + 5 ∨ i = 4 * t + 6 ∨ i = 4 * t + 7 := by omega
        rcases hcases with rfl | rfl | rfl
        · rw [h5] at hEq
          have h' := hne _ _ hEq
          omega
        · rw [h6] at hEq
          have h' := hne _ _ hEq
          omega
        · rw [h7] at hEq
          have h' := hne _ _ hEq
          omega
    · rw [h6, key]; decide
    · intro i a b hne0
      by_cases hi : i ≤ 4 * t + 5
      · exact (hdiv12 i a hi).trans ((key 12 24).mpr (by decide))
      · obtain rfl : i = 4 * t + 7 := by omega
        rw [h7]; exact (key 12 24).mpr (by decide)
  · intro m hm
    rw [h8]
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨hpos, hnp, -⟩ := id hm
    have P1 := good_pair hm (show 1 ≤ 4 * t + 6 by omega) (by omega)
      (show 1 ≤ 4 * t + 7 by omega) (by omega) (by omega)
    rw [h6, h7] at P1
    have hqm : q ∣ m := by
      rcases P1 with h | h
      · exact (Dvd.intro _ rfl).trans h
      · exact (Dvd.intro _ rfl).trans h
    obtain ⟨M, rfl⟩ := hqm
    rw [key, key] at P1
    have b1 := hlt _ _ hcon
    have b0 := hposM _ hpos
    have n18 : M ≠ 18 := fun h => hnp (4 * t + 6) (by omega) (by omega) (by rw [h6, h])
    have n12 : M ≠ 12 := fun h => hnp (4 * t + 7) (by omega) (by omega) (by rw [h7, h])
    omega

theorem least_four : Good 4 (c 4) ∧ ∀ m, Good 4 m → c 4 ≤ m := by
  constructor
  · refine ⟨by decide, ?_, 3, by omega, by omega, by decide, ?_⟩
    · intro i a b
      interval_cases i <;> decide
    · intro i a b hne0
      interval_cases i
      · decide
      · decide
      · exact absurd rfl hne0
  · intro m hm
    obtain ⟨hpos, hnp, -⟩ := hm
    by_contra hcon
    rw [not_le] at hcon
    have hm4 : m < 4 := hcon
    interval_cases m
    · exact hnp 1 (by omega) (by omega) rfl
    · exact hnp 2 (by omega) (by omega) rfl
    · exact hnp 3 (by omega) (by omega) rfl

theorem least_main (n : ℕ) (hn : 4 ≤ n) : Good n (c n) ∧ ∀ m, Good n m → c n ≤ m := by
  rcases Nat.lt_or_ge n 5 with h | h
  · obtain rfl : n = 4 := by omega
    exact least_four
  · obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 4 ∧ n = 4 * t + 5 + r :=
      ⟨(n - 5) / 4, (n - 5) % 4, Nat.mod_lt _ (by norm_num), by omega⟩
    obtain ⟨b5, b6, b7, b8⟩ := least_block t
    interval_cases r
    · exact b5
    · exact b6
    · exact b7
    · exact b8

theorem card_iff (n : ℕ) (hn : 2 ≤ n) (P : ℕ → Prop)
    (inst : DecidablePred (fun i : Fin n => 1 ≤ i.1 ∧ P i.1)) :
    (@Finset.filter (Fin n) (fun i => 1 ≤ i.1 ∧ P i.1) inst Finset.univ).card = n - 2 ↔
      ∃ i0, 1 ≤ i0 ∧ i0 < n ∧ ¬ P i0 ∧ ∀ i, 1 ≤ i → i < n → i ≠ i0 → P i := by
  classical
  have hT : (@Finset.filter (Fin n) (fun i => 1 ≤ i.1 ∧ P i.1) inst Finset.univ).card
      = ((Finset.Ico 1 n).filter P).card := by
    rw [← Finset.card_map Fin.valEmbedding]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨h1, i.2⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨x, h2⟩, ⟨h1, h3⟩, rfl⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 n) P
  rw [Nat.card_Ico] at hsum
  rw [hT]
  have h1 : ((Finset.Ico 1 n).filter P).card = n - 2 ↔
      ((Finset.Ico 1 n).filter (fun i => ¬ P i)).card = 1 := by omega
  rw [h1, Finset.card_eq_one]
  constructor
  · rintro ⟨i0, h0⟩
    have hmem : i0 ∈ (Finset.Ico 1 n).filter (fun i => ¬ P i) := by
      rw [h0]; exact Finset.mem_singleton_self _
    rw [Finset.mem_filter, Finset.mem_Ico] at hmem
    refine ⟨i0, hmem.1.1, hmem.1.2, hmem.2, ?_⟩
    intro i a b hne
    by_contra hP
    have hi : i ∈ (Finset.Ico 1 n).filter (fun i => ¬ P i) := by
      rw [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨a, b⟩, hP⟩
    rw [h0, Finset.mem_singleton] at hi
    exact hne hi
  · rintro ⟨i0, a, b, h1, h2⟩
    refine ⟨i0, ?_⟩
    ext i
    rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, y⟩, z⟩
      by_contra hne
      exact z (h2 i x y hne)
    · rintro rfl
      exact ⟨⟨a, b⟩, h1⟩

theorem mem_iff (n : ℕ) (hn : 4 ≤ n) (f : ℕ → ℕ) (hf : ∀ i, i < n → f i = c i) (m : ℕ)
    (inst : DecidablePred (fun i : Fin n => 1 ≤ i.1 ∧ f i.1 ∣ m)) :
    (0 < m ∧ (∀ i : Fin n, 1 ≤ i.1 → f i.1 ≠ m) ∧
      (@Finset.filter (Fin n) (fun i => 1 ≤ i.1 ∧ f i.1 ∣ m) inst Finset.univ).card = n - 2) ↔
      Good n m := by
  have e1 : (∀ i : Fin n, 1 ≤ i.1 → f i.1 ≠ m) ↔ (∀ i, 1 ≤ i → i < n → c i ≠ m) := by
    constructor
    · intro h i a b
      rw [← hf i b]
      exact h ⟨i, b⟩ a
    · intro h i a
      rw [hf i.1 i.2]
      exact h i.1 a i.2
  have e2 : (@Finset.filter (Fin n) (fun i => 1 ≤ i.1 ∧ f i.1 ∣ m) inst Finset.univ).card = n - 2 ↔
      ∃ i0, 1 ≤ i0 ∧ i0 < n ∧ ¬ c i0 ∣ m ∧ ∀ i, 1 ≤ i → i < n → i ≠ i0 → c i ∣ m := by
    rw [card_iff n (by omega) (fun i => f i ∣ m) inst]
    constructor
    · rintro ⟨i0, a, b, h1, h2⟩
      refine ⟨i0, a, b, ?_, ?_⟩
      · rw [← hf i0 b]; exact h1
      · intro i x y z
        rw [← hf i y]; exact h2 i x y z
    · rintro ⟨i0, a, b, h1, h2⟩
      refine ⟨i0, a, b, ?_, ?_⟩
      · rw [hf i0 b]; exact h1
      · intro i x y z
        rw [hf i y]; exact h2 i x y z
  unfold Good
  rw [e1, e2]

theorem a_eq_c : ∀ n, OMA.S_oeis_a084391.a n = c n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [OMA.S_oeis_a084391.a]
    split_ifs with h
    · interval_cases n <;> rfl
    · have hn : 4 ≤ n := by omega
      obtain ⟨hgood, hleast⟩ := least_main n hn
      apply IsLeast.csInf_eq
      constructor
      · exact (mem_iff n hn OMA.S_oeis_a084391.a ih (c n) _).mpr hgood
      · intro m hm
        exact hleast m ((mem_iff n hn OMA.S_oeis_a084391.a ih m _).mp hm)

end OMA.A084391Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a084391.main := by
  have hac : (fun n => (OMA.S_oeis_a084391.a n : ℤ)) = fun n => (OMA.A084391Proof.c n : ℤ) := by
    funext n
    rw [OMA.A084391Proof.a_eq_c]
  show (PowerSeries.mk fun n => (OMA.S_oeis_a084391.a n : ℤ)) * (1 - 6 * PowerSeries.X ^ 4) =
    -(PowerSeries.X * (6 * PowerSeries.X ^ 6 - 6 * PowerSeries.X ^ 5 - 4 * PowerSeries.X ^ 3
      - 3 * PowerSeries.X ^ 2 - 2 * PowerSeries.X - 1))
  rw [hac]
  have h6 : (6 : PowerSeries ℤ) = PowerSeries.C 6 := by simp
  have h4 : (4 : PowerSeries ℤ) = PowerSeries.C 4 := by simp
  have h3 : (3 : PowerSeries ℤ) = PowerSeries.C 3 := by simp
  have h2 : (2 : PowerSeries ℤ) = PowerSeries.C 2 := by simp
  rw [h6, h4, h3, h2]
  have hL : (PowerSeries.mk fun n => (OMA.A084391Proof.c n : ℤ)) *
      (1 - PowerSeries.C 6 * PowerSeries.X ^ 4) =
      (PowerSeries.mk fun n => (OMA.A084391Proof.c n : ℤ)) - PowerSeries.C 6 *
        (PowerSeries.X ^ 4 * PowerSeries.mk fun n => (OMA.A084391Proof.c n : ℤ)) := by ring
  have hR : (-(PowerSeries.X * (PowerSeries.C (6 : ℤ) * PowerSeries.X ^ 6
      - PowerSeries.C 6 * PowerSeries.X ^ 5 - PowerSeries.C 4 * PowerSeries.X ^ 3
      - PowerSeries.C 3 * PowerSeries.X ^ 2 - PowerSeries.C 2 * PowerSeries.X - 1)) : PowerSeries ℤ) =
      PowerSeries.X ^ 1 + PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C 3 * PowerSeries.X ^ 3
        + PowerSeries.C 4 * PowerSeries.X ^ 4 + PowerSeries.C 6 * PowerSeries.X ^ 6
        - PowerSeries.C 6 * PowerSeries.X ^ 7 := by ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp [OMA.A084391Proof.c]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    have e : k + 9 - 4 = k + 5 := by omega
    have hc : OMA.A084391Proof.c (k + 9) = 6 * OMA.A084391Proof.c (k + 5) := rfl
    rw [e, hc]
    have c1 : ¬ (k + 9 = 1) := by omega
    have c2 : ¬ (k + 9 = 2) := by omega
    have c3 : ¬ (k + 9 = 3) := by omega
    have c4 : ¬ (k + 9 = 4) := by omega
    have c6 : ¬ (k + 9 = 6) := by omega
    have c7 : ¬ (k + 9 = 7) := by omega
    have c8 : (4 ≤ k + 9) := by omega
    rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c6, if_neg c7, if_pos c8]
    push_cast
    ring
