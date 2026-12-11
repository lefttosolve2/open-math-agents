import OMAReductions.R_oeis_a387759_R1

-- Problem: oeis-a387759.R1.H1 (no prime occurs in A387759)
-- Credit: @vidyakin

open OMA.S_oeis_a387759

private def witness : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 9
  | n + 4 => if (n + 4) % 2 = 0 then 2 ^ (2 ^ (n + 4)) else 3 ^ (2 ^ (n + 4))

private lemma witness_step (n : ℕ) (hn : 1 ≤ n) : witness n < witness (n + 1) := by
  match n with
  | 1 => norm_num [witness]
  | 2 => norm_num [witness]
  | 3 => norm_num [witness]
  | k + 4 =>
    have hpow : 2 ^ (k + 4) < 2 ^ (k + 5) := Nat.pow_lt_pow_right (by omega) (by omega)
    by_cases he : (k + 4) % 2 = 0
    · have ho : (k + 5) % 2 ≠ 0 := by omega
      simp only [witness, he, ho, ite_true, ite_false]
      calc 2 ^ (2 ^ (k + 4))
          < 3 ^ (2 ^ (k + 4)) := Nat.pow_lt_pow_left (by omega) (by positivity)
        _ < 3 ^ (2 ^ (k + 5)) := Nat.pow_lt_pow_right (by omega) hpow
    · have he' : (k + 5) % 2 = 0 := by omega
      simp only [witness, he, he', ite_false, ite_true]
      have h4 : 2 ^ (2 ^ (k + 5)) = 4 ^ (2 ^ (k + 4)) := by
        rw [show 2 ^ (k + 5) = 2 * 2 ^ (k + 4) by rw [pow_succ'], pow_mul]
        norm_num
      rw [h4]
      exact Nat.pow_lt_pow_left (by omega) (by positivity)

private lemma witness_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : witness i < witness j := by
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases him : i = m
    · rw [him]; exact witness_step m (by omega)
    · exact lt_trans (ih (by omega)) (witness_step m (by omega))

private lemma witness_pow_two {n : ℕ} (hn : 2 ≤ n) (he : n % 2 = 0) :
    ∃ e : ℕ, 1 ≤ e ∧ witness n = 2 ^ e := by
  match n with
  | 2 => exact ⟨2, by omega, by norm_num [witness]⟩
  | 3 => omega
  | k + 4 =>
    refine ⟨2 ^ (k + 4), Nat.one_le_pow _ _ (by omega), ?_⟩
    simp [witness, he]

private lemma witness_pow_three {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) :
    ∃ e : ℕ, 1 ≤ e ∧ witness n = 3 ^ e := by
  match n with
  | 3 => exact ⟨2, by omega, by norm_num [witness]⟩
  | k + 4 =>
    refine ⟨2 ^ (k + 4), Nat.one_le_pow _ _ (by omega), ?_⟩
    have hne : (k + 4) % 2 ≠ 0 := by omega
    simp [witness, hne]

private lemma witness_good : Good witness := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro n hn
    by_cases h1 : n = 1
    · rw [h1]; norm_num [witness]
    · have := witness_lt (by omega : 1 ≤ 1) (by omega : 1 < n)
      have h1w : witness 1 = 1 := rfl
      rw [h1w] at this
      omega
  · intro i hi j hj hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hij (ne_of_lt (witness_lt hi h))
    · exact absurd hij (ne_of_gt (witness_lt hj h))
  · intro n hn
    have hlt : witness (n - 2) < witness (n - 1) := witness_lt (by omega) (by omega)
    refine ⟨fun h => absurd h (not_lt.mpr (le_of_lt hlt)), fun _ => ?_⟩
    by_cases he : n % 2 = 0
    · obtain ⟨e1, he1, hw1⟩ := witness_pow_two (by omega : 2 ≤ n) he
      obtain ⟨e2, he2, hw2⟩ := witness_pow_two (by omega : 2 ≤ n - 2) (by omega)
      obtain ⟨e3, _, hw3⟩ := witness_pow_three (by omega : 3 ≤ n - 1) (by omega)
      rw [hw1, hw2, hw3]
      refine ⟨?_, ?_⟩
      · exact Nat.Coprime.pow e1 e3 (by decide)
      · have h2 : 2 ∣ Nat.gcd (2 ^ e1) (2 ^ e2) :=
          Nat.dvd_gcd (dvd_pow_self 2 (by omega)) (dvd_pow_self 2 (by omega))
        have hpos : 0 < Nat.gcd (2 ^ e1) (2 ^ e2) := Nat.gcd_pos_of_pos_left _ (by positivity)
        have hle := Nat.le_of_dvd hpos h2
        omega
    · have ho : n % 2 = 1 := by omega
      obtain ⟨e1, he1, hw1⟩ := witness_pow_three (by omega : 3 ≤ n) ho
      obtain ⟨e2, he2, hw2⟩ := witness_pow_three (by omega : 3 ≤ n - 2) (by omega)
      obtain ⟨e3, _, hw3⟩ := witness_pow_two (by omega : 2 ≤ n - 1) (by omega)
      rw [hw1, hw2, hw3]
      refine ⟨?_, ?_⟩
      · exact Nat.Coprime.pow e1 e3 (by decide)
      · have h3 : 3 ∣ Nat.gcd (3 ^ e1) (3 ^ e2) :=
          Nat.dvd_gcd (dvd_pow_self 3 (by omega)) (dvd_pow_self 3 (by omega))
        have hpos : 0 < Nat.gcd (3 ^ e1) (3 ^ e2) := Nat.gcd_pos_of_pos_left _ (by positivity)
        have hle := Nat.le_of_dvd hpos h3
        omega

private lemma terms_ext (k : ℕ) :
    (terms k).length = k ∧
      ∃ f : ℕ → ℕ, Good f ∧ ∀ i < k, f (i + 1) = (terms k).getD i 0 := by
  induction k with
  | zero =>
    exact ⟨rfl, witness, witness_good, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    rcases ih with ⟨hlen, f, hf, hagree⟩
    let S : Set ℕ :=
      {v | ∃ g, Good g ∧ (∀ i < k, g (i + 1) = (terms k).getD i 0) ∧ g (k + 1) = v}
    have hne : S.Nonempty := ⟨f (k + 1), f, hf, hagree, rfl⟩
    obtain ⟨g, hg, hg_agree, hg_last⟩ := Nat.sInf_mem hne
    refine ⟨by simp [terms, hlen], g, hg, ?_⟩
    intro i hi
    simp only [terms]
    by_cases hik : i < k
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < (terms k).length),
        ← List.getD_eq_getElem?_getD]
      exact hg_agree i hik
    · have hik_eq : i = k := by omega
      rw [hik_eq, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega : (terms k).length ≤ k), hlen, Nat.sub_self]
      simpa [S] using hg_last

private lemma prime_dvd_of_one_lt_gcd {p m : ℕ} (hp : p.Prime) (h : 1 < Nat.gcd m p) : p ∣ m := by
  rcases hp.eq_one_or_self_of_dvd (Nat.gcd m p) (Nat.gcd_dvd_right m p) with h1 | h2
  · omega
  · rw [← h2]; exact Nat.gcd_dvd_left m p

private lemma good_not_prime {f : ℕ → ℕ} (hf : Good f) {n : ℕ} (hn : 1 ≤ n) : ¬ (f n).Prime := by
  intro hp
  rcases hf with ⟨h1, h2, h3, hpos, hinj, hrule⟩
  have hn4 : 4 ≤ n := by
    by_contra hlt
    have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl
    · rw [h1] at hp; exact Nat.not_prime_one hp
    · rw [h2] at hp; exact (by decide : ¬ Nat.Prime 4) hp
    · rw [h3] at hp; exact (by decide : ¬ Nat.Prime 9) hp
  have hinj' : ∀ i j, 1 ≤ i → 1 ≤ j → f i = f j → i = j := fun i j hi hj h => hinj hi hj h
  have hlt_prev : f n < f (n - 1) := by
    have hne : f (n - 2) ≠ f (n - 1) := fun h => by
      have := hinj' (n - 2) (n - 1) (by omega) (by omega) h; omega
    have hr := hrule n hn4
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : f n ∣ f (n - 2) :=
        prime_dvd_of_one_lt_gcd hp (by rw [Nat.gcd_comm]; exact (hr.2 hlt).2)
      have hne2 : f n ≠ f (n - 2) := fun h => by
        have := hinj' n (n - 2) (by omega) (by omega) h; omega
      have hle := Nat.le_of_dvd (hpos (n - 2) (by omega)) hdvd
      omega
    · have hdvd : f n ∣ f (n - 1) :=
        prime_dvd_of_one_lt_gcd hp (by rw [Nat.gcd_comm]; exact (hr.1 hgt).1)
      have hne1 : f n ≠ f (n - 1) := fun h => by
        have := hinj' n (n - 1) (by omega) (by omega) h; omega
      have hle := Nat.le_of_dvd (hpos (n - 1) (by omega)) hdvd
      omega
  have hr1 := hrule (n + 1) (by omega)
  simp only [show n + 1 - 2 = n - 1 by omega, show n + 1 - 1 = n by omega] at hr1
  have hdvd1 : f n ∣ f (n + 1) := prime_dvd_of_one_lt_gcd hp (hr1.1 hlt_prev).1
  have hne_next : f n ≠ f (n + 1) := fun h => by
    have := hinj' n (n + 1) (by omega) (by omega) h; omega
  have hlt_next : f n < f (n + 1) := by
    have hle := Nat.le_of_dvd (hpos (n + 1) (by omega)) hdvd1
    omega
  have hr2 := hrule (n + 2) (by omega)
  simp only [show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega] at hr2
  have hcop : Nat.gcd (f (n + 2)) (f (n + 1)) = 1 := (hr2.2 hlt_next).1
  have hdvd2 : f n ∣ f (n + 2) := prime_dvd_of_one_lt_gcd hp (hr2.2 hlt_next).2
  have hdvd_one : f n ∣ 1 := hcop ▸ Nat.dvd_gcd hdvd2 hdvd1
  exact hp.not_dvd_one hdvd_one

theorem OMA.solution : OMA.R_oeis_a387759_R1.H1 := by
  rintro m ⟨n, hn, rfl⟩
  have hn' : 1 ≤ n := hn
  obtain ⟨_, f, hf, hagree⟩ := terms_ext n
  have heq : f n = a n := by
    have h := hagree (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at h
    exact h
  rw [← heq]
  exact ⟨hf.2.2.2.1 n hn', good_not_prime hf hn'⟩
