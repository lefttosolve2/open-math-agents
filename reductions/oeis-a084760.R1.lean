import OMAStatements.S_oeis_a084760

namespace OMA.R_oeis_a084760_R1

open OMA.S_oeis_a084760
open Filter

/-- Every finite set of used gaps leaves an eligible prime above the current term. -/
private theorem next_nonempty (x : ℕ) (used : Finset ℕ) :
    {m : ℕ | x < m ∧ Squarefree m ∧ m - x ∉ used}.Nonempty := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (x + used.sup id + 1)
  refine ⟨p, by omega, hprime.squarefree, fun h => ?_⟩
  have := Finset.le_sup (f := id) h
  simp only [id_eq] at this
  omega

/-- The greedy rule defines a sequence at every positive index. -/
theorem exists_greedy : ∃ a : ℕ → ℕ, IsGreedy a := by
  let step (s : ℕ × Finset ℕ) : ℕ × Finset ℕ :=
    let m := sInf {m : ℕ | s.1 < m ∧ Squarefree m ∧ m - s.1 ∉ s.2}
    (m, insert (m - s.1) s.2)
  let state : ℕ → ℕ × Finset ℕ := Nat.rec (2, ∅) fun _ s => step s
  let a (n : ℕ) := (state (n - 1)).1
  have a_succ (n : ℕ) : a (n + 1) = (state n).1 := by simp [a]
  have hrec (n : ℕ) : (state (n + 1)).2 =
      insert (a (n + 2) - a (n + 1)) (state n).2 := by
    rw [show n + 2 = (n + 1) + 1 by omega, a_succ, a_succ]
  have hused (n : ℕ) : (state n).2 = usedDiffs a (n + 1) := by
    induction n with
    | zero => simp [state, usedDiffs]
    | succ n ih =>
      have hrange : Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hrec, ih]
      simp only [usedDiffs, hrange, Finset.image_insert]
      rw [show n + (1 + 1) - 1 = n + 1 by omega]
  refine ⟨a, rfl, fun n hn => ?_⟩
  have hn' : n - 1 + 1 = n := by omega
  have hu := hused (n - 1)
  rw [hn'] at hu
  let cand : Set ℕ := {m | (state (n - 1)).1 < m ∧ Squarefree m ∧
    m - (state (n - 1)).1 ∉ (state (n - 1)).2}
  have hex : cand.Nonempty := next_nonempty _ _
  have hnext : a (n + 1) = sInf cand := by
    rw [a_succ, ← hn']
  have hequiv (m : ℕ) : eligible a n m ↔ m ∈ cand := by
    change a n < m ∧ Squarefree m ∧ m - a n ∉ usedDiffs a n ↔ _
    rw [← hu]
    rfl
  exact ⟨(hequiv _).mpr (hnext ▸ Nat.sInf_mem hex), fun m hm =>
    hnext.symm ▸ Nat.sInf_le ((hequiv _).mp hm)⟩

/-- Any two greedy sequences agree at every positive index. -/
theorem greedy_unique {a b : ℕ → ℕ} (ha : IsGreedy a) (hb : IsGreedy b) :
    ∀ n : ℕ, 1 ≤ n → a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases he : n = 1
    · simpa [he] using ha.1.trans hb.1.symm
    let j := n - 1
    have hj : 1 ≤ j := by omega
    have hjn : j + 1 = n := by omega
    have hab := ih j (by omega) hj
    have hu : usedDiffs a j = usedDiffs b j := by
      unfold usedDiffs
      apply Finset.image_congr
      intro k hk
      change k ∈ Finset.Icc 2 j at hk
      rw [Finset.mem_Icc] at hk
      change a k - a (k - 1) = b k - b (k - 1)
      rw [ih k (by omega) (by omega), ih (k - 1) (by omega) (by omega)]
    have helig (m : ℕ) : eligible a j m ↔ eligible b j m := by simp [eligible, hab, hu]
    rw [← hjn]
    exact le_antisymm ((ha.2 j hj).2 _ ((helig _).mpr (hb.2 j hj).1))
      ((hb.2 j hj).2 _ ((helig _).mp (ha.2 j hj).1))

/-- A finite arithmetic certificate determines the next greedy term. -/
private theorem determine_next {a : ℕ → ℕ} (ha : IsGreedy a) {n m : ℕ} (hn : 1 ≤ n)
    (hm : eligible a n m)
    (hbetween : ∀ j, a n < j → j < m → ¬ eligible a n j) : a (n + 1) = m := by
  have hle := (ha.2 n hn).2 m hm
  have helig := (ha.2 n hn).1
  by_contra! hne
  exact hbetween _ helig.1 (lt_of_le_of_ne hle hne) helig

/-- The first five differences are 1, 2, 5, 3 and 4. -/
theorem first_terms {a : ℕ → ℕ} (ha : IsGreedy a) :
    a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 5 ∧ a 4 = 10 ∧ a 5 = 13 ∧ a 6 = 17 := by
  have h1 := ha.1
  have u1 : usedDiffs a 1 = ∅ := by simp [usedDiffs]
  have h2 : a 2 = 3 := determine_next ha (n := 1) (by decide)
    (by simp [eligible, h1, u1, Nat.prime_three.squarefree]) (by intro j hj hj'; omega)
  have u2 : usedDiffs a 2 = {1} := by
    rw [usedDiffs, show Finset.Icc (2 : ℕ) 2 = {2} by decide]
    simp [h1, h2]
  have h3 : a 3 = 5 := determine_next ha (n := 2) (by decide)
    (by simp [eligible, h2, u2, Nat.prime_five.squarefree]) (by
      intro j hj hj'
      have : j = 4 := by omega
      subst j
      simp [eligible, h2, u2])
  have u3 : usedDiffs a 3 = {1, 2} := by
    rw [usedDiffs, show Finset.Icc (2 : ℕ) 3 = {2, 3} by decide]
    simp [h1, h2, h3]
  have hsq10 : Squarefree (10 : ℕ) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 2 5)).mpr
      ⟨Nat.prime_two.squarefree, Nat.prime_five.squarefree⟩
  have height : ¬ Squarefree (8 : ℕ) := fun h =>
    (Nat.squarefree_iff_prime_squarefree.mp h) 2 Nat.prime_two (by decide)
  have hnine : ¬ Squarefree (9 : ℕ) := fun h =>
    (Nat.squarefree_iff_prime_squarefree.mp h) 3 Nat.prime_three (by decide)
  have h4 : a 4 = 10 := determine_next ha (n := 3) (by decide)
    (by simp [eligible, h3, u3, hsq10]) (by
      intro j hj hj'
      rw [h3] at hj
      interval_cases j <;> simp [eligible, h3, u3, height, hnine])
  have u4 : usedDiffs a 4 = {1, 2, 5} := by
    rw [usedDiffs, show Finset.Icc (2 : ℕ) 4 = {2, 3, 4} by decide]
    simp [h1, h2, h3, h4]
  have h5 : a 5 = 13 := determine_next ha (n := 4) (by decide)
    (by simp [eligible, h4, u4, (by decide : Nat.Prime 13).squarefree]) (by
      intro j hj hj'
      rw [h4] at hj
      interval_cases j <;> simp [eligible, h4, u4])
  have u5 : usedDiffs a 5 = {1, 2, 5, 3} := by
    rw [usedDiffs, show Finset.Icc (2 : ℕ) 5 = {2, 3, 4, 5} by decide]
    simp [h1, h2, h3, h4, h5]
  have h6 : a 6 = 17 := determine_next ha (n := 5) (by decide)
    (by simp [eligible, h5, u5, (by decide : Nat.Prime 17).squarefree]) (by
      intro j hj hj'
      rw [h5] at hj
      interval_cases j <;> simp [eligible, h5, u5])
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem early_gaps {a : ℕ → ℕ} (ha : IsGreedy a) {r : ℕ} (hr : 0 < r) (hr5 : r ≤ 5) :
    ∃ k : ℕ, 2 ≤ k ∧ a k - a (k - 1) = r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := first_terms ha
  interval_cases r
  · exact ⟨2, by decide, by simp [h1, h2]⟩
  · exact ⟨3, by decide, by simp [h2, h3]⟩
  · exact ⟨5, by decide, by simp [h4, h5]⟩
  · exact ⟨6, by decide, by simp [h5, h6]⟩
  · exact ⟨4, by decide, by simp [h3, h4]⟩

/-- The successive positive gaps are distinct and eventually exceed every fixed bound. -/
theorem gaps_tend_to_infinity {a : ℕ → ℕ} (ha : IsGreedy a) :
    Tendsto (fun n => a (n + 2) - a (n + 1)) atTop atTop := by
  have hinj : Function.Injective fun n : ℕ => a (n + 2) - a (n + 1) := by
    intro i j he
    change a (i + 2) - a (i + 1) = a (j + 2) - a (j + 1) at he
    have hno {i j : ℕ} (hij : i < j)
        (he : a (i + 2) - a (i + 1) = a (j + 2) - a (j + 1)) : False := by
      have hu := (ha.2 (j + 1) (by omega)).1.2.2
      apply hu
      rw [← he]
      exact Finset.mem_image.mpr ⟨i + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
    rcases lt_trichotomy i j with h | h | h
    · exact (hno h he).elim
    · exact h
    · exact (hno h he.symm).elim
  exact hinj.nat_tendsto_atTop

/-- Every permanently missing gap eventually gives a nonsquarefree translate. -/
theorem missing_shift_blocked {a : ℕ → ℕ} (ha : IsGreedy a) {r : ℕ} (hr : 0 < r)
    (hm : ∀ k ≥ 2, a k - a (k - 1) ≠ r) :
    ∃ B : ℕ, ∀ n ≥ B, 1 ≤ n → ¬ Squarefree (a n + r) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp (gaps_tend_to_infinity ha)) (r + 1))
  refine ⟨N + 1, fun n hn hn1 hsq => ?_⟩
  have hbig := hN (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at hbig
  have hfresh : r ∉ usedDiffs a n := by
    intro h
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp h
    exact hm k (Finset.mem_Icc.mp hk).1 heq
  have hle := (ha.2 n hn1).2 (a n + r) ⟨by omega, hsq, by simpa using hfresh⟩
  omega

private theorem endpoint_squarefree {a : ℕ → ℕ} (ha : IsGreedy a) {n : ℕ} (hn : 1 ≤ n) :
    Squarefree (a n) := by
  by_cases h : n = 1
  · rw [h, ha.1]
    exact Nat.prime_two.squarefree
  · simpa only [show n - 1 + 1 = n by omega] using (ha.2 (n - 1) (by omega)).1.2.1

/-- Shifts by a multiple of four cannot introduce divisibility by four. -/
theorem four_cannot_block {a : ℕ → ℕ} (ha : IsGreedy a) {n r : ℕ} (hn : 1 ≤ n) (hr : 4 ∣ r) :
    ¬ 4 ∣ a n + r := by
  intro hd
  have h := (Nat.squarefree_iff_prime_squarefree.mp (endpoint_squarefree ha hn)) 2 Nat.prime_two
  exact h ((Nat.dvd_add_iff_left hr).mpr hd)

/-- A missing shift divisible by four must eventually be obstructed by odd prime squares. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ r > 5, 4 ∣ r →
  (∀ k ≥ 2, a k - a (k - 1) ≠ r) → ∀ B, ∃ n ≥ B, 1 ≤ n ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p * p ∣ a n + r

/-- For a missing shift in another residue class, ask for late endpoints outside the
forbidden class modulo four that also avoid all odd prime squares. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ r > 5, ¬ 4 ∣ r →
  (∀ k ≥ 2, a k - a (k - 1) ≠ r) → ∀ B, ∃ n ≥ B, 1 ≤ n ∧ ¬ 4 ∣ a n + r ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p * p ∣ a n + r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084760.main := by
  intro h₁ h₂
  obtain ⟨a, ha⟩ := exists_greedy
  refine ⟨a, ha, fun r hr => ?_⟩
  by_cases hr5 : r ≤ 5
  · exact early_gaps ha hr hr5
  by_contra! hm
  obtain ⟨B, hB⟩ := missing_shift_blocked ha hr hm
  have hl : ∃ n ≥ B, 1 ≤ n ∧ ¬ 4 ∣ a n + r ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p * p ∣ a n + r := by
    by_cases h4 : 4 ∣ r
    · obtain ⟨n, hn, hn1, hodd⟩ := h₁ a ha r (by omega) h4 hm B
      exact ⟨n, hn, hn1, four_cannot_block ha hn1 h4, hodd⟩
    · exact h₂ a ha r (by omega) h4 hm B
  obtain ⟨n, hn, hn1, h4, hodd⟩ := hl
  apply hB n hn hn1
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp
  by_cases he : p = 2
  · subst p
    exact h4
  · exact hodd p hp he

/-- The obstruction conditions are also necessary, since the greedy sequence is unique. -/
theorem target_iff_obstructions : (type_of% @OMA.S_oeis_a084760.main) ↔ H1 ∧ H2 := by
  refine ⟨fun ⟨a, ha, hhit⟩ => ?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  have hit {b : ℕ → ℕ} (hb : IsGreedy b) {r : ℕ} (hr : 0 < r)
      (hm : ∀ k ≥ 2, b k - b (k - 1) ≠ r) : False := by
    obtain ⟨k, hk, he⟩ := hhit r hr
    have hagree := greedy_unique ha hb
    rw [hagree k (by omega), hagree (k - 1) (by omega)] at he
    exact hm k hk he
  constructor
  · intro b hb r hr _ hm
    exact (hit hb (by omega) hm).elim
  · intro b hb r hr _ hm
    exact (hit hb (by omega) hm).elim

end OMA.R_oeis_a084760_R1
