import OMAReductions.R_oeis_a225868_R1

/-
The finite-divisor counting argument follows the merged main file
reductions/oeis-a225868.R1.lean in lefttosolve2/open-math-agents.
Source license: Apache-2.0.
-/

private theorem classify_few_divisors (n : ℕ) (hn : 1 < n)
    (hno : ∀ a b c d : ℕ, 1 < a → a < b → b < c → c < d →
      a ∣ n → b ∣ n → c ∣ n → d ∣ n → False) :
    n.Prime ∨ n.primeFactorsList.length = 2 ∨
      ∃ p : ℕ, p.Prime ∧ n = p ^ 3 := by
  by_cases hnp : n.Prime
  · exact Or.inl hnp
  let p := n.minFac
  let a := n / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 : 2 ≤ p := hp.two_le
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hnfac : n = p * a := (Nat.mul_div_cancel' hpd).symm
  have hpa : p ≤ a := Nat.minFac_le_div (by omega) hnp
  have ha2 : 2 ≤ a := by omega
  by_cases hap : a.Prime
  · right
    left
    rw [hnfac]
    have hl := (Nat.perm_primeFactorsList_mul hp.ne_zero hap.ne_zero).length_eq
    simpa [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hap] using hl
  let q := a.minFac
  let b := a / q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hq2 : 2 ≤ q := hq.two_le
  have haFac : a = q * b := (Nat.mul_div_cancel' (Nat.minFac_dvd a)).symm
  have hqb : q ≤ b := Nat.minFac_le_div (by omega) hap
  have hb2 : 2 ≤ b := by omega
  have had : a ∣ n := ⟨p, by rw [hnfac]; ring⟩
  have hqd : q ∣ n := (Nat.minFac_dvd a).trans had
  have hbd : b ∣ n := ⟨p * q, by rw [hnfac, haFac]; ring⟩
  have hpq : p ≤ q := Nat.minFac_le_of_dvd hq2 hqd
  have hqa : q < a := by
    rw [haFac]
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < b by omega) hq.pos
  have hba : b < a := by
    rw [haFac]
    simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt (show 0 < b by omega)
  have han : a < n := by
    rw [hnfac]
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (show 0 < a by omega)
  by_cases hpqeq : p = q
  · by_cases hpbeq : p = b
    · right
      right
      refine ⟨p, hp, ?_⟩
      rw [hnfac, haFac, ← hpqeq, ← hpbeq]
      ring
    · exact False.elim (hno p b a n hp.one_lt (by omega) hba han
        hpd hbd had (dvd_refl n))
  · exact False.elim (hno p q a n hp.one_lt (by omega) hqa han
      hpd hqd had (dvd_refl n))


open OMA.S_oeis_a225868

theorem OMA.solution : OMA.R_oeis_a225868_R1.H1 := by
  intro m hm hp
  have hm6 : 6 ≤ m := by
    by_contra hsmall
    have hempty : Finset.Icc 2 ((m - 2) / 2) = ∅ := by
      apply Finset.Icc_eq_empty_of_lt
      omega
    change f m = 3 at hm
    simp [f, hempty] at hm
  have hm2 : m % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  apply classify_few_divisors (m + 2) (by omega)
  intro a b c d ha hab hbc hcd had hbd hcdv hdd
  let s : Finset ℕ := {a, b, c, d}
  have hs : s.card = 4 := by
    simp [s, ne_of_lt hab, ne_of_lt hbc, ne_of_lt hcd,
      ne_of_lt (hab.trans hbc), ne_of_lt (hbc.trans hcd),
      ne_of_lt ((hab.trans hbc).trans hcd)]
  have mem (j : ℕ) (hj : 1 < j) (hjd : j ∣ m + 2) :
      j ∈ (m + 2).divisors.filter (fun x => 1 < x ∧ 2 ∣ m + x) := by
    have hjodd : j % 2 = 1 := by
      by_contra hjodd
      have hdiv2 : 2 ∣ j := by omega
      have hdivn : 2 ∣ m + 2 := hdiv2.trans hjd
      omega
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hjd, by omega⟩, hj, by omega⟩
  have hsub : s ⊆ (m + 2).divisors.filter (fun x => 1 < x ∧ 2 ∣ m + x) := by
    intro j hj
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact mem _ ha had
    · exact mem _ (by omega) hbd
    · exact mem _ (by omega) hcdv
    · exact mem _ (by omega) hdd
  have hcnt : 4 ≤ cnt m 2 := hs ▸ Finset.card_le_card hsub
  have hk : 2 ∈ Finset.Icc 2 ((m - 2) / 2) := by simp; omega
  have hmax : cnt m 2 ≤ f m := Finset.le_sup (f := cnt m) hk
  change f m = 3 at hm
  omega
