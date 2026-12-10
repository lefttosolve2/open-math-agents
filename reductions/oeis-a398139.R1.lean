import OMAStatements.S_oeis_a398139

-- Reduction oeis-a398139.R1 of oeis-a398139.
-- Credit: @para1lel
-- The prior search by @PianothShaveck motivates sieving by a missing prime.

namespace OMA.R_oeis_a398139_R1

open OMA.S_oeis_a398139

private theorem factors_lt_of_missing {n p x : ℕ} (hpc : PC n)
    (hp : p.Prime) (hmiss : ¬ p ∣ n) (hx : x ∣ n) :
    ∀ q : ℕ, q.Prime → q ∣ x → q < p := by
  intro q hq hd
  by_contra! hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact hmiss (hd.trans hx)
  · exact hmiss (hpc q p hq hp hlt (hd.trans hx))

private theorem product_dvd_power {d : ℕ} (l : List ℕ)
    (h : ∀ a ∈ l, a ∣ d) : l.prod ∣ d ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_dvd_mul (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

private theorem pow_length_le_product (l : List ℕ) (h : ∀ a ∈ l, 2 ≤ a) :
    2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

private theorem dvd_power_of_small_factors {x d e : ℕ} (hx : 0 < x) (hbound : x < 2 ^ e)
    (h : ∀ q : ℕ, q.Prime → q ∣ x → q ∣ d) : x ∣ d ^ e := by
  let l := x.primeFactorsList
  have hprod : l.prod = x := Nat.prod_primeFactorsList hx.ne'
  have hlen : l.length ≤ e := by
    have hlo : 2 ^ l.length ≤ x := hprod ▸ pow_length_le_product l
      (fun _ hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
    by_contra! hbad
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) hbad.le).trans hlo)) hbound
  have hd : l.prod ∣ d ^ l.length := product_dvd_power l
    (fun q hq => h q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq))
  exact hprod ▸ hd.trans (Nat.pow_dvd_pow d hlen)

private theorem five_dvd {m : ℕ} (hm : 2 < m) (hpc : PC (m * (m + 1) * (m + 2))) :
    5 ∣ m * (m + 1) * (m + 2) := by
  by_contra hmiss
  have hsmall {x : ℕ} (hx : x ∣ m * (m + 1) * (m + 2)) {p : ℕ}
      (hp : p.Prime) (hd : p ∣ x) : p = 2 ∨ p = 3 := by
    have hlt := factors_lt_of_missing hpc (by decide : Nat.Prime 5) hmiss hx p hp hd
    have hne : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
    have := hp.two_le
    omega
  have hm₀ : m ∣ m * (m + 1) * (m + 2) := dvd_mul_of_dvd_left (dvd_mul_right m _) _
  have hm₁ : m + 1 ∣ m * (m + 1) * (m + 2) := dvd_mul_of_dvd_left (dvd_mul_left _ m) _
  have hm₂ : m + 2 ∣ m * (m + 1) * (m + 2) := dvd_mul_left _ _
  have hone {x : ℕ} (hx : 1 < x) (hd : x ∣ m * (m + 1) * (m + 2)) :
      x % 2 = 0 ∨ x % 3 = 0 := by
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
    rcases hsmall hd hp hpx with rfl | rfl
    · exact Or.inl (Nat.mod_eq_zero_of_dvd hpx)
    · exact Or.inr (Nat.mod_eq_zero_of_dvd hpx)
  have h0 := hone (by omega) hm₀
  have h1 := hone (by omega) hm₁
  have h2 := hone (by omega) hm₂
  have hfour {x : ℕ} (hx : 2 < x) (hd : x ∣ m * (m + 1) * (m + 2))
      (he : x % 2 = 0) (h₃ : x % 3 ≠ 0) : x % 4 = 0 := by
    have hx2 : x / 2 * 2 = x := by omega
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (by omega : x / 2 ≠ 1)
    have hd' : p ∣ x := hx2 ▸ dvd_mul_of_dvd_left hpx 2
    rcases hsmall hd hp hd' with rfl | rfl
    · have hh := Nat.mod_eq_zero_of_dvd hpx
      omega
    · exact (h₃ (Nat.mod_eq_zero_of_dvd hd')).elim
  have hmod₀ := hfour hm hm₀ (by omega) (by omega)
  have hmod₂ := hfour (by omega) hm₂ (by omega) (by omega)
  omega

private def sieveRows : List (ℕ × ℕ) :=
  [(5, 6), (7, 30), (11, 210), (13, 2310), (17, 30030), (19, 510510),
    (23, 9699690), (29, 223092870), (31, 6469693230), (37, 200560490130)]

private theorem sieve_rows_valid : sieveRows.all (fun (p, d) =>
    decide (p.Prime ∧ ∀ r : Fin p, r.val.Prime → r.val ∣ d)) = true := by
  decide +kernel

private def excluded (m : ℕ) : Bool :=
  sieveRows.any (fun (p, d) => 0 < m % p && m % p < p - 2 &&
    let D := d ^ 21
    (D % m != 0 || D % (m + 1) != 0 || D % (m + 2) != 0))

private theorem excluded_sound {m : ℕ} (hm : 0 < m) (hbound : m + 2 < 2 ^ 21)
    (he : excluded m = true) : ¬ PC (m * (m + 1) * (m + 2)) := by
  intro hpc
  obtain ⟨⟨p, d⟩, hrow, hr⟩ := List.any_eq_true.mp he
  have hv := List.all_eq_true.mp sieve_rows_valid _ hrow
  obtain ⟨hp, hpr⟩ := of_decide_eq_true hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at hr
  obtain ⟨⟨hmod, hmod'⟩, hd⟩ := hr
  have hmiss : ¬ p ∣ m * (m + 1) * (m + 2) := by
    intro hdvd
    rcases (hp.dvd_mul.mp hdvd).elim (fun h => (hp.dvd_mul.mp h).elim Or.inl (Or.inr ∘ Or.inl))
      (Or.inr ∘ Or.inr) with h | h | h
    · exact (Nat.ne_of_gt hmod) (Nat.mod_eq_zero_of_dvd h)
    · have hz := Nat.mod_eq_zero_of_dvd h
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mod_eq_of_lt (by omega : m % p + 1 < p)] at hz
      omega
    · have hz := Nat.mod_eq_zero_of_dvd h
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < p), Nat.mod_eq_of_lt (by omega : m % p + 2 < p)] at hz
      omega
  have hdiv {x : ℕ} (hpos : 0 < x) (hcap : x < 2 ^ 21)
      (hx : x ∣ m * (m + 1) * (m + 2)) : x ∣ d ^ 21 := by
    apply dvd_power_of_small_factors hpos hcap
    intro q hq hqx
    exact hpr ⟨q, factors_lt_of_missing hpc hp hmiss hx q hq hqx⟩ hq
  have h0 := Nat.mod_eq_zero_of_dvd
    (hdiv hm (by omega) (dvd_mul_of_dvd_left (dvd_mul_right m _) _))
  have h1 := Nat.mod_eq_zero_of_dvd
    (hdiv (show 0 < m + 1 by omega) (by omega) (dvd_mul_of_dvd_left (dvd_mul_left _ m) _))
  have h2 := Nat.mod_eq_zero_of_dvd
    (hdiv (show 0 < m + 2 by omega) hbound (dvd_mul_left _ _))
  simp [h0, h1, h2] at hd

private def noCandidate (m : ℕ) : Bool := m ≤ 440 || excluded m

private def scan (start : ℕ) : ℕ → Bool
  | 0 => noCandidate start
  | k + 1 => scan start k && scan (start + 2 ^ k) k

private theorem scan_sound {start k m : ℕ} (hs : scan start k = true)
    (hl : start ≤ m) (hh : m < start + 2 ^ k) : noCandidate m = true := by
  induction k generalizing start with
  | zero =>
    simp only [pow_zero] at hh
    obtain rfl : start = m := by omega
    exact hs
  | succ k ih =>
    change (scan start k && scan (start + 2 ^ k) k) = true at hs
    obtain ⟨ha, hb⟩ : scan start k = true ∧ scan (start + 2 ^ k) k = true := by
      simpa only [Bool.and_eq_true] using hs
    by_cases h : m < start + 2 ^ k
    · exact ih ha hl h
    · rw [pow_succ, Nat.mul_two] at hh
      exact ih hb (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem scan_prefix : scan 0 16 = true := by
  decide +kernel

/-- The conjecture holds throughout the certified finite prefix. -/
theorem bounded {m : ℕ} (hm : 0 < m) (hcap : m < 65536)
    (hpc : PC (m * (m + 1) * (m + 2))) : m ≤ 440 := by
  have h := scan_sound scan_prefix (Nat.zero_le _) hcap
  change (decide (m ≤ 440) || excluded m) = true at h
  have hd : m ≤ 440 ∨ excluded m = true := by simpa only [Bool.or_eq_true, decide_eq_true_eq] using h
  rcases hd with h | h
  · exact h
  · exact (excluded_sound hm (by omega) h hpc).elim

/-- Exclude large triples composed entirely of the primes 2, 3 and 5. -/
def H1 : Prop := ∀ m : ℕ, 65536 ≤ m → 5 ∣ m * (m + 1) * (m + 2) →
  (∀ q : ℕ, q.Prime → q ∣ m * (m + 1) * (m + 2) → q ≤ 5) → False

/-- Exclude the remaining large triples, whose product is divisible by 35. -/
def H2 : Prop := ∀ m : ℕ, 65536 ≤ m → 5 ∣ m * (m + 1) * (m + 2) →
  7 ∣ m * (m + 1) * (m + 2) → PC (m * (m + 1) * (m + 2)) → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398139.main := by
  intro h1 h2 m hm hpc
  by_cases hsmall : m < 65536
  · exact bounded hm hsmall hpc
  have hlarge : 65536 ≤ m := by omega
  have h5 := five_dvd (by omega : 2 < m) hpc
  by_cases h7 : 7 ∣ m * (m + 1) * (m + 2)
  · exact (h2 m hlarge h5 h7 hpc).elim
  · refine (h1 m hlarge h5 (fun q hq hqd => ?_)).elim
    have hlt := factors_lt_of_missing hpc (by decide : Nat.Prime 7) h7 dvd_rfl q hq hqd
    have hne : q ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hq
    omega

end OMA.R_oeis_a398139_R1
