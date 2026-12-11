import OMAStatements.S_oeis_a395477

namespace OMA.R_oeis_a395477_R1

open Finset OMA.S_oeis_a395477

private theorem prime_dvd_product {r p q : ℕ} (hr : r.Prime) (hp : p.Prime) (hq : q.Prime) :
    r ∣ p * q ↔ r = p ∨ r = q := by
  rw [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr hp, Nat.prime_dvd_prime_iff_eq hr hq]

private theorem semiprime_pos {n : ℕ} (hn : Semiprime n) : 0 < n := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hn
  exact Nat.mul_pos hp.pos hq.pos

private theorem prime_half_of_even {n : ℕ} (hn : Semiprime n) (he : n % 2 = 0) :
    (n / 2).Prime := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hn
  obtain hp2 | hq2 := (prime_dvd_product Nat.prime_two hp hq).mp
    (Nat.dvd_iff_mod_eq_zero.mpr he)
  · subst p
    simpa using hq
  · subst q
    simpa using hp

private theorem coprime_odd_total {r n : ℕ} (hr : r.Prime) (hn : n % 2 = 1)
    (hlt : 2 * r ≤ n) : (2 * r).Coprime (n - 2 * r) ↔ ¬ r ∣ n := by
  have htwo : (2 : ℕ).Coprime n := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega)
  rw [Nat.coprime_sub_self_right hlt, Nat.coprime_mul_iff_left,
    hr.coprime_iff_not_dvd, and_iff_right htwo]

private theorem odd_total_count {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : (p * q) % 2 = 1) : by
  classical
  exact partitionCount (p * q) = ((range (p * q / 2 + 1)).filter fun r =>
    r.Prime ∧ r ≠ p ∧ r ≠ q ∧ Semiprime (p * q - 2 * r)).card := by
  classical
  let n := p * q
  change n % 2 = 1 at hn
  let parts := (range (n / 2 + 1)).filter fun a =>
    Semiprime a ∧ Semiprime (n - a) ∧ a.Coprime (n - a)
  let halves := (range (n / 2 + 1)).filter fun r =>
    r.Prime ∧ r ≠ p ∧ r ≠ q ∧ Semiprime (n - 2 * r)
  change parts.card = halves.card
  have admissible {e : ℕ} (he : e % 2 = 0) (hel : e ≤ n) (hsem : Semiprime e)
      (hother : Semiprime (n - e)) (hcop : e.Coprime (n - e)) : e / 2 ∈ halves := by
    have hrepr : 2 * (e / 2) = e := by omega
    have hr := prime_half_of_even hsem he
    have hnd := (coprime_odd_total hr hn (show 2 * (e / 2) ≤ n by omega)).mp
      (by simpa only [hrepr] using hcop)
    rw [show n = p * q from rfl, prime_dvd_product hr hp hq] at hnd
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hr,
      fun h => hnd (Or.inl h), fun h => hnd (Or.inr h), by simpa only [hrepr] using hother⟩
  refine Finset.card_bij' (fun a _ => (if a % 2 = 0 then a else n - a) / 2)
    (fun r _ => min (2 * r) (n - 2 * r)) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha, hsa, hsb, hcop⟩ := mem_filter.mp ha
    have hle := mem_range.mp ha
    by_cases he : a % 2 = 0
    · rw [if_pos he]
      exact admissible he (by omega) hsa hsb hcop
    · rw [if_neg he]
      have hswap : n - (n - a) = a := by omega
      apply admissible (by omega) (by omega) hsb
      · simpa only [hswap] using hsa
      · simpa only [hswap] using hcop.symm
  · intro r hr
    obtain ⟨hr, hprime, hnep, hneq, hsb⟩ := mem_filter.mp hr
    have hrle := mem_range.mp hr
    have ht : 2 * r ≤ n := by omega
    have hsa : Semiprime (2 * r) := ⟨2, r, Nat.prime_two, hprime, rfl⟩
    have hcop : (2 * r).Coprime (n - 2 * r) := (coprime_odd_total hprime hn ht).mpr (by
      rw [show n = p * q from rfl, prime_dvd_product hprime hp hq, not_or]
      exact ⟨hnep, hneq⟩)
    apply mem_filter.mpr
    by_cases h : 2 * r ≤ n - 2 * r
    · rw [min_eq_left h]
      exact ⟨mem_range.mpr (by omega), hsa, hsb, hcop⟩
    · rw [min_eq_right (by omega)]
      have hswap : n - (n - 2 * r) = 2 * r := by omega
      exact ⟨mem_range.mpr (by omega), hsb, by simpa only [hswap] using hsa,
        by simpa only [hswap] using hcop.symm⟩
  · intro a ha
    have hle := mem_range.mp (mem_filter.mp ha).1
    by_cases he : a % 2 = 0
    · rw [if_pos he, show 2 * (a / 2) = a by omega, min_eq_left (by omega)]
    · rw [if_neg he, show 2 * ((n - a) / 2) = n - a by omega,
        show n - (n - a) = a by omega, min_eq_right (by omega)]
  · intro r hr
    have hle := mem_range.mp (mem_filter.mp hr).1
    by_cases h : 2 * r ≤ n - 2 * r
    · rw [min_eq_left h, if_pos (by omega)]
      omega
    · rw [min_eq_right (by omega), if_neg (by omega)]
      omega

private theorem coprime_even_total {p a : ℕ} (hp : p.Prime) (ho : a % 2 = 1)
    (ha : Semiprime a) (hb : Semiprime (2 * p - a)) : a.Coprime (2 * p - a) := by
  have hpos := semiprime_pos hb
  have ha_lt : a < 2 * p := by omega
  by_contra hc
  obtain ⟨r, hr, hra, hrb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hsum : r ∣ 2 * p := by
    have he : a + (2 * p - a) = 2 * p := by omega
    simpa only [he] using dvd_add hra hrb
  obtain h | h := (prime_dvd_product hr Nat.prime_two hp).mp hsum
  · subst r
    have := Nat.dvd_iff_mod_eq_zero.mp hra
    omega
  · subst r
    obtain ⟨s, t, hs, ht, hst⟩ := ha
    rw [hst] at hra
    obtain hps | hpt := (prime_dvd_product hp hs ht).mp hra
    · subst s
      have := Nat.mul_le_mul_left p ht.two_le
      rw [Nat.mul_comm p 2] at this
      omega
    · subst t
      have := Nat.mul_le_mul_right p hs.two_le
      omega

private theorem even_total_count {p : ℕ} (hp : p.Prime) : by
  classical
  exact partitionCount (2 * p) = ((range (p + 1)).filter fun a =>
    a % 2 = 1 ∧ Semiprime a ∧ Semiprime (2 * p - a)).card := by
  classical
  unfold partitionCount
  rw [show 2 * p / 2 = p by omega]
  apply congrArg Finset.card
  ext a
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨ha, hsa, hsb, hc⟩
    refine ⟨ha, ?_, hsa, hsb⟩
    by_contra ho
    have hd : 2 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hd' : 2 ∣ 2 * p - a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, hd, hd'⟩) hc
  · rintro ⟨ha, ho, hsa, hsb⟩
    exact ⟨ha, hsa, hsb, coprime_even_total hp ho hsa hsb⟩

/-- For an odd semiprime total, count the possible prime halves of the unique even summand.
Remove the two prime factors of the total from the candidates. -/
def H1 : Prop := by
  classical
  exact ∀ p q : ℕ, p.Prime → q.Prime → p % 2 = 1 → q % 2 = 1 →
    ((range (p * q / 2 + 1)).filter fun r =>
      r.Prime ∧ r ≠ p ∧ r ≠ q ∧ Semiprime (p * q - 2 * r)).card ≠ 542

/-- For an even semiprime total, count the smaller odd semiprime summands.
The two odd summands are automatically coprime. -/
def H2 : Prop := by
  classical
  exact ∀ p : ℕ, p.Prime → ((range (p + 1)).filter fun a =>
    a % 2 = 1 ∧ Semiprime a ∧ Semiprime (2 * p - a)).card ≠ 542

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395477.main := by
  intro hodd heven h
  obtain ⟨_, ⟨p, q, hp, hq, rfl⟩, hc⟩ := h
  rcases hp.eq_two_or_odd with rfl | hpo
  · exact heven q hq ((even_total_count hq).symm ▸ hc)
  rcases hq.eq_two_or_odd with rfl | hqo
  · rw [Nat.mul_comm p 2] at hc
    exact heven p hp ((even_total_count hp).symm ▸ hc)
  · have ho : (p * q) % 2 = 1 := by rw [Nat.mul_mod, hpo, hqo]
    exact hodd p q hp hq hpo hqo ((odd_total_count hp hq ho).symm ▸ hc)

end OMA.R_oeis_a395477_R1
