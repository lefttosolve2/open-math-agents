import OMAReductions.R_oeis_a154800_R1

namespace OMA.R_oeis_a154800_R1_H2_R2

open Finset ArithmeticFunction

/-- Sieve the reflections of primes using their least prime factors.
The first estimate asks for strictly fewer deletions than candidates. -/
def H1 : Prop :=
  ∀ n : ℕ, 1003 < n →
    let candidates := (Ico 2 n).filter fun q => (2 * n - q).Prime
    let small := (range n).filter fun a => a.Prime ∧ a ^ 5 ≤ n
    (∑ a ∈ small, ((Ico 1 n).filter fun b =>
      a * b < n ∧ (b = 1 ∨ a ≤ b.minFac) ∧ (2 * n - a * b).Prime).card) <
      candidates.card

/-- Only an upper bound on the signed sum is needed. -/
def H2 : Prop :=
  ∀ n : ℕ, 1003 < n →
    let rough := (Ico 2 n).filter fun q => (2 * n - q).Prime ∧ n < q.minFac ^ 5
    3 * (∑ q ∈ rough, liouville q) ≤ (rough.card : ℤ)

/-- Count products of three primes in increasing order with ties allowed. -/
def H3 : Prop :=
  ∀ n : ℕ, 1003 < n →
    let rough := (Ico 2 n).filter fun q => (2 * n - q).Prime ∧ n < q.minFac ^ 5
    let triples := (range n ×ˢ range n ×ˢ range n).filter fun t =>
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      n < t.1 ^ 5 ∧ t.1 * t.2.1 * t.2.2 < n ∧ (2 * n - t.1 * t.2.1 * t.2.2).Prime
    10 * triples.card ≤ 3 * rough.card

lemma rough_length {n q : ℕ} (hq : 2 ≤ q) (hqn : q < n) (hrough : n < q.minFac ^ 5) :
    cardFactors q ≤ 4 := by
  have hprod := List.pow_card_le_prod q.primeFactorsList q.minFac fun p hp =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp)
  rw [Nat.prod_primeFactorsList (by omega : q ≠ 0)] at hprod
  by_contra! h
  have := (Nat.pow_le_pow_right (Nat.minFac_pos q) (show 5 ≤ cardFactors q from h)).trans hprod
  omega

lemma triple_form {q : ℕ} (hq : 2 ≤ q) (ht : cardFactors q = 3) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a ≤ b ∧ b ≤ c ∧ q = a * b * c := by
  obtain ⟨a, b, c, h⟩ := List.length_eq_three.mp (show q.primeFactorsList.length = 3 from ht)
  have ord := (Nat.primeFactorsList_sorted q).pairwise
  rw [h] at ord
  simp at ord
  refine ⟨a, b, c, Nat.prime_of_mem_primeFactorsList (n := q) (by rw [h]; simp),
    Nat.prime_of_mem_primeFactorsList (n := q) (by rw [h]; simp),
    Nat.prime_of_mem_primeFactorsList (n := q) (by rw [h]; simp), ord.1.1, ord.2, ?_⟩
  simpa [h, mul_assoc] using (Nat.prod_primeFactorsList (by omega : q ≠ 0)).symm

lemma ordered_factors {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≤ b) (hbc : b ≤ c) :
    (a * b * c).primeFactorsList = [a, b, c] := by
  have perm := Nat.primeFactorsList_unique
    (show [a, b, c].prod = a * b * c by simp [mul_assoc])
    (by simp [ha, hb, hc])
  exact perm.symm.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise
    (by simp [hab, hbc, hab.trans hbc])

lemma minFac_mul_iff {a b : ℕ} (ha : a.Prime) (hb : 1 ≤ b) :
    (a * b).minFac = a ↔ b = 1 ∨ a ≤ b.minFac := by
  by_cases hb1 : b = 1
  · simp [hb1, ha.minFac_eq]
  constructor
  · intro h
    right
    rw [← h]
    exact Nat.minFac_le_of_dvd (Nat.minFac_prime hb1).two_le
      ((Nat.minFac_dvd b).trans (dvd_mul_left b a))
  · intro h
    have hm := Nat.minFac_prime (show a * b ≠ 1 from
      ne_of_gt (ha.one_lt.trans_le (Nat.le_mul_of_pos_right a hb)))
    refine le_antisymm (Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right a b)) ?_
    rcases hm.dvd_mul.mp (Nat.minFac_dvd _) with hdiv | hdiv
    · exact ((Nat.dvd_prime ha).mp hdiv |>.resolve_left hm.ne_one).ge
    · exact (h.resolve_left hb1).trans (Nat.minFac_le_of_dvd hm.two_le hdiv)

lemma count_fiber (n a : ℕ) (ha : a.Prime) :
    ((Ico 1 n).filter fun b =>
      a * b < n ∧ (b = 1 ∨ a ≤ b.minFac) ∧ (2 * n - a * b).Prime).card =
    (((Ico 2 n).filter fun q => (2 * n - q).Prime).filter fun q => q.minFac = a).card := by
  refine card_bij (fun b _ => a * b) ?_ (fun _ _ _ _ e => Nat.mul_left_cancel ha.pos e) ?_
  · intro b h
    simp only [mem_filter, mem_Ico] at h ⊢
    obtain ⟨⟨hb, _⟩, hn, hmin, hp⟩ := h
    exact ⟨⟨⟨ha.two_le.trans (Nat.le_mul_of_pos_right a hb), hn⟩, hp⟩,
      (minFac_mul_iff ha hb).mpr hmin⟩
  · intro q h
    simp only [mem_filter, mem_Ico] at h
    obtain ⟨⟨⟨hq, hn⟩, hp⟩, hmin⟩ := h
    obtain ⟨b, rfl⟩ := (show a ∣ q from hmin ▸ Nat.minFac_dvd q)
    have hb : 1 ≤ b := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
    refine ⟨b, ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hb, (Nat.le_mul_of_pos_left b ha.pos).trans_lt hn⟩,
      hn, (minFac_mul_iff ha hb).mp hmin, hp⟩

/-- Each deletion belongs to exactly one fiber, even for prime powers. -/
lemma sieve_identity (n : ℕ) :
    let candidates := (Ico 2 n).filter fun q => (2 * n - q).Prime
    let small := (range n).filter fun a => a.Prime ∧ a ^ 5 ≤ n
    let rough := (Ico 2 n).filter fun q => (2 * n - q).Prime ∧ n < q.minFac ^ 5
    (∑ a ∈ small, ((Ico 1 n).filter fun b =>
      a * b < n ∧ (b = 1 ∨ a ≤ b.minFac) ∧ (2 * n - a * b).Prime).card) +
      rough.card = candidates.card := by
  intro candidates small rough
  have cut : rough = candidates.filter fun q => q.minFac ∉ small := by
    ext q
    simp only [rough, candidates, small, mem_filter, mem_Ico, mem_range]
    by_cases h : 2 ≤ q ∧ q < n
    · have hprime := Nat.minFac_prime (by omega : q ≠ 1)
      have hlt := (Nat.minFac_le (show 0 < q by omega)).trans_lt h.2
      simp [h, hprime, hlt, not_le]
    · simp [h]
  rw [cut, ← card_filter_add_card_filter_not (s := candidates) (fun q => q.minFac ∈ small),
    ← sum_card_fiberwise_eq_card_filter candidates small Nat.minFac]
  exact congrArg (· + _) (sum_congr rfl (fun a ha => count_fiber n a (mem_filter.mp ha).2.1))

lemma minFac_three {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≤ b) (hbc : b ≤ c) : (a * b * c).minFac = a := by
  have hbc' := (minFac_mul_iff hb hc.pos).mpr (Or.inr (hc.minFac_eq.symm ▸ hbc))
  rw [mul_assoc]
  exact (minFac_mul_iff ha (Nat.mul_pos hb.pos hc.pos)).mpr (Or.inr (by rw [hbc']; exact hab))

/-- Multiplication gives a bijection. Sorting the three primes prevents any
overcount, including when two or three factors coincide. -/
lemma triple_identity (n : ℕ) :
    let rough := (Ico 2 n).filter fun q => (2 * n - q).Prime ∧ n < q.minFac ^ 5
    let triples := (range n ×ˢ range n ×ˢ range n).filter fun t =>
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      n < t.1 ^ 5 ∧ t.1 * t.2.1 * t.2.2 < n ∧ (2 * n - t.1 * t.2.1 * t.2.2).Prime
    triples.card = (rough.filter fun q => cardFactors q = 3).card := by
  intro rough triples
  refine card_bij (fun t _ => t.1 * t.2.1 * t.2.2) ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ ht
    obtain ⟨_, ha, hb, hc, hab, hbc, hz, hn, hp⟩ := mem_filter.mp ht
    have hq : 2 ≤ a * b * c := (ha.two_le.trans (Nat.le_mul_of_pos_right a hb.pos)).trans
      (Nat.le_mul_of_pos_right _ hc.pos)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hq, hn⟩, hp, ?_⟩, ?_⟩
    · change n < (a * b * c).minFac ^ 5
      rw [minFac_three ha hb hc hab hbc]
      exact hz
    · change (a * b * c).primeFactorsList.length = 3
      rw [ordered_factors ha hb hc hab hbc]
      rfl
  · rintro ⟨a, b, c⟩ ht ⟨x, y, z⟩ hu e
    obtain ⟨_, ha, hb, hc, hab, hbc, _⟩ := mem_filter.mp ht
    obtain ⟨_, hx, hy, hz, hxy, hyz, _⟩ := mem_filter.mp hu
    change a * b * c = x * y * z at e
    have lists : [a, b, c] = [x, y, z] := by
      rw [← ordered_factors ha hb hc hab hbc, e, ordered_factors hx hy hz hxy hyz]
    simpa using lists
  · intro q h
    simp only [rough, mem_filter, mem_Ico] at h
    obtain ⟨⟨⟨hq, hn⟩, hp, hz⟩, ht⟩ := h
    obtain ⟨a, b, c, ha, hb, hc, hab, hbc, rfl⟩ := triple_form hq ht
    rw [minFac_three ha hb hc hab hbc] at hz
    have hcn := (Nat.le_mul_of_pos_left c (Nat.mul_pos ha.pos hb.pos)).trans_lt hn
    refine ⟨(a, b, c), mem_filter.mpr ⟨?_, ha, hb, hc, hab, hbc, hz, hn, hp⟩, rfl⟩
    simp only [mem_product, mem_range]
    exact ⟨(hab.trans hbc).trans_lt hcn, hbc.trans_lt hcn, hcn⟩

lemma parity_weight {n q : ℕ} (hq : 2 ≤ q) (hqn : q < n) (hrough : n < q.minFac ^ 5) :
    1 - liouville q = 2 * (if q.Prime then 1 else 0) +
      2 * (if cardFactors q = 3 then 1 else 0) := by
  have hlo := cardFactors_pos_iff_one_lt.mpr (show 1 < q from hq)
  have hhi := rough_length hq hqn hrough
  have hcases : cardFactors q = 1 ∨ cardFactors q = 2 ∨ cardFactors q = 3 ∨
      cardFactors q = 4 := by omega
  simp only [liouville_apply (by omega : q ≠ 0), ← cardFactors_eq_one_iff_prime]
  rcases hcases with h | h | h | h <;> norm_num [h]

/-- The signed count isolates the primes and the products of three primes.
All multiplicities in this formula are exact. -/
lemma parity_identity (n : ℕ) :
    let rough := (Ico 2 n).filter fun q => (2 * n - q).Prime ∧ n < q.minFac ^ 5
    (rough.card : ℤ) - (∑ q ∈ rough, liouville q) =
      2 * ((rough.filter Nat.Prime).card : ℤ) +
      2 * ((rough.filter fun q => cardFactors q = 3).card : ℤ) := by
  intro rough
  have total :
      (∑ q ∈ rough, (1 - liouville q)) =
        ∑ q ∈ rough, (2 * (if q.Prime then 1 else 0) +
          2 * (if cardFactors q = 3 then 1 else 0)) := by
    refine sum_congr rfl ?_
    intro q hq
    obtain ⟨h, _, hz⟩ := mem_filter.mp hq
    exact parity_weight (mem_Ico.mp h).1 (mem_Ico.mp h).2 hz
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole] at total
  simpa using total

/-- The two estimates leave at least one prime per thirty surviving values. -/
lemma proportion (h₂ : H2) (h₃ : H3) (n : ℕ) (hn : 1003 < n) :
    let rough := (Ico 2 n).filter fun q => (2 * n - q).Prime ∧ n < q.minFac ^ 5
    rough.card ≤ 30 * (rough.filter Nat.Prime).card := by
  intro rough
  have bias := h₂ n hn
  have triples := h₃ n hn
  have parity := parity_identity n
  have switch := triple_identity n
  dsimp only at bias triples parity switch
  rw [switch] at triples
  unfold rough
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a154800_R1.H2 := by
  intro h₁ h₂ h₃ n _ hn
  let rough := (Ico 2 n).filter fun q => (2 * n - q).Prime ∧ n < q.minFac ^ 5
  have pos : 0 < rough.card := by
    have deleted := h₁ n hn
    have partition := sieve_identity n
    dsimp only at deleted partition
    unfold rough
    omega
  have lower : rough.card ≤ 30 * (rough.filter Nat.Prime).card := proportion h₂ h₃ n hn
  obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (rough.filter Nat.Prime).card by omega)
  simp only [rough, mem_filter, mem_Ico] at hq
  obtain ⟨⟨⟨hlo, hhi⟩, hp, _⟩, hprime⟩ := hq
  refine ⟨n - q, by omega, by omega, ?_, ?_⟩
  · rwa [show n - (n - q) = q by omega]
  · rwa [show n + (n - q) = 2 * n - q by omega]

end OMA.R_oeis_a154800_R1_H2_R2
