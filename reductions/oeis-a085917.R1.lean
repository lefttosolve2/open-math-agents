import OMAStatements.S_oeis_a085917

-- Credit: @para1lel

namespace OMA.R_oeis_a085917_R1

open ArithmeticFunction

private def candidate (n : ℕ) : ℕ := 509203 * 2 ^ n - 1

private def cover : Finset ℕ := {3, 5, 7, 13, 17, 241}

private def divisors (n : ℕ) : Finset ℕ := cover.filter (fun p => p ∣ candidate n)

private def surviving (n : ℕ) : Finset ℕ :=
  if (divisors n).card = 1 ∧ ¬ 9 ∣ candidate n then divisors n else ∅

private def evenPairs : Finset (ℕ × ℕ) := {(4, 3), (10, 3), (16, 3), (22, 3)}

private def oddPairs : Finset (ℕ × ℕ) :=
  {(1, 5), (3, 241), (9, 5), (11, 7), (13, 5), (15, 17), (19, 13), (21, 5)}

private theorem cover_properties {p : ℕ} (hp : p ∈ cover) :
    p.Prime ∧ p ≤ 241 ∧ 2 ^ 24 ≡ 1 [MOD p] := by
  have h : ∀ q ∈ cover, q.Prime ∧ q ≤ 241 ∧ 2 ^ 24 ≡ 1 [MOD q] := by decide +kernel
  exact h p hp

private theorem cover_table (r : Fin 24) : (divisors r).Nonempty ∧
    (surviving r).image (fun p => (r.val, p)) = (evenPairs ∪ oddPairs).filter (fun a => a.1 = r.val) := by
  have h : ∀ r : Fin 24, (divisors r).Nonempty ∧
      (surviving r).image (fun p => (r.val, p)) = (evenPairs ∪ oddPairs).filter (fun a => a.1 = r.val) := by
    decide +kernel
  exact h r

private theorem candidate_large (n : ℕ) : 241 * 241 < candidate n := by
  have hp : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
  have hmul := Nat.mul_le_mul_left 509203 hp
  unfold candidate
  omega

private theorem mod_period {p : ℕ} (hp : 2 ^ 24 ≡ 1 [MOD p]) (n : ℕ) :
    candidate n ≡ candidate (n % 24) [MOD p] := by
  have hpow := hp.pow (n / 24)
  have hbase : 2 ^ n = (2 ^ 24) ^ (n / 24) * 2 ^ (n % 24) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have he : 509203 * 2 ^ n ≡ 509203 * 2 ^ (n % 24) [MOD p] := by
    rw [hbase]
    simpa using (hpow.mul_right (2 ^ (n % 24))).mul_left 509203
  have h₁ : 0 < 509203 * 2 ^ n := by positivity
  have h₂ : 0 < 509203 * 2 ^ (n % 24) := by positivity
  exact he.sub h₁ h₂ (Nat.ModEq.refl 1)

private theorem divisors_period (n : ℕ) : divisors n = divisors (n % 24) := by
  ext p
  simp only [divisors, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hd⟩
    exact ⟨hp, ((mod_period (cover_properties hp).2.2 n).dvd_iff (dvd_refl p)).1 hd⟩
  · rintro ⟨hp, hd⟩
    exact ⟨hp, ((mod_period (cover_properties hp).2.2 n).dvd_iff (dvd_refl p)).2 hd⟩

private theorem prime_cofactor {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) :
    cardFactors m = 2 ↔ (m / p).Prime := by
  have he := Nat.mul_div_cancel' hd
  have hn : m / p ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact hm he.symm
  have hc : cardFactors m = 1 + cardFactors (m / p) := by
    nth_rw 1 [← he]
    rw [cardFactors_mul hp.ne_zero hn, cardFactors_apply_prime hp]
  rw [hc, ← cardFactors_eq_one_iff_prime]
  omega

private theorem unique_cover_of_semiprime {n p q : ℕ} (hs : cardFactors (candidate n) = 2)
    (hp : p ∈ divisors n) (hq : q ∈ divisors n) : p = q := by
  obtain ⟨hpC, hpD⟩ := Finset.mem_filter.1 hp
  obtain ⟨hqC, hqD⟩ := Finset.mem_filter.1 hq
  obtain ⟨hp', hpBound, _⟩ := cover_properties hpC
  obtain ⟨hq', hqBound, _⟩ := cover_properties hqC
  have hbig := candidate_large n
  have hco := (prime_cofactor (by omega) hp' hpD).1 hs
  have he := Nat.mul_div_cancel' hpD
  rw [← he] at hqD
  rcases hq'.dvd_mul.1 hqD with hd | hd
  · exact (((Nat.dvd_prime hp').1 hd).resolve_left hq'.ne_one).symm
  · have hqeq := ((Nat.dvd_prime hco).1 hd).resolve_left hq'.ne_one
    rw [← hqeq] at he
    have hsmall := Nat.mul_le_mul hpBound hqBound
    omega

private theorem square_exclusion {n : ℕ} (hs : cardFactors (candidate n) = 2) : ¬ 9 ∣ candidate n := by
  rintro ⟨d, hd⟩
  have hbig := candidate_large n
  have hd1 : 1 < d := by omega
  have hfac : cardFactors (candidate n) = 2 + cardFactors d := by
    rw [hd, cardFactors_mul (by decide : 9 ≠ 0) (by omega : d ≠ 0)]
    have h9 : cardFactors 9 = 2 := cardFactors_apply_prime_pow (p := 3) (k := 2) Nat.prime_three
    rw [h9]
  have := cardFactors_pos_iff_one_lt.2 hd1
  omega

/-- Every multiple-of-six exponent gives a term divisible by nine and with at least three prime factors. -/
theorem six_dvd_excludes {n : ℕ} (hn : 6 ∣ n) : cardFactors (candidate n) ≠ 2 := by
  intro hs
  obtain ⟨t, rfl⟩ := hn
  have hpow : 2 ^ (6 * t) ≡ 1 [MOD 9] := by
    rw [pow_mul]
    simpa using (show 2 ^ 6 ≡ 1 [MOD 9] by decide).pow t
  have hm : candidate (6 * t) ≡ 509202 [MOD 9] := by
    apply (hpow.mul_left 509203).sub _ _ (Nat.ModEq.refl 1)
    · have : 0 < 509203 * 2 ^ (6 * t) := by positivity
      exact this
    · decide
  exact square_exclusion hs ((hm.dvd_iff (dvd_refl 9)).2 (by decide))

/-- Exactly the listed singly covered residue classes can give a semiprime, with a prime cofactor. -/
theorem semiprime_iff (n : ℕ) : cardFactors (candidate n) = 2 ↔
    ∃ p : ℕ, ((n % 24, p) ∈ evenPairs ∨ (n % 24, p) ∈ oddPairs) ∧ (candidate n / p).Prime := by
  let r : Fin 24 := ⟨n % 24, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hne, ht⟩ := cover_table r
  have hdr : divisors n = divisors r := divisors_period n
  have hnz : candidate n ≠ 0 := by have := candidate_large n; omega
  have hmem (p : ℕ) : p ∈ surviving r ↔ (n % 24, p) ∈ evenPairs ∨ (n % 24, p) ∈ oddPairs := by
    have h' : (r.val, p) ∈ (surviving r).image (fun q => (r.val, q)) ↔ p ∈ surviving r := by simp
    rw [ht, Finset.mem_filter, Finset.mem_union] at h'
    exact (by simpa [r] using h'.symm)
  constructor
  · intro hs
    obtain ⟨p, hp⟩ := hne
    have hp' : p ∈ divisors n := hdr.symm ▸ hp
    have hsingleton : divisors r = {p} := by
      apply Finset.eq_singleton_iff_unique_mem.2
      exact ⟨hp, fun q hq => unique_cover_of_semiprime hs (hdr.symm ▸ hq) hp'⟩
    have h9 : ¬ 9 ∣ candidate r := by
      exact fun h => square_exclusion hs (((mod_period (by decide : 2 ^ 24 ≡ 1 [MOD 9]) n).dvd_iff (dvd_refl 9)).2 h)
    have hps : p ∈ surviving r := by simp [surviving, hsingleton, h9]
    obtain ⟨hpC, hpD⟩ := Finset.mem_filter.1 hp'
    exact ⟨p, (hmem p).1 hps, (prime_cofactor hnz (cover_properties hpC).1 hpD).1 hs⟩
  · rintro ⟨p, hp, hco⟩
    have hps := (hmem p).2 hp
    unfold surviving at hps
    split at hps
    · have hp' : p ∈ divisors n := hdr.symm ▸ hps
      obtain ⟨hpC, hpD⟩ := Finset.mem_filter.1 hp'
      exact (prime_cofactor hnz (cover_properties hpC).1 hpD).2 hco
    · exact False.elim (Finset.notMem_empty p hps)

/-- The first two samples are enough to rule out a fixed prime divisor for every surviving cofactor progression. -/
theorem no_fixed_prime {r p q : ℕ} (ha : (r, p) ∈ evenPairs ∪ oddPairs) (hq : q.Prime) :
    ∃ t : ℕ, ¬ q ∣ candidate (24 * t + r) / p := by
  have table : ∀ a ∈ evenPairs ∪ oddPairs,
      Nat.Coprime (candidate a.1 / a.2) (candidate (24 + a.1) / a.2) := by decide +kernel
  have h := table (r, p) ha
  by_contra! hn
  have h0 : q ∣ candidate r / p := by simpa using hn 0
  have h1 : q ∣ candidate (24 + r) / p := by simpa using hn 1
  have hd := Nat.dvd_gcd h0 h1
  rw [h.gcd_eq_one] at hd
  exact hq.not_dvd_one hd

private def cofactorFiber (a : ℕ × ℕ) : Set ℕ := {n | n % 24 = a.1 ∧ (candidate n / a.2).Prime}

private theorem semiprime_set : {n : ℕ | cardFactors (candidate n) = 2} =
    ⋃ a ∈ (↑(evenPairs ∪ oddPairs) : Set (ℕ × ℕ)), cofactorFiber a := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_union]
  rw [semiprime_iff]
  constructor
  · rintro ⟨p, hp, hc⟩
    exact ⟨(n % 24, p), hp, rfl, hc⟩
  · rintro ⟨⟨r, p⟩, ha, hn, hc⟩
    exact ⟨p, by simpa [hn] using ha, hc⟩

private theorem cofactorFiber_iff {a : ℕ × ℕ} (ha : a.1 < 24) :
    (cofactorFiber a).Infinite ↔ {t : ℕ | (candidate (24 * t + a.1) / a.2).Prime}.Infinite := by
  let f := fun t : ℕ => 24 * t + a.1
  let s : Set ℕ := {t : ℕ | (candidate (f t) / a.2).Prime}
  have hf : Function.Injective f := by intro x y h; dsimp [f] at h; omega
  have he : f '' s = cofactorFiber a := by
    ext n
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by dsimp [f]; omega, ht⟩
    · rintro ⟨hn, hp⟩
      have hn' : f (n / 24) = n := by dsimp [f]; omega
      refine ⟨n / 24, ?_, hn'⟩
      change (candidate (f (n / 24)) / a.2).Prime
      rwa [hn']
  rw [← he]
  exact Set.infinite_image_iff hf.injOn

private theorem pair_range {a : ℕ × ℕ} (ha : a ∈ evenPairs ∪ oddPairs) : a.1 < 24 := by
  have h : ∀ x ∈ evenPairs ∪ oddPairs, x.1 < 24 := by decide
  exact h a ha

private theorem semiprime_infinite_iff : {n : ℕ | cardFactors (candidate n) = 2}.Infinite ↔
    ∃ r p : ℕ, ((r, p) ∈ evenPairs ∨ (r, p) ∈ oddPairs) ∧
      {t : ℕ | (candidate (24 * t + r) / p).Prime}.Infinite := by
  rw [semiprime_set]
  constructor
  · intro h
    by_contra! hn
    apply h
    apply (evenPairs ∪ oddPairs).finite_toSet.biUnion
    rintro ⟨r, p⟩ ha
    have hp : (r, p) ∈ evenPairs ∨ (r, p) ∈ oddPairs := Finset.mem_union.1 ha
    exact Set.not_infinite.1 (fun hi => ((cofactorFiber_iff (pair_range ha)).1 hi) (hn r p hp))
  · rintro ⟨r, p, hp, hi⟩
    have ha : (r, p) ∈ evenPairs ∪ oddPairs := Finset.mem_union.2 hp
    apply ((cofactorFiber_iff (pair_range ha)).2 hi).mono
    intro n hn
    exact Set.mem_iUnion.2 ⟨(r, p), Set.mem_iUnion.2 ⟨ha, hn⟩⟩

/-- A surviving even progression has infinitely many prime cofactors. -/
def H1 : Prop := ∃ r p : ℕ, (r, p) ∈ evenPairs ∧
  {t : ℕ | ((509203 * 2 ^ (24 * t + r) - 1) / p).Prime}.Infinite

/-- A surviving odd progression has infinitely many prime cofactors. -/
def H2 : Prop := ∃ r p : ℕ, (r, p) ∈ oddPairs ∧
  {t : ℕ | ((509203 * 2 ^ (24 * t + r) - 1) / p).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085917.main := by
  intro h1 _
  obtain ⟨r, p, hp, hi⟩ := h1
  exact semiprime_infinite_iff.2 ⟨r, p, Or.inl hp, hi⟩

/-- The exact target is equivalent to infinitude of one of the two cofactor families. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a085917.main) ↔ H1 ∨ H2 := by
  change {n : ℕ | cardFactors (candidate n) = 2}.Infinite ↔ H1 ∨ H2
  rw [semiprime_infinite_iff]
  constructor
  · rintro ⟨r, p, hp | hp, hi⟩
    · exact Or.inl ⟨r, p, hp, hi⟩
    · exact Or.inr ⟨r, p, hp, hi⟩
  · rintro (⟨r, p, hp, hi⟩ | ⟨r, p, hp, hi⟩)
    · exact ⟨r, p, Or.inl hp, hi⟩
    · exact ⟨r, p, Or.inr hp, hi⟩

end OMA.R_oeis_a085917_R1
