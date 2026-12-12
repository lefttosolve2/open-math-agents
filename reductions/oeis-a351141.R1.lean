import OMAStatements.S_oeis_a351141

namespace OMA.R_oeis_a351141_R1

open OMA.S_oeis_a351141

private theorem term (a : ℕ) (hp : (4 * a ^ 2 + 1).Prime) : IsSqPlusOnePrime (4 * a ^ 2 + 1) :=
  ⟨hp, 2 * a, by ring⟩

private theorem half_root {p : ℕ} (hp : IsSqPlusOnePrime p) (hp2 : 2 < p) :
    ∃ a : ℕ, p = 4 * a ^ 2 + 1 := by
  obtain ⟨hprime, x, rfl⟩ := hp
  have hpodd := hprime.eq_two_or_odd.resolve_left (by omega)
  have hx := Nat.mul_mod x x 2
  rw [← pow_two, ← pow_two] at hx
  have hxe : x % 2 = 0 := by
    by_contra! hn
    have ho : x % 2 = 1 := by omega
    rw [ho] at hx
    omega
  refine ⟨x / 2, ?_⟩
  have he : x = 2 * (x / 2) := by omega
  conv_lhs => rw [he]
  ring

private theorem half_strict : StrictMono (fun a : ℕ => 4 * a ^ 2 + 1) := by
  intro a b hab
  have h := Nat.pow_lt_pow_left hab (show 2 ≠ 0 by decide)
  change 4 * a ^ 2 + 1 < 4 * b ^ 2 + 1
  omega

private theorem factor_two_radical {d : ℕ} (hd : d ≠ 0) (h2 : 2 ∣ d) :
    (radical d).factorization 2 = 1 := by
  have hm : 2 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hd⟩
  unfold radical
  rw [Nat.factorization_prod_apply (fun p hp => (Nat.mem_primeFactors.mp hp).1.ne_zero)]
  rw [Finset.sum_eq_single 2]
  · exact Nat.prime_two.factorization_self
  · intro p hp hne
    rw [(Nat.mem_primeFactors.mp hp).1.factorization, Finsupp.single_eq_of_ne hne.symm]
  · exact fun h => (h hm).elim

/-- For an even nonzero gap, the exponent of a radical power is forced by the valuation at two. -/
theorem radical_exponent {d r : ℕ} (hd : d ≠ 0) (h2 : 2 ∣ d)
    (h : d = radical d ^ r) : r = d.factorization 2 := by
  have hv := congrArg (fun n : ℕ => n.factorization 2) h
  simpa [Nat.factorization_pow, factor_two_radical hd h2] using hv.symm

private theorem gap_factor {a b : ℕ} (h : a < b) :
    4 * b ^ 2 + 1 - (4 * a ^ 2 + 1) = 4 * ((b - a) * (b + a)) := by
  let k := b - a
  have he : k + a = b := by dsimp [k]; omega
  have hb : b ^ 2 = a ^ 2 + k * (b + a) := by
    calc
      b ^ 2 = (k + a) ^ 2 := congrArg (· ^ 2) he.symm
      _ = a ^ 2 + k * ((k + a) + a) := by ring
      _ = a ^ 2 + k * (b + a) := by rw [he]
  change 4 * b ^ 2 + 1 - (4 * a ^ 2 + 1) = 4 * (k * (b + a))
  rw [hb]
  omega

private theorem gap_test {a b : ℕ} (hab : a < b) :
    let d := 4 * ((b - a) * (b + a))
    (∃ r : ℕ, 2 ≤ r ∧ d = radical d ^ r) ↔ d = radical d ^ d.factorization 2 := by
  dsimp only
  let k := (b - a) * (b + a)
  have hk : 0 < k := Nat.mul_pos (by omega) (by omega)
  have hd : 4 * k ≠ 0 := by omega
  have h2 : 2 ∣ 4 * k := ⟨2 * k, by omega⟩
  have h4 : 2 ^ 2 ∣ 4 * k := ⟨k, rfl⟩
  constructor
  · rintro ⟨r, _, hr⟩
    rw [← radical_exponent hd h2 hr]
    exact hr
  · intro h
    exact ⟨_, (Nat.prime_two.pow_dvd_iff_le_factorization hd).mp h4, h⟩

/-- With opposite-parity half-roots, the only possible radical exponent is two. -/
theorem opposite_parity_exponent {a b r : ℕ} (hab : a < b) (hpar : a % 2 ≠ b % 2)
    (h : 4 * ((b - a) * (b + a)) = radical (4 * ((b - a) * (b + a))) ^ r) : r = 2 := by
  let k := (b - a) * (b + a)
  have hk : 0 < k := Nat.mul_pos (by omega) (by omega)
  have hodd1 : (b - a) % 2 = 1 := by omega
  have hodd2 : (b + a) % 2 = 1 := by omega
  have hodd : ¬ 2 ∣ k := by
    dsimp [k]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, hodd1, hodd2]
    decide
  have hd : 4 * k ≠ 0 := by omega
  have h2 : 2 ∣ 4 * k := ⟨2 * k, by omega⟩
  rw [radical_exponent hd h2 h, Nat.factorization_mul (by decide : (4 : ℕ) ≠ 0) hk.ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hodd]
  rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.factorization_pow, Finsupp.smul_apply,
    Nat.prime_two.factorization_self]
  decide

private theorem prime_adjacent_iff {a b : ℕ} (hi : 0 < a) :
    (∀ c, a < c → c < b → ¬ (4 * c ^ 2 + 1).Prime) ↔
      ∀ p, 4 * a ^ 2 + 1 < p → p < 4 * b ^ 2 + 1 → ¬ IsSqPlusOnePrime p := by
  constructor
  · intro h p hap hpb hp
    have hpos : 1 ≤ a ^ 2 := by have := pow_pos hi 2; omega
    obtain ⟨c, rfl⟩ := half_root hp (by omega)
    exact h c (half_strict.lt_iff_lt.mp hap) (half_strict.lt_iff_lt.mp hpb) hp.1
  · intro h c hac hcb hc
    exact h _ (half_strict hac) (half_strict hcb) (term c hc)

private theorem ranks_consecutive [DecidablePred IsSqPlusOnePrime]
    (hinf : (Set.ofPred IsSqPlusOnePrime).Infinite)
    {p q : ℕ} (hp : IsSqPlusOnePrime p) (hq : IsSqPlusOnePrime q) (hpq : p < q)
    (hn : ∀ z, p < z → z < q → ¬ IsSqPlusOnePrime z) :
    Nat.nth IsSqPlusOnePrime (Nat.count IsSqPlusOnePrime p + 1) = q := by
  classical
  let m := Nat.count IsSqPlusOnePrime p
  let n := Nat.count IsSqPlusOnePrime q
  have hpm : Nat.nth IsSqPlusOnePrime m = p := @Nat.nth_count _ _ _ hp
  have hqn : Nat.nth IsSqPlusOnePrime n = q := @Nat.nth_count _ _ _ hq
  have hmn : m < n := (Nat.nth_strictMono hinf).lt_iff_lt.mp (by rw [hpm, hqn]; exact hpq)
  have he : m + 1 = n := by
    by_contra! he
    have hz := Nat.nth_mem_of_infinite hinf (m + 1)
    have hl := Nat.nth_strictMono hinf (Nat.lt_succ_self m)
    have hr := Nat.nth_strictMono hinf (show m + 1 < n by omega)
    rw [hpm] at hl
    rw [hqn] at hr
    exact hn _ hl hr hz
  rwa [show Nat.count IsSqPlusOnePrime p + 1 = n from he]

/-- Arbitrarily large lower half-roots have an upper prime endpoint with the exact gap test. -/
def H1 : Prop := ∀ B : ℕ, ∃ a > B, (4 * a ^ 2 + 1).Prime ∧ ∃ b > a,
  (4 * b ^ 2 + 1).Prime ∧ let d := 4 * ((b - a) * (b + a))
  d = radical d ^ d.factorization 2

/-- For arbitrarily late cutoffs, the first candidate lower half-root and its least
eligible upper half-root have no intervening square-plus-one prime. -/
def H2 : Prop := ∀ B : ℕ, ∃ C ≥ B,
  let good := fun a b : ℕ => a < b ∧ (4 * b ^ 2 + 1).Prime ∧
    let d := 4 * ((b - a) * (b + a))
    d = radical d ^ d.factorization 2
  ∀ a > C, (4 * a ^ 2 + 1).Prime →
    (∀ x > C, (4 * x ^ 2 + 1).Prime → (∃ y, good x y) → a ≤ x) →
    ∀ b, good a b → (∀ y, good a y → b ≤ y) →
    ∀ c, a < c → c < b → ¬ (4 * c ^ 2 + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351141.main := by
  classical
  intro h₁ h₂
  have hinf : (Set.ofPred IsSqPlusOnePrime).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨a, ha, hp, _⟩ := h₁ B
    have hlt := half_strict ha
    have : B ≤ 4 * B ^ 2 + 1 := by have := half_strict.id_le B; exact this
    exact ⟨4 * a ^ 2 + 1, term a hp, this.trans_lt hlt⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  let v := Nat.nth IsSqPlusOnePrime B
  obtain ⟨C, hC, hcut⟩ := h₂ v
  let a := Nat.find (h₁ C)
  have ha := Nat.find_spec (h₁ C)
  change C < a ∧ _ at ha
  let b := Nat.find ha.2.2
  have hb := Nat.find_spec ha.2.2
  change a < b ∧ _ at hb
  have hnone := hcut a ha.1 ha.2.1 (fun x hx hp hg => Nat.find_min' (h₁ C) ⟨hx, hp, hg⟩)
    b hb (fun y hy => Nat.find_min' ha.2.2 hy)
  have hp := term a ha.2.1
  have hq := term b hb.2.1
  let m := Nat.count IsSqPlusOnePrime (4 * a ^ 2 + 1)
  have hm : Nat.nth IsSqPlusOnePrime m = 4 * a ^ 2 + 1 := Nat.nth_count hp
  have hnext := ranks_consecutive hinf hp hq (half_strict hb.1)
    ((prime_adjacent_iff (by omega)).mp hnone)
  have hav : v < 4 * a ^ 2 + 1 := (hC.trans_lt ha.1).trans_le (half_strict.id_le a)
  have hBm : B < m := (Nat.nth_strictMono hinf).lt_iff_lt.mp (hm.symm ▸ hav)
  refine ⟨m, ?_, hBm⟩
  change IsPairIndex m
  unfold IsPairIndex
  rw [hm, hnext, gap_factor hb.1]
  exact (gap_test hb.1).mpr hb.2.2

/-- Infinitely many recorded indices force infinitely many square-plus-one primes. -/
theorem source_infinite (h : (type_of% @OMA.S_oeis_a351141.main)) :
    (Set.ofPred IsSqPlusOnePrime).Infinite := by
  intro hfin
  obtain ⟨m, hm, hlarge⟩ := h.exists_gt hfin.toFinset.card
  change IsPairIndex m at hm
  unfold IsPairIndex at hm
  rw [Nat.nth_of_card_le hfin (by omega : hfin.toFinset.card ≤ m),
    Nat.nth_of_card_le hfin (by omega : hfin.toFinset.card ≤ m + 1)] at hm
  simp [radical] at hm

/-- The endpoint and adjacency obligations also follow from infinitely many gap indices. -/
theorem target_iff_endpoints : (type_of% @OMA.S_oeis_a351141.main) ↔ H1 ∧ H2 := by
  classical
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  have hinf := source_infinite h
  have hmono := Nat.nth_strictMono hinf
  have tail (B : ℕ) : ∃ a > B, (4 * a ^ 2 + 1).Prime ∧ ∃ b > a,
      (4 * b ^ 2 + 1).Prime ∧
      (let d := 4 * ((b - a) * (b + a)); d = radical d ^ d.factorization 2) ∧
      ∀ c, a < c → c < b → ¬ (4 * c ^ 2 + 1).Prime := by
    obtain ⟨m, hm, hlarge⟩ := h.exists_gt (4 * (B + 1) ^ 2 + 1)
    let p := Nat.nth IsSqPlusOnePrime m
    let q := Nat.nth IsSqPlusOnePrime (m + 1)
    have hp := Nat.nth_mem_of_infinite hinf m
    have hq := Nat.nth_mem_of_infinite hinf (m + 1)
    have hpq : p < q := hmono (Nat.lt_succ_self m)
    have hmp : m ≤ p := hmono.id_le m
    have hp2 : 2 < p := by have := pow_pos (by omega : 0 < B + 1) 2; omega
    obtain ⟨a, ha⟩ := half_root hp hp2
    obtain ⟨b, hb⟩ := half_root hq (hp2.trans hpq)
    change p = 4 * a ^ 2 + 1 at ha
    change q = 4 * b ^ 2 + 1 at hb
    have hab : a < b := half_strict.lt_iff_lt.mp (ha ▸ hb ▸ hpq)
    have hBa : B < a := by
      apply lt_of_lt_of_le (Nat.lt_succ_self B)
      apply half_strict.le_iff_le.mp
      change 4 * (B + 1) ^ 2 + 1 ≤ 4 * a ^ 2 + 1
      omega
    change ∃ r, 2 ≤ r ∧ q - p = radical (q - p) ^ r at hm
    rw [ha, hb, gap_factor hab] at hm
    refine ⟨a, hBa, ha ▸ hp.1, b, hab, hb ▸ hq.1, (gap_test hab).mp hm, ?_⟩
    intro c hac hcb hc
    let j := Nat.count IsSqPlusOnePrime (4 * c ^ 2 + 1)
    have hj : Nat.nth IsSqPlusOnePrime j = 4 * c ^ 2 + 1 := Nat.nth_count (term c hc)
    have hl : m < j := hmono.lt_iff_lt.mp (by rw [hj]; change p < _; rw [ha]; exact half_strict hac)
    have hr : j < m + 1 := hmono.lt_iff_lt.mp (by rw [hj]; change _ < q; rw [hb]; exact half_strict hcb)
    omega
  constructor
  · intro B
    obtain ⟨a, ha, hp, b, hb, hq, hg, _⟩ := tail B
    exact ⟨a, ha, hp, b, hb, hq, hg⟩
  · intro B
    obtain ⟨a, ha, hp, b, hb, hq, hg, hn⟩ := tail B
    refine ⟨a - 1, by omega, fun x hx _ hxmin y hy hymin => ?_⟩
    have hxle := hxmin a (by omega) hp ⟨b, hb, hq, hg⟩
    have he : x = a := by omega
    subst x
    have hyle := hymin b ⟨hb, hq, hg⟩
    have hyl : a < y := hy.1
    have hyp : (4 * y ^ 2 + 1).Prime := hy.2.1
    have he : y = b := by
      by_contra! hne
      exact hn y hyl (by omega) hyp
    subst y
    exact hn

end OMA.R_oeis_a351141_R1
