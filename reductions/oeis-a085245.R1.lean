import OMAStatements.S_oeis_a085245

-- Credit: @para1lel

namespace OMA.R_oeis_a085245_R1

open OMA.S_oeis_a085245

private def candidate (n : ℕ) : ℕ := 78557 * 2 ^ n + 1

private def cover : Finset ℕ := {3, 5, 7, 13, 19, 37, 73, 109}

private def divisors (n : ℕ) : Finset ℕ := cover.filter (fun p => p ∣ candidate n)

private def single (n : ℕ) : Finset ℕ := if (divisors n).card = 1 then divisors n else ∅

private def evenPairs : Finset (ℕ × ℕ) :=
  {(0, 3), (2, 3), (6, 3), (8, 3), (14, 3), (18, 3), (20, 3), (24, 3), (26, 3), (32, 3)}

private def oddPairs : Finset (ℕ × ℕ) :=
  {(3, 73), (5, 5), (7, 7), (9, 5), (11, 13), (15, 19), (17, 5), (19, 7),
   (23, 13), (27, 37), (29, 5), (35, 13)}

private theorem cover_properties {p : ℕ} (hp : p ∈ cover) :
    p.Prime ∧ p ≤ 109 ∧ 2 ^ 36 ≡ 1 [MOD p] := by
  have h : ∀ q ∈ cover, q.Prime ∧ q ≤ 109 ∧ 2 ^ 36 ≡ 1 [MOD q] := by decide +kernel
  exact h p hp

private theorem cover_table (r : Fin 36) : (divisors r).Nonempty ∧
    (single r).image (fun p => (r.val, p)) = (evenPairs ∪ oddPairs).filter (fun a => a.1 = r.val) := by
  have h : ∀ r : Fin 36, (divisors r).Nonempty ∧
      (single r).image (fun p => (r.val, p)) = (evenPairs ∪ oddPairs).filter (fun a => a.1 = r.val) := by
    decide +kernel
  exact h r

private theorem mod_period {p : ℕ} (hp : p ∈ cover) (n : ℕ) :
    candidate n ≡ candidate (n % 36) [MOD p] := by
  have hpow := (cover_properties hp).2.2.pow (n / 36)
  have hbase : 2 ^ n = (2 ^ 36) ^ (n / 36) * 2 ^ (n % 36) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  unfold candidate
  rw [hbase]
  simpa using ((hpow.mul_right (2 ^ (n % 36))).mul_left 78557).add_right 1

private theorem divisors_period (n : ℕ) : divisors n = divisors (n % 36) := by
  ext p
  simp only [divisors, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hd⟩
    exact ⟨hp, ((mod_period hp n).dvd_iff (dvd_refl p)).1 hd⟩
  · rintro ⟨hp, hd⟩
    exact ⟨hp, ((mod_period hp n).dvd_iff (dvd_refl p)).2 hd⟩

private theorem candidate_large (n : ℕ) : 109 * 109 < candidate n := by
  have hp : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
  have hmul := Nat.mul_le_mul_left 78557 hp
  unfold candidate
  omega

private theorem prime_factor_pair {m p : ℕ} (hp : p.Prime) (hd : p ∣ m) :
    IsSemiprime m ↔ (m / p).Prime := by
  constructor
  · rintro ⟨a, b, ha, hb, he⟩
    rw [he] at hd
    rcases (hp.dvd_mul).1 hd with hd | hd
    · have hap : p = a := ((Nat.dvd_prime ha).1 hd).resolve_left hp.ne_one
      subst a
      rwa [Nat.div_eq_of_eq_mul_right hp.pos he]
    · have hbp : p = b := ((Nat.dvd_prime hb).1 hd).resolve_left hp.ne_one
      subst b
      have he' : m = p * a := he.trans (mul_comm a p)
      rwa [Nat.div_eq_of_eq_mul_right hp.pos he']
  · intro hq
    exact ⟨p, m / p, hp, hq, (Nat.mul_div_cancel' hd).symm⟩

private theorem unique_cover_of_semiprime {n p q : ℕ} (hs : IsSemiprime (candidate n))
    (hp : p ∈ divisors n) (hq : q ∈ divisors n) : p = q := by
  obtain ⟨hpC, hpD⟩ := Finset.mem_filter.1 hp
  obtain ⟨hqC, hqD⟩ := Finset.mem_filter.1 hq
  obtain ⟨hp', hpBound, _⟩ := cover_properties hpC
  obtain ⟨hq', hqBound, _⟩ := cover_properties hqC
  have hco := (prime_factor_pair hp' hpD).1 hs
  have he := Nat.mul_div_cancel' hpD
  rw [← he] at hqD
  rcases hq'.dvd_mul.1 hqD with hd | hd
  · exact (((Nat.dvd_prime hp').1 hd).resolve_left hq'.ne_one).symm
  · have hqeq := ((Nat.dvd_prime hco).1 hd).resolve_left hq'.ne_one
    rw [← hqeq] at he
    have hsmall := Nat.mul_le_mul hpBound hqBound
    have hbig := candidate_large n
    omega

/-- Each term comes from exactly one fixed covering divisor. Its residue and divisor appear in the table. -/
theorem semiprime_iff (n : ℕ) : IsSemiprime (candidate n) ↔
    ∃ p : ℕ, ((n % 36, p) ∈ evenPairs ∨ (n % 36, p) ∈ oddPairs) ∧
      (candidate n / p).Prime := by
  let r : Fin 36 := ⟨n % 36, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hne, ht⟩ := cover_table r
  have hdr : divisors n = divisors r := divisors_period n
  have hmem (p : ℕ) : p ∈ single r ↔ (n % 36, p) ∈ evenPairs ∨ (n % 36, p) ∈ oddPairs := by
    have h' : (r.val, p) ∈ (single r).image (fun q => (r.val, q)) ↔ p ∈ single r := by simp
    rw [ht, Finset.mem_filter, Finset.mem_union] at h'
    exact (by simpa [r] using h'.symm)
  constructor
  · intro hs
    obtain ⟨p, hp⟩ := hne
    have hp' : p ∈ divisors n := hdr.symm ▸ hp
    have hsingleton : divisors r = {p} := by
      apply Finset.eq_singleton_iff_unique_mem.2
      exact ⟨hp, fun q hq => unique_cover_of_semiprime hs (hdr.symm ▸ hq) hp'⟩
    have hps : p ∈ single r := by simp [single, hsingleton]
    obtain ⟨hpC, hpD⟩ := Finset.mem_filter.1 hp'
    exact ⟨p, (hmem p).1 hps, (prime_factor_pair (cover_properties hpC).1 hpD).1 hs⟩
  · rintro ⟨p, hp, hco⟩
    have hps := (hmem p).2 hp
    unfold single at hps
    split at hps
    · have hp' : p ∈ divisors n := hdr.symm ▸ hps
      obtain ⟨hpC, hpD⟩ := Finset.mem_filter.1 hp'
      exact (prime_factor_pair (cover_properties hpC).1 hpD).2 hco
    · exact False.elim (Finset.notMem_empty p hps)

private def cofactorFiber (a : ℕ × ℕ) : Set ℕ := {n | n % 36 = a.1 ∧ (candidate n / a.2).Prime}

private theorem semiprime_set : {n : ℕ | IsSemiprime (candidate n)} =
    ⋃ a ∈ (↑(evenPairs ∪ oddPairs) : Set (ℕ × ℕ)), cofactorFiber a := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_union]
  rw [semiprime_iff]
  constructor
  · rintro ⟨p, hp, hc⟩
    exact ⟨(n % 36, p), hp, rfl, hc⟩
  · rintro ⟨⟨r, p⟩, ha, hn, hc⟩
    exact ⟨p, by simpa [hn] using ha, hc⟩

private theorem cofactorFiber_iff {a : ℕ × ℕ} (ha : a.1 < 36) :
    (cofactorFiber a).Infinite ↔ {t : ℕ | (candidate (36 * t + a.1) / a.2).Prime}.Infinite := by
  let f := fun t : ℕ => 36 * t + a.1
  let s : Set ℕ := {t : ℕ | (candidate (f t) / a.2).Prime}
  have hf : Function.Injective f := by intro x y h; dsimp [f] at h; omega
  have he : f '' s = cofactorFiber a := by
    ext n
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by dsimp [f]; omega, ht⟩
    · rintro ⟨hn, hp⟩
      have hn' : f (n / 36) = n := by dsimp [f]; omega
      refine ⟨n / 36, ?_, hn'⟩
      change (candidate (f (n / 36)) / a.2).Prime
      rwa [hn']
  rw [← he]
  exact Set.infinite_image_iff hf.injOn

private theorem pair_range {a : ℕ × ℕ} (ha : a ∈ evenPairs ∪ oddPairs) : a.1 < 36 := by
  have h : ∀ x ∈ evenPairs ∪ oddPairs, x.1 < 36 := by decide
  exact h a ha

private theorem semiprime_infinite_iff : {n : ℕ | IsSemiprime (candidate n)}.Infinite ↔
    ∃ r p : ℕ, ((r, p) ∈ evenPairs ∨ (r, p) ∈ oddPairs) ∧
      {t : ℕ | (candidate (36 * t + r) / p).Prime}.Infinite := by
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

/-- The first two cofactors certify that every surviving progression has no fixed prime divisor. -/
theorem no_fixed_prime {r p q : ℕ} (ha : (r, p) ∈ evenPairs ∪ oddPairs) (hq : q.Prime) :
    ∃ t : ℕ, ¬ q ∣ candidate (36 * t + r) / p := by
  have table : ∀ a ∈ evenPairs ∪ oddPairs,
      Nat.Coprime (candidate a.1 / a.2) (candidate (36 + a.1) / a.2) := by decide +kernel
  have h := table (r, p) ha
  by_contra! hn
  have h0 : q ∣ candidate r / p := by simpa using hn 0
  have h1 : q ∣ candidate (36 + r) / p := by simpa using hn 1
  have hd := Nat.dvd_gcd h0 h1
  rw [h.gcd_eq_one] at hd
  exact hq.not_dvd_one hd

/-- An even residue class has infinitely many prime cofactors. -/
def H1 : Prop := ∃ r p : ℕ, (r, p) ∈ evenPairs ∧
  {t : ℕ | ((78557 * 2 ^ (36 * t + r) + 1) / p).Prime}.Infinite

/-- An odd residue class has infinitely many prime cofactors. -/
def H2 : Prop := ∃ r p : ℕ, (r, p) ∈ oddPairs ∧
  {t : ℕ | ((78557 * 2 ^ (36 * t + r) + 1) / p).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085245.main := by
  intro h1 _
  obtain ⟨r, p, hp, hi⟩ := h1
  exact semiprime_infinite_iff.2 ⟨r, p, Or.inl hp, hi⟩

/-- Either family alone suffices, and infinitude requires one of them. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a085245.main) ↔ H1 ∨ H2 := by
  change {n : ℕ | IsSemiprime (candidate n)}.Infinite ↔ H1 ∨ H2
  rw [semiprime_infinite_iff]
  constructor
  · rintro ⟨r, p, hp | hp, hi⟩
    · exact Or.inl ⟨r, p, hp, hi⟩
    · exact Or.inr ⟨r, p, hp, hi⟩
  · rintro (⟨r, p, hp, hi⟩ | ⟨r, p, hp, hi⟩)
    · exact ⟨r, p, Or.inl hp, hi⟩
    · exact ⟨r, p, Or.inr hp, hi⟩

end OMA.R_oeis_a085245_R1
