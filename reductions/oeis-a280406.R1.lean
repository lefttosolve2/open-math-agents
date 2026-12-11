import OMAStatements.S_oeis_a280406

-- Reduction oeis-a280406.R1 of A280406.
-- Credit: @para1lel
-- Earlier desk work by @vubui identified the one-dimensional count and the mod-3 obstruction.

namespace OMA.R_oeis_a280406_R1

open OMA.S_oeis_a280406 (r OddSemiprime IsTerm)

/-- The benchmark inequality for semiprimes congruent to 1 modulo 3. -/
def H1 : Prop :=
  let c : ℕ → ℕ := fun s => ((Finset.range (s / 3 + 1)).filter fun q =>
    q.Prime ∧ (s - 3 * q) % 2 = 0 ∧ ((s - 3 * q) / 2).Prime).card
  ∀ s : ℕ, OddSemiprime s → 1963 < s → ¬ 5 ∣ s → s % 3 = 1 → 0 < c s →
    ∃ t : ℕ, t < s ∧ OddSemiprime t ∧ (t ≤ 1963 ∨ 5 ∣ t) ∧ c s ≤ c t

/-- The benchmark inequality for semiprimes congruent to 2 modulo 3. -/
def H2 : Prop :=
  let c : ℕ → ℕ := fun s => ((Finset.range (s / 3 + 1)).filter fun q =>
    q.Prime ∧ (s - 3 * q) % 2 = 0 ∧ ((s - 3 * q) / 2).Prime).card
  ∀ s : ℕ, OddSemiprime s → 1963 < s → ¬ 5 ∣ s → s % 3 = 2 → 0 < c s →
    ∃ t : ℕ, t < s ∧ OddSemiprime t ∧ (t ≤ 1963 ∨ 5 ∣ t) ∧ c s ≤ c t

/-- Projection to the second prime is a bijection with the one-dimensional count. -/
theorem representation_count (s : ℕ) : r s =
    ((Finset.range (s / 3 + 1)).filter fun q =>
      q.Prime ∧ (s - 3 * q) % 2 = 0 ∧ ((s - 3 * q) / 2).Prime).card := by
  unfold r
  refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
  · rintro ⟨p, q⟩ h
    obtain ⟨_, hp, hq, heq⟩ := Finset.mem_filter.mp h
    have hp' : (s - 3 * q) / 2 = p := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq, by omega, hp' ▸ hp⟩
  · rintro ⟨p, q⟩ h ⟨p', q'⟩ h' hq
    obtain ⟨_, _, _, hp⟩ := Finset.mem_filter.mp h
    obtain ⟨_, _, _, hp'⟩ := Finset.mem_filter.mp h'
    exact Prod.ext (by dsimp at *; omega) hq
  · intro q h
    obtain ⟨hq, hprime, hmod, hp⟩ := Finset.mem_filter.mp h
    have hb := Finset.mem_range.mp hq
    refine ⟨((s - 3 * q) / 2, q), Finset.mem_filter.mpr ⟨?_, hp, hprime, by omega⟩, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

private theorem first_prime_eq_three {s p q : ℕ} (hs : 3 ∣ s) (hp : p.Prime)
    (heq : 2 * p + 3 * q = s) : p = 3 := by
  have hmul : 3 ∣ 2 * p := by
    rw [Nat.dvd_iff_mod_eq_zero] at hs ⊢
    omega
  have hd : 3 ∣ p := (Nat.prime_three.dvd_mul.mp hmul).resolve_left (by decide)
  exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm

/-- A multiple of three has at most one representation, since its first prime is three. -/
theorem count_le_one_of_three_dvd {s : ℕ} (hs : 3 ∣ s) : r s ≤ 1 := by
  apply Finset.card_le_one.mpr
  rintro ⟨p, q⟩ h ⟨p', q'⟩ h'
  obtain ⟨_, hp, _, heq⟩ := Finset.mem_filter.mp h
  obtain ⟨_, hp', _, heq'⟩ := Finset.mem_filter.mp h'
  have h3 := first_prime_eq_three hs hp heq
  have h3' := first_prime_eq_three hs hp' heq'
  exact Prod.ext (h3.trans h3'.symm) (by dsimp at *; omega)

private theorem two_le_count_twenty_five : 2 ≤ r 25 := by
  have hsubset : ({(2, 7), (5, 5)} : Finset (ℕ × ℕ)) ⊆
      ((Finset.range (25 + 1) ×ˢ Finset.range (25 + 1)).filter
        (fun t => t.1.Prime ∧ t.2.Prime ∧ 2 * t.1 + 3 * t.2 = 25)) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨by decide, Nat.prime_two, by norm_num, by decide⟩
    · rw [Finset.mem_singleton] at hx
      subst x
      exact Finset.mem_filter.mpr ⟨by decide, by norm_num, by norm_num, by decide⟩
  have hc := Finset.card_le_card hsubset
  have htwo : ({(2, 7), (5, 5)} : Finset (ℕ × ℕ)).card = 2 := by decide
  rw [htwo] at hc
  exact hc

/-- Multiples of three cannot set a strict record after the two representations of 25. -/
theorem not_three_dvd_of_record {s : ℕ} (h : IsTerm s) (h25 : 25 < s) : ¬ 3 ∣ s := by
  intro hd
  have hle := count_le_one_of_three_dvd hd
  have hsem : OddSemiprime 25 := by
    constructor
    · exact ⟨12, rfl⟩
    · change (5 ^ 2 : ℕ).primeFactorsList.length = 2
      have hp : Nat.Prime 5 := by norm_num
      rw [hp.primeFactorsList_pow]
      simp
  have hlt := h.2.2 25 h25 hsem
  have htwo := two_le_count_twenty_five
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a280406.main := by
  intro h₁ h₂ s hs hlate
  by_contra h5
  have h3 := not_three_dvd_of_record hs (by omega)
  obtain ⟨hs, hpos, hrecord⟩ := hs
  have hmod : s % 3 = 1 ∨ s % 3 = 2 := by
    rw [Nat.dvd_iff_mod_eq_zero] at h3
    omega
  have hpos' := (representation_count s) ▸ hpos
  obtain ⟨t, hts, ht, _, hbound⟩ := hmod.elim
    (fun h => h₁ s hs hlate h5 h hpos') (fun h => h₂ s hs hlate h5 h hpos')
  have hlt := hrecord t hts ht
  have hle : r s ≤ r t := by simpa only [representation_count] using hbound
  omega

private theorem benchmark_of_target (h : type_of% @OMA.S_oeis_a280406.main) {s : ℕ}
    (hs : OddSemiprime s) (hlate : 1963 < s) (h5 : ¬ 5 ∣ s) (hpos : 0 < r s) :
    ∃ t : ℕ, t < s ∧ OddSemiprime t ∧ (t ≤ 1963 ∨ 5 ∣ t) ∧ r s ≤ r t := by
  let candidates : Set ℕ := {t | OddSemiprime t ∧ r s ≤ r t}
  have hsmem : s ∈ candidates := ⟨hs, le_rfl⟩
  let t := sInf candidates
  have htmem : t ∈ candidates := Nat.sInf_mem ⟨s, hsmem⟩
  have hts : t ≤ s := Nat.sInf_le hsmem
  have hrec : IsTerm t := by
    refine ⟨htmem.1, ?_, ?_⟩
    · exact hpos.trans_le htmem.2
    · intro u hut hu
      apply lt_of_not_ge
      intro htu
      have humem : u ∈ candidates := ⟨hu, htmem.2.trans htu⟩
      have htu' : t ≤ u := Nat.sInf_le humem
      omega
  have hgood : t ≤ 1963 ∨ 5 ∣ t := by
    by_cases ht : t ≤ 1963
    · exact Or.inl ht
    · exact Or.inr (h t hrec (by omega))
  have hlt : t < s := by
    rcases lt_or_eq_of_le hts with hlt | heq
    · exact hlt
    · exact False.elim (h5 (h s (heq ▸ hrec) hlate))
  exact ⟨t, hlt, htmem.1, hgood, htmem.2⟩

/-- The conjecture implies the benchmark in both nonzero residue classes. -/
theorem conditions_of_target (h : type_of% @OMA.S_oeis_a280406.main) : H1 ∧ H2 := by
  constructor
  all_goals
    dsimp only [H1, H2]
    intro s hs hlate h5 _ hpos
    have hpos' : 0 < r s := by rwa [representation_count]
    obtain ⟨t, hts, ht, hgood, hle⟩ := benchmark_of_target h hs hlate h5 hpos'
    exact ⟨t, hts, ht, hgood, by simpa only [representation_count] using hle⟩

end OMA.R_oeis_a280406_R1
