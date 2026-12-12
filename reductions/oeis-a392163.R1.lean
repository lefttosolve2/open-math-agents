import OMAStatements.S_oeis_a392163

namespace OMA.R_oeis_a392163_R1

open OMA.S_oeis_a392163

/-- The largest prime factor of any prime-complete composite block product is at most 19. -/
def H1 : Prop :=
  ∀ N : ℕ, IsPrimeComplete N → IsConsecutiveCompositeProduct N →
    ∀ p : ℕ, p.Prime → p ∣ N → p ≤ 19

/-- The 19-smooth consecutive-pair bound in OEIS A002072. -/
def H2 : Prop :=
  ∀ a : ℕ, 0 < a → (∀ p : ℕ, p.Prime → p ∣ a → p ≤ 19) →
    (∀ p : ℕ, p.Prime → p ∣ a + 1 → p ≤ 19) → a ≤ 11859210

/-- The bounded search for prime-complete blocks with 19-smooth factors. -/
def H3 : Prop :=
  ∀ m k : ℕ, 2 ≤ k → m + k - 1 ≤ 11859211 →
    (∀ i < k, 1 < m + i ∧ ¬ (m + i).Prime) →
    (∀ p : ℕ, p.Prime → p ∣ (∏ i ∈ Finset.range k, (m + i)) → p ≤ 19) →
    IsPrimeComplete (∏ i ∈ Finset.range k, (m + i)) →
    (∏ i ∈ Finset.range k, (m + i)) ∈
      ({72, 90, 210, 240, 420, 600, 720, 1260, 3360, 6480, 9240, 15750, 50400, 117600, 147840,
        166320, 194040, 291060, 510510, 970200, 2942940, 4324320, 5762400, 9147600, 17297280,
        19136250, 43243200, 85765680, 96049800, 153153000, 15178363200, 37822664880,
        401392571580} : Set ℕ)

/-- The 33 reported products have prime-completeness and composite-block certificates. -/
def H4 : Prop :=
  ∀ N ∈ ({72, 90, 210, 240, 420, 600, 720, 1260, 3360, 6480, 9240, 15750, 50400, 117600, 147840,
      166320, 194040, 291060, 510510, 970200, 2942940, 4324320, 5762400, 9147600, 17297280,
      19136250, 43243200, 85765680, 96049800, 153153000, 15178363200, 37822664880,
      401392571580} : Set ℕ), IsPrimeComplete N ∧ IsConsecutiveCompositeProduct N

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a392163.main := by
  intro hcap hpair hsearch hreported
  ext N
  change (IsPrimeComplete N ∧ IsConsecutiveCompositeProduct N) ↔ _
  refine ⟨?_, hreported N⟩
  rintro ⟨hc, hb⟩
  have hs := hcap N hc hb
  obtain ⟨m, k, hk, hcomp, rfl⟩ := hb
  have hsFactor (i : ℕ) (hi : i < k) : ∀ p : ℕ, p.Prime → p ∣ m + i → p ≤ 19 := by
    intro p hp hdiv
    exact hs p hp (hdiv.trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)))
  have hlast : m + (k - 2) + 1 = m + (k - 1) := by omega
  have hpositive : 0 < m + (k - 2) :=
    lt_trans Nat.zero_lt_one (hcomp (k - 2) (by omega)).1
  have hsLast : ∀ p : ℕ, p.Prime → p ∣ m + (k - 2) + 1 → p ≤ 19 := by
    rw [hlast]
    exact hsFactor (k - 1) (by omega)
  have hbound := hpair (m + (k - 2)) hpositive (hsFactor (k - 2) (by omega)) hsLast
  exact hsearch m k hk (by omega) hcomp hs hc

end OMA.R_oeis_a392163_R1
