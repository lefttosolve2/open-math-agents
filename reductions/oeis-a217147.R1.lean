import OMAStatements.S_oeis_a217147

-- Reduction oeis-a217147.R1 of A217147: Prime numbers after which at least four distinct classes modulo 7 are equally represented among the primes to that point.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a217147_R1

open OMA.S_oeis_a217147 (FiveEqual cnt)

/-- The second-largest count is strictly greater than the minimum: two distinct
classes beat some common comparison class. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 223 < p →
  ∃ r ∈ Finset.Icc 1 6, ∃ s ∈ Finset.Icc 1 6, ∃ t ∈ Finset.Icc 1 6,
    r ≠ s ∧ cnt p t < cnt p r ∧ cnt p t < cnt p s

/-- Two distinct classes have counts strictly below a common comparison class. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 223 < p →
  ∃ r ∈ Finset.Icc 1 6, ∃ s ∈ Finset.Icc 1 6, ∃ t ∈ Finset.Icc 1 6,
    r ≠ s ∧ cnt p r < cnt p t ∧ cnt p s < cnt p t

private theorem five_iff_level (p : ℕ) : FiveEqual p ↔
    ∃ r : Fin 6, 0 < cnt p (r.val + 1) ∧
      5 ≤ ((Finset.Icc 1 6).filter fun t => cnt p t = cnt p (r.val + 1)).card := by
  constructor
  · rintro ⟨S, hS, hc, v, hv, hvS⟩
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have rbound := Finset.mem_Icc.mp (hS hr)
    let j : Fin 6 := ⟨r - 1, by omega⟩
    have hj : j.val + 1 = r := by change r - 1 + 1 = r; omega
    have hrv := hvS r hr
    refine ⟨j, by rwa [hj, hrv], ?_⟩
    rw [hj, hrv, ← hc]
    exact Finset.card_le_card fun t ht => Finset.mem_filter.mpr ⟨hS ht, hvS t ht⟩
  · rintro ⟨r, hr, hc⟩
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hc
    refine ⟨S, ?_, hcard, cnt p (r.val + 1), hr, ?_⟩
    · exact fun t ht => (Finset.mem_filter.mp (hS ht)).1
    · exact fun t ht => (Finset.mem_filter.mp (hS ht)).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem small_level (p : Fin 224) : p.val.Prime →
    ((∃ r : Fin 6, 0 < cnt p.val (r.val + 1) ∧
      5 ≤ ((Finset.Icc 1 6).filter fun t => cnt p.val t = cnt p.val (r.val + 1)).card) ↔
      p.val = 13 ∨ p.val = 223) := by
  revert p
  decide +kernel

private theorem at_most_one_outside {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 6)
    (hc : S.card = 5) {r s : ℕ} (hr : r ∈ Finset.Icc 1 6) (hs : s ∈ Finset.Icc 1 6)
    (hrS : r ∉ S) (hsS : s ∉ S) : r = s := by
  by_contra hne
  have hmem : r ∉ insert s S := by simpa only [Finset.mem_insert, not_or] using And.intro hne hrS
  have hsubset : insert r (insert s S) ⊆ Finset.Icc 1 6 :=
    Finset.insert_subset hr (Finset.insert_subset hs hS)
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_insert_of_notMem hmem, Finset.card_insert_of_notMem hsS, hc] at hcard
  exact (by decide : ¬ (5 + 1 + 1 ≤ (Finset.Icc (1 : ℕ) 6).card)) hcard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217147.main := by
  intro h₁ h₂ p hp
  by_cases hsmall : p < 224
  · rw [five_iff_level]
    exact small_level ⟨p, hsmall⟩ hp
  have hp223 : 223 < p := by omega
  constructor
  · rintro ⟨S, hS, hc, v, _, hvS⟩
    have outside {r : ℕ} (h : cnt p r ≠ v) : r ∉ S := fun hr => h (hvS r hr)
    obtain ⟨r, hr, s, hs, t, ht, hrs, htr, hts⟩ := h₁ p hp hp223
    by_cases htv : v ≤ cnt p t
    · exact (hrs (at_most_one_outside hS hc hr hs
        (outside (by omega)) (outside (by omega)))).elim
    obtain ⟨u, hu, w, hw, j, hj, huw, huj, hwj⟩ := h₂ p hp hp223
    have hjv : cnt p j ≤ v := by
      by_contra hjv
      have h := at_most_one_outside hS hc ht hj (outside (by omega)) (outside (by omega))
      subst j
      omega
    exact (huw (at_most_one_outside hS hc hu hw
      (outside (by omega)) (outside (by omega)))).elim
  · rintro (rfl | rfl) <;> omega

end OMA.R_oeis_a217147_R1
