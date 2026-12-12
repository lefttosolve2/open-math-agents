import OMAStatements.S_oeis_a211204

-- Reduction oeis-a211204.R1 of the gap-six conjecture for the greedy admissible primes.
-- Credit: Sudharsan Rajendiran
-- The existence argument follows Dimiter Skordev's Dirichlet observation in the OEIS entry.

namespace OMA.R_oeis_a211204_R1

open OMA.S_oeis_a211204 (Adm tab a)

private theorem misses_large (l : List ℕ) {r : ℕ} (hr : l.length < r) :
    ∃ c < r, ∀ x ∈ l, x % r ≠ c := by
  have hc : (l.toFinset.image (· % r)).card < (Finset.range r).card := by
    rw [Finset.card_range]
    exact (Finset.card_image_le.trans (List.toFinset_card_le l)).trans_lt hr
  obtain ⟨c, hcr, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨c, Finset.mem_range.mp hcr, fun x hx he =>
    hc (Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, he⟩)⟩

private theorem misses_zero {l : List ℕ} {r : ℕ} (hr : r.Prime) (hn : r ∉ l)
    (hl : ∀ x ∈ l, x.Prime) : ∃ c < r, ∀ x ∈ l, x % r ≠ c := by
  refine ⟨0, hr.pos, ?_⟩
  intro x hx h0
  have he := ((Nat.dvd_prime (hl x hx)).mp (Nat.dvd_of_mod_eq_zero h0)).resolve_left hr.ne_one
  exact hn (he ▸ hx)

private theorem exists_adm {l : List ℕ} (h2 : 2 ∈ l)
    (hmiss : ∀ r : ℕ, r.Prime → r ≠ 2 → ∃ c < r, ∀ x ∈ l, x % r ≠ c) :
    ∃ p, Adm l p := by
  classical
  let s := (Finset.range (l.length + 2)).filter (fun r => r.Prime ∧ r ≠ 2)
  let M := ∏ r ∈ s, r
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r hr => (Finset.mem_filter.mp hr).2.1.ne_zero)
  have hcop : Nat.Coprime 2 M := Nat.Coprime.prod_right (fun r hr => by
    obtain ⟨hpr, hne⟩ := (Finset.mem_filter.mp hr).2
    exact (hpr.coprime_iff_not_dvd.mpr (fun h => hne
      (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hpr.ne_one))).symm)
  obtain ⟨p, hpl, hp, hpm⟩ := Nat.forall_exists_prime_gt_and_modEq (l.getLastD 0) hM hcop
  refine ⟨p, hp, hpl, ?_⟩
  intro r hr hr2 _
  by_cases hrl : r ≤ l.length + 1
  · have hrs : r ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr, hr2⟩
    have he : p % r = 2 % r := hpm.of_dvd (Finset.dvd_prod_of_mem id hrs)
    obtain ⟨c, hcr, hc⟩ := hmiss r hr hr2
    refine ⟨c, hcr, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he.trans_ne (hc 2 h2)
    · exact hc x hx
  · exact misses_large (p :: l) (by simp; omega)

private theorem tab_invariant (n : ℕ) :
    2 ∈ tab n ∧ (∀ x ∈ tab n, x.Prime ∧ x ≤ (tab n).getLastD 0) ∧
    ∀ r : ℕ, r.Prime → r ≠ 2 → ∃ c < r, ∀ x ∈ tab n, x % r ≠ c := by
  induction n with
  | zero =>
    refine ⟨by simp [tab], by simp [tab, Nat.prime_two], ?_⟩
    intro r hr hr2
    exact misses_zero hr (by simpa [tab] using hr2) (by simp [tab, Nat.prime_two])
  | succ n ih =>
    obtain ⟨h2, hl, hmiss⟩ := ih
    let p := sInf {p : ℕ | Adm (tab n) p}
    have hp : Adm (tab n) p := Nat.sInf_mem (exists_adm h2 hmiss)
    have he : tab (n + 1) = tab n ++ [p] := rfl
    have hlast : (tab (n + 1)).getLastD 0 = p := by rw [he, List.getLastD_concat]
    have hnew : ∀ x ∈ tab (n + 1), x.Prime ∧ x ≤ p := by
      intro x hx
      rw [he, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ⟨(hl x hx).1, (hl x hx).2.trans (Nat.le_of_lt hp.2.1)⟩
      · exact ⟨hp.1, le_rfl⟩
    refine ⟨by simp [he, h2], hlast ▸ hnew, ?_⟩
    · intro r hr hr2
      by_cases hrp : r ≤ p
      · obtain ⟨c, hcr, hc⟩ := hp.2.2 r hr hr2 hrp
        exact ⟨c, hcr, fun x hx => hc x (by simpa [he, or_comm] using hx)⟩
      · exact misses_zero hr (fun h => hrp (hnew r h).2) (fun x hx => (hnew x hx).1)

/-- Each finite greedy prefix admits a further prime by Dirichlet's theorem. -/
theorem next_admissible (n : ℕ) : Adm (tab n) ((tab (n + 1)).getLastD 0) := by
  rw [tab, List.getLastD_concat]
  obtain ⟨h2, _, hmiss⟩ := tab_invariant n
  exact Nat.sInf_mem (exists_adm h2 hmiss)

private theorem tab_length (n : ℕ) : (tab n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

private theorem last_mem (n : ℕ) : (tab n).getLastD 0 ∈ tab n := by
  cases n with
  | zero => simp [tab]
  | succ n => simp [tab]

private theorem last_lower (n : ℕ) : n + 2 ≤ (tab n).getLastD 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep := (next_admissible n).2.1
    omega

private theorem tab_one : tab 1 = [2, 3] := by
  have h3 : Adm [2] 3 := by
    refine ⟨by decide, by decide, ?_⟩
    intro r hr hr2 hr3
    have he : r = 3 := by have := hr.two_le; omega
    subst r
    exact ⟨1, by decide, by decide⟩
  have hle := Nat.sInf_le (show 3 ∈ {p : ℕ | Adm [2] p} from h3)
  have hmem : sInf {p : ℕ | Adm [2] p} ∈ {p : ℕ | Adm [2] p} := Nat.sInf_mem ⟨3, h3⟩
  have hlo := (show Adm [2] (sInf {p : ℕ | Adm [2] p}) from hmem).2.1
  have he : sInf {p : ℕ | Adm [2] p} = 3 := by norm_num at hlo; omega
  simp [tab, he]

private theorem three_mem {n : ℕ} (hn : 1 ≤ n) : 3 ∈ tab n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; simp [tab_one]
    · exact List.mem_append_left _ (ih (by omega))

private theorem last_mod_six {n : ℕ} (hn : 2 ≤ n) : (tab n).getLastD 0 % 6 = 5 := by
  obtain ⟨h2, hl, hmiss⟩ := tab_invariant n
  have h3 := three_mem (by omega : 1 ≤ n)
  obtain ⟨c, hc, hx⟩ := hmiss 3 Nat.prime_three (by decide)
  have h2c := hx 2 h2
  have h3c := hx 3 h3
  have he : c = 1 := by norm_num at h2c h3c; omega
  have hlast := last_mem n
  have hlower := last_lower n
  have hp := (hl _ hlast).1
  have hp1 := hx _ hlast
  have hp0 : (tab n).getLastD 0 % 3 ≠ 0 := by
    intro h
    have heq := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)
    omega
  have hp2 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  omega

private theorem a_eq_last (n : ℕ) : a (n + 1) = (tab n).getLastD 0 := by
  unfold a
  rw [Nat.add_sub_cancel]
  cases n with
  | zero => rfl
  | succ n =>
    rw [tab, List.getLastD_concat, List.getD_append_right _ _ _ _ (by rw [tab_length])]
    simp [tab_length]

/-- Admissibility of the next six-gap candidate only needs tests at small primes already selected. -/
theorem six_admissible_iff {n : ℕ} (hn : 2 ≤ n) :
    Adm (tab n) ((tab n).getLastD 0 + 6) ↔
      ((tab n).getLastD 0 + 6).Prime ∧
      ∀ r ∈ tab n, 5 ≤ r → r ≤ n + 2 →
        ∃ c < r, ∀ x ∈ ((tab n).getLastD 0 + 6) :: tab n, x % r ≠ c := by
  obtain ⟨h2, hl, hmiss⟩ := tab_invariant n
  let p := (tab n).getLastD 0 + 6
  change Adm (tab n) p ↔ p.Prime ∧ ∀ r ∈ tab n, 5 ≤ r → r ≤ n + 2 →
    ∃ c < r, ∀ x ∈ p :: tab n, x % r ≠ c
  constructor
  · intro hp
    refine ⟨hp.1, fun r hr hr5 _ => hp.2.2 r (hl r hr).1 (by omega) ?_⟩
    have hle := (hl r hr).2
    dsimp [p]; omega
  · rintro ⟨hp, hs⟩
    refine ⟨hp, by dsimp [p]; omega, ?_⟩
    intro r hr hr2 _
    by_cases hbig : n + 2 < r
    · exact misses_large _ (by simp [tab_length]; omega)
    by_cases hr3 : r = 3
    · subst r
      obtain ⟨c, hc, hnot⟩ := hmiss 3 Nat.prime_three (by decide)
      have hp3 : p % 3 = 2 := by
        have h6 := last_mod_six hn
        dsimp [p]; omega
      refine ⟨c, hc, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa [hp3] using hnot 2 h2
      · exact hnot x hx
    by_cases hm : r ∈ tab n
    · have hr5 : 5 ≤ r := by
        have hh := hr.eq_two_or_odd
        have htwo := hr.two_le
        omega
      exact hs r hm hr5 (by omega)
    · have hlower := last_lower n
      have hrp : r ≠ p := by dsimp [p]; omega
      exact misses_zero hr (by simp [hrp, hm]) (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hp
        · exact (hl x hx).1)

/-- Beyond the starting terms, an admissible six-step is necessarily the greedy next term. -/
theorem gap_six_iff {n : ℕ} (hn : 2 ≤ n) :
    a (n + 2) = a (n + 1) + 6 ↔ Adm (tab n) ((tab n).getLastD 0 + 6) := by
  rw [show n + 2 = (n + 1) + 1 by omega, a_eq_last, a_eq_last]
  constructor
  · intro h
    exact h ▸ next_admissible n
  · intro hadm
    have hle := Nat.sInf_le (show (tab n).getLastD 0 + 6 ∈ {p : ℕ | Adm (tab n) p} from hadm)
    have hs : (tab (n + 1)).getLastD 0 ≤ (tab n).getLastD 0 + 6 := by
      simpa [tab, List.getLastD_concat] using hle
    have hlt := (next_admissible n).2.1
    have h₁ := last_mod_six hn
    have h₂ := last_mod_six (show 2 ≤ n + 1 by omega)
    omega

/-- Unboundedly many greedy prefixes end at a prime with a prime six units later. -/
def H1 : Prop := ∀ B : ℕ, ∃ n : ℕ, B < n ∧ 2 ≤ n ∧ ((tab n).getLastD 0 + 6).Prime

/-- Beyond cofinally many cutoffs the first prime six-step survives the selected-prime residue tests. -/
def H2 : Prop := ∀ B : ℕ, ∃ C : ℕ, B ≤ C ∧ ∀ n : ℕ, C < n → 2 ≤ n →
  ((tab n).getLastD 0 + 6).Prime →
  (∀ j : ℕ, C < j → 2 ≤ j → ((tab j).getLastD 0 + 6).Prime → n ≤ j) →
  ∀ r ∈ tab n, 5 ≤ r → r ≤ n + 2 →
    ∃ c < r, ∀ x ∈ ((tab n).getLastD 0 + 6) :: tab n, x % r ≠ c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a211204.main := by
  classical
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨C, hBC, hs⟩ := h₂ B
  let n := Nat.find (h₁ C)
  have ⟨hCn, hn, hp⟩ := Nat.find_spec (h₁ C)
  have hm := hs n hCn hn hp (fun j hj hj2 hjp => Nat.find_min' (h₁ C) ⟨hj, hj2, hjp⟩)
  have hg := (gap_six_iff hn).mpr ((six_admissible_iff hn).mpr ⟨hp, hm⟩)
  refine ⟨n + 2, ⟨by omega, ?_⟩, by omega⟩
  rw [show (n + 2) - 1 = n + 1 by omega]
  exact hg

/-- The prime-candidate condition and the finite residue lift together characterize infinitude. -/
theorem target_iff_six_candidates : (type_of% @OMA.S_oeis_a211204.main) ↔ H1 ∧ H2 := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  intro h
  have hc (B : ℕ) : ∃ n : ℕ, B < n ∧ 2 ≤ n ∧ Adm (tab n) ((tab n).getLastD 0 + 6) := by
    obtain ⟨k, hk, hBk⟩ := h.exists_gt (max (B + 2) 3)
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 2 := ⟨k - 2, by omega⟩
    have hn : 2 ≤ n := by omega
    exact ⟨n, by omega, hn, (gap_six_iff hn).mp (by simpa using hk.2)⟩
  constructor
  · intro B
    obtain ⟨n, hBn, hn, hd⟩ := hc B
    exact ⟨n, hBn, hn, hd.1⟩
  · intro B
    obtain ⟨n, hBn, hn, hd⟩ := hc B
    refine ⟨n - 1, by omega, ?_⟩
    intro j hj _ _ hmin
    have hjn := hmin n (by omega) hn hd.1
    have he : j = n := by omega
    subst j
    exact ((six_admissible_iff hn).mp hd).2

end OMA.R_oeis_a211204_R1
