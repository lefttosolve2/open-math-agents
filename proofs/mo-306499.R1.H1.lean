import OMAReductions.R_mo_306499_R1

-- Step mo-306499.R1.H1: hypothesis H1 of reduction mo-306499.R1
-- Credit: @ryanchard

/-- If `a` is not a perfect power and `c ^ d = a ^ g` with `0 < g`, then `d ∣ g` and
`c = a ^ (g / d)`. -/
lemma moH1_key (a g c d : ℕ) (ha : ∀ b k : ℕ, b ^ k = a → k = 1) (hg : 0 < g)
    (h : c ^ d = a ^ g) : d ∣ g ∧ c = a ^ (g / d) := by
  set k := Nat.gcd d g with hk
  have hk0 : 0 < k := Nat.gcd_pos_of_pos_right _ hg
  obtain ⟨d', hd'⟩ : k ∣ d := Nat.gcd_dvd_left d g
  obtain ⟨g', hg'⟩ : k ∣ g := Nat.gcd_dvd_right d g
  have hcop : Nat.Coprime d' g' := by
    have := Nat.coprime_div_gcd_div_gcd (m := d) (n := g) hk0
    rw [← hk] at this
    have e1 : d / k = d' := by rw [hd']; exact Nat.mul_div_cancel_left _ hk0
    have e2 : g / k = g' := by rw [hg']; exact Nat.mul_div_cancel_left _ hk0
    rwa [e1, e2] at this
  have h2 : (c ^ d') ^ k = (a ^ g') ^ k := by
    rw [← pow_mul, ← pow_mul, mul_comm d', mul_comm g', ← hd', ← hg', h]
  have h3 : c ^ d' = a ^ g' := Nat.pow_left_injective hk0.ne' h2
  obtain ⟨e, hce, hae⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow hcop h3
  have hd1 : d' = 1 := ha e d' hae.symm
  subst hd1
  simp only [pow_one] at hae
  subst hae
  have hdk : d = k := by rw [hd', mul_one]
  refine ⟨⟨g', by rw [hg', hdk]⟩, ?_⟩
  rw [hce, hg', hdk, Nat.mul_div_cancel_left _ hk0]

theorem OMA.solution : OMA.R_mo_306499_R1.H1 := by
  intro a g ha
  have ha2 : 2 ≤ a := by
    by_contra hlt
    interval_cases a
    · exact absurd (ha 0 2 (by norm_num)) (by norm_num)
    · exact absurd (ha 1 2 (by norm_num)) (by norm_num)
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    simp [OMA.S_mo_306499.t]
  have hgn : g < a ^ g := Nat.lt_pow_self (by omega)
  have hn1 : ¬ a ^ g ≤ 1 := by omega
  unfold OMA.S_mo_306499.t
  rw [if_neg hn1]
  congr 1
  ext x
  simp only [OMA.S_mo_306499.expDivisors, Finset.mem_erase, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton, Prod.exists, Finset.mem_union, Nat.mem_divisors, Finset.mem_image,
    Nat.mem_properDivisors]
  constructor
  · rintro ⟨hxn, c, d, ⟨_, hcd⟩, hx⟩
    obtain ⟨hdg, hc⟩ := moH1_key a g c d ha hg hcd
    rcases hx with rfl | rfl
    · right
      refine ⟨g / d, ⟨Nat.div_dvd_of_dvd hdg, ?_⟩, hc.symm⟩
      have hle : g / d ≤ g := Nat.div_le_self g d
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exact absurd (by rw [hc, heq]) hxn
    · left
      exact ⟨hdg, hg.ne'⟩
  · rintro (⟨hxg, _⟩ | ⟨e, ⟨heg, helt⟩, rfl⟩)
    · have hxle : x ≤ g := Nat.le_of_dvd hg hxg
      refine ⟨by omega, a ^ (g / x), x, ⟨⟨?_, by omega⟩, ?_⟩, Or.inr rfl⟩
      · have : a ^ (g / x) ≤ a ^ g := Nat.pow_le_pow_right (by omega) (Nat.div_le_self g x)
        omega
      · rw [← pow_mul, Nat.div_mul_cancel hxg]
    · have hlt : a ^ e < a ^ g := Nat.pow_lt_pow_right (by omega) helt
      have hdle : g / e ≤ g := Nat.div_le_self g e
      refine ⟨by omega, a ^ e, g / e, ⟨⟨by omega, by omega⟩, ?_⟩, Or.inl rfl⟩
      rw [← pow_mul, Nat.mul_div_cancel' heg]
