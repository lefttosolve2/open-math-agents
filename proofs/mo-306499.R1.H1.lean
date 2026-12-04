import OMAReductions.R_mo_306499_R1
import Mathlib

lemma mo306499_mem_of {n x c d : ℕ} (hc : c ≤ n) (hd : d ≤ n) (he : c ^ d = n)
    (hx : x = c ∨ x = d) (hxn : x ≠ n) : x ∈ OMA.S_mo_306499.expDivisors n := by
  unfold OMA.S_mo_306499.expDivisors
  apply Finset.mem_erase.mpr
  refine ⟨hxn, ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨(c, d), ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hc), Finset.mem_range.mpr (Nat.lt_succ_of_le hd)⟩,
      he⟩
  · rcases hx with hx | hx
    · first
        | (rw [hx]; exact Finset.mem_insert_self _ _)
        | simp [hx]
    · first
        | (rw [hx]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        | simp [hx]

lemma mo306499_of_mem {n x : ℕ} (h : x ∈ OMA.S_mo_306499.expDivisors n) :
    x ≠ n ∧ ∃ c d : ℕ, c ≤ n ∧ d ≤ n ∧ c ^ d = n ∧ (x = c ∨ x = d) := by
  unfold OMA.S_mo_306499.expDivisors at h
  obtain ⟨hxn, hb⟩ := Finset.mem_erase.mp h
  obtain ⟨⟨c, d⟩, hp, hxp⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨hp1, he⟩ := Finset.mem_filter.mp hp
  obtain ⟨hc, hd⟩ := Finset.mem_product.mp hp1
  have hc' : c < n + 1 := Finset.mem_range.mp hc
  have hd' : d < n + 1 := Finset.mem_range.mp hd
  have he' : c ^ d = n := he
  have hxx : x = c ∨ x = d := by
    rcases Finset.mem_insert.mp hxp with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Finset.mem_singleton.mp h1)
  exact ⟨hxn, c, d, by omega, by omega, he', hxx⟩

theorem OMA.solution : OMA.R_mo_306499_R1.H1 := by
  intro a g ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := ha 0 2 (by norm_num)
    omega
  have ha1 : a ≠ 1 := by
    rintro rfl
    have := ha 1 0 (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    simp [OMA.S_mo_306499.t]
  · have hglt : g < a ^ g := Nat.lt_pow_self (by omega)
    have hpow : 1 < a ^ g := by omega
    have key : ∀ c d : ℕ, c ^ d = a ^ g → d ∣ g ∧ c = a ^ (g / d) := by
      intro c d hcd
      have hd0 : d ≠ 0 := by
        rintro rfl
        rw [pow_zero] at hcd
        omega
      obtain ⟨h, d', g', hh, hcop, hd, hg'⟩ :=
        Nat.exists_coprime' (Nat.gcd_pos_of_pos_right d hg)
      have h1 : (c ^ d') ^ h = (a ^ g') ^ h := by
        rw [← pow_mul, ← pow_mul, ← hd, ← hg']
        exact hcd
      have hh0 : h ≠ 0 := by omega
      have h2 : c ^ d' = a ^ g' := Nat.pow_left_injective hh0 h1
      obtain ⟨e, hce, hae⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow hcop h2
      have hd1 : d' = 1 := ha e d' hae.symm
      rw [hd1, one_mul] at hd
      rw [hd1, pow_one] at hae
      have hgd : g = g' * d := by rw [hg', hd]
      have hdiv : g / d = g' := by
        rw [hgd]
        exact Nat.mul_div_cancel g' (by omega)
      refine ⟨Dvd.intro_left g' hgd.symm, ?_⟩
      rw [hdiv, hce, hae]
    have hset : OMA.S_mo_306499.expDivisors (a ^ g) =
        g.divisors ∪ g.properDivisors.image (fun e => a ^ e) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxn, c, d, hc, hd, he, hxx⟩ := mo306499_of_mem hx
        obtain ⟨hdg, hca⟩ := key c d he
        rw [Finset.mem_union]
        rcases hxx with hxc | hxd
        · right
          rw [Finset.mem_image]
          have hlt : g / d < g := by
            rcases Nat.lt_or_ge (g / d) g with hl | hl
            · exact hl
            · exfalso
              apply hxn
              have h3 : g / d = g := le_antisymm (Nat.div_le_self g d) hl
              rw [hxc, hca, h3]
          refine ⟨g / d, ?_, ?_⟩
          · rw [Nat.mem_properDivisors]
            exact ⟨Nat.div_dvd_of_dvd hdg, hlt⟩
          · show a ^ (g / d) = x
            rw [hxc, hca]
        · left
          rw [Nat.mem_divisors, hxd]
          exact ⟨hdg, by omega⟩
      · intro hx
        rcases Finset.mem_union.mp hx with h | h
        · obtain ⟨hxg, _⟩ := Nat.mem_divisors.mp h
          have hxle : x ≤ g := Nat.le_of_dvd hg hxg
          refine mo306499_mem_of (c := a ^ (g / x)) (d := x) ?_ ?_ ?_ ?_ ?_
          · exact Nat.pow_le_pow_right (by omega) (Nat.div_le_self g x)
          · omega
          · rw [← pow_mul, Nat.div_mul_cancel hxg]
          · exact Or.inr rfl
          · omega
        · obtain ⟨e, he, hex⟩ := Finset.mem_image.mp h
          obtain ⟨heg, helt⟩ := Nat.mem_properDivisors.mp he
          have hex' : x = a ^ e := hex.symm
          refine mo306499_mem_of (c := a ^ e) (d := g / e) ?_ ?_ ?_ ?_ ?_
          · exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt helt)
          · have := Nat.div_le_self g e
            omega
          · rw [← pow_mul, Nat.mul_div_cancel' heg]
          · exact Or.inl hex'
          · rw [hex']
            exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by omega) helt)
    unfold OMA.S_mo_306499.t
    rw [if_neg (Nat.not_le.mpr hpow), hset]
