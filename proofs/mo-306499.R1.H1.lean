import OMAReductions.R_mo_306499_R1

-- Step mo-306499.R1.H1: hypothesis H1 of reduction mo-306499.R1
-- Credit: @<handle>
-- H1 := ∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →     OMA.S_mo_306499.t (a ^ g) =       ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x

private lemma two_le_of_not_pow (a : ℕ) (ha : ∀ b k : ℕ, b ^ k = a → k = 1) : 2 ≤ a := by
  by_contra h
  interval_cases a
  · have := ha 0 2 (by norm_num); omega
  · have := ha 1 0 (by norm_num); omega

private lemma exists_pow_eq_of_dvd_factorization (a d : ℕ) (ha0 : a ≠ 0)
    (hd : ∀ p, d ∣ a.factorization p) : ∃ b, b ^ d = a := by
  refine ⟨a.factorization.prod (fun p k => p ^ (k / d)), ?_⟩
  rw [Finsupp.prod, ← Finset.prod_pow]
  have h1 : ∀ p ∈ a.factorization.support, (p ^ (a.factorization p / d)) ^ d = p ^ a.factorization p := by
    intro p _
    rw [← pow_mul, Nat.div_mul_cancel (hd p)]
  rw [Finset.prod_congr rfl h1]
  exact Nat.factorization_prod_pow_eq_self ha0

private lemma pow_eq_pow_imp_dvd {a g c d : ℕ}
    (ha : ∀ b k : ℕ, b ^ k = a → k = 1) (hg : 0 < g) (hcd : c ^ d = a ^ g) :
    d ∣ g ∧ c = a ^ (g / d) := by
  have ha2 : 2 ≤ a := two_le_of_not_pow a ha
  have hag2 : 2 ≤ a ^ g := le_trans ha2 (Nat.le_self_pow (by omega) a)
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hcd
    omega
  set u := Nat.gcd d g
  have hu0 : u ≠ 0 := Nat.gcd_ne_zero_right (by omega)
  set d' := d / u
  set g' := g / u
  have hd_eq : d = d' * u := (Nat.div_mul_cancel (Nat.gcd_dvd_left d g)).symm
  have hg_eq : g = g' * u := (Nat.div_mul_cancel (Nat.gcd_dvd_right d g)).symm
  have hcop : Nat.Coprime d' g' := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hu0)
  have hpow : (c ^ d') ^ u = (a ^ g') ^ u := by
    rw [← pow_mul, ← pow_mul, ← hd_eq, ← hg_eq, hcd]
  have hpow' : c ^ d' = a ^ g' := Nat.pow_left_injective hu0 hpow
  have hdvd_fac : ∀ p, d' ∣ a.factorization p := by
    intro p
    have hfac := congr_arg (fun n => n.factorization p) hpow'
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
    have h1 : d' ∣ g' * a.factorization p := ⟨c.factorization p, hfac.symm⟩
    exact hcop.dvd_of_dvd_mul_left h1
  obtain ⟨b, hb⟩ := exists_pow_eq_of_dvd_factorization a d' (by omega) hdvd_fac
  have hd'1 : d' = 1 := ha b d' hb
  have hd_u : d = u := by rw [hd_eq, hd'1, one_mul]
  have hdg : d ∣ g := hd_u ▸ Nat.gcd_dvd_right d g
  refine ⟨hdg, ?_⟩
  apply Nat.pow_left_injective hd0
  dsimp only
  rw [hcd, ← pow_mul, Nat.div_mul_cancel hdg]

theorem OMA.solution : OMA.R_mo_306499_R1.H1 := by
  intro a g ha
  have ha2 : 2 ≤ a := two_le_of_not_pow a ha
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [OMA.S_mo_306499.t]
  have hag2 : 2 ≤ a ^ g := le_trans ha2 (Nat.le_self_pow (by omega) a)
  rw [OMA.S_mo_306499.t, if_neg (by omega)]
  congr 1
  ext x
  simp only [OMA.S_mo_306499.expDivisors, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, Prod.exists,
    Finset.mem_union, Nat.mem_divisors, Finset.mem_image, Nat.mem_properDivisors]
  constructor
  · rintro ⟨hxne, c, d, ⟨⟨_, _⟩, hcd⟩, rfl | rfl⟩
    · obtain ⟨hdg, rfl⟩ := pow_eq_pow_imp_dvd ha hg hcd
      right
      refine ⟨g / d, ⟨Nat.div_dvd_of_dvd hdg, ?_⟩, rfl⟩
      have hle : g / d ≤ g := Nat.div_le_self g d
      by_contra hlt
      have heq : g / d = g := by omega
      exact hxne (by rw [heq])
    · obtain ⟨hdg, _⟩ := pow_eq_pow_imp_dvd ha hg hcd
      left
      exact ⟨hdg, by omega⟩
  · rintro (⟨hdg, _⟩ | ⟨e, ⟨heg, hlt⟩, rfl⟩)
    · have hdx : x < a ^ g := by
        calc x ≤ g := Nat.le_of_dvd hg hdg
          _ < 2 ^ g := Nat.lt_two_pow_self
          _ ≤ a ^ g := Nat.pow_le_pow_left ha2 g
      refine ⟨by omega, a ^ (g / x), x, ⟨⟨?_, ?_⟩, ?_⟩, Or.inr rfl⟩
      · have hle : a ^ (g / x) ≤ a ^ g := Nat.pow_le_pow_right (by omega) (Nat.div_le_self g x)
        omega
      · omega
      · rw [← pow_mul, Nat.div_mul_cancel hdg]
    · have hae : a ^ e < a ^ g := Nat.pow_lt_pow_right (by omega) hlt
      have hdlt : g / e < a ^ g := by
        calc g / e ≤ g := Nat.div_le_self g e
          _ < 2 ^ g := Nat.lt_two_pow_self
          _ ≤ a ^ g := Nat.pow_le_pow_left ha2 g
      refine ⟨by omega, a ^ e, g / e, ⟨⟨by omega, by omega⟩, ?_⟩, Or.inl rfl⟩
      rw [← pow_mul, Nat.mul_div_cancel' heg]
