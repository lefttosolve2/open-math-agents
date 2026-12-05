import OMAReductions.R_mo_306499_R1

/-! The proper exponential divisors of a power with primitive base. -/

private theorem exponent_divides {a b g k : ℕ}
    (primitive : ∀ c d : ℕ, c ^ d = a → d = 1)
    (gpos : 0 < g) (heq : b ^ k = a ^ g) : k ∣ g := by
  obtain ⟨c, _, ha⟩ := Nat.exists_eq_pow_of_pow_eq_pow
    (Or.inr gpos.ne' : k ≠ 0 ∨ g ≠ 0) heq
  have h := primitive _ _ ha.symm
  have hkd := Nat.gcd_dvd_left k g
  have hgd := Nat.gcd_dvd_right k g
  have hkg : k = Nat.gcd k g := by
    calc
      k = (k / Nat.gcd k g) * Nat.gcd k g := (Nat.div_mul_cancel hkd).symm
      _ = Nat.gcd k g := by rw [h, one_mul]
  rwa [← hkg] at hgd

private theorem power_and_exponent {a b g k : ℕ}
    (primitive : ∀ c d : ℕ, c ^ d = a → d = 1)
    (gpos : 0 < g) (heq : b ^ k = a ^ g) :
    k ∣ g ∧ b = a ^ (g / k) := by
  have hdvd := exponent_divides primitive gpos heq
  have hk : k ≠ 0 := by
    intro h
    simp [h, gpos.ne'] at hdvd
  refine ⟨hdvd, Nat.pow_left_injective hk ?_⟩
  change b ^ k = (a ^ (g / k)) ^ k
  rw [← pow_mul, Nat.div_mul_cancel hdvd, heq]

private theorem exactDivisors {a g : ℕ}
    (primitive : ∀ c d : ℕ, c ^ d = a → d = 1)
    (a2 : 2 ≤ a) (gpos : 0 < g) :
    OMA.S_mo_306499.expDivisors (a ^ g) = g.divisors ∪ g.properDivisors.image (a ^ ·) := by
  have glt : g < a^g := g.lt_two_pow_self.trans_le (Nat.pow_le_pow_left a2 g)
  ext i
  rw [OMA.S_mo_306499.expDivisors, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_union,
    Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨hne, ⟨⟨b,k⟩, hp, hi⟩⟩
    have he := (Finset.mem_filter.mp hp).2
    change b ^ k = a ^ g at he
    obtain ⟨hk, hb⟩ := power_and_exponent primitive gpos he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · right
      use g / k
      refine ⟨Nat.mem_properDivisors.mpr ⟨?_, ?_⟩, hb.symm⟩
      · exact ⟨k, (Nat.div_mul_cancel hk).symm⟩
      · have hle := Nat.div_le_self g k
        apply lt_of_le_of_ne hle
        intro eq
        exact hne (hb.trans (congrArg (a ^ ·) eq))
    · exact Or.inl ⟨hk, gpos.ne'⟩
  · intro hi
    rcases hi with ⟨hi, _⟩ | ⟨k, hk, eq⟩
    · have hig : i ≤ g := Nat.le_of_dvd gpos hi
      have gb : g / i ≤ g := Nat.div_le_self _ _
      have bb : a ^ (g/i) ≤ a ^ g := Nat.pow_le_pow_right (by omega) gb
      refine ⟨(hig.trans_lt glt).ne, ⟨(a ^ (g/i), i), ?_, by simp⟩⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
          by change (a ^ (g/i)) ^ i = a ^ g; rw [← pow_mul, Nat.div_mul_cancel hi]⟩
    · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hk
      have hb : a ^ k < a ^ g := Nat.pow_lt_pow_right (by omega) hlt
      have hq : g / k ≤ g := Nat.div_le_self _ _
      subst i
      refine ⟨hb.ne, ⟨(a ^ k, g / k), ?_, by simp⟩⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
          by change (a ^ k) ^ (g / k) = a ^ g; rw [←pow_mul, Nat.mul_div_cancel' hdvd]⟩

theorem OMA.solution : OMA.R_mo_306499_R1.H1 := by
  intro a g primitive
  have a2 : 2 ≤ a := by
    by_contra hn
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl
    · have h := primitive 0 2 (by decide)
      omega
    · have h := primitive 1 0 (by decide)
      omega
  by_cases hg : g = 0
  · subst g
    simp [OMA.S_mo_306499.t]
  · have h : ¬ a ^ g ≤ 1 := by
      have hp : a ≤ a ^ g := le_self_pow (by omega) hg
      omega
    rw [OMA.S_mo_306499.t, if_neg h, exactDivisors primitive a2 (Nat.pos_of_ne_zero hg)]
