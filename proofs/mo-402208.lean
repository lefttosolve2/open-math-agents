import OMAStatements.S_mo_402208

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_402208.main := by
  intro p n hp hp5
  dsimp only
  have h2 : p % 2 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  have h3 : p % 3 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have ha_pos : 0 < (p + 3) / 6 := by omega
  have ha_lt : (p + 3) / 6 < p := by omega
  have : Fact p.Prime := ⟨hp⟩
  have h6ne : (6 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp h
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hp5' : p = 5 := by omega
    subst hp5'
    norm_num at hdvd
  have h6a : (6 : ZMod p) * ((p + 3) / 6 : ℕ) = 1 ∨ (6 : ZMod p) * ((p + 3) / 6 : ℕ) = -1 := by
    rcases hp6 with h1 | h5
    · right
      have heq : 6 * ((p + 3) / 6) + 1 = p := by omega
      have hz : ((6 * ((p + 3) / 6) + 1 : ℕ) : ZMod p) = 0 := by
        rw [heq]; exact ZMod.natCast_self p
      push_cast at hz
      linear_combination hz
    · left
      have heq : 6 * ((p + 3) / 6) = p + 1 := by omega
      have hz : ((6 * ((p + 3) / 6) : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := by rw [heq]
      push_cast at hz
      simpa [ZMod.natCast_self] using hz
  have hmod_iff : ∀ k : ℕ, k < p → (n % p = k ↔ (n : ZMod p) = (k : ZMod p)) := fun k hk => by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk]
  have h6mod_iff : ∀ k : ℕ, k < p → (6 * n % p = k ↔ (6 : ZMod p) * (n : ZMod p) = (k : ZMod p)) :=
    fun k hk => by
      have := ZMod.natCast_eq_natCast_iff' (6 * n) k p
      rw [Nat.mod_eq_of_lt hk] at this
      simpa [Nat.cast_mul] using this.symm
  have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have : ((p - 1 + 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.sub_add_cancel (by omega)]; exact ZMod.natCast_self p
    push_cast at this
    linear_combination this
  have hpma : ((p - (p + 3) / 6 : ℕ) : ZMod p) = -((p + 3) / 6 : ℕ) := by
    have : ((p - (p + 3) / 6 + (p + 3) / 6 : ℕ) : ZMod p) = 0 := by
      rw [Nat.sub_add_cancel (by omega)]; exact ZMod.natCast_self p
    push_cast at this
    linear_combination this
  rw [hmod_iff _ ha_lt, hmod_iff _ (by omega), h6mod_iff 1 (by omega), h6mod_iff (p - 1) (by omega),
    hpm1, hpma]
  simp only [Nat.cast_one]
  constructor
  · rintro (h | h) <;> rw [h]
    · exact h6a
    · rcases h6a with h1 | hm1
      · right; linear_combination -h1
      · left; linear_combination -hm1
  · rintro (h | h)
    · rcases h6a with h1 | hm1
      · left; exact mul_left_cancel₀ h6ne (h.trans h1.symm)
      · right; exact mul_left_cancel₀ h6ne (by linear_combination h + hm1)
    · rcases h6a with h1 | hm1
      · right; exact mul_left_cancel₀ h6ne (by linear_combination h + h1)
      · left; exact mul_left_cancel₀ h6ne (h.trans hm1.symm)
