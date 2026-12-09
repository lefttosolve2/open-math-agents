import OMAStatements.S_mo_510049

open OMA.S_mo_510049

lemma jac_neg_f (f p : ℕ) (hf : f % 4 = 3) (hp : Odd p) (hfp : p % f = 1) :
    jacobiSym (-(f : ℤ)) p = 1 := by
  have hfodd : Odd f := Nat.odd_iff.mpr (by omega)
  have hmod : jacobiSym (p : ℤ) f = 1 := by
    rw [jacobiSym.mod_left]
    have : (p : ℤ) % (f : ℤ) = 1 := by exact_mod_cast hfp
    rw [this, jacobiSym.one_left]
  rw [jacobiSym.neg _ hp]
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp with ⟨m, hm⟩
    omega
  rcases hp4 with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, ← jacobiSym.quadratic_reciprocity_one_mod_four h hfodd, hmod]
    norm_num
  · rw [ZMod.χ₄_nat_three_mod_four h, jacobiSym.quadratic_reciprocity_three_mod_four hf h, hmod]
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_510049.main := by
  intro n k f g hn hk _hf hf4 hfk hng p hp hpk s hs x hx hidx
  have : Fact p.Prime := ⟨hp⟩
  have hkpos : 0 < k := hk.pos
  have hdvd : 2 * k ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_le).1 hpk.symm
  obtain ⟨t, ht⟩ := hdvd
  have hp1 := hp.one_lt
  have hm : p - 1 = 2 * (k * t) := by rw [ht]; ring
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      simp at hm
      omega
    · exact h
  have hp' : p = 2 * (k * t) + 1 := by omega
  have hpodd : Odd p := ⟨k * t, hp'⟩
  have hcard : orderOf x * k = p - 1 := by
    have h1 := Subgroup.card_mul_index (Subgroup.zpowers x)
    rw [Nat.card_zpowers, hidx, Nat.card_eq_fintype_card, ZMod.card_units] at h1
    exact h1
  have hord : orderOf x = 2 * t := by
    have : orderOf x * k = (2 * t) * k := by rw [hcard, hm]; ring
    exact Nat.eq_of_mul_eq_mul_right hkpos this
  have hxt : (x : ZMod p) ^ t = -1 := by
    have h2 : ((x : ZMod p) ^ t) * ((x : ZMod p) ^ t) = 1 := by
      have h4 : x ^ (t + t) = 1 := by
        have : t + t = orderOf x := by omega
        rw [this]
        exact pow_orderOf_eq_one x
      have h3 := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) h4
      simpa [pow_add] using h3
    rcases mul_self_eq_one_iff.1 h2 with h | h
    · exfalso
      have h5 : x ^ t = 1 := Units.ext (by simpa using h)
      have h6 := orderOf_dvd_of_pow_eq_one h5
      rw [hord] at h6
      have := Nat.le_of_dvd htpos h6
      omega
    · exact h
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h3 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h3
    omega
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h
    exact h2ne (by linear_combination -h)
  have hxns : ¬ IsSquare (x : ZMod p) := by
    rintro ⟨z, hz⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    have h1 := ZMod.pow_card_sub_one_eq_one hz0
    have h7 : (x : ZMod p) ^ (k * t) = 1 := by
      rw [hz, ← sq, ← pow_mul, ← hm]
      exact h1
    have h8 : (x : ZMod p) ^ (k * t) = -1 := by
      rw [mul_comm, pow_mul, hxt, hk.neg_one_pow]
    rw [h8] at h7
    exact hneg h7
  have h1s : (1 + s) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hx
    exact h2ne (by linear_combination h - hx)
  have hxsq : (x : ZMod p) * (1 + s) ^ 2 = 1 - (n : ZMod p) := by
    calc (x : ZMod p) * (1 + s) ^ 2 = ((x : ZMod p) * (1 + s)) * (1 + s) := by ring
      _ = (1 - s) * (1 + s) := by rw [hx]
      _ = 1 - s ^ 2 := by ring
      _ = 1 - (n : ZMod p) := by rw [hs]
  have hns : ¬ IsSquare (((1 : ℤ) - n : ℤ) : ZMod p) := by
    rintro ⟨w, hw⟩
    apply hxns
    refine ⟨w * (1 + s)⁻¹, ?_⟩
    have e : (x : ZMod p) * (1 + s) ^ 2 = w * w := by
      rw [hxsq]
      push_cast at hw
      exact hw
    calc (x : ZMod p) = ((x : ZMod p) * (1 + s) ^ 2) * ((1 + s)⁻¹ * (1 + s)⁻¹) := by
          field_simp
      _ = w * w * ((1 + s)⁻¹ * (1 + s)⁻¹) := by rw [e]
      _ = _ := by ring
  have hleg : legendreSym p ((1 : ℤ) - n) = -1 := (legendreSym.eq_neg_one_iff p).2 hns
  have hngz : (1 : ℤ) - n = -(f : ℤ) * (g : ℤ) ^ 2 := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hng
    push_cast [Nat.cast_sub hn.le] at h
    linarith
  have hcast0 : (((1 : ℤ) - n : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    rw [← hxsq]
    exact mul_ne_zero x.ne_zero (pow_ne_zero 2 h1s)
  have hg0 : ((g : ℤ) : ZMod p) ≠ 0 := by
    intro h
    apply hcast0
    rw [hngz]
    push_cast at h ⊢
    rw [h]
    simp
  rw [hngz, legendreSym.mul, legendreSym.sq_one' p hg0, mul_one] at hleg
  rw [jacobiSym.legendreSym.to_jacobiSym] at hleg
  have hfd : f ∣ p - 1 := by
    rw [hm]
    exact Dvd.dvd.mul_left (hfk.mul_right t) 2
  have hfp : p % f = 1 := by
    have h9 := (Nat.modEq_iff_dvd' hp.one_le).2 hfd
    unfold Nat.ModEq at h9
    rw [← h9]
    exact Nat.mod_eq_of_lt (by omega)
  rw [jac_neg_f f p hf4 hpodd hfp] at hleg
  norm_num at hleg
