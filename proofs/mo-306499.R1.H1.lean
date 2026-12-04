import OMAReductions.R_mo_306499_R1

/-! The exponent-divisor classification follows Gerhard Paseman’s answer to MathOverflow
question 306499. Taking a union counts a number occurring as both a base and an exponent once. -/

namespace ExpDivisorFormula

open OMA.S_mo_306499

lemma mem_expDivisor {n x : ℕ} : x ∈ expDivisors n ↔
    x ≠ n ∧ ∃ b d : ℕ, b ≤ n ∧ d ≤ n ∧ b ^ d = n ∧ (x = b ∨ x = d) := by
  simp only [expDivisors, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_insert,
    Finset.mem_singleton, Prod.exists]
  aesop

lemma classify {a g b d : ℕ} (ha : ∀ c e : ℕ, c ^ e = a → e = 1)
    (hg : g ≠ 0) (h : b ^ d = a ^ g) : ∃ e, e * d = g ∧ b = a ^ e := by
  obtain ⟨c,hb,hc⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inr hg) h
  have hd := ha c _ hc.symm
  have hde : d = Nat.gcd d g := by
    have hdiv := Nat.div_mul_cancel (Nat.gcd_dvd_left d g)
    rw [hd, one_mul] at hdiv
    exact hdiv.symm
  rw [hd, pow_one] at hc
  refine ⟨g / Nat.gcd d g, ?_, by simpa [hc] using hb⟩
  conv_lhs => rhs; rw [hde]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_right d g)

lemma factors {a g : ℕ} (ha : ∀ c e : ℕ, c ^ e = a → e = 1) (ha' : 1 < a) (hg : 0 < g) :
    expDivisors (a ^ g) = g.divisors ∪ g.properDivisors.image (fun e => a ^ e) := by
  have hgap : g < a ^ g := Nat.lt_pow_self ha'
  ext x
  rw [mem_expDivisor, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hx, b, d, -, -, hb, hchoice⟩
    obtain ⟨e, hed, hbe⟩ := classify ha hg.ne' hb
    have he : e ∣ g := ⟨d, hed.symm⟩
    have hd : d ∣ g := ⟨e, by simpa [mul_comm] using hed.symm⟩
    rcases hchoice with rfl | rfl
    · right
      refine ⟨e, Nat.mem_properDivisors.mpr ⟨he, ?_⟩, hbe.symm⟩
      apply lt_of_le_of_ne (Nat.le_of_dvd hg he)
      rintro rfl
      exact hx hbe
    · exact Or.inl (Nat.mem_divisors.mpr ⟨hd,hg.ne'⟩)
  · have mk {e d : ℕ} (hed : e*d = g) :
        ∃ b k : ℕ, b ≤ a^g ∧ k ≤ a^g ∧ b^k = a^g ∧ b = a^e ∧ k = d := by
      have he : e ∣ g := ⟨d, hed.symm⟩
      have hd : d ∣ g := ⟨e, by simpa [mul_comm] using hed.symm⟩
      exact ⟨a^e,d, Nat.pow_le_pow_right (by omega) (Nat.le_of_dvd hg he),
        (Nat.le_of_dvd hg hd).trans hgap.le, by rw [← pow_mul, hed], rfl, rfl⟩
    rintro (hd | ⟨e, he, rfl⟩)
    · obtain ⟨d, hd⟩ := (Nat.mem_divisors.mp hd).1
      obtain ⟨b,k,hb,hk,hpow,-,hkd⟩ := mk (by simpa [mul_comm] using hd.symm : d*x = g)
      have hx : x ∣ g := ⟨d, hd⟩
      exact ⟨((Nat.le_of_dvd hg hx).trans_lt hgap).ne, b,k,hb,hk,hpow,Or.inr hkd.symm⟩
    · obtain ⟨dvd,hlt⟩ := Nat.mem_properDivisors.mp he
      obtain ⟨d,hd⟩ := dvd
      obtain ⟨b,k,hb,hk,hpow,hbe,-⟩ := mk hd.symm
      exact ⟨(Nat.pow_lt_pow_right ha' hlt).ne, b,k,hb,hk,hpow,Or.inl hbe.symm⟩

end ExpDivisorFormula

theorem OMA.solution : OMA.R_mo_306499_R1.H1 := by
  intro a g ha
  have ha' : 1 < a := by
    by_contra! h
    interval_cases a
    · have := ha 0 2 (by decide)
      omega
    · have := ha 1 2 (by decide)
      omega
  by_cases hg : g = 0
  · simp [hg, OMA.S_mo_306499.t]
  have hpos := one_lt_pow₀ ha' hg
  rw [OMA.S_mo_306499.t, if_neg (not_le.mpr hpos), ExpDivisorFormula.factors ha ha' (Nat.pos_of_ne_zero hg)]
