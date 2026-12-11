import OMAReductions.R_oeis_a130654_R1

-- Credit: @y9295915-pixel
namespace OMA.R_oeis_a130654_R1_H2_R1

/-- Integer power sum over a complete system of residues modulo p^k. -/
def powerSum (p k e : ℕ) : ℕ := ∑ a ∈ Finset.range (p^k), a^e

/-- An exact divisibility test for the valuation of an even Bernoulli number. -/
def H1 : Prop := ∀ p k e : ℕ, p.Prime → 5 ≤ p → 0 < k → 4 ≤ e → Even e →
    ((k : ℤ) ≤ padicValRat p (bernoulli e) ↔ p^(2*k) ∣ powerSum p k e)

/-- The remaining condition uses only integer powers, factorials and divisibility. -/
def H2 : Prop := ∀ p m : ℕ, p.Prime → 5 ≤ p → 0 < m →
    let l := 2*m % (p-1)
    let k := padicValNat p (2*(p*m)).factorial - padicValNat p (4^(p*m)-1) + 1
    0 < l → p^6 ∣ powerSum p 3 (p*l) → ¬ p^(2*k) ∣ powerSum p k (2*(p*m))

theorem main : H1 → H2 → OMA.R_oeis_a130654_R1.H2 := by
  intro test exclude p m hp hp5 hm
  let : Fact p.Prime := ⟨hp⟩
  let l := 2*m % (p-1)
  dsimp only
  intro hl hdiag
  change 0 < l at hl
  change 2 ≤ padicValRat p (bernoulli (p*l) / ((p*l : ℕ) : ℚ)) at hdiag
  have hlp : l < p := (Nat.mod_lt _ (by omega : 0 < p-1)).trans (by omega)
  have hnd : ¬ p ∣ l := Nat.not_dvd_of_pos_of_lt hl hlp
  have he : 2 ∣ l := (Nat.dvd_mod_iff (show 2 ∣ p-1 from by
    have := hp.odd_of_ne_two (by omega); obtain ⟨a, ha⟩ := this; omega)).mpr (dvd_mul_right 2 m)
  have hd : p*l ≠ 0 := Nat.mul_ne_zero hp.ne_zero hl.ne'
  have hb : bernoulli (p*l) ≠ 0 := by intro hz; simp [hz] at hdiag
  rw [padicValRat.div hb (by exact_mod_cast hd), padicValRat.of_nat,
    padicValNat.mul hp.ne_zero hl.ne', padicValNat_self, padicValNat.eq_zero_of_not_dvd hnd] at hdiag
  have hlarge : 4 ≤ p*l := by nlinarith
  have hcrit := (test p 3 (p*l) hp hp5 (by decide) hlarge ((even_iff_two_dvd.mpr he).mul_left p)).mp (by omega)
  let k := padicValNat p (2*(p*m)).factorial - padicValNat p (4^(p*m)-1) + 1
  have hno : ¬ p^(2*k) ∣ powerSum p k (2*(p*m)) := exclude p m hp hp5 hm hl hcrit
  have hpos : 0 < k := Nat.succ_pos _
  have hn : 4 ≤ 2*(p*m) := by nlinarith
  have hlt := lt_of_not_ge (fun h => hno ((test p k (2*(p*m)) hp hp5 hpos hn (even_two_mul _)).mp h))
  have hbudget := Adamchuk.absorb hp5 (Nat.mul_pos hp.pos hm) (dvd_mul_right p m)
  dsimp [k] at hlt
  omega

end OMA.R_oeis_a130654_R1_H2_R1
