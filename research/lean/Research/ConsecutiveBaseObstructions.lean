import Research.BoundedBaseObstruction

/-! Five consecutive exponents in OEIS A283450 for which none of the bases 2, 3, 4 or 5 works. -/
namespace ConsecutiveBaseObstructions

/-- Rows correspond to exponents 355 through 359 and columns to bases 2 through 5. -/
private def factors : List (List ℕ) :=
  [[2,3,2,7], [11,7,7,5], [2,5,2,11], [5,3,43,13], [2,5,2,3]]

private theorem table :
    ∀ j : Fin 5, ∀ i : Fin 4,
      let h := 355+j.val
      let a := 2+i.val
      let q := (factors[j.val]!)[i.val]!
      q.Prime ∧ q < 355 ∧ q ∣ h*(a^h-1)+1 ∧ q ∣ 2582580 ∧
        ((a.Coprime q ∧ q.totient ∣ 2582580) ∨ q ∣ a) := by
  decide +kernel

/-- When the prime divides the base, every positive power vanishes modulo that prime. -/
private theorem shift_nonunit {a h q t : ℕ} (ha : 0 < a) (hh : 0 < h) (hqa : q ∣ a)
    (hd : q ∣ h*(a^h-1)+1) (ht : q ∣ t) : q ∣ (h+t)*(a^(h+t)-1)+1 := by
  have zeroPow (k : ℕ) (hk : 0 < k) : a^k ≡ 0 [MOD q] :=
    Nat.modEq_zero_iff_dvd.mpr (hqa.trans (dvd_pow_self a (by omega)))
  have he : h+t ≡ h [MOD q] := by
    simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr ht).add_left h
  have hp := (zeroPow (h+t) (by omega)).trans (zeroPow h hh).symm
  have hv := (he.mul (hp.sub_right (pow_pos ha _) (pow_pos ha _))).add_right 1
  exact (hv.dvd_iff (dvd_refl q)).mpr hd

/-- For every multiple of 2,582,580 the five exponents starting 355 places later
give composite values at every integer base from 2 to 5. -/
theorem five_consecutive (k j a : ℕ) (hj : j < 5) (ha : 2 ≤ a) (h5 : a ≤ 5) :
    let n := 355 + k*2582580 + j
    ¬ (n * (a^n - 1) + 1).Prime := by
  let q := (factors[j]!)[a-2]!
  have data := table ⟨j,hj⟩ ⟨a-2,by omega⟩
  change q.Prime ∧ q < 355 ∧ q ∣ (355+j)*((2+(a-2))^(355+j)-1)+1 ∧
    q ∣ 2582580 ∧ (((2+(a-2)).Coprime q ∧ q.totient ∣ 2582580) ∨ q ∣ 2+(a-2)) at data
  rw [show 2+(a-2)=a by omega] at data
  obtain ⟨hq,hsmall,hd,hperiod,hcase⟩ := data
  have shift : q ∣ k*2582580 := hperiod.trans (dvd_mul_left _ _)
  have hdiv : q ∣ (355+j+k*2582580)*(a^(355+j+k*2582580)-1)+1 := by
    rcases hcase with ⟨hc,ht⟩ | hqa
    · exact BoundedBaseObstruction.anchor_divides (by omega) hc hd shift
        (ht.trans (dvd_mul_left _ _))
    · exact shift_nonunit (by omega) (by omega) hqa hd shift
  dsimp only
  rw [show 355+k*2582580+j=355+j+k*2582580 by omega]
  let n := 355+j+k*2582580
  change q ∣ n*(a^n-1)+1 at hdiv
  have hn : 355 ≤ n := by dsimp [n]; omega
  have hp : 1 < a^n := one_lt_pow₀ ha (by omega)
  have hlt : q < n*(a^n-1)+1 :=
    Nat.lt_succ_of_le (le_trans (by omega : q ≤ n) (Nat.le_mul_of_pos_right n (by omega)))
  intro hp
  rcases (Nat.dvd_prime hp).mp hdiv with eq | eq
  · exact hq.ne_one eq
  · exact hlt.ne eq

end ConsecutiveBaseObstructions

#print axioms ConsecutiveBaseObstructions.five_consecutive
