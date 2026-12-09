import OMAReductions.R_oeis_a186267_R1

/-! To test a divisor `m` in a prescribed phase, use one of `m, 2*m, 3*m`.
Their residues cover all phases when `3 ∤ m`. When `3 ∣ m`, the offset and
the tested number determine the phase, except for `t+6`, where the previously
proved primality of `t` excludes that divisor. -/

namespace PeriodicTrialDivision
open OMA.S_oeis_a186267

private theorem threeResidues : ∀ a b r : Fin 3, (b = 0 → a = r) →
    ∃ k : Fin 3, ((k.val+1)*b.val+r.val)%3 = a.val := by decide

private theorem chooseTest (t m r : ℕ) (hm : 0 < m) (hr : r < 3) (hsize : 3*m < t)
    (hz : m%3 = 0 → t%3 = r) :
    ∃ j, 1 ≤ j ∧ j ≤ 3*m ∧ m ∣ j ∧ (t-j+1+2)%3 = r := by
  let a : Fin 3 := ⟨t%3, Nat.mod_lt _ (by decide)⟩
  let b : Fin 3 := ⟨m%3, Nat.mod_lt _ (by decide)⟩
  let c : Fin 3 := ⟨r, hr⟩
  obtain ⟨k, hk⟩ := threeResidues a b c (fun h => Fin.ext (hz (congrArg Fin.val h)))
  let j := (k.val+1)*m
  have hk3 : k.val+1 ≤ 3 := by have := k.isLt; omega
  have hj : j ≤ 3*m := Nat.mul_le_mul_right m hk3
  have hjt : j ≤ t := by omega
  have hdiv : m ∣ j := ⟨k.val+1, Nat.mul_comm _ _⟩
  have he : Nat.ModEq 3 ((k.val+1)*(m%3)+r) t := hk
  have hsum : Nat.ModEq 3 (j+r) t :=
    (((Nat.mod_modEq m 3).symm.mul_left (k.val+1)).add_right r).trans he
  have hsub : Nat.ModEq 3 (t-j) r := by
    apply Nat.ModEq.add_left_cancel' j
    rw [show j + (t-j) = t by omega]
    exact hsum.symm
  change (t-j)%3 = r%3 at hsub
  refine ⟨j, Nat.mul_pos (by omega) hm, hj, hdiv, ?_⟩
  rw [show t-j+1+2 = (t-j)+3 by omega, Nat.add_mod_right, hsub, Nat.mod_eq_of_lt hr]

private theorem phase_value (k r : ℕ) (hr : r < 3) (h : (k+2)%3 = r) :
    f k = (![-1,1,5] : Fin 3 → ℤ) ⟨r,hr⟩ := by
  unfold f
  exact congrArg (fun x : Fin 3 => (![-1,1,5] : Fin 3 → ℤ) x) (Fin.ext h)

theorem triple : OMA.R_oeis_a186267_R1.H2 := by
  intro t ht length tests
  have primeOffset (d r : ℕ) (hd6 : d ≤ 6) (hr : r < 3)
      (value : (![-1,1,5] : Fin 3 → ℤ) ⟨r,hr⟩ + 1 = (d : ℤ))
      (compatible : 3 ∣ t+d → t%3 = r) : (t+d).Prime := by
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro m hm hsmall hmd
    have hb : m ≤ Nat.sqrt (t+6) := hsmall.trans (Nat.sqrt_le_sqrt (by omega))
    obtain ⟨j, hpos, hbound, hmj, phase⟩ := chooseTest t m r (by omega) hr (by omega)
      (fun hzero => compatible ((Nat.dvd_of_mod_eq_zero hzero).trans hmd))
    have hc := tests j hpos (by omega)
    have hs : f (t-j+1) + 1 = (d : ℤ) := by rw [phase_value _ r hr phase]; exact value
    have he : (((t-j+1 : ℕ) : ℤ) + f (t-j+1)) = ((t+d-j : ℕ) : ℤ) := by omega
    rw [he, Int.natAbs_natCast] at hc
    have hcommon := Nat.dvd_gcd hmj (Nat.dvd_sub hmd hmj)
    rw [show j.gcd (t+d-j) = 1 from hc] at hcommon
    have := Nat.le_of_dvd (by decide : 0 < 1) hcommon
    omega
  have h0 : t.Prime := by
    simpa using primeOffset 0 0 (by decide) (by decide) (by decide) (fun hd => by
      simpa using Nat.mod_eq_zero_of_dvd hd)
  refine ⟨h0, primeOffset 2 1 (by decide) (by decide) (by decide) ?_,
    primeOffset 6 2 (by decide) (by decide) (by decide) ?_⟩
  · intro hd
    have h := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod] at h
    have := Nat.mod_lt t (by decide : 0 < 3)
    omega
  · intro hd
    have h := Nat.mod_eq_zero_of_dvd hd
    have ht3 : t%3 = 0 := by simpa [Nat.add_mod] using h
    rcases (Nat.dvd_prime h0).mp (Nat.dvd_of_mod_eq_zero ht3) with h | h <;> omega

end PeriodicTrialDivision

theorem OMA.solution : OMA.R_oeis_a186267_R1.H2 := PeriodicTrialDivision.triple
