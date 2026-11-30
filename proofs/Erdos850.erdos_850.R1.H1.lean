import OMAReductions.R_Erdos850_erdos_850_R1

/- The exact conditional step for Erdos 850: a six-factor divisibility
   certificate forces equal prime-factor sets at each of three shifts.
   The existence of such a certificate is the separate H2 obligation. -/

namespace Erdos850Certificate

/-- Two nonzero numbers separated by `d` have the same prime factors if
both divide a common power of `d`. -/
lemma primeFactors_eq_of_common_power {a b d k : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hshift : b = a + d)
    (had : a ∣ d ^ k) (hbd : b ∣ d ^ k) :
    a.primeFactors = b.primeFactors := by
  apply Finset.ext
  intro p
  constructor
  · intro hpa
    obtain ⟨hp, hpa, _⟩ := Nat.mem_primeFactors.mp hpa
    have hpd : p ∣ d := hp.dvd_of_dvd_pow (hpa.trans had)
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hb⟩
    rw [hshift]
    exact Nat.dvd_add hpa hpd
  · intro hpb
    obtain ⟨hp, hpb, _⟩ := Nat.mem_primeFactors.mp hpb
    have hpd : p ∣ d := hp.dvd_of_dvd_pow (hpb.trans hbd)
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, ha⟩
    apply (Nat.dvd_add_iff_left hpd).mpr
    simpa only [hshift] using hpb

end Erdos850Certificate

theorem OMA.solution : OMA.R_Erdos850_erdos_850_R1.H1 := by
  rintro ⟨x, d, k, hx, hd, hprod⟩
  let P : ℕ := x * (x + 1) * (x + 2) * (x + d) * (x + d + 1) * (x + d + 2)
  have hP : P ∣ d ^ k := hprod
  have hxP : x ∣ P := by
    refine ⟨(x + 1) * (x + 2) * (x + d) * (x + d + 1) * (x + d + 2), ?_⟩
    dsimp [P]
    ring
  have hx1P : x + 1 ∣ P := by
    refine ⟨x * (x + 2) * (x + d) * (x + d + 1) * (x + d + 2), ?_⟩
    dsimp [P]
    ring
  have hx2P : x + 2 ∣ P := by
    refine ⟨x * (x + 1) * (x + d) * (x + d + 1) * (x + d + 2), ?_⟩
    dsimp [P]
    ring
  have hxdP : x + d ∣ P := by
    refine ⟨x * (x + 1) * (x + 2) * (x + d + 1) * (x + d + 2), ?_⟩
    dsimp [P]
    ring
  have hxd1P : x + d + 1 ∣ P := by
    refine ⟨x * (x + 1) * (x + 2) * (x + d) * (x + d + 2), ?_⟩
    dsimp [P]
    ring
  have hxd2P : x + d + 2 ∣ P := by
    refine ⟨x * (x + 1) * (x + 2) * (x + d) * (x + d + 1), ?_⟩
    dsimp [P]
    ring
  refine ⟨x, x + d, by omega, ?_, ?_, ?_⟩
  · exact Erdos850Certificate.primeFactors_eq_of_common_power
      (a := x) (b := x + d) (d := d) (k := k)
      (by omega) (by omega) rfl (hxP.trans hP) (hxdP.trans hP)
  · exact Erdos850Certificate.primeFactors_eq_of_common_power
      (a := x + 1) (b := x + d + 1) (d := d) (k := k)
      (by omega) (by omega) (by omega) (hx1P.trans hP) (hxd1P.trans hP)
  · exact Erdos850Certificate.primeFactors_eq_of_common_power
      (a := x + 2) (b := x + d + 2) (d := d) (k := k)
      (by omega) (by omega) (by omega) (hx2P.trans hP) (hxd2P.trans hP)
