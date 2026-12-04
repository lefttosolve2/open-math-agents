import OMAStatements.S_oeis_a253108

open OMA.S_oeis_a253108

theorem OMA.solution : type_of% @OMA.S_oeis_a253108.main := by
  intro k hk hprime
  have hbound : 49 ≤ P k := by
    change P 1 ≤ P k
    unfold P
    gcongr
  have hcongr {m r : ℕ} (h : Nat.ModEq m k r) : Nat.ModEq m (P k) (P r) := by
    unfold P
    have hcubic := (h.pow 3).mul_left 4
    have hquadratic := (h.pow 2).mul_left 14
    exact ((hcubic.add hquadratic).add (h.mul_left 20)).add_right 11
  have hexclude {m r : ℕ} (hm : 2 ≤ m) (hlt : m < 49)
      (hzero : Nat.ModEq m (P r) 0) : k % m ≠ r := by
    intro hr
    have hkr : Nat.ModEq m k r := by
      rw [← hr]
      exact (Nat.mod_modEq k m).symm
    have hdvd : m ∣ P k := Nat.modEq_zero_iff_dvd.mp ((hcongr hkr).trans hzero)
    have heq : m = P k := (Nat.dvd_prime_two_le hprime hm).mp hdvd
    exact (Nat.not_lt_of_ge hbound) (heq ▸ hlt)
  exact ⟨hexclude (by decide) (by decide) (by decide),
    hexclude (by decide) (by decide) (by decide),
    hexclude (by decide) (by decide) (by decide)⟩
