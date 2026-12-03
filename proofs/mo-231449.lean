import OMAStatements.S_mo_231449

theorem OMA.mo231449_inv {G : Type} [Group G] [Fintype G] [DecidableEq G] (s : G) (hs1 : s ≠ 1)
    (hs : s * s = 1) : Equiv.Perm.sign (Equiv.mulLeft s) = (-1) ^ (Fintype.card G / 2) := by
  have h2 : (Equiv.mulLeft s) ^ 2 = 1 := by
    ext x
    simp [sq, Equiv.Perm.mul_apply, ← mul_assoc, hs]
  have hne : Equiv.mulLeft s ≠ 1 := by
    intro h
    have := congrArg (fun e : Equiv.Perm G => e 1) h
    simp at this
    exact hs1 this
  have hord : orderOf (Equiv.mulLeft s) = 2 := orderOf_eq_prime h2 hne
  obtain ⟨k, hk⟩ := Equiv.Perm.cycleType_prime_order (hord ▸ Nat.prime_two)
  rw [hord] at hk
  have hfix : Fintype.card (Function.fixedPoints (Equiv.mulLeft s)) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨x, hx⟩
    have : s * x = x := hx
    exact hs1 (by simpa using this)
  rw [Equiv.Perm.sign_of_cycleType_eq_replicate (n := 2) (by norm_num)
    (by rw [hk, Multiset.card_replicate]), hfix, Nat.sub_zero]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_231449.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn g
    induction g using Equiv.Perm.swap_induction_on with
    | one => simp [Equiv.mulLeft_one]
    | swap_mul f x y hxy ih =>
      rw [Equiv.mulLeft_mul, map_mul, ih, mul_one,
        OMA.mo231449_inv _ (by simpa using hxy) (Equiv.swap_mul_self x y),
        Fintype.card_perm, Fintype.card_fin]
      obtain ⟨c, hc⟩ : 24 ∣ n.factorial := by
        have := Nat.factorial_dvd_factorial hn
        simpa [Nat.factorial] using this
      rw [hc, show 24 * c / 2 = 2 * (6 * c) by omega, pow_mul]
      simp
  · rw [OMA.mo231449_inv _ (by decide) (Equiv.swap_mul_self _ _), Fintype.card_perm,
      Fintype.card_fin]
    decide
  · rw [OMA.mo231449_inv _ (by decide) (Equiv.swap_mul_self _ _), Fintype.card_perm,
      Fintype.card_fin]
    decide
