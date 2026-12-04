import OMAReductions.R_mo_418864_R1

-- Step mo-418864.R1.H2: hypothesis H2 of reduction mo-418864.R1
-- Credit: @ryanchard

/-- `(1 + y)^J ≡ 1 + J y` modulo `q` when `q ∣ y ^ 2`. -/
lemma OMA_mo418864_binom (q y : ℤ) (hy : q ∣ y ^ 2) (J : ℕ) :
    q ∣ (1 + y) ^ J - (1 + J * y) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have : (1 + y) ^ (J + 1) - (1 + ((J + 1 : ℕ) : ℤ) * y)
        = ((1 + y) ^ J - (1 + J * y)) * (1 + y) + J * y ^ 2 := by push_cast; ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right hy _)

theorem OMA.solution : OMA.R_mo_418864_R1.H2 := by
  intro a b p s hp hp2 hs hpa _ h1 h2 hb
  have hp1 : Odd p := hp.odd_of_ne_two (by omega)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  set x := a ^ (p - 1) with hx
  have hxs : (p : ℤ) ^ s ∣ x - 1 := (Int.ModEq.dvd h1.symm)
  have hxs' : ¬ (p : ℤ) ^ (s + 1) ∣ x - 1 := fun h => h2 (Int.ModEq.symm (Int.modEq_of_dvd h))
  have hpx : ¬ (p : ℤ) ∣ x := by
    intro h; exact hpa (hpZ.dvd_of_dvd_pow h)
  have hmx : emultiplicity (p : ℤ) (x - 1) = s := emultiplicity_eq_coe.2 ⟨hxs, hxs'⟩
  -- exact valuation of x ^ (p ^ j) - 1
  have hval : ∀ j : ℕ, (p : ℤ) ^ (s + j) ∣ x ^ (p ^ j) - 1 ∧
      ¬ (p : ℤ) ^ (s + j + 1) ∣ x ^ (p ^ j) - 1 := by
    intro j
    have hdvd1 : (p : ℤ) ∣ x - 1 := (dvd_pow_self _ hs.ne').trans hxs
    have := Int.emultiplicity_pow_sub_pow hp hp1 hdvd1 hpx (p ^ j)
    rw [one_pow, hmx, Nat.Prime.emultiplicity_pow_self hp] at this
    exact emultiplicity_eq_coe.1 (by rw [this]; norm_cast)
  -- lifting step
  have step : ∀ m : ℕ, s ≤ m → ∀ k : ℕ, (p : ℤ) ^ m ∣ b - a ^ k →
      ∃ k' : ℕ, (p : ℤ) ^ (m + 1) ∣ b - a ^ k' := by
    intro m hm k hk
    obtain ⟨hv1, hv2⟩ := hval (m - s)
    rw [show s + (m - s) = m by omega] at hv1 hv2
    obtain ⟨u, hu⟩ := hv1
    have hpu : ¬ (p : ℤ) ∣ u := by
      rintro ⟨w, rfl⟩; exact hv2 ⟨w, by rw [hu]; ring⟩
    obtain ⟨t, ht⟩ := hk
    -- choose J with p ∣ t - a^k * J * u
    have hne : ((a ^ k * u : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro h
      rcases hpZ.dvd_or_dvd h with h | h
      · exact hpa (hpZ.dvd_of_dvd_pow h)
      · exact hpu h
    have : Fact p.Prime := ⟨hp⟩
    set J : ℕ := (((t : ℤ) : ZMod p) / ((a ^ k * u : ℤ) : ZMod p)).val with hJ
    have hJp : (p : ℤ) ∣ t - a ^ k * J * u := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hJc : ((J : ℕ) : ZMod p) = ((t : ℤ) : ZMod p) / ((a ^ k * u : ℤ) : ZMod p) := by
        rw [hJ, ZMod.natCast_zmod_val]
      rw [hJc]
      push_cast at hne ⊢
      rw [show (a : ZMod p) ^ k * ((t : ZMod p) / ((a : ZMod p) ^ k * (u : ZMod p))) * (u : ZMod p)
          = ((a : ZMod p) ^ k * (u : ZMod p)) * ((t : ZMod p) / ((a : ZMod p) ^ k * (u : ZMod p)))
          by ring, mul_div_cancel₀ _ hne, sub_self]
    refine ⟨k + J * ((p - 1) * p ^ (m - s)), ?_⟩
    have hpow : a ^ (k + J * ((p - 1) * p ^ (m - s))) = a ^ k * (1 + (p : ℤ) ^ m * u) ^ J := by
      have hxe : a ^ ((p - 1) * p ^ (m - s)) = 1 + (p : ℤ) ^ m * u := by
        rw [pow_mul, ← hx]; linarith
      rw [pow_add, mul_comm J, pow_mul, hxe]
    rw [hpow]
    have hm1 : 1 ≤ m := by omega
    have hsq : (p : ℤ) ^ (m + 1) ∣ ((p : ℤ) ^ m * u) ^ 2 := by
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    have hbin := OMA_mo418864_binom _ _ hsq J
    have e : b - a ^ k * (1 + (p : ℤ) ^ m * u) ^ J
        = (p : ℤ) ^ m * (t - a ^ k * J * u)
          - a ^ k * ((1 + (p : ℤ) ^ m * u) ^ J - (1 + J * ((p : ℤ) ^ m * u))) := by
      rw [show b = a ^ k + (p : ℤ) ^ m * t by linarith]; ring
    rw [e]
    refine dvd_sub ?_ (dvd_mul_of_dvd_right hbin _)
    rw [pow_succ]
    exact mul_dvd_mul_left _ hJp
  obtain ⟨k0, hk0⟩ := hb
  have hbase : (p : ℤ) ^ s ∣ b - a ^ k0 := Int.ModEq.dvd hk0
  have up : ∀ i : ℕ, ∃ k : ℕ, (p : ℤ) ^ (s + i) ∣ b - a ^ k := by
    intro i
    induction i with
    | zero => exact ⟨k0, hbase⟩
    | succ i ih =>
      obtain ⟨k, hk⟩ := ih
      exact step (s + i) (by omega) k hk
  intro m
  obtain ⟨k, hk⟩ := up m
  refine ⟨k, Int.modEq_of_dvd ?_⟩
  exact (pow_dvd_pow _ (by omega)).trans hk
