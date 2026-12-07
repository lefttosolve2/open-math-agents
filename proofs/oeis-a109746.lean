import OMAStatements.S_oeis_a109746

open ArithmeticFunction OMA.S_oeis_a109746

-- Modulo each prime power, the base either becomes zero after k powers or is a unit.
private lemma periodicPow {n k : ℕ} [NeZero n] (hk : A051903 n ≤ k) (m : ZMod n) :
    m ^ (k + carmichael n) = m ^ k := by
  let x := m.val
  have hm : m = ((x : ℤ) : ZMod n) := by simp [x]
  rw [hm, ← Int.cast_pow, ← Int.cast_pow, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub,
    pow_add, ← mul_sub_one, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p j hp hd
  rcases j with _ | j
  · simp
  have hj := (hp.pow_dvd_iff_le_factorization (NeZero.ne n)).mp hd
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by omega)).trans hd, NeZero.ne n⟩
  have hle := (Finset.le_sup (f := n.factorization) hmem).trans hk
  rw [← Int.natCast_dvd]
  push_cast
  by_cases hx : p ∣ x
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hx) _).trans
      (pow_dvd_pow _ (hj.trans hle))) _
  · apply dvd_mul_of_dvd_right
    let u := ZMod.unitOfCoprime x ((hp.coprime_iff_not_dvd.mpr hx).symm.pow_right (j+1))
    obtain ⟨c, hc⟩ := carmichael_dvd hd
    have hu : u ^ carmichael n = 1 := by rw [hc, pow_mul, pow_carmichael, one_pow]
    have hu' := congrArg Units.val hu
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hu'
    have hz : (((x : ℤ) ^ carmichael n - 1 : ℤ) : ZMod (p ^ (j+1))) = 0 := by
      simpa using sub_eq_zero.mpr hu'
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz

-- Testing a collision on primes bounds the starting exponent. Testing it on units bounds the period.
private lemma collision {n j d : ℕ} [NeZero n]
    (h : ∀ m : ZMod n, m ^ j = m ^ (j + (d+1))) :
    A051903 n ≤ j ∧ carmichael n ∣ d+1 := by
  constructor
  · apply Finset.sup_le
    intro p hp
    have he := h ((p : ℤ) : ZMod n)
    rw [← Int.cast_pow, ← Int.cast_pow, ZMod.intCast_eq_intCast_iff_dvd_sub,
      pow_add, ← mul_sub_one] at he
    have hd := (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd n p)).trans he
    push_cast at hd
    have hc : IsCoprime ((p : ℤ) ^ n.factorization p) ((p : ℤ) ^ (d+1) - 1) :=
      IsCoprime.pow_left ⟨(p : ℤ) ^ d, -1, by ring⟩
    apply (Nat.pow_dvd_pow_iff_le_right (Nat.prime_of_mem_primeFactors hp).one_lt).mp
    exact_mod_cast hc.dvd_of_dvd_mul_right hd
  · rw [carmichael_eq_exponent' n]
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro u
    have he : u ^ j = u ^ (j + (d+1)) := Units.ext (by simpa using h (u : ZMod n))
    simpa [pow_add, mul_assoc] using he.symm

private lemma height_pos {n : ℕ} (hn : 2 ≤ n) : 1 ≤ A051903 n := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  exact (hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)).trans_le
    (Finset.le_sup (f := n.factorization) (Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, by omega⟩))

private theorem countPowers (n : ℕ) (hn : 2 ≤ n) : a n = A002322 n + A051903 n - 1 := by
  have : NeZero n := ⟨by omega⟩
  let L := carmichael n
  let e := A051903 n
  have he : 1 ≤ e := height_pos hn
  have hL : 0 < L := Nat.pos_of_dvd_of_pos (carmichael_dvd_totient n) (Nat.totient_pos.mpr (by omega))
  let g (k : ℕ) (m : ZMod n) := m ^ (k+1)
  -- These initial exponents represent every power map, and no two of them coincide.
  let s := Finset.range (L+e-1)
  have cover : ∀ k, ∃ i ∈ s, g i = g k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < L+e-1
      · exact ⟨k, Finset.mem_range.mpr hk, rfl⟩
      obtain ⟨i, hi, hg⟩ := ih (k-L) (by omega)
      refine ⟨i, hi, hg.trans (funext fun m => ?_)⟩
      change m ^ (k-L+1) = m ^ (k+1)
      rw [show k+1 = (k-L+1)+L by omega]
      exact (periodicPow (show e ≤ k-L+1 by omega) m).symm
  have hr : Set.range g = ↑(s.image g) := by
    ext f
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image]
    exact ⟨fun ⟨k, h⟩ => h ▸ cover k, fun ⟨i, _, h⟩ => ⟨i, h⟩⟩
  change (Set.range g).ncard = L+e-1
  rw [hr, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
  suffices sep : ∀ i d, i+d+1 < L+e-1 → g i ≠ g (i+d+1) by
    intro i hi j hj h
    simp only [s, Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with hij | hij | hij
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      exact (sep _ _ hj h).elim
    · exact hij
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      exact (sep _ _ hi h.symm).elim
  intro i d bound h
  have ⟨h₁, h₂⟩ := collision (n := n) (j := i+1) (d := d) (fun m => by
    simpa [g, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using congrFun h m)
  have : L ≤ d+1 := Nat.le_of_dvd (by omega) h₂
  change e ≤ i+1 at h₁
  omega

private lemma primeHeight {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : A051903 (p ^ k) = k := by
  simp [A051903, Nat.primeFactors_prime_pow hk hp, Nat.factorization_pow, hp.factorization_self]

private lemma primeLambda {p : ℕ} (hp : p.Prime) : carmichael p = p-1 := by
  rcases eq_or_ne p 2 with rfl | h
  · simpa using carmichael_two_pow_of_le_two (n := 1) (by decide)
  · simpa [Nat.totient_prime hp] using carmichael_pow_of_prime_ne_two 1 hp h

theorem OMA.solution : type_of% @OMA.S_oeis_a109746.main := by
  have sf {n : ℕ} (hn : 2 ≤ n) (hs : Squarefree n) : a n = carmichael n := by
    have he : A051903 n = 1 :=
      le_antisymm (Finset.sup_le fun p _ => hs.natFactorization_le_one p) (height_pos hn)
    simp [countPowers n hn, he, A002322]
  refine ⟨fun p hp => (sf hp.two_le hp.squarefree).trans (primeLambda hp), ?_, ?_, ?_, ?_, countPowers⟩
  · intro p hp h
    have hc := (Nat.coprime_primes Nat.prime_two hp).mpr h.symm
    rw [sf (by have := hp.two_le; omega)
      (Nat.squarefree_mul_iff.mpr ⟨hc, Nat.prime_two.squarefree, hp.squarefree⟩),
      carmichael_mul hc, primeLambda hp, primeLambda Nat.prime_two]
    simp
  · intro n hn hs
    have : NeZero n := ⟨hs.ne_zero⟩
    rw [sf hn hs, carmichael_factorization]
    apply Finset.lcm_congr rfl
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_eq_one_of_squarefree hs h (Nat.dvd_of_mem_primeFactors hp), pow_one, primeLambda h]
  · intro p hp
    have := hp.two_le
    rw [countPowers _ (by nlinarith), primeHeight hp two_ne_zero, A002322]
    rcases eq_or_ne p 2 with rfl | h
    · rw [carmichael_two_pow_of_le_two le_rfl]
      decide
    · rw [carmichael_pow_of_prime_ne_two 2 hp h, Nat.totient_prime_pow hp two_pos, Nat.mul_sub_one]
      simp [sq]
  · intro k hk
    rw [countPowers _ (Nat.le_self_pow (by omega) _), primeHeight Nat.prime_two (by omega),
      A002322, carmichael_two_pow_of_ne_two (by omega)]
