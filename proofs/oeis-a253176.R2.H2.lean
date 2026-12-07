import OMAReductions.R_oeis_a253176_R2

namespace TwinCert


open Function Polynomial

/-- If the Lucas trace vanishes after `j` doublings modulo `N`, every odd prime
factor of `N` is congruent to `1` or `-1` modulo `2 ^ (j + 2)`. -/
private theorem minus_trace_prime_divisor {N p j : ℕ} {t : ZMod N}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpN : p ∣ N)
    (ht : (fun x : ZMod N => x ^ 2 - 2)^[j] t = 0) :
    2 ^ (j + 2) ∣ p - 1 ∨ 2 ^ (j + 2) ∣ p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le hp2.symm⟩
  let K := AlgebraicClosure (ZMod p)
  let f := (algebraMap (ZMod p) K).comp (ZMod.castHom hpN (ZMod p))
  let a := f t
  have hf : Semiconj f (fun x : ZMod N => x ^ 2 - 2) (fun x : K => x ^ 2 - 2) :=
    fun x => by simp only [map_sub, map_pow, map_ofNat]
  have ha : (fun x : K => x ^ 2 - 2)^[j] a = 0 := by
    rw [show a = f t from rfl, ← hf.iterate_right j t, ht, map_zero]
  have haf : a ^ p = a := by
    exact (map_pow (algebraMap (ZMod p) K) _ p).symm.trans
      (congrArg (algebraMap (ZMod p) K) (ZMod.pow_card _))

  -- The roots of X² − aX + 1 have sum a and product 1.
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (C (1 : K) * X ^ 2 + C (-a) * X + C 1) (by
    rw [degree_quadratic one_ne_zero]
    norm_num)
  have hroot : x ^ 2 + -a * x + 1 = 0 := by
    simpa only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_mul] using hx
  let y := a - x
  have hsum : x + y = a := by
    dsimp [y]
    ring
  have hprod : x * y = 1 := by
    dsimp [y]
    linear_combination -hroot

  -- Trace doubling squares both roots. A zero trace forces the exact order.
  have htrace (n : ℕ) : (fun z : K => z ^ 2 - 2)^[n] a = x ^ (2 ^ n) + y ^ (2 ^ n) := by
    induction n with
    | zero => simpa using hsum.symm
    | succ n ih =>
      rw [iterate_succ_apply', ih, pow_succ (2 : ℕ) n, pow_mul, pow_mul]
      linear_combination 2 * pow_mul_pow_eq_one (2 ^ n) hprod
  have hz := (htrace j).symm.trans ha
  have hpow : x ^ (2 ^ (j + 1)) = -1 := by
    rw [pow_succ (2 : ℕ) j, pow_mul, pow_two]
    linear_combination x ^ (2 ^ j) * hz - pow_mul_pow_eq_one (2 ^ j) hprod
  have hord : orderOf x = 2 ^ (j + 2) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply orderOf_eq_prime_pow (p := 2) (n := j + 1)
    · rw [hpow]
      exact CharP.neg_one_ne_one K p
    · rw [pow_succ (2 : ℕ) (j + 1), pow_mul, hpow, neg_one_sq]

  -- Frobenius fixes the coefficients and sends x to one of the two roots.
  have hF (z : K) : frobenius K p z = z ^ p := rfl
  have hfp : (x ^ p) ^ 2 + -(a ^ p) * x ^ p + 1 = 0 := by
    have h := congrArg (frobenius K p) hroot
    simp only [map_add, map_pow, map_neg, map_mul, map_one, map_zero] at h
    simpa only [hF] using h
  rw [haf] at hfp
  have hfactor : (x ^ p - x) * (x ^ p - y) = 0 := by
    linear_combination hfp - x ^ p * hsum + hprod
  rw [← hord, orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one]
  rcases mul_eq_zero.mp hfactor with hfix | hswap
  · have hx0 : x ≠ 0 := by
      intro hx0
      rw [hx0, zero_mul] at hprod
      exact zero_ne_one hprod
    left
    apply mul_right_cancel₀ hx0
    rw [← pow_succ, Nat.sub_add_cancel hp.one_le, sub_eq_zero.mp hfix, one_mul]
  · right
    rw [pow_succ, sub_eq_zero.mp hswap, mul_comm]
    exact hprod




private theorem trace_iterate {R : Type*} [Field R] (z : R) (hz : z ≠ 0) (j : ℕ) :
    (fun x : R => x ^ 2 - 2)^[j] (z + z⁻¹) = z ^ (2^j) + (z ^ (2^j))⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ (2:ℕ) j, pow_mul]
    have hn := pow_ne_zero (2^j) hz
    field_simp
    <;> ring

/-- The norm-one subgroup supplies a trace whose j-th doubling vanishes. -/
private theorem trace_exists {p j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 2^(j+2) ∣ p+1) :
    ∃ t : ZMod p, (fun x : ZMod p => x^2 - 2)^[j] t = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  letI : NeZero (2 : ZMod p) := ⟨by
    intro h
    have h' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (2^(j+2))
  have hz0 := hz.ne_zero (by positivity)
  have hzp : z^p = z⁻¹ := by
    apply (mul_left_inj' hz0).mp
    rw [← pow_succ, (hz.pow_eq_one_iff_dvd _).mpr hd, inv_mul_cancel₀ hz0]
  have hfix : (z + z⁻¹)^p = z + z⁻¹ := by
    rw [add_pow_char, inv_pow, hzp, inv_inv, add_comm]
  obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p K).mp ((Subfield.mem_bot_iff_pow_eq_self K p).mpr hfix)
  refine ⟨(m : ZMod p), ?_⟩
  let f := algebraMap (ZMod p) K
  apply f.injective
  have comm : Function.Semiconj f (fun x : ZMod p => x^2-2) (fun x : K => x^2-2) := fun x => by
    simp only [map_sub, map_pow, ← one_add_one_eq_two, map_add, map_one]
  rw [map_zero, comm.iterate_right j, map_intCast, hm, trace_iterate z hz0]
  have hhalf : IsPrimitiveRoot (z ^ 2^(j+1)) 2 := by
    have h := hz.pow_of_dvd (p := 2^(j+1)) (by positivity) (pow_dvd_pow 2 (by omega))
    simpa [show j+2 = (j+1)+1 by omega, pow_succ (2:ℕ) (j+1), Nat.mul_div_cancel_left _ (by positivity : 0 < 2^(j+1))] using h
  have hs : (z^(2^j))^2 = -1 := by rw [← pow_mul, ← pow_succ]; exact hhalf.eq_neg_one_of_two_right
  have hne := pow_ne_zero (2^j) hz0
  apply (mul_left_inj' hne).mp
  rw [add_mul, inv_mul_cancel₀ hne, zero_mul, ← sq, hs, neg_add_cancel]




private theorem minus_certificate_iff_prime {N j : ℕ} (hN : 2 < N) (hodd : ¬2 ∣ N)
    (hd : 2^(j+2) ∣ N+1) (hsize : N < (2^(j+2)-1)^2) :
    (∃ t : ZMod N, (fun x : ZMod N => x^2-2)^[j] t = 0) ↔ N.Prime := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra hn
    let p := N.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hdvd : p ∣ N := Nat.minFac_dvd N
    have hp2 : p ≠ 2 := fun h => hodd (h ▸ hdvd)
    have hle : 2^(j+2)-1 ≤ p := by
      rcases minus_trace_prime_divisor hp hp2 hdvd ht with h | h
      · have := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) h
        omega
      · have := Nat.le_of_dvd (by omega : 0 < p+1) h
        omega
    have := Nat.pow_le_pow_left hle 2
    have := Nat.minFac_sq_le_self (by omega : 0 < N) hn
    dsimp [p] at *
    omega
  · exact fun h => trace_exists h (by omega) hd

end TwinCert

theorem OMA.solution : OMA.R_oeis_a253176_R2.H2 := @TwinCert.minus_certificate_iff_prime
