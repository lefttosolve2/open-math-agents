import OMAReductions.R_oeis_a330718_R1_H1_R1_H1_R1
import Mathlib

-- Step oeis-a330718.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction oeis-a330718.R1.H1.R1.H1.R1 (Granville's congruence)

/-!
Granville's congruence (step `oeis-a330718.R1.H1.R1.H1.R1.H3`): for a prime `p ≥ 5`,
`G2 = ∑_{r<p} 2^r/r^2 ≡ -q^2 (mod p)`, `q = (2^(p-1) - 1)/p`
(A. Granville, The square of the Fermat quotient, Integers 4 (2004) #A22).

Elementary proof (new route, not Granville's):
* `gr_ident`: `∑_{k≤n} C(n,k) x^k/k = ∑_{j≤n} ((1+x)^j - 1)/j` (exact, induction on `n`).
* `gra_T` (`n = p`, `x = -2`, `p` odd): `T := ∑_{k<p} C(p,k)(-2)^k/k = 2q + ∑_{j<p} (-1)^j/j - H_{p-1}`.
* `gr_term`: `k C(p,k) = p C(p-1,k-1)` and `C(p-1,k-1) ≡ (-1)^(k-1) (mod p)` give `T ≡ -p G2 (mod p^2)`.
* `gr_alt` (Lehmer): `∑_{j<p} (-1)^j/j ≡ -2q + p q^2 (mod p^2)`; `gr_H` (Wolstenholme): `H_{p-1} ≡ 0 (mod p^2)`.
  Both are ported from the merged proof `proofs/oeis-a178808.lean` (`alt_harmonic_mod_p2`,
  `sum_inv_mod_p2` and their dependencies, renamed `grb_`), through the bridge `grb_bridge`
  from `ZMod (p^n)` to `padicValRat`.
* `gr_main`: `p (G2 + q^2) = (T + p G2) - (A + 2q - p q^2) + H` with `A = ∑ (-1)^j/j`.
-/

namespace OMA.GranvilleA330718

open OMA.R_oeis_a330718_R1_H1_R1_H1_R1

lemma grb_zmod_mul_inv (p r k : ℕ) (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod (p ^ r)) * (k : ZMod (p ^ r))⁻¹ = 1 := by
  have hcop : Nat.Coprime k (p ^ r) :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk1 hkp)).symm).pow_right r
  exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime k (p ^ r)).mpr hcop)

lemma grb_zmod_inv_mul (p r k : ℕ) (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod (p ^ r))⁻¹ * (k : ZMod (p ^ r)) = 1 := by
  rw [mul_comm]; exact grb_zmod_mul_inv p r k hp hk1 hkp

lemma grb_zmod_two_mul_inv (p r : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    (2 : ZMod (p ^ r)) * (2 : ZMod (p ^ r))⁻¹ = 1 := by
  simpa using grb_zmod_mul_inv p r 2 hp (by norm_num) (by omega)

lemma grb_zmod_inv_two_mul (p r : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    (2 : ZMod (p ^ r))⁻¹ * (2 : ZMod (p ^ r)) = 1 := by
  simpa using grb_zmod_inv_mul p r 2 hp (by norm_num) (by omega)

lemma grb_prod_one_add_mul {ι R : Type*} [CommRing R] (s : Finset ι) (x : R) (hx : x ^ 3 = 0)
    (f : ι → R) :
    2 * (∏ i ∈ s, (1 + x * f i)) =
      2 + 2 * x * (∑ i ∈ s, f i) + x ^ 2 * ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hmul : 2 * ((1 + x * f a) * ∏ i ∈ s, (1 + x * f i)) =
        (1 + x * f a) * (2 * ∏ i ∈ s, (1 + x * f i)) := by ring
    rw [hmul, ih]
    linear_combination (f a * ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2)) * hx

lemma grb_sum_inv_sq_mod_p (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p) ^ 2)⁻¹ = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let S : ZMod p := ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p) ^ 2)⁻¹
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h4ne : (2 : ZMod p) ^ 2 ≠ 1 := by
    intro h
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) ^ 2 - 1 = ((3 : ℕ) : ZMod p) := by norm_num
      rw [← this, h, sub_self]
    have := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    have := Nat.le_of_dvd (by norm_num) this
    omega
  -- Compare S with ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ 2)⁻¹
  have hS_eq : S = ∑ x : ZMod p, if x ≠ 0 then (x ^ 2)⁻¹ else 0 := by
    dsimp [S]
    rw [← Finset.sum_filter]
    apply Finset.sum_nbij' (fun (k : ℕ) => (k : ZMod p)) (fun (x : ZMod p) => x.val)
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro h0
      have := (ZMod.natCast_eq_zero_iff k p).mp h0
      have := Nat.le_of_dvd (by omega) this
      omega
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_Icc]
      have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx.2 (by rw [← ZMod.natCast_zmod_val x, h]; simp))
      exact ⟨hxpos, Nat.le_pred_of_lt (ZMod.val_lt x)⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ZMod.val_natCast_of_lt (by omega)
    · intro x _
      exact ZMod.natCast_zmod_val x
    · intro k _; rfl
  have hscale : (2 : ZMod p) ^ 2 * S = S := by
    rw [hS_eq, Finset.mul_sum]
    let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ (2 : ZMod p) h2ne
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro x _
    change (2 : ZMod p) ^ 2 * (if (2 : ZMod p) * x ≠ 0 then (((2 : ZMod p) * x) ^ 2)⁻¹ else 0) =
      if x ≠ 0 then (x ^ 2)⁻¹ else 0
    by_cases hx : x = 0
    · simp [hx]
    · have h2x : (2 : ZMod p) * x ≠ 0 := mul_ne_zero h2ne hx
      rw [if_pos h2x, if_pos hx]
      have hsq : ((2 : ZMod p) * x) ^ 2 = (2 : ZMod p) ^ 2 * x ^ 2 := by ring
      rw [hsq, mul_inv]
      field_simp [h2ne, hx]
  have h0 : ((2 : ZMod p) ^ 2 - 1) * S = 0 := by linear_combination hscale
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr h4ne)

lemma sum_alt_inv_sq_mod_p (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ZMod p) ^ k * ((k : ZMod p) ^ 2)⁻¹ = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h <;> omega
  let S : ZMod p := ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ZMod p) ^ k * ((k : ZMod p) ^ 2)⁻¹
  have hrev : S = -S := by
    dsimp [S]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_nbij' (fun k => p - k) (fun k => p - k)
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hcast : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        rw [Nat.cast_sub (by omega : k ≤ p), ZMod.natCast_self, zero_sub]
      rw [hcast, neg_sq]
      have hsign : (-1 : ZMod p) ^ (p - k) = -((-1 : ZMod p) ^ k) := by
        have h1 : (-1 : ZMod p) ^ (p - k) * (-1 : ZMod p) ^ k = (-1 : ZMod p) ^ p := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ p)]
        have h2 : (-1 : ZMod p) ^ p = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hp_odd)
        have h3 : ((-1 : ZMod p) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        calc (-1 : ZMod p) ^ (p - k)
            = (-1 : ZMod p) ^ (p - k) * ((-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k) := by
              rw [← sq, h3, mul_one]
          _ = ((-1 : ZMod p) ^ (p - k) * (-1 : ZMod p) ^ k) * (-1 : ZMod p) ^ k := by ring
          _ = -((-1 : ZMod p) ^ k) := by rw [h1, h2]; ring
      rw [hsign]; ring
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h0 : (2 : ZMod p) * S = 0 := by linear_combination hrev
  exact (mul_eq_zero.mp h0).resolve_left h2ne

lemma grb_sum_inv_mod_p2 (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 2))⁻¹ = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let S : ZMod (p ^ 2) := ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 2))⁻¹
  have hrev : S = ∑ k ∈ Finset.Icc 1 (p - 1), ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ := by
    dsimp [S]
    apply Finset.sum_nbij' (fun k => p - k) (fun k => p - k)
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [show p - (p - k) = k by omega]
  have h2S : 2 * S = ∑ k ∈ Finset.Icc 1 (p - 1),
      ((k : ZMod (p ^ 2))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 2))⁻¹) := by
    rw [Finset.sum_add_distrib, ← hrev]; ring
  have hterm : ∀ k ∈ Finset.Icc 1 (p - 1),
      (k : ZMod (p ^ 2))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ =
      -(p : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2)) ^ 2)⁻¹ := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hki := grb_zmod_mul_inv p 2 k hp hk.1 (by omega)
    have hpki := grb_zmod_mul_inv p 2 (p - k) hp (by omega) (by omega)
    have hsub : ((p - k : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - (k : ZMod (p ^ 2)) := by
      rw [Nat.cast_sub (by omega : k ≤ p)]
    have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    have hstep1 : (k : ZMod (p ^ 2))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ =
        (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ := by
      calc (k : ZMod (p ^ 2))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 2))⁻¹
          = (k : ZMod (p ^ 2))⁻¹ * (((p - k : ℕ) : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹) +
            ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ := by
              rw [hki, hpki, mul_one, one_mul]
        _ = (((p - k : ℕ) : ZMod (p ^ 2)) + (k : ZMod (p ^ 2))) *
              (k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ := by ring
        _ = (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ := by
              rw [hsub]; ring
    have hstep2 : (p : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ =
        -(p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ := by
      have hmul : (p : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2)) =
          -(p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
        rw [hsub]; linear_combination hp2
      calc (p : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹
          = (p : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ * ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) := by
              rw [hki, mul_one]
        _ = (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ * (k : ZMod (p ^ 2))⁻¹ := by ring
        _ = -(p : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ * (k : ZMod (p ^ 2))⁻¹ := by
              linear_combination ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ * (k : ZMod (p ^ 2))⁻¹ * hmul
        _ = -(p : ZMod (p ^ 2)) * (((p - k : ℕ) : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹) * (k : ZMod (p ^ 2))⁻¹ := by ring
        _ = -(p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ := by rw [hpki, mul_one]
    have hsqinv : ((k : ZMod (p ^ 2)) ^ 2)⁻¹ = (k : ZMod (p ^ 2))⁻¹ * (k : ZMod (p ^ 2))⁻¹ := by
      have hcop : Nat.Coprime k (p ^ 2) :=
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 (by omega))).symm).pow_right 2
      have hu : IsUnit (k : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime k (p ^ 2)).mpr hcop
      have hu2 : IsUnit ((k : ZMod (p ^ 2)) ^ 2) := hu.pow 2
      have hmul2 : (k : ZMod (p ^ 2)) ^ 2 * ((k : ZMod (p ^ 2))⁻¹ * (k : ZMod (p ^ 2))⁻¹) = 1 := by
        calc (k : ZMod (p ^ 2)) ^ 2 * ((k : ZMod (p ^ 2))⁻¹ * (k : ZMod (p ^ 2))⁻¹)
            = ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) * ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) := by ring
          _ = 1 := by rw [hki, mul_one]
      have hmul1 : (k : ZMod (p ^ 2)) ^ 2 * ((k : ZMod (p ^ 2)) ^ 2)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
      exact hu2.mul_left_cancel (hmul1.trans hmul2.symm)
    rw [hstep1, hsqinv]
    linear_combination (k : ZMod (p ^ 2))⁻¹ * hstep2
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h2S
  -- Lift ∑ ((k : ZMod (p^2)) ^ 2)⁻¹ = 0 mod p via castHom
  have hmodp : (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p))
      (∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 2)) ^ 2)⁻¹) = 0 := by
    rw [map_sum]
    have heq : ∀ k ∈ Finset.Icc 1 (p - 1),
        (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)) (((k : ZMod (p ^ 2)) ^ 2)⁻¹) =
        ((k : ZMod p) ^ 2)⁻¹ := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hcop : Nat.Coprime k (p ^ 2) :=
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 (by omega))).symm).pow_right 2
      have hu2 : IsUnit ((k : ZMod (p ^ 2)) ^ 2) := ((ZMod.isUnit_iff_coprime k (p ^ 2)).mpr hcop).pow 2
      have hmul : (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)) ((k : ZMod (p ^ 2)) ^ 2) *
          (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)) (((k : ZMod (p ^ 2)) ^ 2)⁻¹) = 1 := by
        rw [← map_mul, ZMod.mul_inv_of_unit _ hu2, map_one]
      have hkn : (k : ZMod p) ≠ 0 := by
        intro h0
        have := (ZMod.natCast_eq_zero_iff k p).mp h0
        have := Nat.le_of_dvd hk.1 this
        omega
      have : Fact p.Prime := ⟨hp⟩
      rw [map_pow, map_natCast] at hmul
      calc (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)) (((k : ZMod (p ^ 2)) ^ 2)⁻¹)
          = ((k : ZMod p) ^ 2)⁻¹ * ((k : ZMod p) ^ 2 *
              (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)) (((k : ZMod (p ^ 2)) ^ 2)⁻¹)) := by
            field_simp [hkn]
        _ = ((k : ZMod p) ^ 2)⁻¹ := by rw [hmul, mul_one]
    rw [Finset.sum_congr rfl heq]
    exact grb_sum_inv_sq_mod_p p hp hp3
  have hp_mul_zero : (p : ZMod (p ^ 2)) * (∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 2)) ^ 2)⁻¹) = 0 := by
    set T := ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 2)) ^ 2)⁻¹
    have hTcast : (T.val : ZMod p) = 0 := by
      have := hmodp
      rw [← ZMod.natCast_zmod_val T] at this
      simpa using this
    have hdvd : p ∣ T.val := (ZMod.natCast_eq_zero_iff T.val p).mp hTcast
    rcases hdvd with ⟨c, hc⟩
    rw [← ZMod.natCast_zmod_val T, hc]
    push_cast
    have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
    linear_combination (c : ZMod (p ^ 2)) * hp2
  have h2S0 : 2 * S = 0 := by
    rw [h2S]; linear_combination -hp_mul_zero
  have h2i := grb_zmod_inv_two_mul p 2 hp hp3
  calc S = ((2 : ZMod (p ^ 2))⁻¹ * 2) * S := by rw [h2i, one_mul]
    _ = (2 : ZMod (p ^ 2))⁻¹ * (2 * S) := by ring
    _ = 0 := by rw [h2S0, mul_zero]


lemma grb_morley_int_id (m : ℕ) :
    (-1 : ℤ) ^ m * ((2 * m).choose m : ℤ) * ((2 * m).factorial : ℤ) =
      (2 : ℤ) ^ (2 * m) * ∏ k ∈ Finset.Icc 1 (2 * m), (2 * (k : ℤ) - (2 * m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hch : (m + 1) ^ 2 * ((2 * (m + 1)).choose (m + 1)) =
        (2 * m + 2) * (2 * m + 1) * ((2 * m).choose m) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
      rw [show 2 * m - m = m by omega] at h1
      rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at h2
      have hpos : m.factorial * m.factorial ≠ 0 :=
        mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero m)
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hpos)
      calc (m + 1) ^ 2 * (2 * (m + 1)).choose (m + 1) * (m.factorial * m.factorial)
          = (2 * (m + 1)).choose (m + 1) * ((m + 1) * m.factorial) * ((m + 1) * m.factorial) := by ring
        _ = (2 * (m + 1)).choose (m + 1) * (m + 1).factorial * (m + 1).factorial := by
            rw [Nat.factorial_succ]
        _ = (2 * (m + 1)).factorial := h2
        _ = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        _ = (2 * m + 2) * (2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by
            rw [← h1]; ring
        _ = (2 * m + 2) * (2 * m + 1) * (2 * m).choose m * (m.factorial * m.factorial) := by ring
    have hfac : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
    have hprod : ∏ k ∈ Finset.Icc 1 (2 * (m + 1)), (2 * (k : ℤ) - (2 * (m + 1 : ℕ) + 1)) =
        -(2 * (m : ℤ) + 1) ^ 2 * ∏ k ∈ Finset.Icc 1 (2 * m), (2 * (k : ℤ) - (2 * m + 1)) := by
      have hsplit : Finset.Icc 1 (2 * (m + 1)) =
          insert 1 (insert (2 * m + 2) (Finset.Icc 2 (2 * m + 1))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      have hshift : ∏ k ∈ Finset.Icc 2 (2 * m + 1), (2 * (k : ℤ) - (2 * (m + 1 : ℕ) + 1)) =
          ∏ k ∈ Finset.Icc 1 (2 * m), (2 * (k : ℤ) - (2 * m + 1)) := by
        apply Finset.prod_nbij' (fun k => k - 1) (fun k => k + 1)
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k hk; rw [Finset.mem_Icc] at hk; omega
        · intro k hk; rw [Finset.mem_Icc] at hk; omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          rw [this]; push_cast; ring
      rw [hshift]
      push_cast; ring
    have hchz : ((m : ℤ) + 1) ^ 2 * ((2 * (m + 1)).choose (m + 1) : ℤ) =
        (2 * (m : ℤ) + 2) * (2 * (m : ℤ) + 1) * ((2 * m).choose m : ℤ) := by exact_mod_cast hch
    have hfacz : ((2 * (m + 1)).factorial : ℤ) =
        (2 * (m : ℤ) + 2) * (2 * (m : ℤ) + 1) * ((2 * m).factorial : ℤ) := by exact_mod_cast hfac
    have hm1 : ((m : ℤ) + 1) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hm1
    rw [hprod, hfacz]
    calc ((m : ℤ) + 1) ^ 2 * ((-1 : ℤ) ^ (m + 1) * ((2 * (m + 1)).choose (m + 1) : ℤ) *
            ((2 * (m : ℤ) + 2) * (2 * (m : ℤ) + 1) * ((2 * m).factorial : ℤ)))
        = (-1 : ℤ) ^ (m + 1) * (((m : ℤ) + 1) ^ 2 * ((2 * (m + 1)).choose (m + 1) : ℤ)) *
            ((2 * (m : ℤ) + 2) * (2 * (m : ℤ) + 1) * ((2 * m).factorial : ℤ)) := by ring
      _ = (-1 : ℤ) ^ (m + 1) * ((2 * (m : ℤ) + 2) * (2 * (m : ℤ) + 1) * ((2 * m).choose m : ℤ)) *
            ((2 * (m : ℤ) + 2) * (2 * (m : ℤ) + 1) * ((2 * m).factorial : ℤ)) := by rw [hchz]
      _ = -4 * ((m : ℤ) + 1) ^ 2 * (2 * (m : ℤ) + 1) ^ 2 *
            ((-1 : ℤ) ^ m * ((2 * m).choose m : ℤ) * ((2 * m).factorial : ℤ)) := by
            rw [pow_succ]; ring
      _ = -4 * ((m : ℤ) + 1) ^ 2 * (2 * (m : ℤ) + 1) ^ 2 *
            ((2 : ℤ) ^ (2 * m) * ∏ k ∈ Finset.Icc 1 (2 * m), (2 * (k : ℤ) - (2 * m + 1))) := by
            rw [ih]
      _ = ((m : ℤ) + 1) ^ 2 * ((2 : ℤ) ^ (2 * (m + 1)) *
            (-(2 * (m : ℤ) + 1) ^ 2 * ∏ k ∈ Finset.Icc 1 (2 * m), (2 * (k : ℤ) - (2 * m + 1)))) := by
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; norm_num; ring

lemma grb_morley_congruence (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    (-1 : ZMod (p ^ 3)) ^ ((p - 1) / 2) * ((p - 1).choose ((p - 1) / 2) : ZMod (p ^ 3)) =
      (4 : ZMod (p ^ 3)) ^ (p - 1) := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have hp_odd : p % 2 = 1 := by rcases hp.eq_two_or_odd with rfl | h <;> omega
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by omega
  have h2m1 : 2 * m + 1 = p := by omega
  have hid := congrArg (Int.cast (R := ZMod (p ^ 3))) (grb_morley_int_id m)
  push_cast at hid
  rw [h2m] at hid
  -- Rewrite ∏ (2*k - p) = 2^(p-1) * (p-1)! * ∏ (1 + p * (-(2*k)⁻¹))
  have hprod : ∏ k ∈ Finset.Icc 1 (p - 1), (2 * (k : ZMod (p ^ 3)) - (2 * (m : ZMod (p ^ 3)) + 1)) =
      (2 : ZMod (p ^ 3)) ^ (p - 1) * ((p - 1).factorial : ZMod (p ^ 3)) *
        ∏ k ∈ Finset.Icc 1 (p - 1), (1 + (p : ZMod (p ^ 3)) * -((2 : ZMod (p ^ 3))⁻¹ * (k : ZMod (p ^ 3))⁻¹)) := by
    have h2m1z : (2 * (m : ZMod (p ^ 3)) + 1) = (p : ZMod (p ^ 3)) := by
      simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast (R := ZMod (p ^ 3))) h2m1
    have hfac : ∏ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 3)) = ((p - 1).factorial : ZMod (p ^ 3)) := by
      have h : ∀ n : ℕ, ∏ k ∈ Finset.Icc 1 n, (k : ZMod (p ^ 3)) = (n.factorial : ZMod (p ^ 3)) := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
          have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.prod_insert (by simp), ihn, Nat.factorial_succ]; push_cast; ring
      exact h (p - 1)
    have h2pow : (2 : ZMod (p ^ 3)) ^ (p - 1) = ∏ _k ∈ Finset.Icc 1 (p - 1), (2 : ZMod (p ^ 3)) := by
      rw [Finset.prod_const, show (Finset.Icc 1 (p - 1)).card = p - 1 by simp]
    rw [← hfac, h2pow]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h2i := grb_zmod_two_mul_inv p 3 hp hp3
    have hki := grb_zmod_mul_inv p 3 k hp hk.1 (by omega)
    rw [h2m1z]
    calc 2 * (k : ZMod (p ^ 3)) - (p : ZMod (p ^ 3))
        = 2 * (k : ZMod (p ^ 3)) - (p : ZMod (p ^ 3)) * ((2 * (2 : ZMod (p ^ 3))⁻¹) * ((k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹)) := by
            rw [h2i, hki, mul_one, mul_one]
      _ = 2 * (k : ZMod (p ^ 3)) * (1 + (p : ZMod (p ^ 3)) * -((2 : ZMod (p ^ 3))⁻¹ * (k : ZMod (p ^ 3))⁻¹)) := by ring
  -- Evaluate ∏ (1 + p * (-(2k)⁻¹)) = 1 in ZMod (p^3)
  have hprod1 : ∏ k ∈ Finset.Icc 1 (p - 1),
      (1 + (p : ZMod (p ^ 3)) * -((2 : ZMod (p ^ 3))⁻¹ * (k : ZMod (p ^ 3))⁻¹)) = 1 := by
    have hp3z : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    have hexp := grb_prod_one_add_mul (Finset.Icc 1 (p - 1)) (p : ZMod (p ^ 3)) hp3z
      (fun k => -((2 : ZMod (p ^ 3))⁻¹ * (k : ZMod (p ^ 3))⁻¹))
    set S1 : ZMod (p ^ 3) := ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 3))⁻¹
    set S2 : ZMod (p ^ 3) := ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 3))⁻¹) ^ 2
    have hsum1 : ∑ k ∈ Finset.Icc 1 (p - 1), -((2 : ZMod (p ^ 3))⁻¹ * (k : ZMod (p ^ 3))⁻¹) =
        -(2 : ZMod (p ^ 3))⁻¹ * S1 := by
      dsimp [S1]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    have hsum2 : ∑ k ∈ Finset.Icc 1 (p - 1), (-((2 : ZMod (p ^ 3))⁻¹ * (k : ZMod (p ^ 3))⁻¹)) ^ 2 =
        ((2 : ZMod (p ^ 3))⁻¹) ^ 2 * S2 := by
      dsimp [S2]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    rw [hsum1, hsum2] at hexp
    -- p * S1 = 0 in ZMod (p^3) because S1 = 0 in ZMod (p^2)
    have hpS1 : (p : ZMod (p ^ 3)) * S1 = 0 := by
      have hcast : (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))) S1 = 0 := by
        dsimp only [S1]; rw [map_sum]
        have heq : ∀ k ∈ Finset.Icc 1 (p - 1),
            (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))) ((k : ZMod (p ^ 3))⁻¹) =
            (k : ZMod (p ^ 2))⁻¹ := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hki3 := grb_zmod_mul_inv p 3 k hp hk.1 (by omega)
          have hki2 := grb_zmod_inv_mul p 2 k hp hk.1 (by omega)
          have hmul : (k : ZMod (p ^ 2)) *
              (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))) ((k : ZMod (p ^ 3))⁻¹) = 1 := by
            have := congrArg (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))) hki3
            rw [map_mul, map_natCast, map_one] at this
            exact this
          calc (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))) ((k : ZMod (p ^ 3))⁻¹)
              = ((k : ZMod (p ^ 2))⁻¹ * (k : ZMod (p ^ 2))) *
                  (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))) ((k : ZMod (p ^ 3))⁻¹) := by
                rw [hki2, one_mul]
            _ = (k : ZMod (p ^ 2))⁻¹ * ((k : ZMod (p ^ 2)) *
                  (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))) ((k : ZMod (p ^ 3))⁻¹)) := by ring
            _ = (k : ZMod (p ^ 2))⁻¹ := by rw [hmul, mul_one]
        rw [Finset.sum_congr rfl heq]
        exact grb_sum_inv_mod_p2 p hp hp3
      have hdvd : p ^ 2 ∣ S1.val := by
        have hS1c : (S1.val : ZMod (p ^ 2)) = 0 := by
          have := hcast
          rw [← ZMod.natCast_zmod_val S1] at this
          simpa using this
        exact (ZMod.natCast_eq_zero_iff S1.val (p ^ 2)).mp hS1c
      rcases hdvd with ⟨c, hc⟩
      rw [← ZMod.natCast_zmod_val S1, hc]; push_cast
      linear_combination (c : ZMod (p ^ 3)) * hp3z
    -- p^2 * S2 = 0 in ZMod (p^3) because S2 = 0 in ZMod p
    have hp2S2 : (p : ZMod (p ^ 3)) ^ 2 * S2 = 0 := by
      have hcast : (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) S2 = 0 := by
        dsimp only [S2]; rw [map_sum]
        have heq : ∀ k ∈ Finset.Icc 1 (p - 1),
            (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) (((k : ZMod (p ^ 3))⁻¹) ^ 2) =
            ((k : ZMod p) ^ 2)⁻¹ := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hki3 := grb_zmod_mul_inv p 3 k hp hk.1 (by omega)
          have hmul : (k : ZMod p) *
              (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) ((k : ZMod (p ^ 3))⁻¹) = 1 := by
            have := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) hki3
            simpa using this
          have : Fact p.Prime := ⟨hp⟩
          have hkn : (k : ZMod p) ≠ 0 := by
            intro h0
            have := (ZMod.natCast_eq_zero_iff k p).mp h0
            have := Nat.le_of_dvd hk.1 this
            omega
          have h1 : (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) ((k : ZMod (p ^ 3))⁻¹) =
              (k : ZMod p)⁻¹ := by
            calc _ = (k : ZMod p)⁻¹ * ((k : ZMod p) *
                  (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) ((k : ZMod (p ^ 3))⁻¹)) := by
                  field_simp [hkn]
              _ = (k : ZMod p)⁻¹ := by rw [hmul, mul_one]
          rw [map_pow, h1, inv_pow]
        rw [Finset.sum_congr rfl heq]
        exact grb_sum_inv_sq_mod_p p hp hp3
      have hdvd : p ∣ S2.val := by
        have hS2c : (S2.val : ZMod p) = 0 := by
          have := hcast
          rw [← ZMod.natCast_zmod_val S2] at this
          simpa using this
        exact (ZMod.natCast_eq_zero_iff S2.val p).mp hS2c
      rcases hdvd with ⟨c, hc⟩
      rw [← ZMod.natCast_zmod_val S2, hc]; push_cast
      linear_combination (c : ZMod (p ^ 3)) * hp3z
    have h2prod : 2 * (∏ k ∈ Finset.Icc 1 (p - 1),
        (1 + (p : ZMod (p ^ 3)) * -((2 : ZMod (p ^ 3))⁻¹ * (k : ZMod (p ^ 3))⁻¹))) = 2 := by
      rw [hexp]
      linear_combination
        (-(2 * (2 : ZMod (p ^ 3))⁻¹) + (p : ZMod (p ^ 3)) * ((2 : ZMod (p ^ 3))⁻¹) ^ 2 * S1) * hpS1 -
        ((2 : ZMod (p ^ 3))⁻¹) ^ 2 * hp2S2
    have h2i := grb_zmod_inv_two_mul p 3 hp hp3
    set P : ZMod (p ^ 3) := ∏ k ∈ Finset.Icc 1 (p - 1),
      (1 + (p : ZMod (p ^ 3)) * -((2 : ZMod (p ^ 3))⁻¹ * (k : ZMod (p ^ 3))⁻¹))
    calc P = ((2 : ZMod (p ^ 3))⁻¹ * 2) * P := by rw [h2i, one_mul]
      _ = (2 : ZMod (p ^ 3))⁻¹ * (2 * P) := by ring
      _ = (2 : ZMod (p ^ 3))⁻¹ * 2 := by rw [h2prod]
      _ = 1 := h2i
  rw [hprod, hprod1, mul_one] at hid
  have hfac_unit : IsUnit ((p - 1).factorial : ZMod (p ^ 3)) := by
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    have hnd : ¬ p ∣ (p - 1).factorial := fun hd => by
      have := hp.dvd_factorial.mp hd; omega
    exact ((hp.coprime_iff_not_dvd.mpr hnd).symm).pow_right 3
  have h4eq : (2 : ZMod (p ^ 3)) ^ (p - 1) * (2 : ZMod (p ^ 3)) ^ (p - 1) = (4 : ZMod (p ^ 3)) ^ (p - 1) := by
    rw [← mul_pow]; norm_num
  apply hfac_unit.mul_right_cancel
  calc (-1 : ZMod (p ^ 3)) ^ m * ((p - 1).choose m : ZMod (p ^ 3)) * ((p - 1).factorial : ZMod (p ^ 3))
      = (2 : ZMod (p ^ 3)) ^ (p - 1) * ((2 : ZMod (p ^ 3)) ^ (p - 1) * ((p - 1).factorial : ZMod (p ^ 3))) := hid
    _ = (4 : ZMod (p ^ 3)) ^ (p - 1) * ((p - 1).factorial : ZMod (p ^ 3)) := by rw [← mul_assoc, h4eq]

lemma grb_harmonic_half_mod_p2 (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    let q : ℤ := ((2 ^ (p - 1) - 1) / p : ℕ)
    (p : ZMod (p ^ 3)) * (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (k : ZMod (p ^ 3))⁻¹) =
      -2 * (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)) ^ 2 := by
  intro q
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have hp_odd : p % 2 = 1 := by rcases hp.eq_two_or_odd with rfl | h <;> omega
  set m := (p - 1) / 2
  -- Expand (-1)^m * C(p-1, m) = ∏_{k=1}^m (1 + p * (-k⁻¹)) in ZMod (p^3)
  have hch_prod : (-1 : ZMod (p ^ 3)) ^ m * ((p - 1).choose m : ZMod (p ^ 3)) =
      ∏ k ∈ Finset.Icc 1 m, (1 + (p : ZMod (p ^ 3)) * -(k : ZMod (p ^ 3))⁻¹) := by
    have hdesc : (p - 1).choose m * m.factorial = ∏ i ∈ Finset.range m, (p - 1 - i) := by
      have := Nat.descFactorial_eq_factorial_mul_choose (p - 1) m
      rw [mul_comm] at this
      rw [← this, Nat.descFactorial_eq_prod_range]
    have hdescz : ((p - 1).choose m : ZMod (p ^ 3)) * (m.factorial : ZMod (p ^ 3)) =
        ∏ i ∈ Finset.range m, ((p - 1 - i : ℕ) : ZMod (p ^ 3)) := by
      simpa [Nat.cast_mul, Nat.cast_prod] using congrArg (Nat.cast (R := ZMod (p ^ 3))) hdesc
    have hfac_eq : (m.factorial : ZMod (p ^ 3)) = ∏ k ∈ Finset.Icc 1 m, (k : ZMod (p ^ 3)) := by
      have h : ∀ n : ℕ, (n.factorial : ZMod (p ^ 3)) = ∏ k ∈ Finset.Icc 1 n, (k : ZMod (p ^ 3)) := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
          have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.prod_insert (by simp), ← ihn, Nat.factorial_succ]; push_cast; ring
      exact h m
    have hunit : IsUnit (m.factorial : ZMod (p ^ 3)) := by
      apply (ZMod.isUnit_iff_coprime _ _).mpr
      have hnd : ¬ p ∣ m.factorial := fun hd => by
        have := hp.dvd_factorial.mp hd; omega
      exact ((hp.coprime_iff_not_dvd.mpr hnd).symm).pow_right 3
    apply hunit.mul_right_cancel
    have hshift : ∏ i ∈ Finset.range m, ((p - 1 - i : ℕ) : ZMod (p ^ 3)) =
        ∏ k ∈ Finset.Icc 1 m, ((p : ZMod (p ^ 3)) - (k : ZMod (p ^ 3))) := by
      apply Finset.prod_nbij' (fun i => i + 1) (fun k => k - 1)
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro i _; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; omega
      · intro i hi
        rw [Finset.mem_range] at hi
        rw [show p - 1 - i = p - (i + 1) by omega, Nat.cast_sub (by omega)]
    rw [mul_assoc, hdescz, hshift, hfac_eq, ← Finset.prod_mul_distrib]
    have hsign : (-1 : ZMod (p ^ 3)) ^ m = ∏ _k ∈ Finset.Icc 1 m, (-1 : ZMod (p ^ 3)) := by
      rw [Finset.prod_const, show (Finset.Icc 1 m).card = m by simp]
    rw [hsign, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hki := grb_zmod_mul_inv p 3 k hp hk.1 (by omega)
    calc (-1 : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) - (k : ZMod (p ^ 3)))
        = (k : ZMod (p ^ 3)) - (p : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹) := by
          rw [hki, mul_one]; ring
      _ = (1 + (p : ZMod (p ^ 3)) * -(k : ZMod (p ^ 3))⁻¹) * (k : ZMod (p ^ 3)) := by ring
  -- Expand RHS using grb_prod_one_add_mul
  have hp3z : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hexp := grb_prod_one_add_mul (Finset.Icc 1 m) (p : ZMod (p ^ 3)) hp3z (fun k => -(k : ZMod (p ^ 3))⁻¹)
  set H : ZMod (p ^ 3) := ∑ k ∈ Finset.Icc 1 m, (k : ZMod (p ^ 3))⁻¹
  set H2 : ZMod (p ^ 3) := ∑ k ∈ Finset.Icc 1 m, ((k : ZMod (p ^ 3))⁻¹) ^ 2
  have hsum1 : ∑ k ∈ Finset.Icc 1 m, -(k : ZMod (p ^ 3))⁻¹ = -H := by
    dsimp [H]; rw [Finset.sum_neg_distrib]
  have hsum2 : ∑ k ∈ Finset.Icc 1 m, (-(k : ZMod (p ^ 3))⁻¹) ^ 2 = H2 := by
    dsimp [H2]; apply Finset.sum_congr rfl; intro k _; ring
  rw [hsum1, hsum2, ← hch_prod, grb_morley_congruence p hp hp3] at hexp
  -- Show p^2 * H2 = 0 in ZMod (p^3)
  have hp2H2 : (p : ZMod (p ^ 3)) ^ 2 * H2 = 0 := by
    have hH2_modp : (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) H2 = 0 := by
      have : Fact p.Prime := ⟨hp⟩
      have h2sum : 2 * (∑ k ∈ Finset.Icc 1 m, ((k : ZMod p) ^ 2)⁻¹) =
          ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p) ^ 2)⁻¹ := by
        have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (p - 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (p - 1)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hsym : ∑ k ∈ Finset.Icc (m + 1) (p - 1), ((k : ZMod p) ^ 2)⁻¹ =
            ∑ k ∈ Finset.Icc 1 m, ((k : ZMod p) ^ 2)⁻¹ := by
          apply Finset.sum_nbij' (fun k => p - k) (fun k => p - k)
          · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
          · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
          · intro k hk; rw [Finset.mem_Icc] at hk; omega
          · intro k hk; rw [Finset.mem_Icc] at hk; omega
          · intro k hk
            rw [Finset.mem_Icc] at hk
            rw [Nat.cast_sub (by omega : k ≤ p), ZMod.natCast_self, zero_sub, neg_sq]
        rw [hsym]; ring
      rw [grb_sum_inv_sq_mod_p p hp hp3] at h2sum
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h; have := (ZMod.natCast_eq_zero_iff 2 p).mp h; have := Nat.le_of_dvd (by norm_num) this; omega
      have hzero : ∑ k ∈ Finset.Icc 1 m, ((k : ZMod p) ^ 2)⁻¹ = 0 :=
        (mul_eq_zero.mp h2sum).resolve_left h2ne
      dsimp only [H2]; rw [map_sum]
      have heq : ∀ k ∈ Finset.Icc 1 m,
          (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) (((k : ZMod (p ^ 3))⁻¹) ^ 2) =
          ((k : ZMod p) ^ 2)⁻¹ := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hki3 := grb_zmod_mul_inv p 3 k hp hk.1 (by omega)
        have hmul : (k : ZMod p) *
            (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) ((k : ZMod (p ^ 3))⁻¹) = 1 := by
          have := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) hki3
          simpa using this
        have hkn : (k : ZMod p) ≠ 0 := by
          intro h0; have := (ZMod.natCast_eq_zero_iff k p).mp h0; have := Nat.le_of_dvd hk.1 this; omega
        have h1 : (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) ((k : ZMod (p ^ 3))⁻¹) =
            (k : ZMod p)⁻¹ := by
          calc _ = (k : ZMod p)⁻¹ * ((k : ZMod p) *
                (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) ((k : ZMod (p ^ 3))⁻¹)) := by
                field_simp [hkn]
            _ = (k : ZMod p)⁻¹ := by rw [hmul, mul_one]
        rw [map_pow, h1, inv_pow]
      rw [Finset.sum_congr rfl heq, hzero]
    have hdvd : p ∣ H2.val := by
      have hH2c : (H2.val : ZMod p) = 0 := by
        have := hH2_modp; rw [← ZMod.natCast_zmod_val H2] at this; simpa using this
      exact (ZMod.natCast_eq_zero_iff H2.val p).mp hH2c
    rcases hdvd with ⟨c, hc⟩
    rw [← ZMod.natCast_zmod_val H2, hc]; push_cast
    linear_combination (c : ZMod (p ^ 3)) * hp3z
  -- Express 4^(p-1) = (1 + p*q)^2 = 1 + 2*p*q + p^2*q^2
  have hfermat : p ∣ 2 ^ (p - 1) - 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h; have := (ZMod.natCast_eq_zero_iff 2 p).mp h; have := Nat.le_of_dvd (by norm_num) this; omega
    have h1 : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
    have hpos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by norm_num)
    have h0 : ((2 ^ (p - 1) - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hpos]; push_cast; rw [h1, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ p).mp h0
  have h2pow : (2 : ZMod (p ^ 3)) ^ (p - 1) = 1 + (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) := by
    have hpos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by norm_num)
    have hnat : 2 ^ (p - 1) = 1 + p * ((2 ^ (p - 1) - 1) / p) := by
      have hdiv := Nat.mul_div_cancel' hfermat
      omega
    have hcast : ((2 ^ (p - 1) : ℕ) : ZMod (p ^ 3)) =
        ((1 + p * ((2 ^ (p - 1) - 1) / p) : ℕ) : ZMod (p ^ 3)) := congrArg Nat.cast hnat
    push_cast at hcast
    have hq : (q : ZMod (p ^ 3)) = (((2 ^ (p - 1) - 1) / p : ℕ) : ZMod (p ^ 3)) := by
      dsimp only [q]; exact Int.cast_natCast _
    rw [hq]; exact hcast
  have h4pow : (4 : ZMod (p ^ 3)) ^ (p - 1) =
      1 + 2 * (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)) ^ 2 := by
    have : (4 : ZMod (p ^ 3)) ^ (p - 1) = ((2 : ZMod (p ^ 3)) ^ (p - 1)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this, h2pow]; ring
  rw [h4pow] at hexp
  -- hexp : 2 + 4pq + 2p^2 q^2 = 2 - 2pH + p^2 H^2 - p^2 H2
  have hrel : 2 * (p : ZMod (p ^ 3)) * H =
      -4 * (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) - 2 * (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)) ^ 2 +
      (p : ZMod (p ^ 3)) ^ 2 * H ^ 2 := by
    linear_combination hexp - hp2H2
  -- Multiply hrel by p to get p^2 * H = -2 * p^2 * q
  have hp2H : (p : ZMod (p ^ 3)) ^ 2 * H = -2 * (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)) := by
    have h2 : 2 * ((p : ZMod (p ^ 3)) ^ 2 * H) = 2 * (-2 * (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3))) := by
      linear_combination (p : ZMod (p ^ 3)) * hrel - (2 * (q : ZMod (p ^ 3)) ^ 2 - H ^ 2) * hp3z
    have h2i := grb_zmod_inv_two_mul p 3 hp hp3
    calc (p : ZMod (p ^ 3)) ^ 2 * H
        = ((2 : ZMod (p ^ 3))⁻¹ * 2) * ((p : ZMod (p ^ 3)) ^ 2 * H) := by rw [h2i, one_mul]
      _ = (2 : ZMod (p ^ 3))⁻¹ * (2 * ((p : ZMod (p ^ 3)) ^ 2 * H)) := by ring
      _ = (2 : ZMod (p ^ 3))⁻¹ * (2 * (-2 * (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)))) := by rw [h2]
      _ = ((2 : ZMod (p ^ 3))⁻¹ * 2) * (-2 * (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3))) := by ring
      _ = -2 * (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)) := by rw [h2i, one_mul]
  -- Hence p^2 * H^2 = 4 * p^2 * q^2
  have hp2Hsq : (p : ZMod (p ^ 3)) ^ 2 * H ^ 2 = 4 * (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)) ^ 2 := by
    calc (p : ZMod (p ^ 3)) ^ 2 * H ^ 2
        = ((p : ZMod (p ^ 3)) ^ 2 * H) * H := by ring
      _ = (-2 * (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3))) * H := by rw [hp2H]
      _ = -2 * (q : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) ^ 2 * H) := by ring
      _ = -2 * (q : ZMod (p ^ 3)) * (-2 * (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3))) := by rw [hp2H]
      _ = 4 * (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)) ^ 2 := by ring
  rw [hp2Hsq] at hrel
  have h2i := grb_zmod_inv_two_mul p 3 hp hp3
  have h2goal : 2 * ((p : ZMod (p ^ 3)) * H) =
      2 * (-2 * (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)) ^ 2) := by
    linear_combination hrel
  calc (p : ZMod (p ^ 3)) * H
      = ((2 : ZMod (p ^ 3))⁻¹ * 2) * ((p : ZMod (p ^ 3)) * H) := by rw [h2i, one_mul]
    _ = (2 : ZMod (p ^ 3))⁻¹ * (2 * ((p : ZMod (p ^ 3)) * H)) := by ring
    _ = (2 : ZMod (p ^ 3))⁻¹ * (2 * (-2 * (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) +
          (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)) ^ 2)) := by rw [h2goal]
    _ = ((2 : ZMod (p ^ 3))⁻¹ * 2) * (-2 * (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) +
          (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)) ^ 2) := by ring
    _ = _ := by rw [h2i, one_mul]

lemma grb_alt_harmonic_mod_p2 (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    let q : ℤ := ((2 ^ (p - 1) - 1) / p : ℕ)
    (p : ZMod (p ^ 3)) * (∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ZMod (p ^ 3)) ^ k * (k : ZMod (p ^ 3))⁻¹) =
      -2 * (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)) ^ 2 := by
  intro q
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have hp_odd : p % 2 = 1 := by rcases hp.eq_two_or_odd with rfl | h <;> omega
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by omega
  -- ∑_{k=1}^{p-1} (-1)^k / k = 2 * ∑_{j=1}^m 1/(2j) - ∑_{k=1}^{p-1} 1/k = ∑_{j=1}^m 1/j - ∑_{k=1}^{p-1} 1/k
  have hsplit : ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ZMod (p ^ 3)) ^ k * (k : ZMod (p ^ 3))⁻¹ +
      ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 3))⁻¹ =
      ∑ j ∈ Finset.Icc 1 m, (j : ZMod (p ^ 3))⁻¹ := by
    rw [← Finset.sum_add_distrib]
    have hfilter : ∑ k ∈ Finset.Icc 1 (p - 1),
        ((-1 : ZMod (p ^ 3)) ^ k * (k : ZMod (p ^ 3))⁻¹ + (k : ZMod (p ^ 3))⁻¹) =
        ∑ k ∈ (Finset.Icc 1 (p - 1)).filter (fun k => k % 2 = 0),
          (2 * (k : ZMod (p ^ 3))⁻¹) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p - 1)) (fun k => k % 2 = 0)]
      have hodd0 : ∑ k ∈ (Finset.Icc 1 (p - 1)).filter (fun k => ¬ k % 2 = 0),
          ((-1 : ZMod (p ^ 3)) ^ k * (k : ZMod (p ^ 3))⁻¹ + (k : ZMod (p ^ 3))⁻¹) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_filter] at hk
        have h1 : (-1 : ZMod (p ^ 3)) ^ k = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        rw [h1]; ring
      rw [hodd0, add_zero]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_filter] at hk
      have h1 : (-1 : ZMod (p ^ 3)) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr hk.2)
      rw [h1]; ring
    rw [hfilter]
    apply Finset.sum_nbij' (fun k => k / 2) (fun j => 2 * j)
    · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_filter, Finset.mem_Icc]; omega
    · intro k hk; rw [Finset.mem_filter] at hk; omega
    · intro j _; omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hk2 : k = 2 * (k / 2) := by omega
      have h2i := grb_zmod_two_mul_inv p 3 hp hp3
      have hki := grb_zmod_mul_inv p 3 k hp hk.1.1 (by omega)
      have hji := grb_zmod_mul_inv p 3 (k / 2) hp (by omega) (by omega)
      have hmul : (2 : ZMod (p ^ 3)) * ((k / 2 : ℕ) : ZMod (p ^ 3)) = (k : ZMod (p ^ 3)) := by
        simpa [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod (p ^ 3))) hk2.symm
      calc 2 * (k : ZMod (p ^ 3))⁻¹
          = 2 * (k : ZMod (p ^ 3))⁻¹ * (((k / 2 : ℕ) : ZMod (p ^ 3)) * ((k / 2 : ℕ) : ZMod (p ^ 3))⁻¹) := by
              rw [hji, mul_one]
        _ = (2 * ((k / 2 : ℕ) : ZMod (p ^ 3))) * (k : ZMod (p ^ 3))⁻¹ * ((k / 2 : ℕ) : ZMod (p ^ 3))⁻¹ := by ring
        _ = ((k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹) * ((k / 2 : ℕ) : ZMod (p ^ 3))⁻¹ := by rw [hmul]
        _ = ((k / 2 : ℕ) : ZMod (p ^ 3))⁻¹ := by rw [hki, one_mul]
  -- And p * ∑_{k=1}^{p-1} k⁻¹ = 0 in ZMod (p^3)
  set S1 : ZMod (p ^ 3) := ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 3))⁻¹
  have hpS1 : (p : ZMod (p ^ 3)) * S1 = 0 := by
    have hp3z : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    have hcast : (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))) S1 = 0 := by
      dsimp only [S1]; rw [map_sum]
      have heq : ∀ k ∈ Finset.Icc 1 (p - 1),
          (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))) ((k : ZMod (p ^ 3))⁻¹) =
          (k : ZMod (p ^ 2))⁻¹ := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hki3 := grb_zmod_mul_inv p 3 k hp hk.1 (by omega)
        have hki2 := grb_zmod_inv_mul p 2 k hp hk.1 (by omega)
        have hmul : (k : ZMod (p ^ 2)) *
            (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))) ((k : ZMod (p ^ 3))⁻¹) = 1 := by
          have := congrArg (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))) hki3
          rw [map_mul, map_natCast, map_one] at this
          exact this
        calc (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))) ((k : ZMod (p ^ 3))⁻¹)
            = ((k : ZMod (p ^ 2))⁻¹ * (k : ZMod (p ^ 2))) *
                (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))) ((k : ZMod (p ^ 3))⁻¹) := by
              rw [hki2, one_mul]
          _ = (k : ZMod (p ^ 2))⁻¹ * ((k : ZMod (p ^ 2)) *
                (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))) ((k : ZMod (p ^ 3))⁻¹)) := by ring
          _ = (k : ZMod (p ^ 2))⁻¹ := by rw [hmul, mul_one]
      rw [Finset.sum_congr rfl heq]
      exact grb_sum_inv_mod_p2 p hp hp3
    have hdvd : p ^ 2 ∣ S1.val := by
      have hS1c : (S1.val : ZMod (p ^ 2)) = 0 := by
        have := hcast; rw [← ZMod.natCast_zmod_val S1] at this; simpa using this
      exact (ZMod.natCast_eq_zero_iff S1.val (p ^ 2)).mp hS1c
    rcases hdvd with ⟨c, hc⟩
    rw [← ZMod.natCast_zmod_val S1, hc]; push_cast
    linear_combination (c : ZMod (p ^ 3)) * hp3z
  have hharm := grb_harmonic_half_mod_p2 p hp hp3
  dsimp only at hharm
  calc (p : ZMod (p ^ 3)) * (∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ZMod (p ^ 3)) ^ k * (k : ZMod (p ^ 3))⁻¹)
      = (p : ZMod (p ^ 3)) * (∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ZMod (p ^ 3)) ^ k * (k : ZMod (p ^ 3))⁻¹ + S1) -
          (p : ZMod (p ^ 3)) * S1 := by ring
    _ = (p : ZMod (p ^ 3)) * (∑ j ∈ Finset.Icc 1 m, (j : ZMod (p ^ 3))⁻¹) := by rw [hsplit, hpS1, sub_zero]
    _ = _ := hharm



/-! ### Part B (bridge from ZMod (p^3) / ZMod (p^2), Lehmer and Wolstenholme) -/

lemma grb_bridge (p : ℕ) (hp : p.Prime) (n : ℕ) (c : ℕ → ℤ) (z : ℤ)
    (h : ∑ k ∈ Finset.Icc 1 (p - 1), (c k : ZMod (p ^ n)) * (k : ZMod (p ^ n))⁻¹ = (z : ZMod (p ^ n))) :
    (∑ k ∈ Finset.Icc 1 (p - 1), (c k : ℚ) / k) - z = 0 ∨
      (n : ℤ) ≤ padicValRat p ((∑ k ∈ Finset.Icc 1 (p - 1), (c k : ℚ) / k) - z) := by
  have : Fact p.Prime := ⟨hp⟩
  set L : ℕ := (p - 1).factorial with hL
  set X : ℚ := (∑ k ∈ Finset.Icc 1 (p - 1), (c k : ℚ) / k) - z with hX
  set Y : ℤ := (∑ k ∈ Finset.Icc 1 (p - 1), c k * ((L / k : ℕ) : ℤ)) - z * L with hY
  have hdivk : ∀ k ∈ Finset.Icc 1 (p - 1), k ∣ L := by
    intro k hk; rw [Finset.mem_Icc] at hk; exact Nat.dvd_factorial hk.1 hk.2
  have hYz : (Y : ZMod (p ^ n)) = 0 := by
    have hterm : ∀ k ∈ Finset.Icc 1 (p - 1),
        ((c k * ((L / k : ℕ) : ℤ) : ℤ) : ZMod (p ^ n)) =
          (L : ZMod (p ^ n)) * ((c k : ZMod (p ^ n)) * (k : ZMod (p ^ n))⁻¹) := by
      intro k hk
      have hk' := hk
      rw [Finset.mem_Icc] at hk'
      have hki := grb_zmod_mul_inv p n k hp hk'.1 (by omega)
      have hLk : ((L / k : ℕ) : ZMod (p ^ n)) * (k : ZMod (p ^ n)) = (L : ZMod (p ^ n)) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel (hdivk k hk)]
      rw [Int.cast_mul, Int.cast_natCast, ← hLk]
      linear_combination -(c k : ZMod (p ^ n)) * ((L / k : ℕ) : ZMod (p ^ n)) * hki
    rw [hY, Int.cast_sub, Int.cast_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum, h,
      Int.cast_mul, Int.cast_natCast]
    ring
  have hdvd : ((p : ℤ) ^ n) ∣ Y := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd Y (p ^ n)).mp hYz
    exact_mod_cast this
  have hL0 : (L : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hYX : (Y : ℚ) = L * X := by
    rw [hY, hX, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_sub, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' := hk
      rw [Finset.mem_Icc] at hk'
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (hdivk k hk) hk0]
      field_simp
    · ring
  by_cases hX0 : X = 0
  · exact Or.inl hX0
  right
  have hY0 : Y ≠ 0 := by
    intro h0
    have : (Y : ℚ) = 0 := by exact_mod_cast h0
    rw [hYX] at this
    exact hX0 ((mul_eq_zero.mp this).resolve_left hL0)
  have hvL : padicValRat p (L : ℚ) = 0 := by
    rw [padicValRat.of_nat]
    have : ¬ p ∣ L := by
      rw [hL, hp.dvd_factorial]; have := hp.two_le; omega
    simp [padicValNat.eq_zero_of_not_dvd this]
  have hvY : (n : ℤ) ≤ padicValRat p (Y : ℚ) := by
    rw [padicValRat.of_int]
    have := (padicValInt_dvd_iff (p := p) n Y).mp hdvd
    rcases this with h0 | h0
    · exact absurd h0 hY0
    · exact_mod_cast h0
  rw [hYX, padicValRat.mul hL0 hX0, hvL, zero_add] at hvY
  exact hvY

/-- Lehmer: `∑_{j<p} (-1)^j/j ≡ -2q + p q^2 (mod p^2)`. -/
theorem gr_alt (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    let q : ℚ := ((2 : ℚ) ^ (p - 1) - 1) / p
    let X : ℚ := (∑ j ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ j / j) + 2 * q - p * q ^ 2
    X = 0 ∨ 2 ≤ padicValRat p X := by
  intro q X
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 < p := by omega
  have halt := grb_alt_harmonic_mod_p2 p hp hp3
  dsimp only at halt
  set qn : ℕ := (2 ^ (p - 1) - 1) / p with hqn
  have hdvd : p ∣ 2 ^ (p - 1) - 1 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
      have := Nat.le_of_dvd (by norm_num) this
      omega
    have hf := ZMod.pow_card_sub_one_eq_one h2
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]
    push_cast
    rw [hf, sub_self]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq : q = (qn : ℚ) := by
    show ((2 : ℚ) ^ (p - 1) - 1) / p = (qn : ℚ)
    rw [hqn, Nat.cast_div hdvd hp0, Nat.cast_sub (Nat.one_le_two_pow)]
    push_cast; ring
  have hb := grb_bridge p hp 3 (fun k => (p : ℤ) * (-1) ^ k)
    (-2 * (p : ℤ) * (qn : ℤ) + (p : ℤ) ^ 2 * (qn : ℤ) ^ 2) (by
      push_cast at halt ⊢
      rw [← halt, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring)
  have h2 := cg_divp 1 hb
  have heq : ((∑ k ∈ Finset.Icc 1 (p - 1), (((p : ℤ) * (-1) ^ k : ℤ) : ℚ) / k) -
      ((-2 * (p : ℤ) * (qn : ℤ) + (p : ℤ) ^ 2 * (qn : ℤ) ^ 2 : ℤ) : ℚ)) / (p : ℚ) ^ 1 = X := by
    show _ = (∑ j ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ j / j) + 2 * q - p * q ^ 2
    rw [hq]
    push_cast
    rw [pow_one, sub_div, add_div, Finset.sum_div]
    have hs : ∑ k ∈ Finset.Icc 1 (p - 1), (p : ℚ) * (-1) ^ k / (k : ℚ) / (p : ℚ) =
        ∑ j ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ j / j := by
      apply Finset.sum_congr rfl
      intro k _
      field_simp
    rw [hs]
    field_simp
    ring
  rw [heq] at h2
  have h3 : ((3 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = 2 := by norm_num
  rw [h3] at h2
  exact h2

/-- Wolstenholme: `∑_{j<p} 1/j ≡ 0 (mod p^2)`. -/
theorem gr_H (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    let X : ℚ := ∑ j ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / j
    X = 0 ∨ 2 ≤ padicValRat p X := by
  intro X
  have hb := grb_bridge p hp 2 (fun _ => 1) 0 (by
    simpa using grb_sum_inv_mod_p2 p hp (by omega))
  simpa [X] using hb

/-! ### Part A (rational side) -/

theorem gra_Icc (n : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem gra_step (n : ℕ) (x : ℚ) :
    ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℚ) * x ^ (k + 1) / ((k + 1 : ℕ) : ℚ) =
      ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℚ) * x ^ (k + 1) / ((k + 1 : ℕ) : ℚ)
      + ((1 + x) ^ (n + 1) - 1) / ((n + 1 : ℕ) : ℚ) := by
  have hn0 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hb : (1 + x) ^ (n + 1) - 1 =
      ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℚ) * x ^ (k + 1) := by
    rw [add_comm, add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
    ring_nf
  have e1 : ∀ k ∈ Finset.range (n + 1),
      ((n + 1).choose (k + 1) : ℚ) * x ^ (k + 1) / ((k + 1 : ℕ) : ℚ) =
        (n.choose (k + 1) : ℚ) * x ^ (k + 1) / ((k + 1 : ℕ) : ℚ)
        + ((n + 1).choose (k + 1) : ℚ) * x ^ (k + 1) / ((n + 1 : ℕ) : ℚ) := by
    intro k _
    have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h1 : ((n + 1).choose (k + 1) : ℚ) = n.choose k + n.choose (k + 1) := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    have h2 : ((n + 1 : ℕ) : ℚ) * n.choose k = ((n + 1).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    rw [div_add_div _ _ hk0 hn0, div_eq_div_iff hk0 (mul_ne_zero hk0 hn0)]
    rw [h1] at h2 ⊢
    linear_combination (x ^ (k + 1) * ((k + 1 : ℕ) : ℚ)) * h2
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_range_succ, hb,
    Finset.sum_div, Nat.choose_succ_self]
  simp


theorem gr_ident (n : ℕ) (x : ℚ) :
    ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℚ) * x ^ k / k =
      ∑ j ∈ Finset.Icc 1 n, ((1 + x) ^ j - 1) / j := by
  rw [gra_Icc, gra_Icc]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gra_step, ih, Finset.sum_range_succ]

theorem gra_T (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ k ∈ Finset.Icc 1 (p - 1), (p.choose k : ℚ) * (-2) ^ k / k =
      2 * (((2 : ℚ) ^ (p - 1) - 1) / p) + (∑ j ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ j / j)
        - ∑ j ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / j := by
  have h := gr_ident p (-2)
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)] at h
  simp only [Nat.add_sub_cancel]
  have hodd : Odd (n + 1) := hp.odd_of_ne_two hp2
  have hm : (-1 : ℚ) ^ (n + 1) = -1 := hodd.neg_one_pow
  have hm2 : (-2 : ℚ) ^ (n + 1) = -2 ^ (n + 1) := hodd.neg_pow 2
  have hn0 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hs : ∀ j ∈ Finset.Icc 1 n, ((1 + -2 : ℚ) ^ j - 1) / j = (-1 : ℚ) ^ j / j - 1 / j := by
    intro j _; norm_num; ring
  rw [Finset.sum_congr rfl hs, Finset.sum_sub_distrib, Nat.choose_self] at h
  norm_num at h
  rw [hm, hm2] at h
  have e : (2 : ℚ) * ((2 ^ n - 1) / ((n + 1 : ℕ) : ℚ)) =
      ((-1 : ℚ) - 1) / ((n + 1 : ℕ) : ℚ) - (-(2 : ℚ) ^ (n + 1)) / ((n + 1 : ℕ) : ℚ) := by
    field_simp; ring
  push_cast at e h ⊢
  rw [e]
  simp only [one_div] at h ⊢
  linarith

theorem gra_cong (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : j < p) :
    (p : ℤ) ∣ ((p - 1).choose j : ℤ) - (-1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih := ih (by omega)
    have hc : ((p - 1 + 1).choose (j + 1) : ℤ) = (p - 1).choose j + (p - 1).choose (j + 1) := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    rw [Nat.sub_add_cancel hp.one_le] at hc
    have hd : (p : ℤ) ∣ (p.choose (j + 1) : ℤ) := by
      exact_mod_cast hp.dvd_choose_self (by omega) hj
    have : ((p - 1).choose (j + 1) : ℤ) - (-1) ^ (j + 1) =
        (p.choose (j + 1) : ℤ) - (((p - 1).choose j : ℤ) - (-1) ^ j) := by
      rw [hc]; ring
    rw [this]
    exact dvd_sub hd ih

theorem gra_term1 (p : ℕ) [hF : Fact p.Prime] (j : ℕ) (hj : j + 1 < p) :
    let g : ℚ := (p.choose (j + 1) : ℚ) * (-2) ^ (j + 1) / ((j + 1 : ℕ) : ℚ)
      + p * ((2 : ℚ) ^ (j + 1) / ((j + 1 : ℕ) : ℚ) ^ 2)
    g = 0 ∨ 2 ≤ padicValRat p g := by
  intro g
  have hp := hF.out
  obtain ⟨M, hM⟩ : (p : ℤ) ∣ (-1) ^ (j + 1) * ((p - 1).choose j : ℤ) + 1 := by
    obtain ⟨c, hc⟩ := gra_cong p hp j (by omega)
    refine ⟨-((-1) ^ j * c), ?_⟩
    have hsq : ((-1 : ℤ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
    linear_combination (-(-1 : ℤ) ^ j) * hc - hsq
  have hMq : (-1 : ℚ) ^ (j + 1) * ((p - 1).choose j : ℚ) + 1 = p * (M : ℚ) := by
    exact_mod_cast hM
  have hc : (p.choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) = p * ((p - 1).choose j : ℚ) := by
    have := Nat.add_one_mul_choose_eq (p - 1) j
    rw [Nat.sub_add_cancel hp.one_le] at this
    exact_mod_cast this.symm
  have hk0 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hg : g = (p : ℚ) ^ 2 * (((2 ^ (j + 1) : ℕ) : ℚ) * (M : ℚ) *
      ((1 / ((j + 1 : ℕ) : ℚ)) * (1 / ((j + 1 : ℕ) : ℚ)))) := by
    have hC : (p.choose (j + 1) : ℚ) = p * ((p - 1).choose j : ℚ) / ((j + 1 : ℕ) : ℚ) := by
      rw [← hc]; field_simp
    simp only [g]
    rw [hC, neg_pow (2 : ℚ)]
    rw [show ∀ X Y : ℚ, (p : ℚ) ^ 2 * (X * (M : ℚ) * Y) = p * X * Y * (p * M) by intros; ring,
      ← hMq]
    push_cast
    field_simp
  rw [hg]
  have hnd : ¬ p ∣ (j + 1) := Nat.not_dvd_of_pos_of_lt (by omega) hj
  have hi : (1 / ((j + 1 : ℕ) : ℚ)) = 0 ∨ (0 : ℤ) ≤ padicValRat p (1 / ((j + 1 : ℕ) : ℚ)) :=
    Or.inr (le_of_eq (cg_inv (p := p) (j + 1) hnd).symm)
  have hMv : (M : ℚ) = 0 ∨ (0 : ℤ) ≤ padicValRat p (M : ℚ) := by
    right; rw [padicValRat.of_int]; exact_mod_cast Nat.zero_le _
  have := cg_mul (cg_ppow' (p := p) 2) (cg_mul (cg_mul (cg_nat (p := p) (2 ^ (j + 1))) hMv)
    (cg_mul hi hi))
  simpa using this


theorem gr_term (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    let X : ℚ := (∑ k ∈ Finset.Icc 1 (p - 1), (p.choose k : ℚ) * (-2) ^ k / k)
      + p * ∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ r / (r : ℚ) ^ 2
    X = 0 ∨ 2 ≤ padicValRat p X := by
  intro X
  have : Fact p.Prime := ⟨hp⟩
  have hX : X = ∑ k ∈ Finset.Icc 1 (p - 1), ((p.choose k : ℚ) * (-2) ^ k / k
      + p * ((2 : ℚ) ^ k / (k : ℚ) ^ 2)) := by
    simp only [X]; rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hX]
  apply l5_sum p 2
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; omega⟩
  have hj : j + 1 < p := by have := (Finset.mem_Icc.mp hk).2; have := hp.pos; omega
  exact gra_term1 p j hj

theorem gr_main : OMA.R_oeis_a330718_R1_H1_R1_H1_R1.H3 := by
  intro p hp h5
  haveI := Fact.mk hp
  have h1 := gr_term p hp h5
  have h2 := gr_alt p hp h5
  have h3 := gr_H p hp h5
  have hT := gra_T p hp (by omega)
  simp only at h1 h2 h3
  have hY := cg_divp (p := p) 1 (cg_add (cg_sub h1 h2) h3)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e : ((∑ k ∈ Finset.Icc 1 (p - 1), (p.choose k : ℚ) * (-2) ^ k / k)
      + p * ∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ r / (r : ℚ) ^ 2
      - ((∑ j ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ j / j) + 2 * (((2 : ℚ) ^ (p - 1) - 1) / p)
        - p * (((2 : ℚ) ^ (p - 1) - 1) / p) ^ 2)
      + ∑ j ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / j) / (p : ℚ) ^ 1
      = (∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ r / (r : ℚ) ^ 2)
        + (((2 : ℚ) ^ (p - 1) - 1) / p) ^ 2 := by
    rw [hT]; field_simp; ring
  rw [e] at hY
  norm_num at hY
  exact hY

end OMA.GranvilleA330718

theorem OMA.solution : OMA.R_oeis_a330718_R1_H1_R1_H1_R1.H3 := by
  exact OMA.GranvilleA330718.gr_main
