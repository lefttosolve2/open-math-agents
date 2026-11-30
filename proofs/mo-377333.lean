import OMAStatements.S_mo_377333
import Mathlib

open OMA.S_mo_377333

namespace OMA.S_mo_377333_Proof

private lemma stdChar_intCast (q : ℕ) [NeZero q] (k : ℤ) :
    stdChar q (k : ZMod q) = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ)) := by
  unfold stdChar
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hval : (((k : ZMod q).val : ℤ)) = k % (q : ℤ) := ZMod.val_intCast k
  have hdiv : k = (q : ℤ) * (k / (q : ℤ)) + (((k : ZMod q).val : ℤ)) := by
    rw [hval]
    exact (Int.mul_ediv_add_emod k (q : ℤ)).symm
  have hcast : ((k : ZMod q).val : ℂ) = (k : ℂ) - (q : ℂ) * ((k / (q : ℤ) : ℤ) : ℂ) := by
    have := congr_arg (Int.cast (R := ℂ)) hdiv
    push_cast at this
    linear_combination -this
  rw [hcast]
  have hexp_eq :
      2 * Real.pi * Complex.I * ((k : ℂ) - (q : ℂ) * ((k / (q : ℤ) : ℤ) : ℂ)) / (q : ℂ) =
      2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ) -
        ((k / (q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hq]
  rw [hexp_eq, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

private lemma stdChar_natCast (q : ℕ) [NeZero q] (k : ℕ) :
    stdChar q (k : ZMod q) = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ)) := by
  simpa using stdChar_intCast q (k : ℤ)

private lemma stdChar_zero (q : ℕ) [NeZero q] : stdChar q 0 = 1 := by
  simpa using stdChar_natCast q 0

private lemma stdChar_add (q : ℕ) [NeZero q] (x y : ZMod q) :
    stdChar q (x + y) = stdChar q x * stdChar q y := by
  have hx : x = ((x.val : ℤ) : ZMod q) := by simp
  have hy : y = ((y.val : ℤ) : ZMod q) := by simp
  conv_lhs => rw [hx, hy, ← Int.cast_add, stdChar_intCast]
  rw [stdChar, stdChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma stdChar_mul_cancel (A B : ℕ) [NeZero A] [NeZero B] (k : ℤ) :
    stdChar (A * B) (((A : ℤ) * k : ℤ) : ZMod (A * B)) = stdChar B (k : ZMod B) := by
  rw [stdChar_intCast, stdChar_intCast]
  have hA : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne A)
  have hB : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  congr 1
  push_cast
  field_simp [hA, hB]

private lemma stdChar_eq_one_iff (q : ℕ) [NeZero q] (k : ℤ) :
    stdChar q (k : ZMod q) = 1 ↔ (q : ℤ) ∣ k := by
  rw [stdChar_intCast, Complex.exp_eq_one_iff]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  constructor
  · rintro ⟨m, hm⟩
    have h1 : (k : ℂ) = ((q : ℤ) * m : ℤ) := by
      have hm' : 2 * Real.pi * Complex.I * (k : ℂ) =
          2 * Real.pi * Complex.I * ((q : ℂ) * (m : ℂ)) := by
        have := (div_eq_iff hq).mp hm
        linear_combination this
      have := mul_left_cancel₀ h2pi hm'
      push_cast
      exact this
    exact ⟨m, Int.cast_injective h1⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    field_simp [hq]

private lemma sum_stdChar_mul_eq_zero (q : ℕ) [NeZero q] (a : ℤ) (ha : ¬ ((q : ℤ) ∣ a)) :
    ∑ s : ZMod q, stdChar q ((a : ZMod q) * s) = 0 := by
  let ζ : ℂ := stdChar q (a : ZMod q)
  have hζ : ζ ≠ 1 := by
    intro h
    exact ha ((stdChar_eq_one_iff q a).mp h)
  have hshift : ζ * ∑ s : ZMod q, stdChar q ((a : ZMod q) * s) =
      ∑ s : ZMod q, stdChar q ((a : ZMod q) * s) := by
    rw [Finset.mul_sum]
    have h1 : ∑ s : ZMod q, ζ * stdChar q ((a : ZMod q) * s) =
        ∑ s : ZMod q, stdChar q ((a : ZMod q) * (s + 1)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [mul_add, mul_one, add_comm, stdChar_add]
    rw [h1]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod q))
      (fun s => stdChar q ((a : ZMod q) * s))
  have hsub : (ζ - 1) * ∑ s : ZMod q, stdChar q ((a : ZMod q) * s) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hζ)

-- Bijection Fin A × Fin B ≃ ZMod (A * B) sending (r, s) ↦ r + A * s
private def splitEquiv (A B : ℕ) [NeZero A] [NeZero B] : Fin A × Fin B ≃ ZMod (A * B) where
  toFun rs := ((rs.1.val + A * rs.2.val : ℕ) : ZMod (A * B))
  invFun c :=
    (⟨c.val % A, Nat.mod_lt _ (NeZero.pos A)⟩,
     ⟨c.val / A, Nat.div_lt_of_lt_mul c.val_lt⟩)
  left_inv := by
    rintro ⟨r, s⟩
    have hlt : r.val + A * s.val < A * B := by
      have h1 : r.val < A := r.isLt
      have h2 : s.val + 1 ≤ B := s.isLt
      nlinarith
    have hval : (((r.val + A * s.val : ℕ) : ZMod (A * B)).val) = r.val + A * s.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    ext
    · simp only [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
    · simp only [hval, Nat.add_mul_div_left _ _ (NeZero.pos A), Nat.div_eq_of_lt r.isLt, zero_add]
  right_inv := by
    intro c
    simp only [Nat.mod_add_div, ZMod.natCast_zmod_val]

private lemma sum_zmod_eq_sum_fin (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    ∑ x : ZMod q, f x = ∑ i : Fin q, f (i.val : ZMod q) := by
  let e : Fin q ≃ ZMod q :=
    { toFun := fun i => (i.val : ZMod q)
      invFun := fun x => ⟨x.val, x.val_lt⟩
      left_inv := fun i => by ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun x => by simp }
  exact (Equiv.sum_comp e f).symm

-- Step 2: Completing the square in ZMod (p ^ m) when p is an odd prime and p ∤ a2
private lemma quadExpSum_complete_square {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a2 a1 : ℤ) (ha2 : ¬ ((p : ℤ) ∣ a2)) :
    quadExpSum (p ^ m) a2 a1 0 =
      stdChar (p ^ m) (-((a1 : ZMod (p ^ m)) ^ 2) * (4 * (a2 : ZMod (p ^ m)))⁻¹) *
        quadGaussSum (p ^ m) a2 := by
  have hp : p.Prime := Fact.out
  have h2cop : Nat.Coprime 2 (p ^ m) := by
    apply Nat.Coprime.pow_right
    exact (hp.coprime_iff_not_dvd.mpr (by
      intro hd
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))).symm
  have ha2cop : IsCoprime a2 (p ^ m : ℤ) := by
    apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hnot : ¬ (p ∣ a2.natAbs) := fun h => ha2 (Int.natCast_dvd.mpr h)
    have hcop : Nat.Coprime p a2.natAbs := hp.coprime_iff_not_dvd.mpr hnot
    simpa [Int.gcd, Nat.gcd_comm] using hcop
  have h2unit : IsUnit (2 : ZMod (p ^ m)) :=
    (ZMod.isUnit_iff_coprime 2 (p ^ m)).mpr h2cop
  have ha2unit : IsUnit (a2 : ZMod (p ^ m)) := by
    obtain ⟨u, v, huv⟩ := ha2cop
    refine isUnit_iff_exists_inv.mpr ⟨(u : ZMod (p ^ m)), ?_⟩
    have hcast := congr_arg (Int.cast (R := ZMod (p ^ m))) huv
    have hpm0 : (p : ZMod (p ^ m)) ^ m = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    push_cast at hcast
    rw [hpm0, mul_zero, add_zero] at hcast
    simpa [mul_comm] using hcast
  have h2a2unit : IsUnit ((2 : ZMod (p ^ m)) * (a2 : ZMod (p ^ m))) := h2unit.mul ha2unit
  have h4a2unit : IsUnit ((4 : ZMod (p ^ m)) * (a2 : ZMod (p ^ m))) := by
    have : (4 : ZMod (p ^ m)) * (a2 : ZMod (p ^ m)) =
        (2 : ZMod (p ^ m)) * ((2 : ZMod (p ^ m)) * (a2 : ZMod (p ^ m))) := by ring
    rw [this]
    exact h2unit.mul h2a2unit
  let A2 : ZMod (p ^ m) := (a2 : ZMod (p ^ m))
  let A1 : ZMod (p ^ m) := (a1 : ZMod (p ^ m))
  let u : ZMod (p ^ m) := A1 * (2 * A2)⁻¹
  have h2a2_inv : (2 * A2) * (2 * A2)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit (2 * A2) h2a2unit
  have h4a2_inv : (4 * A2) * (4 * A2)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit (4 * A2) h4a2unit
  have hsq : ∀ x : ZMod (p ^ m),
      A2 * (x - u) ^ 2 + A1 * (x - u) = A2 * x ^ 2 + (-(A1 ^ 2) * (4 * A2)⁻¹) := by
    intro x
    apply h4a2unit.mul_left_cancel
    have h2u : 2 * A2 * u = A1 := by
      dsimp only [u]
      rw [mul_left_comm, h2a2_inv, mul_one]
    calc (4 * A2) * (A2 * (x - u) ^ 2 + A1 * (x - u))
        = (2 * A2 * x - 2 * A2 * u) ^ 2 + 2 * A1 * (2 * A2 * x - 2 * A2 * u) := by ring
      _ = (2 * A2 * x - A1) ^ 2 + 2 * A1 * (2 * A2 * x - A1) := by rw [h2u]
      _ = 4 * A2 * (A2 * x ^ 2) - A1 ^ 2 * 1 := by ring
      _ = 4 * A2 * (A2 * x ^ 2) - A1 ^ 2 * ((4 * A2) * (4 * A2)⁻¹) := by rw [h4a2_inv]
      _ = (4 * A2) * (A2 * x ^ 2 + (-(A1 ^ 2) * (4 * A2)⁻¹)) := by ring
  unfold quadExpSum quadGaussSum
  rw [Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.subRight u)]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Equiv.subRight_apply, Int.cast_zero, add_zero]
  change stdChar (p ^ m) (A2 * (x - u) ^ 2 + A1 * (x - u)) =
    stdChar (p ^ m) (-(A1 ^ 2) * (4 * A2)⁻¹) * stdChar (p ^ m) (A2 * x ^ 2)
  rw [hsq x, stdChar_add, mul_comm]

-- Step 3: Two-step recursion G(a, p^(m+2)) = p * G(a, p^m)
private lemma quadGaussSum_step {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a : ℤ) (ha : ¬ ((p : ℤ) ∣ a)) :
    quadGaussSum (p ^ (m + 2)) a = (p : ℂ) * quadGaussSum (p ^ m) a := by
  have hp : p.Prime := Fact.out
  unfold quadGaussSum
  have hpow : p ^ (m + 2) = p ^ (m + 1) * p := by ring
  have hsum1 : ∑ x : ZMod (p ^ (m + 2)), stdChar (p ^ (m + 2)) ((a : ZMod (p ^ (m + 2))) * x ^ 2) =
      ∑ rs : Fin (p ^ (m + 1)) × Fin p,
        stdChar (p ^ (m + 2)) ((a : ZMod (p ^ (m + 2))) *
          (((rs.1.val + p ^ (m + 1) * rs.2.val : ℕ) : ZMod (p ^ (m + 2))) ^ 2)) := by
    let e : Fin (p ^ (m + 1)) × Fin p ≃ ZMod (p ^ (m + 2)) :=
      (splitEquiv (p ^ (m + 1)) p).trans (ZMod.ringEquivCongr hpow.symm).toEquiv
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro rs _
    congr 2
    simp only [e, Equiv.trans_apply, splitEquiv, Equiv.coe_fn_mk, RingEquiv.toEquiv_eq_coe,
      EquivLike.coe_coe, map_natCast]
  rw [hsum1, Fintype.sum_prod_type]
  have hterm : ∀ (r : Fin (p ^ (m + 1))) (s : Fin p),
      stdChar (p ^ (m + 2)) ((a : ZMod (p ^ (m + 2))) *
        (((r.val + p ^ (m + 1) * s.val : ℕ) : ZMod (p ^ (m + 2))) ^ 2)) =
      stdChar (p ^ (m + 2)) ((a : ZMod (p ^ (m + 2))) * ((r.val : ZMod (p ^ (m + 2))) ^ 2)) *
        stdChar p (((2 * a * (r.val : ℤ)) : ZMod p) * (s.val : ZMod p)) := by
    intro r s
    have hlhs : (a : ZMod (p ^ (m + 2))) *
        (((r.val + p ^ (m + 1) * s.val : ℕ) : ZMod (p ^ (m + 2))) ^ 2) =
        (((a * ((r.val : ℤ) + (p ^ (m + 1) : ℤ) * (s.val : ℤ)) ^ 2 : ℤ)) : ZMod (p ^ (m + 2))) := by
      push_cast; ring
    rw [hlhs, stdChar_intCast]
    have hsplit_int : a * ((r.val : ℤ) + (p ^ (m + 1) : ℤ) * (s.val : ℤ)) ^ 2 =
        a * (r.val : ℤ) ^ 2 + (p ^ (m + 1) : ℤ) * (2 * a * (r.val : ℤ) * (s.val : ℤ)) +
          (p ^ (m + 2) : ℤ) * (a * (p ^ m : ℤ) * (s.val : ℤ) ^ 2) := by
      ring
    rw [hsplit_int]
    have hpm2 : ((p ^ (m + 2) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have harg1 : (a : ZMod (p ^ (m + 2))) * ((r.val : ZMod (p ^ (m + 2))) ^ 2) =
        (((a * (r.val : ℤ) ^ 2 : ℤ)) : ZMod (p ^ (m + 2))) := by
      push_cast; ring
    have harg2 : (((2 * a * (r.val : ℤ)) : ZMod p) * (s.val : ZMod p)) =
        (((2 * a * (r.val : ℤ) * (s.val : ℤ) : ℤ)) : ZMod p) := by
      push_cast; ring
    rw [harg1, harg2, stdChar_intCast, stdChar_intCast, ← Complex.exp_add]
    have hmul :
        2 * Real.pi * Complex.I *
          ((a * (r.val : ℤ) ^ 2 + (p ^ (m + 1) : ℤ) * (2 * a * (r.val : ℤ) * (s.val : ℤ)) +
            (p ^ (m + 2) : ℤ) * (a * (p ^ m : ℤ) * (s.val : ℤ) ^ 2) : ℤ) : ℂ) /
          ((p ^ (m + 2) : ℕ) : ℂ) =
        (2 * Real.pi * Complex.I * ((a * (r.val : ℤ) ^ 2 : ℤ) : ℂ) / ((p ^ (m + 2) : ℕ) : ℂ) +
          2 * Real.pi * Complex.I * ((2 * a * (r.val : ℤ) * (s.val : ℤ) : ℤ) : ℂ) / (p : ℂ)) +
          ((a * (p ^ m : ℤ) * (s.val : ℤ) ^ 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hpm2, hp0]
      ring
    rw [hmul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hterm, ← Finset.mul_sum]
  -- Evaluate the inner sum over s : Fin p
  have hinner : ∀ r : Fin (p ^ (m + 1)),
      (∑ s : Fin p, stdChar p (((2 * a * (r.val : ℤ)) : ZMod p) * (s.val : ZMod p))) =
        if p ∣ r.val then (p : ℂ) else 0 := by
    intro r
    rw [← sum_zmod_eq_sum_fin p (fun s => stdChar p (((2 * a * (r.val : ℤ)) : ZMod p) * s))]
    split_ifs with hpr
    · obtain ⟨t, ht⟩ := hpr
      have hdiv : (p : ℤ) ∣ 2 * a * (r.val : ℤ) := ⟨2 * a * (t : ℤ), by push_cast [ht]; ring⟩
      have hcast0 : ((2 * a * (r.val : ℤ)) : ZMod p) = 0 := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * a * (r.val : ℤ)) p).mpr hdiv
        simpa using this
      calc ∑ x : ZMod p, stdChar p ((2 * (a : ZMod p) * ((r.val : ℤ) : ZMod p)) * x)
          = ∑ x : ZMod p, stdChar p (0 * x) := by
            apply Finset.sum_congr rfl; intro x _
            rw [show (2 : ZMod p) * (a : ZMod p) * ((r.val : ℤ) : ZMod p) = 0 by
              simpa using hcast0]
        _ = (p : ℂ) := by
            simp only [zero_mul, stdChar_zero, Finset.sum_const, Finset.card_univ,
              ZMod.card, nsmul_eq_mul, mul_one]
    · have hcast_eq : (2 : ZMod p) * (a : ZMod p) * ((r.val : ℤ) : ZMod p) =
          (((2 * a * (r.val : ℤ) : ℤ)) : ZMod p) := by
        push_cast; rfl
      have hrew : (∑ s : ZMod p, stdChar p ((2 : ZMod p) * (a : ZMod p) * ((r.val : ℤ) : ZMod p) * s)) =
          ∑ s : ZMod p, stdChar p ((((2 * a * (r.val : ℤ) : ℤ)) : ZMod p) * s) := by
        apply Finset.sum_congr rfl; intro s _; rw [hcast_eq]
      rw [hrew]
      apply sum_stdChar_mul_eq_zero p (2 * a * (r.val : ℤ))
      intro hdvd
      have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have h1 : (p : ℤ) ∣ 2 * a ∨ (p : ℤ) ∣ (r.val : ℤ) := hprime_int.dvd_or_dvd hdvd
      rcases h1 with h2a | hr
      · rcases hprime_int.dvd_or_dvd h2a with h2 | ha'
        · have h2nat : p ∣ 2 := Int.ofNat_dvd.mp h2
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2nat)
        · exact ha ha'
      · exact hpr (Int.ofNat_dvd.mp hr)
  simp_rw [hinner]
  -- Collapse sum to multiples r = p * t with t : Fin (p ^ m)
  rw [Finset.mul_sum, sum_zmod_eq_sum_fin (p ^ m)]
  have hfilter : ∑ r : Fin (p ^ (m + 1)),
      stdChar (p ^ (m + 2)) ((a : ZMod (p ^ (m + 2))) * (r.val : ZMod (p ^ (m + 2))) ^ 2) *
        (if p ∣ r.val then (p : ℂ) else 0) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (p ^ (m + 1)) => p ∣ r.val),
        (p : ℂ) * stdChar (p ^ (m + 2)) ((a : ZMod (p ^ (m + 2))) * (r.val : ZMod (p ^ (m + 2))) ^ 2) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> ring
  rw [hfilter]
  refine Finset.sum_bij (fun r _ => ⟨r.val / p,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq r.isLt (by rw [pow_succ, mul_comm]))⟩) ?_ ?_ ?_ ?_
  · intro r _; exact Finset.mem_univ _
  · intro r₁ hr₁ r₂ hr₂ heq
    have hd₁ : p ∣ r₁.val := (Finset.mem_filter.mp hr₁).2
    have hd₂ : p ∣ r₂.val := (Finset.mem_filter.mp hr₂).2
    have hdiv_eq : r₁.val / p = r₂.val / p := congr_arg Fin.val heq
    ext
    calc r₁.val = p * (r₁.val / p) := (Nat.mul_div_cancel' hd₁).symm
      _ = p * (r₂.val / p) := by rw [hdiv_eq]
      _ = r₂.val := Nat.mul_div_cancel' hd₂
  · intro t _
    have hlt : p * t.val < p ^ (m + 1) := by
      rw [pow_succ, mul_comm (p ^ m) p]
      exact Nat.mul_lt_mul_of_pos_left t.isLt hp.pos
    refine ⟨⟨p * t.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_right p t.val⟩, ?_⟩
    ext
    exact Nat.mul_div_cancel_left t.val hp.pos
  · intro r hr
    have hd : p ∣ r.val := (Finset.mem_filter.mp hr).2
    set k : ℕ := r.val / p
    have hr_eq : r.val = p * k := (Nat.mul_div_cancel' hd).symm
    congr 1
    have h1 : (a : ZMod (p ^ (m + 2))) * (r.val : ZMod (p ^ (m + 2))) ^ 2 =
        (((a * (r.val : ℤ) ^ 2 : ℤ)) : ZMod (p ^ (m + 2))) := by push_cast; ring
    have h2 : (a : ZMod (p ^ m)) * (k : ZMod (p ^ m)) ^ 2 =
        (((a * (k : ℤ) ^ 2 : ℤ)) : ZMod (p ^ m)) := by push_cast; ring
    rw [h1, h2, stdChar_intCast, stdChar_intCast]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpm : ((p ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    congr 1
    have hrc : (r.val : ℂ) = (p : ℂ) * (k : ℂ) := by
      exact_mod_cast hr_eq
    push_cast
    rw [hrc]
    field_simp [hp0, hpm]
    ring

private lemma quadGaussSum_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a : ℤ) (ha : ¬ ((p : ℤ) ∣ a)) :
    ∀ m : ℕ, quadGaussSum (p ^ m) a =
      ((p : ℂ) ^ (m / 2)) * (if Even m then 1 else quadGaussSum p a) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      simp only [pow_zero, Nat.zero_div, Even.zero, ↓reduceIte, mul_one]
      unfold quadGaussSum
      have hsub : ∀ x : ZMod 1, (a : ZMod 1) * x ^ 2 = 0 := fun x => Subsingleton.elim _ _
      simp [hsub, stdChar_zero]
    | 1 =>
      have hnot : ¬ Even (1 : ℕ) := by decide
      simp [hnot]
    | m + 2 =>
      rw [quadGaussSum_step hp2 a ha, ih m (by omega)]
      have hev : Even (m + 2) ↔ Even m := by
        constructor
        · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
      have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
      rw [hdiv, pow_succ', mul_assoc]
      by_cases hm : Even m
      · simp [hm, hev.mpr hm]
      · simp [hm, mt hev.mp hm]

end OMA.S_mo_377333_Proof

open OMA.S_mo_377333_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_377333.main := by
  intro p n hp_fact hp2 hn a2 a1 a0 ha2_ndvd
  have hp : p.Prime := Fact.out
  dsimp only
  set v : ℕ := padicValInt p a2
  set a2' : ℤ := a2 / (p ^ v : ℤ)
  have ha2_ne : a2 ≠ 0 := by
    rintro rfl
    exact ha2_ndvd (dvd_zero _)
  have hpv_dvd_a2 : (p ^ v : ℤ) ∣ a2 := padicValInt_dvd a2
  have hv_lt_n : v < n := by
    by_contra hge
    push Not at hge
    have hdvd_pow : (p ^ n : ℤ) ∣ (p ^ v : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow p hge
    exact ha2_ndvd (hdvd_pow.trans hpv_dvd_a2)
  have ha2_eq : a2 = (p ^ v : ℤ) * a2' := (Int.mul_ediv_cancel' hpv_dvd_a2).symm
  have ha2'_ndvd : ¬ ((p : ℤ) ∣ a2') := by
    intro hpa2'
    have hpow_succ : (p ^ (v + 1) : ℤ) ∣ a2 := by
      obtain ⟨k, hk⟩ := hpa2'
      refine ⟨k, ?_⟩
      rw [ha2_eq, hk, pow_succ]
      ring
    have hle : a2 = 0 ∨ v + 1 ≤ padicValInt p a2 :=
      (padicValInt_dvd_iff (v + 1) a2).mp hpow_succ
    rcases hle with h0 | hle
    · exact ha2_ne h0
    · omega
  set m : ℕ := n - v
  have hm_pos : 1 ≤ m := by omega
  have hmv : m + v = n := by omega
  have hpow : p ^ n = p ^ m * p ^ v := by rw [← pow_add, hmv]
  -- Factor out stdChar (p ^ n) a0 and split ZMod (p ^ n) via Fin (p ^ m) × Fin (p ^ v)
  have hfactor_a0 : quadExpSum (p ^ n) a2 a1 a0 =
      stdChar (p ^ n) (a0 : ZMod (p ^ n)) *
        ∑ c : ZMod (p ^ n), stdChar (p ^ n) ((a2 : ZMod (p ^ n)) * c ^ 2 + (a1 : ZMod (p ^ n)) * c) := by
    unfold quadExpSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [stdChar_add, mul_comm]
  have hsplit_sum :
      ∑ c : ZMod (p ^ n), stdChar (p ^ n) ((a2 : ZMod (p ^ n)) * c ^ 2 + (a1 : ZMod (p ^ n)) * c) =
      ∑ r : Fin (p ^ m),
        stdChar (p ^ n) ((a2 : ZMod (p ^ n)) * (r.val : ZMod (p ^ n)) ^ 2 +
          (a1 : ZMod (p ^ n)) * (r.val : ZMod (p ^ n))) *
        ∑ s : ZMod (p ^ v), stdChar (p ^ v) ((a1 : ZMod (p ^ v)) * s) := by
    let e : Fin (p ^ m) × Fin (p ^ v) ≃ ZMod (p ^ n) :=
      (splitEquiv (p ^ m) (p ^ v)).trans (ZMod.ringEquivCongr hpow.symm).toEquiv
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum, sum_zmod_eq_sum_fin (p ^ v)]
    apply Finset.sum_congr rfl
    intro s _
    have he_val : e (r, s) = ((r.val + p ^ m * s.val : ℕ) : ZMod (p ^ n)) := by
      simp only [e, Equiv.trans_apply, splitEquiv, Equiv.coe_fn_mk, RingEquiv.toEquiv_eq_coe,
        EquivLike.coe_coe, map_natCast]
    rw [he_val]
    have h1 : (a2 : ZMod (p ^ n)) * ((r.val + p ^ m * s.val : ℕ) : ZMod (p ^ n)) ^ 2 +
        (a1 : ZMod (p ^ n)) * ((r.val + p ^ m * s.val : ℕ) : ZMod (p ^ n)) =
        (((a2 * ((r.val : ℤ) + (p ^ m : ℤ) * (s.val : ℤ)) ^ 2 +
          a1 * ((r.val : ℤ) + (p ^ m : ℤ) * (s.val : ℤ)) : ℤ)) : ZMod (p ^ n)) := by
      push_cast; ring
    have h2 : (a2 : ZMod (p ^ n)) * (r.val : ZMod (p ^ n)) ^ 2 +
        (a1 : ZMod (p ^ n)) * (r.val : ZMod (p ^ n)) =
        (((a2 * (r.val : ℤ) ^ 2 + a1 * (r.val : ℤ) : ℤ)) : ZMod (p ^ n)) := by
      push_cast; ring
    have h3 : (a1 : ZMod (p ^ v)) * (s.val : ZMod (p ^ v)) =
        (((a1 * (s.val : ℤ) : ℤ)) : ZMod (p ^ v)) := by
      push_cast; ring
    rw [h1, h2, h3, stdChar_intCast, stdChar_intCast, stdChar_intCast, ← Complex.exp_add]
    have hpowz : (p ^ n : ℤ) = (p ^ m : ℤ) * (p ^ v : ℤ) := by exact_mod_cast hpow
    have hexpand : a2 * ((r.val : ℤ) + (p ^ m : ℤ) * (s.val : ℤ)) ^ 2 +
        a1 * ((r.val : ℤ) + (p ^ m : ℤ) * (s.val : ℤ)) =
        (a2 * (r.val : ℤ) ^ 2 + a1 * (r.val : ℤ)) +
        (p ^ m : ℤ) * (a1 * (s.val : ℤ)) +
        (p ^ n : ℤ) * (a2' * (2 * (r.val : ℤ) * (s.val : ℤ) + (p ^ m : ℤ) * (s.val : ℤ) ^ 2)) := by
      rw [ha2_eq, hpowz]
      ring
    rw [hexpand]
    have hpm0 : ((p ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    have hpv0 : ((p ^ v : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    have hpowc : ((p ^ n : ℕ) : ℂ) = ((p ^ m : ℕ) : ℂ) * ((p ^ v : ℕ) : ℂ) := by
      exact_mod_cast hpow
    have harg_eq :
        2 * Real.pi * Complex.I *
          (((a2 * (r.val : ℤ) ^ 2 + a1 * (r.val : ℤ)) +
            (p ^ m : ℤ) * (a1 * (s.val : ℤ)) +
            (p ^ n : ℤ) * (a2' * (2 * (r.val : ℤ) * (s.val : ℤ) + (p ^ m : ℤ) * (s.val : ℤ) ^ 2)) : ℤ) : ℂ) /
          ((p ^ n : ℕ) : ℂ) =
        (2 * Real.pi * Complex.I * ((a2 * (r.val : ℤ) ^ 2 + a1 * (r.val : ℤ) : ℤ) : ℂ) / ((p ^ n : ℕ) : ℂ) +
          2 * Real.pi * Complex.I * ((a1 * (s.val : ℤ) : ℤ) : ℂ) / ((p ^ v : ℕ) : ℂ)) +
          ((a2' * (2 * (r.val : ℤ) * (s.val : ℤ) + (p ^ m : ℤ) * (s.val : ℤ) ^ 2) : ℤ) : ℂ) *
            (2 * Real.pi * Complex.I) := by
      rw [hpowc]
      have hpowc' : ((p ^ n : ℤ) : ℂ) = ((p ^ m : ℕ) : ℂ) * ((p ^ v : ℕ) : ℂ) := by
        exact_mod_cast hpow
      have hpmc : ((p ^ m : ℤ) : ℂ) = ((p ^ m : ℕ) : ℂ) := by push_cast; rfl
      push_cast
      have hpowc2 : (p : ℂ) ^ n = (p : ℂ) ^ m * (p : ℂ) ^ v := by exact_mod_cast hpow
      rw [hpowc2]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      field_simp [hp0]
    rw [harg_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Split on whether p ^ v divides a1
  by_cases ha1_dvd : (p ^ v : ℤ) ∣ a1
  · simp only [ha1_dvd, not_true_eq_false, ↓reduceIte]
    set a1' : ℤ := a1 / (p ^ v : ℤ)
    have ha1_eq : a1 = (p ^ v : ℤ) * a1' := (Int.mul_ediv_cancel' ha1_dvd).symm
    have hinner_pv : ∑ s : ZMod (p ^ v), stdChar (p ^ v) ((a1 : ZMod (p ^ v)) * s) = (p : ℂ) ^ v := by
      have ha1_zmod : (a1 : ZMod (p ^ v)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd a1 (p ^ v)).mpr (by simpa using ha1_dvd)
      simp [ha1_zmod, stdChar_zero, ZMod.card]
    have houter :
        ∑ r : Fin (p ^ m),
          stdChar (p ^ n) ((a2 : ZMod (p ^ n)) * (r.val : ZMod (p ^ n)) ^ 2 +
            (a1 : ZMod (p ^ n)) * (r.val : ZMod (p ^ n))) =
        quadExpSum (p ^ m) a2' a1' 0 := by
      unfold quadExpSum
      rw [sum_zmod_eq_sum_fin (p ^ m)]
      apply Finset.sum_congr rfl
      intro r _
      have h1 : (a2 : ZMod (p ^ n)) * (r.val : ZMod (p ^ n)) ^ 2 +
          (a1 : ZMod (p ^ n)) * (r.val : ZMod (p ^ n)) =
          (((a2 * (r.val : ℤ) ^ 2 + a1 * (r.val : ℤ) : ℤ)) : ZMod (p ^ n)) := by
        push_cast; ring
      have h2 : (a2' : ZMod (p ^ m)) * (r.val : ZMod (p ^ m)) ^ 2 +
          (a1' : ZMod (p ^ m)) * (r.val : ZMod (p ^ m)) + (0 : ℤ) =
          (((a2' * (r.val : ℤ) ^ 2 + a1' * (r.val : ℤ) : ℤ)) : ZMod (p ^ m)) := by
        push_cast; ring
      rw [h1, h2, stdChar_intCast, stdChar_intCast]
      have hpn0 : ((p ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
      have hpm0 : ((p ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
      congr 1
      rw [ha2_eq, ha1_eq]
      push_cast
      rw [show (p : ℂ) ^ n = (p : ℂ) ^ m * (p : ℂ) ^ v by exact_mod_cast hpow]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      field_simp [hp0]
    rw [hfactor_a0, hsplit_sum]
    simp_rw [hinner_pv, ← Finset.sum_mul]
    rw [houter, quadExpSum_complete_square hp2 a2' a1' ha2'_ndvd,
      quadGaussSum_pow hp2 a2' ha2'_ndvd m]
    ring
  · simp only [ha1_dvd, not_false_eq_true, ↓reduceIte]
    rw [hfactor_a0, hsplit_sum]
    have hzero : ∑ s : ZMod (p ^ v), stdChar (p ^ v) ((a1 : ZMod (p ^ v)) * s) = 0 :=
      sum_stdChar_mul_eq_zero (p ^ v) a1 (by simpa using ha1_dvd)
    simp [hzero]
