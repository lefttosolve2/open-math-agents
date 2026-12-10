import OMAStatements.S_mo_229321
import Mathlib

-- Problem: mo-229321
-- Upstream: https://mathoverflow.net/questions/229321
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_229321

open scoped BigOperators

private theorem trace_cast (p : ℕ) [Fact p.Prime] (hp₂ : p ≠ 2) :
    (OMA.S_mo_229321.a p : ZMod p) =
      -(∑ x : ZMod p, (x ^ 3 - x) ^ (p / 2)) := by
  classical
  let e : {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1} ≃
      Σ x : ZMod p, {y : ZMod p // y ^ 2 = x ^ 3 - x} :=
    { toFun := fun xy => ⟨xy.1.1, ⟨xy.1.2, xy.2⟩⟩
      invFun := fun xy => ⟨(xy.1, xy.2.1), xy.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp₂
  have hf (x : ZMod p) :
      (Fintype.card {y : ZMod p // y ^ 2 = x ^ 3 - x} : ℤ) =
        quadraticChar (ZMod p) (x ^ 3 - x) + 1 := by
    rw [← quadraticChar_card_sqrts hc (x ^ 3 - x), Set.toFinset_card]
    exact congrArg (fun n : ℕ => (n : ℤ)) (Fintype.card_congr (Equiv.refl _))
  have he (x : ZMod p) :
      (quadraticChar (ZMod p) (x ^ 3 - x) : ZMod p) = (x ^ 3 - x) ^ (p / 2) := by
    simpa only [ZMod.card] using quadraticChar_eq_pow_of_char_ne_two' hc (x ^ 3 - x)
  unfold OMA.S_mo_229321.a
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hcount :
      ((∑ x : ZMod p, Fintype.card {y : ZMod p // y ^ 2 = x ^ 3 - x} : ℕ) : ℤ) =
        ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 - x) + 1) := by
    push_cast
    simp only [hf]
  rw [hcount]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_sum, Int.cast_add, Int.cast_one, he]
  simp [Finset.sum_add_distrib, ZMod.card]

private theorem field_power_sum (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : 0 < m) :
    (∑ x : ZMod p, x ^ m) = if (p - 1) ∣ m then -1 else 0 := by
  classical
  let f : (ZMod p)ˣ ↪ ZMod p := ⟨fun x => ↑x, Units.val_injective⟩
  have hmap : Finset.univ.map f = Finset.univ.erase (0 : ZMod p) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ Units.ne_zero u,
      fun hx => ⟨Units.mk0 x hx, rfl⟩⟩
  calc
    (∑ x : ZMod p, x ^ m) =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ m := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow hm.ne', add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x ^ m : ZMod p) := by
      rw [← hmap, Finset.sum_map]
      simp [f]
    _ = _ := by simpa only [ZMod.card] using FiniteField.sum_pow_units (ZMod p) m

private theorem trace_ne_zero (p : ℕ) [Fact p.Prime] (hp₁ : p % 4 = 1) :
    (OMA.S_mo_229321.a p : ZMod p) ≠ 0 := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  let k := p / 4
  have hp' : p = 4 * k + 1 := by dsimp [k]; omega
  have hk : 0 < k := by omega
  have hk₂ : p / 2 = 2 * k := by omega
  have hbin (x : ZMod p) :
      (x ^ 3 - x) ^ (p / 2) =
        ∑ i ∈ Finset.range (2 * k + 1),
          x ^ (2 * k + 2 * i) * ((-1 : ZMod p) ^ (2 * k - i) * ((2 * k).choose i : ZMod p)) := by
    rw [hk₂, show x ^ 3 - x = x * (x ^ 2 + -1) by ring, mul_pow, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, pow_add]
    ring
  have hsum (i : ℕ) (hi : i ∈ Finset.range (2 * k + 1)) :
      (∑ x : ZMod p, x ^ (2 * k + 2 * i)) = if i = k then -1 else 0 := by
    have hi' := Finset.mem_range.mp hi
    rw [field_power_sum p _ (by omega)]
    have hd : (p - 1) ∣ 2 * k + 2 * i ↔ i = k := by
      constructor
      · rintro ⟨j, hj⟩
        have hfour : p - 1 = 4 * k := by omega
        rw [hfour] at hj
        have hj₁ : j ≠ 0 := by
          intro h
          simp [h] at hj
          omega
        have hj₂ : j < 2 := by
          by_contra! h
          have hmul := Nat.mul_le_mul_left (4 * k) h
          omega
        have hj' : j = 1 := by omega
        simp [hj'] at hj
        omega
      · rintro rfl
        have : 2 * k + 2 * k = p - 1 := by omega
        rw [this]
    simp only [hd]
  rw [trace_cast p (by omega), Finset.sum_congr rfl (fun x _ => hbin x), Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have hcollapse :
      (∑ i ∈ Finset.range (2 * k + 1),
        (∑ x : ZMod p, x ^ (2 * k + 2 * i)) *
          ((-1 : ZMod p) ^ (2 * k - i) * ((2 * k).choose i : ZMod p))) =
        -1 * ((-1 : ZMod p) ^ (2 * k - k) * ((2 * k).choose k : ZMod p)) := by
    rw [Finset.sum_eq_single k]
    · rw [hsum k (Finset.mem_range.mpr (by omega)), if_pos rfl]
    · intro i hi hik
      simp [hsum i hi, hik]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  rw [hcollapse]
  simp only [neg_mul, one_mul, neg_neg, mul_ne_zero_iff]
  refine ⟨pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero), ?_⟩
  intro hzero
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hzero
  have hf : p ∣ (2 * k).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  have := (Fact.out : p.Prime).dvd_factorial.mp hf
  omega

open OMA.S_mo_229321

private theorem normalized_trace_sq {p : ℕ} (hp : p.Prime) {z : ℂ}
    (hz : z ^ 2 - (a p : ℂ) * z + (p : ℂ) = 0) :
    (z / (Real.sqrt p : ℂ) + (z / (Real.sqrt p : ℂ))⁻¹) ^ 2 =
      (a p : ℂ) ^ 2 / (p : ℂ) := by
  let r : ℂ := (Real.sqrt p : ℂ)
  have hr₂ : r ^ 2 = (p : ℂ) := by
    dsimp [r]
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
  have hp₀ : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hr₀ : r ≠ 0 := by
    intro hr
    exact hp₀ (by simpa [hr] using hr₂.symm)
  have hz₀ : z ≠ 0 := by
    intro he
    exact hp₀ (by simpa [he] using hz)
  have hs : z / r + (z / r)⁻¹ = (a p : ℂ) / r := by
    rw [inv_div]
    field_simp
    linear_combination hz + hr₂
  change (z / r + (z / r)⁻¹) ^ 2 = _
  rw [hs, div_pow, hr₂]

private theorem normalized_not_root_of_unity {p n : ℕ} (hp : p.Prime) (hp₁ : p % 4 = 1)
    (hn : 0 < n) {z : ℂ} (hz : z ^ 2 - (a p : ℂ) * z + (p : ℂ) = 0) :
    (z / (Real.sqrt p : ℂ)) ^ n ≠ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let w : ℂ := z / (Real.sqrt p : ℂ)
  change w ^ n ≠ 1
  intro hw
  have hi : IsIntegral ℤ w :=
    IsIntegral.of_pow hn (by rw [hw]; exact isIntegral_one)
  have hii : IsIntegral ℤ w⁻¹ :=
    IsIntegral.of_pow hn (by rw [inv_pow, hw, inv_one]; exact isIntegral_one)
  have ht : IsIntegral ℤ ((a p : ℂ) ^ 2 / (p : ℂ)) := by
    rw [← normalized_trace_sq hp hz]
    exact (hi.add hii).pow 2
  let t : ℚ := (a p : ℚ) ^ 2 / (p : ℚ)
  let f : ℚ →ₐ[ℤ] ℂ := IsScalarTower.toAlgHom ℤ ℚ ℂ
  have hf : f t = (a p : ℂ) ^ 2 / (p : ℂ) := by
    change (t : ℂ) = _
    dsimp [t]
    push_cast
    rfl
  have ht' : IsIntegral ℤ t := (isIntegral_algHom_iff f f.injective).mp (hf ▸ ht)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ht'
  change (m : ℚ) = (a p : ℚ) ^ 2 / (p : ℚ) at hm
  have hp₀ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : m * (p : ℤ) = a p ^ 2 := by
    exact_mod_cast (eq_div_iff hp₀).mp hm
  have hmod := congrArg (fun x : ℤ => (x : ZMod p)) he
  have hzero : (a p : ZMod p) ^ 2 = 0 := by simpa using hmod.symm
  exact (pow_ne_zero 2 (trace_ne_zero p hp₁)) hzero

private theorem exists_trace_root (p : ℕ) : ∃ z : ℂ,
    z ^ 2 - (a p : ℂ) * z + (p : ℂ) = 0 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((a p : ℂ) ^ 2 - 4 * (p : ℂ))
    (n := 2) (by decide)
  refine ⟨((a p : ℂ) + d) / 2, ?_⟩
  linear_combination hd / 4

private theorem normalized_eq_imp_prime_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp₁ : p % 4 = 1) {z u : ℂ}
    (hz : z ^ 2 - (a p : ℂ) * z + (p : ℂ) = 0)
    (hu : u ^ 2 - (a q : ℂ) * u + (q : ℂ) = 0)
    (heq : z / (Real.sqrt p : ℂ) = u / (Real.sqrt q : ℂ)) : p = q := by
  let : Fact p.Prime := ⟨hp⟩
  have he := (normalized_trace_sq hp hz).symm.trans
    ((congrArg (fun w : ℂ => (w + w⁻¹) ^ 2) heq).trans (normalized_trace_sq hq hu))
  have hp₀ : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq₀ : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have he' : a p ^ 2 * (q : ℤ) = a q ^ 2 * (p : ℤ) := by
    exact_mod_cast (div_eq_div_iff hp₀ hq₀).mp he
  have hmod := congrArg (fun x : ℤ => (x : ZMod p)) he'
  have hzero : (a p : ZMod p) ^ 2 * (q : ZMod p) = 0 := by simpa using hmod
  have hqz := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (trace_ne_zero p hp₁))
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp hqz)

end OMA.Aux_mo_229321

open OMA.Aux_mo_229321 in
theorem OMA.solution : type_of% @OMA.S_mo_229321.main := by
  refine ⟨?_, ?_⟩
  · intro p hp hp₁ n hn z hz
    exact normalized_not_root_of_unity hp hp₁ hn hz
  · choose z hz using exists_trace_root
    have hprimes : Set.Infinite {p : ℕ | p.Prime ∧ p % 4 = 1} :=
      Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by decide)
    refine Set.infinite_of_injOn_mapsTo (f := fun p : ℕ => z p / (Real.sqrt p : ℂ))
      ?_ ?_ hprimes
    · intro p hp q hq he
      exact normalized_eq_imp_prime_eq hp.1 hq.1 hp.2 (hz p) (hz q) he
    · intro p hp
      exact ⟨p, hp.1, hp.2, z p, hz p, rfl⟩
