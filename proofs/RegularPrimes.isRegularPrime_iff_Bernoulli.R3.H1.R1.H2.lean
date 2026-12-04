import OMAReductions.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R3_H1_R1
import Mathlib.NumberTheory.Bernoulli
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
Proof of step RegularPrimes.isRegularPrime_iff_Bernoulli.R3.H1.R1.H2:
Kummer-Faulhaber congruence modulo p^2 relating the power sum of exponent 1 + p*(k-1)
to B_k / k modulo p for even k in [2, p - 3].
-/


private lemma q1 (p : ℕ) : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
  norm_cast
  exact ZMod.natCast_self (p ^ 2)

private lemma q2 (p : ℕ) (t : ZMod (p ^ 2)) {m : ℕ} (hm : 2 ≤ m) :
    ((p : ZMod (p ^ 2)) * t) ^ m = 0 := by
  have z58 : m = 2 + (m - 2) := by omega
  rw [z58, mul_pow, pow_add, q1, zero_mul, zero_mul]

private lemma q3 {p : ℕ} (z9 : 5 ≤ p) (x t : ZMod (p ^ 2)) :
    ((p : ZMod (p ^ 2)) * t + x) ^ p = x ^ p := by
  rw [add_pow]
  have z15 : p + 1 = (p - 1) + 1 + 1 := by omega
  rw [z15, Finset.sum_range_succ', Finset.sum_range_succ']
  have z5 : ∑ j ∈ Finset.range (p - 1),
      ((p : ZMod (p ^ 2)) * t) ^ (j + 1 + 1) * x ^ (p - (j + 1 + 1)) *
        ↑(p.choose (j + 1 + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [q2 p t (by omega : 2 ≤ j + 1 + 1), zero_mul, zero_mul]
  have z49 : ((p : ZMod (p ^ 2)) * t) ^ (0 + 1) * x ^ (p - (0 + 1)) *
      ↑(p.choose (0 + 1)) = 0 := by
    simp only [zero_add, pow_one, Nat.choose_one_right]
    calc (p : ZMod (p ^ 2)) * t * x ^ (p - 1) * (p : ZMod (p ^ 2))
        = (p : ZMod (p ^ 2)) ^ 2 * (t * x ^ (p - 1)) := by ring
      _ = 0 := by rw [q1, zero_mul]
  rw [z5, zero_add, z49, zero_add]
  simp

private lemma q4 {p : ℕ} [Fact p.Prime] {k : ℕ} (hk2 : 2 ≤ k) (a : ℕ) :
    (a : ZMod (p ^ 2)) ^ k =
      (1 - (k : ZMod (p ^ 2))) * ((a : ZMod (p ^ 2)) ^ p) ^ k +
        (k : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) ^ (1 + p * (k - 1)) := by
  have z20 : (((a : ℤ) - (a : ℤ) ^ p : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.pow_card, sub_self]
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) - (a : ℤ) ^ p) p).mp z20
  let u : ZMod (p ^ 2) := (a : ZMod (p ^ 2)) ^ p
  let δ : ZMod (p ^ 2) := (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2))
  have hδ : (a : ZMod (p ^ 2)) - u = δ := by
    have z41 : (((a : ℤ) - (a : ℤ) ^ p : ℤ) : ZMod (p ^ 2)) =
        (((p : ℤ) * c : ℤ) : ZMod (p ^ 2)) := congrArg Int.cast hc
    push_cast at z41
    exact z41
  have z35 : (a : ZMod (p ^ 2)) = δ + u := by
    rw [← hδ]
    ring
  have z19 : (δ + u) ^ k =
      u ^ k + δ * u ^ (k - 1) * (k : ZMod (p ^ 2)) := by
    rw [add_pow]
    have z14 : k + 1 = (k - 1) + 1 + 1 := by omega
    rw [z14, Finset.sum_range_succ', Finset.sum_range_succ']
    have z5 : ∑ j ∈ Finset.range (k - 1),
        δ ^ (j + 1 + 1) * u ^ (k - (j + 1 + 1)) * ↑(k.choose (j + 1 + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have h0 : δ ^ (j + 1 + 1) = 0 := q2 p (c : ZMod (p ^ 2)) (by omega)
      rw [h0, zero_mul, zero_mul]
    rw [z5, zero_add]
    simp only [zero_add, pow_one, Nat.choose_one_right, pow_zero, one_mul, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one]
    ring
  have z55 : (a : ZMod (p ^ 2)) * u ^ (k - 1) = (a : ZMod (p ^ 2)) ^ (1 + p * (k - 1)) := by
    dsimp only [u]
    rw [pow_add, pow_one, pow_mul]
  have z59 : u * u ^ (k - 1) = u ^ k := by
    conv_rhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
  calc (a : ZMod (p ^ 2)) ^ k
      = (δ + u) ^ k := by rw [← z35]
    _ = u ^ k + ((a : ZMod (p ^ 2)) - u) * u ^ (k - 1) * (k : ZMod (p ^ 2)) := by
        rw [z19, ← hδ]
    _ = u ^ k + (k : ZMod (p ^ 2)) * ((a : ZMod (p ^ 2)) * u ^ (k - 1)) -
          (k : ZMod (p ^ 2)) * (u * u ^ (k - 1)) := by ring
    _ = (1 - (k : ZMod (p ^ 2))) * u ^ k +
          (k : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) ^ (1 + p * (k - 1)) := by
        rw [z55, z59]
        ring

private lemma q5 {p : ℕ} [hp : Fact p.Prime] {k : ℕ}
    (hk2 : 2 ≤ k) (hkp : k ≤ p - 3) :
    ∑ a ∈ Finset.Ico 1 p, ((a : ZMod (p ^ 2)) ^ p) ^ k = 0 := by
  have z9 : 5 ≤ p := by omega
  have : NeZero p := ⟨by omega⟩
  have : NeZero (p ^ 2) := ⟨by positivity⟩
  let τ : ZMod p → ZMod (p ^ 2) := fun x => (x.val : ZMod (p ^ 2)) ^ p
  have z32 : ∀ x y : ZMod p, τ (x * y) = τ x * τ y := by
    intro x y
    dsimp only [τ]
    let qv : ℕ := x.val * y.val / p
    have z47 : p * qv + (x * y).val = x.val * y.val := by
      dsimp only [qv]
      rw [ZMod.val_mul]
      exact Nat.div_add_mod (x.val * y.val) p
    have z36 : (p : ZMod (p ^ 2)) * (qv : ZMod (p ^ 2)) +
        ((x * y).val : ZMod (p ^ 2)) = (x.val : ZMod (p ^ 2)) * (y.val : ZMod (p ^ 2)) := by
      have h1 := congrArg (Nat.cast (R := ZMod (p ^ 2))) z47
      push_cast at h1
      exact h1
    rw [← mul_pow, ← z36, q3 z9]
  have z24 : ∑ a ∈ Finset.Ico 1 p, ((a : ZMod (p ^ 2)) ^ p) ^ k =
      ∑ x : ZMod p, (τ x) ^ k := by
    have z45 : ∑ x : ZMod p, (τ x) ^ k =
        ∑ a ∈ Finset.range p, ((a : ZMod (p ^ 2)) ^ p) ^ k := by
      refine Finset.sum_bij (fun (x : ZMod p) _ => x.val) ?_ ?_ ?_ ?_
      · intro x _
        exact Finset.mem_range.mpr (ZMod.val_lt x)
      · intro x₁ _ x₂ _ z53
        exact ZMod.val_injective p z53
      · intro a ha
        exact ⟨(a : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)⟩
      · intro x _
        rfl
    have z2 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext a
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [z45, z2, Finset.sum_insert (by simp)]
    have hz : (((0 : ℕ) : ZMod (p ^ 2)) ^ p) ^ k = 0 := by
      rw [Nat.cast_zero, zero_pow (by omega), zero_pow (by omega)]
    rw [hz, zero_add]
  rw [z24]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have z28 : Function.Bijective (fun x : ZMod p => (g : ZMod p) * x) := by
    refine ⟨fun x y z60 => ?_, fun y => ⟨(↑g⁻¹ : ZMod p) * y, ?_⟩⟩
    · have h1 := congrArg ((↑g⁻¹ : ZMod p) * ·) z60
      dsimp only at h1
      rw [← mul_assoc, Units.inv_mul, one_mul, ← mul_assoc, Units.inv_mul, one_mul] at h1
      exact h1
    · dsimp only
      rw [← mul_assoc, Units.mul_inv, one_mul]
  have z31 : ∑ x : ZMod p, (τ x) ^ k =
      (τ (g : ZMod p)) ^ k * ∑ x : ZMod p, (τ x) ^ k := by
    conv_lhs =>
      rw [← Fintype.sum_bijective (fun x : ZMod p => (g : ZMod p) * x) z28
        (fun x => (τ ((g : ZMod p) * x)) ^ k) (fun x => (τ x) ^ k) (fun _ => rfl)]
    simp_rw [z32, mul_pow]
    rw [← Finset.mul_sum]
  let z : ZMod (p ^ 2) := (τ (g : ZMod p)) ^ k - 1
  have z43 : z * ∑ x : ZMod p, (τ x) ^ k = 0 := by
    dsimp only [z]
    linear_combination -z31
  let φ : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have z61 : φ z = (g : ZMod p) ^ k - 1 := by
    dsimp only [z, τ]
    rw [map_sub, map_one, map_pow, map_pow, map_natCast, ZMod.natCast_zmod_val, ZMod.pow_card]
  have z7 : (g : ZMod p) ^ k ≠ 1 := by
    intro h1
    have z54 : g ^ k = 1 := Units.ext (by simpa using h1)
    have z0 : orderOf g ∣ k := orderOf_dvd_iff_pow_eq_one.mpr z54
    have z51 : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    rw [z51] at z0
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) z0
  have z33 : φ z ≠ 0 := by
    rw [z61]
    exact sub_ne_zero.mpr z7
  have z25 : IsUnit z := by
    have z11 : (z.val : ZMod (p ^ 2)) = z := ZMod.natCast_zmod_val z
    rw [← z11]
    have z23 : ¬ p ∣ z.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      intro h0
      apply z33
      rw [← z11, map_natCast, h0]
    have z46 : z.val.Coprime (p ^ 2) :=
      ((hp.out.coprime_iff_not_dvd.mpr z23).symm).pow_right 2
    exact (ZMod.isUnit_iff_coprime z.val (p ^ 2)).mpr z46
  exact z25.mul_left_cancel (by rw [z43, mul_zero])

private lemma bernoulli_den_coprime {p : ℕ} [hp : Fact p.Prime] (z9 : 5 ≤ p)
    {i : ℕ} (hi : i ≤ p - 3) : ((bernoulli i).den).Coprime p := by
  apply Nat.Coprime.symm
  rw [hp.out.coprime_iff_not_dvd]
  rcases eq_or_ne i 0 with rfl | z63
  · simp
    omega
  rcases eq_or_ne i 1 with rfl | z57
  · have z37 : (bernoulli 1).den = 2 := by norm_num [bernoulli]
    rw [z37]
    intro z0
    have := Nat.le_of_dvd (by decide) z0
    omega
  rcases i.even_or_odd with z38 | z50
  · rw [bernoulli_eq_bernoulli'_of_ne_one z57]
    exact OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R3.denominator_coprime p i
      (Finset.mem_Icc.mpr ⟨by omega, hi⟩) z38
  · rw [bernoulli_eq_zero_of_odd z50 (by omega)]
    simp
    omega

private lemma q6 {p : ℕ} [hp : Fact p.Prime] {k : ℕ}
    (hk2 : 2 ≤ k) (hkp : k ≤ p - 3) :
    (((bernoulli' k).den : ℕ) : ZMod (p ^ 2)) *
        (∑ a ∈ Finset.Ico 1 p, (a : ZMod (p ^ 2)) ^ k) =
      (p : ZMod (p ^ 2)) * ((bernoulli' k).num : ZMod (p ^ 2)) := by
  have z9 : 5 ≤ p := by omega
  let D : ℕ := ∏ i ∈ Finset.range (k + 1), (bernoulli i).den
  let qd : ℕ → ℕ := fun i => D / (bernoulli i).den
  have z39 := sum_range_pow p k
  have z30 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have z6 : ((D : ℚ) * ((k : ℚ) + 1) * ∑ a ∈ Finset.range p, (a : ℚ) ^ k) =
      ∑ i ∈ Finset.range (k + 1),
        (bernoulli i * (D : ℚ)) * ((k + 1).choose i : ℚ) * (p : ℚ) ^ (k + 1 - i) := by
    rw [z39, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [z30]
  have z10 : ∀ i ∈ Finset.range (k + 1),
      bernoulli i * (D : ℚ) = ((bernoulli i).num : ℚ) * (qd i : ℚ) := by
    intro i hi
    have z0 : (bernoulli i).den ∣ D := Finset.dvd_prod_of_mem _ hi
    have z34 : D = (bernoulli i).den * qd i := (Nat.mul_div_cancel' z0).symm
    calc bernoulli i * (D : ℚ)
        = bernoulli i * ((bernoulli i).den : ℚ) * (qd i : ℚ) := by
            conv_lhs => rw [z34]
            push_cast
            ring
      _ = ((bernoulli i).num : ℚ) * (qd i : ℚ) := by
            rw [Rat.mul_den_eq_num]
  have z21 : ((D : ℤ) * ((k : ℤ) + 1) * ∑ a ∈ Finset.range p, (a : ℤ) ^ k) =
      ∑ i ∈ Finset.range (k + 1),
        (bernoulli i).num * (qd i : ℤ) *
          ((k + 1).choose i : ℤ) * (p : ℤ) ^ (k + 1 - i) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [z6]
    apply Finset.sum_congr rfl
    intro i hi
    rw [z10 i hi]
  have z1 : (((D : ℤ) * ((k : ℤ) + 1) * ∑ a ∈ Finset.range p, (a : ℤ) ^ k : ℤ) : ZMod (p ^ 2)) =
      ((∑ i ∈ Finset.range (k + 1),
        (bernoulli i).num * (qd i : ℤ) *
          ((k + 1).choose i : ℤ) * (p : ℤ) ^ (k + 1 - i) : ℤ) : ZMod (p ^ 2)) :=
    congrArg Int.cast z21
  push_cast at z1
  rw [Finset.sum_range_succ] at z1
  have z8 : ∑ x ∈ Finset.range k,
      ((bernoulli x).num : ZMod (p ^ 2)) * (qd x : ZMod (p ^ 2)) *
        ↑((k + 1).choose x) * (p : ZMod (p ^ 2)) ^ (k + 1 - x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have z62 : x < k := Finset.mem_range.mp hx
    have z48 : k + 1 - x = 2 + (k - 1 - x) := by omega
    rw [z48, pow_add, q1, zero_mul, mul_zero]
  rw [z8, zero_add] at z1
  have z29 : bernoulli k = bernoulli' k := bernoulli_eq_bernoulli'_of_ne_one (by omega)
  have z52 : qd k = D / (bernoulli' k).den := by
    dsimp only [qd]
    rw [z29]
  have z56 : (k + 1).choose k = k + 1 := by
    have z44 : ∀ m : ℕ, (m + 1).choose m = m + 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Nat.choose_succ_succ, ih, Nat.choose_self]
    exact z44 k
  rw [z52, z29, show k + 1 - k = 1 by omega, pow_one, z56] at z1
  have z4 : ∑ a ∈ Finset.range p, (a : ZMod (p ^ 2)) ^ k =
      ∑ a ∈ Finset.Ico 1 p, (a : ZMod (p ^ 2)) ^ k := by
    have z2 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext a
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [z2, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
  rw [z4] at z1
  let Q : ℕ := D / (bernoulli' k).den
  have z3 : D = (bernoulli' k).den * Q := by
    have z0 : (bernoulli k).den ∣ D :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega : k < k + 1))
    rw [z29] at z0
    exact (Nat.mul_div_cancel' z0).symm
  have z26 : D.Coprime p :=
    Nat.Coprime.prod_left fun i hi =>
      bernoulli_den_coprime z9 (by have := Finset.mem_range.mp hi; omega)
  have z27 : Q.Coprime (p ^ 2) := by
    have z42 : Q.Coprime p := Nat.Coprime.of_dvd_left ⟨(bernoulli' k).den, by rw [z3, mul_comm]⟩ z26
    exact z42.pow_right 2
  have z22 : (k + 1).Coprime (p ^ 2) := by
    have z40 : (k + 1).Coprime p :=
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    exact z40.pow_right 2
  have z17 : IsUnit (Q : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime Q (p ^ 2)).mpr z27
  have z13 : IsUnit ((k + 1 : ℕ) : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime (k + 1) (p ^ 2)).mpr z22
  have z16 : (D : ZMod (p ^ 2)) = (((bernoulli' k).den : ℕ) : ZMod (p ^ 2)) * (Q : ZMod (p ^ 2)) := by
    have h1 := congrArg (Nat.cast (R := ZMod (p ^ 2))) z3
    push_cast at h1
    exact h1
  have z12 : ((k : ZMod (p ^ 2)) + 1) = ((k + 1 : ℕ) : ZMod (p ^ 2)) := by push_cast; ring
  have z18 : ((Q : ZMod (p ^ 2)) * ((k + 1 : ℕ) : ZMod (p ^ 2))) *
      ((((bernoulli' k).den : ℕ) : ZMod (p ^ 2)) * ∑ a ∈ Finset.Ico 1 p, (a : ZMod (p ^ 2)) ^ k) =
      ((Q : ZMod (p ^ 2)) * ((k + 1 : ℕ) : ZMod (p ^ 2))) *
      ((p : ZMod (p ^ 2)) * ((bernoulli' k).num : ZMod (p ^ 2))) := by
    calc ((Q : ZMod (p ^ 2)) * ((k + 1 : ℕ) : ZMod (p ^ 2))) *
          ((((bernoulli' k).den : ℕ) : ZMod (p ^ 2)) * ∑ a ∈ Finset.Ico 1 p, (a : ZMod (p ^ 2)) ^ k)
        = (D : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2)) + 1) *
            ∑ a ∈ Finset.Ico 1 p, (a : ZMod (p ^ 2)) ^ k := by
            rw [z16, z12]
            ring
      _ = ((bernoulli' k).num : ZMod (p ^ 2)) * (Q : ZMod (p ^ 2)) *
            ((k + 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := z1
      _ = ((Q : ZMod (p ^ 2)) * ((k + 1 : ℕ) : ZMod (p ^ 2))) *
            ((p : ZMod (p ^ 2)) * ((bernoulli' k).num : ZMod (p ^ 2))) := by ring
  exact (z17.mul z13).mul_left_cancel z18


theorem OMA.solution : OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R3_H1_R1.H2 := by
  intro p hp k z6 z12 z11
  have z19 : 5 ≤ p := by omega
  let S : ℕ := ∑ a ∈ Finset.Ico 1 p, a ^ (1 + p * (k - 1))
  have z5 : (∑ a ∈ Finset.Ico 1 p, (a : ZMod (p ^ 2)) ^ k) =
      (k : ZMod (p ^ 2)) * (S : ZMod (p ^ 2)) := by
    have z16 : (∑ a ∈ Finset.Ico 1 p, (a : ZMod (p ^ 2)) ^ k) =
        ∑ a ∈ Finset.Ico 1 p,
          ((1 - (k : ZMod (p ^ 2))) * ((a : ZMod (p ^ 2)) ^ p) ^ k +
            (k : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) ^ (1 + p * (k - 1))) := by
      apply Finset.sum_congr rfl
      intro a _
      exact q4 z6 a
    rw [z16, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      q5 z6 z12, mul_zero, zero_add]
    dsimp only [S]
    push_cast
    rfl
  have z0 : (S : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) * (((bernoulli' k).den : ℕ) : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * ((bernoulli' k).num : ZMod (p ^ 2)) := by
    have hf := q6 z6 z12
    rw [z5] at hf
    linear_combination hf
  let φ : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have z13 : (S : ZMod p) * (k : ZMod p) * (((bernoulli' k).den : ℕ) : ZMod p) = 0 := by
    have h := congrArg φ z0
    simpa [map_mul, map_natCast, CharP.cast_eq_zero] using h
  have z15 : (k : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff k p).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have z8 : (((bernoulli' k).den : ℕ) : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff _ p).not.mpr
      (OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R3.denominator_coprime p k
        (Finset.mem_Icc.mpr ⟨z6, z12⟩) z11)
  have z7 : (S : ZMod p) = 0 := by
    have h1 : (S : ZMod p) * (k : ZMod p) = 0 := (mul_eq_zero.mp z13).resolve_right z8
    exact (mul_eq_zero.mp h1).resolve_right z15
  have z4 : p ∣ S := (ZMod.natCast_eq_zero_iff S p).mp z7
  let Q : ℕ := S / p
  have z18 : p * Q = S := Nat.mul_div_cancel' z4
  have z2 : ((((p : ℤ) * (Q : ℤ) * (k : ℤ) * ((bernoulli' k).den : ℤ) : ℤ)) : ZMod (p ^ 2)) =
      (((p : ℤ) * (bernoulli' k).num : ℤ) : ZMod (p ^ 2)) := by
    have z14 : (p : ℤ) * (Q : ℤ) = (S : ℤ) := by exact_mod_cast z18
    rw [z14]
    simpa using z0
  have z17 : ((p ^ 2 : ℕ) : ℤ) ∣
      (p : ℤ) * (bernoulli' k).num - (p : ℤ) * (Q : ℤ) * (k : ℤ) * ((bernoulli' k).den : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (p ^ 2)).mp z2
  have z3 : (p : ℤ) * (p : ℤ) ∣
      (p : ℤ) * ((bernoulli' k).num - (Q : ℤ) * (k : ℤ) * ((bernoulli' k).den : ℤ)) := by
    have h1 : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) := by push_cast; ring
    have h2 : (p : ℤ) * (bernoulli' k).num - (p : ℤ) * (Q : ℤ) * (k : ℤ) * ((bernoulli' k).den : ℤ) =
        (p : ℤ) * ((bernoulli' k).num - (Q : ℤ) * (k : ℤ) * ((bernoulli' k).den : ℤ)) := by ring
    rwa [← h1, ← h2]
  have z9 : (p : ℤ) ≠ 0 := by omega
  have z10 : ((p : ℕ) : ℤ) ∣
      (bernoulli' k).num - (Q : ℤ) * (k : ℤ) * ((bernoulli' k).den : ℤ) :=
    (mul_dvd_mul_iff_left z9).mp z3
  have z1 : (((bernoulli' k).num - (Q : ℤ) * (k : ℤ) * ((bernoulli' k).den : ℤ) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr z10
  push_cast at z1
  change (Q : ZMod p) * ((k : ZMod p) * (((bernoulli' k).den : ℕ) : ZMod p)) =
      ((bernoulli' k).num : ZMod p)
  linear_combination -z1
