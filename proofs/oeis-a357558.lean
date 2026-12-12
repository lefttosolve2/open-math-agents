import OMAStatements.S_oeis_a357558


namespace A357558Proof
open OMA.S_oeis_a357558
open scoped BigOperators

private abbrev R (p : ℕ) := ZMod (p ^ 2)

private def invAt (p i : ℕ) : R p := ((i + 1 : ℕ) : R p)⁻¹

private def q0 (p n : ℕ) : R p :=
  ∑ i ∈ Finset.range n, invAt p i

private def q6 (p n : ℕ) : R p :=
  ∑ i ∈ Finset.range n, invAt p i ^ 2

private theorem q9 (p i : ℕ) [Fact p.Prime] (h₁ : 0 < i) (h₂ : i < p) :
    i.Coprime p :=
  ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h₁ h₂)).symm

private theorem qm (p i : ℕ) [Fact p.Prime] (h₁ : 0 < i) (h₂ : i < p) :
    IsUnit (i : R p) :=
  (ZMod.isUnit_iff_coprime i (p ^ 2)).mpr ((q9 p i h₁ h₂).pow_right 2)

private theorem q3 (p i : ℕ) [Fact p.Prime] (h₁ : 0 < i) (h₂ : i < p) :
    ((i : R p)⁻¹) * (i : R p) = 1 :=
  ZMod.inv_mul_of_unit _ (qm p i h₁ h₂)

private theorem q8 (p : ℕ) : (p : R p) ^ 2 = 0 := by
  rw [← Nat.cast_pow]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl

private def qc (p : ℕ) : R p →+* ZMod p :=
  ZMod.castHom (show p ∣ p ^ 2 by exact dvd_pow_self _ (by decide)) _

private theorem qi (p i : ℕ) [Fact p.Prime] (h₁ : 0 < i) (h₂ : i < p) :
    qc p ((i : R p)⁻¹) = ((i : ZMod p)⁻¹) := by
  have hi : (i : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt h₁ h₂
  have hm : qc p ((i : R p)⁻¹) * (i : ZMod p) = 1 := by
    rw [← map_natCast (qc p) i, ← map_mul, q3 p i h₁ h₂, map_one]
  calc
    qc p ((i : R p)⁻¹) =
        (qc p ((i : R p)⁻¹) * (i : ZMod p)) * ((i : ZMod p)⁻¹) := by
      rw [mul_assoc, mul_inv_cancel₀ hi, mul_one]
    _ = (i : ZMod p)⁻¹ := by simp [hm]

private theorem qg (p : ℕ) [Fact p.Prime] (z : R p)
    (hz : qc p z = 0) : (p : R p) * z = 0 := by
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hv : (z.val : ZMod p) = 0 := by
    rw [← map_natCast (qc p), ZMod.natCast_zmod_val, hz]
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hv
  rw [← ZMod.natCast_zmod_val z, hq, Nat.cast_mul, ← mul_assoc, ← pow_two, q8, zero_mul]

private theorem qj (p : ℕ) [NeZero p] (i : Fin p) :
    ZMod.finEquiv p i = (i.val : ZMod p) := by
  cases p with
  | zero => exact i.elim0
  | succ p =>
      exact (ZMod.natCast_zmod_val (ZMod.finEquiv (p + 1) i)).symm

private theorem ql (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ZMod p)⁻¹) ^ 2) = 0 := by
  let f (i : ℕ) : ZMod p := ((i : ZMod p)⁻¹) ^ 2
  have hf : (∑ i : ZMod p, i ^ 2) = 0 :=
    FiniteField.sum_pow_lt_card_sub_one (ZMod p) 2 (by rw [ZMod.card]; omega)
  have hsum : (∑ i ∈ Finset.range p, f i) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      (∑ i : Fin p, f i.val) = ∑ i : ZMod p, i⁻¹ ^ 2 := by
        apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
        intro i
        change f i.val = (ZMod.finEquiv p i)⁻¹ ^ 2
        rw [qj]
      _ = ∑ i : ZMod p, i ^ 2 := by
        exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun _ => rfl)
      _ = 0 := hf
  calc
    (∑ i ∈ Finset.range (p - 1), f (i + 1)) =
        (∑ i ∈ Finset.range (p - 1), f (i + 1)) + f 0 := by simp [f]
    _ = ∑ i ∈ Finset.range (p - 1 + 1), f i := (Finset.sum_range_succ' f (p - 1)).symm
    _ = 0 := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)]

private theorem q5 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (p : R p) * q6 p (p - 1) = 0 := by
  apply qg
  unfold q6
  rw [map_sum]
  simp only [map_pow]
  convert ql p hp using 1
  apply Finset.sum_congr rfl
  intro i hi
  unfold invAt
  rw [qi p (i + 1) (by omega) (by have := Finset.mem_range.mp hi; omega)]

private theorem qe (p i : ℕ) [Fact p.Prime] (h₁ : 0 < i) (h₂ : i < p) :
    (i : R p)⁻¹ + ((p - i : ℕ) : R p)⁻¹ = -(p : R p) * ((i : R p)⁻¹) ^ 2 := by
  let x : R p := i
  let y : R p := (p - i : ℕ)
  have hx : x⁻¹ * x = 1 := q3 p i h₁ h₂
  have hy : y⁻¹ * y = 1 := q3 p (p - i) (by omega) (by omega)
  have hxy : x + y = (p : R p) := by
    dsimp [x, y]
    rw [Nat.cast_sub (by omega)]
    ring
  have h : x⁻¹ + y⁻¹ = (p : R p) * (x⁻¹ * y⁻¹) := by
    rw [← hxy]
    linear_combination -y⁻¹ * hx - x⁻¹ * hy
  have hp0 : (p : R p) ^ 2 = 0 := q8 p
  have hz : (p : R p) * (x⁻¹ + y⁻¹) = 0 := by
    rw [h, ← mul_assoc, ← pow_two, hp0, zero_mul]
  change x⁻¹ + y⁻¹ = -(p : R p) * x⁻¹ ^ 2
  linear_combination h + x⁻¹ * hz

private theorem qa (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    q0 p (p - 1) = 0 := by
  have hr :
      (∑ i ∈ Finset.range (p - 1), invAt p (p - 1 - 1 - i)) = q0 p (p - 1) :=
    Finset.sum_range_reflect (invAt p) (p - 1)
  have h : (2 : R p) * q0 p (p - 1) = 0 := by
    calc
      (2 : R p) * q0 p (p - 1) =
        ∑ i ∈ Finset.range (p - 1), (invAt p i + invAt p (p - 1 - 1 - i)) := by
          rw [Finset.sum_add_distrib, hr, two_mul]
          rfl
      _ = ∑ i ∈ Finset.range (p - 1), -(p : R p) * invAt p i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hr' : p - 1 - 1 - i + 1 = p - (i + 1) := by omega
        simpa [invAt, hr'] using qe p (i + 1) (by omega) (by omega)
      _ = 0 := by
        rw [← Finset.mul_sum, neg_mul]
        exact neg_eq_zero.mpr (q5 p hp)
  have hi : (2 : R p)⁻¹ * 2 = 1 := by
    simpa only [Nat.cast_ofNat] using q3 p 2 (by decide) (by omega)
  calc
    q0 p (p - 1) = (2 : R p)⁻¹ * ((2 : R p) * q0 p (p - 1)) := by
      rw [← mul_assoc, hi, one_mul]
    _ = 0 := by rw [h, mul_zero]

private theorem qb (p n : ℕ) :
    2 * (∑ i ∈ Finset.range n, invAt p i * q0 p i) =
      q0 p n ^ 2 - q6 p n := by
  induction n with
  | zero => simp [q0, q6]
  | succ n ih =>
      have h₁ : q0 p (n + 1) = q0 p n + invAt p n :=
        Finset.sum_range_succ _ _
      have h₂ : q6 p (n + 1) = q6 p n + invAt p n ^ 2 :=
        Finset.sum_range_succ _ _
      rw [Finset.sum_range_succ, h₁, h₂]
      linear_combination ih

private theorem qn (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (p : R p) * (∑ i ∈ Finset.range (p - 1), invAt p i * q0 p i) = 0 := by
  have hs := qb p (p - 1)
  rw [qa p hp, zero_pow (by decide : 2 ≠ 0), zero_sub] at hs
  have hn := q5 p hp
  let x := (p : R p) * (∑ i ∈ Finset.range (p - 1), invAt p i * q0 p i)
  have hx : 2 * x = 0 := by
    dsimp [x]
    linear_combination (p : R p) * hs - hn
  have hi : (2 : R p)⁻¹ * 2 = 1 := by
    simpa only [Nat.cast_ofNat] using q3 p 2 (by decide) (by omega)
  change x = 0
  calc
    x = (2 : R p)⁻¹ * (2 * x) := by rw [← mul_assoc, hi, one_mul]
    _ = 0 := by rw [hx, mul_zero]

private def q1 (p k : ℕ) : R p :=
  (-1 : R p) ^ k * ((p - 1).choose k : R p)

private theorem qf (p k : ℕ) [Fact p.Prime] (hk : k < p) :
    q1 p k = 1 - (p : R p) * q0 p k := by
  induction k with
  | zero => simp [q1, q0]
  | succ k ih =>
      have hnat := Nat.choose_succ_right_eq (p - 1) k
      have hsub : (((p - 1 - k : ℕ) : R p)) = (p : R p) - ((k + 1 : ℕ) : R p) := by
        rw [show p - 1 - k = p - (k + 1) by omega, Nat.cast_sub (by omega)]
      have hrec : ((k + 1 : ℕ) : R p) * q1 p (k + 1) =
          (((k + 1 : ℕ) : R p) - (p : R p)) * q1 p k := by
        have he := congrArg (fun n : ℕ => (n : R p)) hnat
        simp only [Nat.cast_mul] at he
        rw [hsub] at he
        simp only [q1, pow_succ]
        linear_combination -((-1 : R p) ^ k) * he
      have hu : invAt p k * ((k + 1 : ℕ) : R p) = 1 :=
        q3 p (k + 1) (by omega) hk
      have hx : q1 p (k + 1) =
          q1 p k * (1 - (p : R p) * invAt p k) := by
        calc
          q1 p (k + 1) =
              invAt p k * (((k + 1 : ℕ) : R p) * q1 p (k + 1)) := by
            rw [← mul_assoc, hu, one_mul]
          _ = q1 p k * (1 - (p : R p) * invAt p k) := by
            rw [hrec]
            linear_combination q1 p k * hu
      rw [hx, ih (by omega), show q0 p (k + 1) = q0 p k + invAt p k from
        Finset.sum_range_succ _ _]
      linear_combination (q0 p k * invAt p k) * q8 p

private theorem qh (p k : ℕ) [Fact p.Prime] (hk : k < p) :
    ((p + k).choose k : R p) = 1 + (p : R p) * q0 p k := by
  induction k with
  | zero => simp [q0]
  | succ k ih =>
      have hnat : (k + 1) * (p + (k + 1)).choose (k + 1) =
          (p + (k + 1)) * (p + k).choose k := by
        simpa only [Nat.add_assoc, Nat.mul_comm _ (k + 1)] using
          (Nat.add_one_mul_choose_eq (p + k) k).symm
      have hrec := congrArg (fun n : ℕ => (n : R p)) hnat
      simp only [Nat.cast_mul] at hrec
      have hu : invAt p k * ((k + 1 : ℕ) : R p) = 1 :=
        q3 p (k + 1) (by omega) hk
      have hx : ((p + (k + 1)).choose (k + 1) : R p) =
          ((p + k).choose k : R p) * (1 + (p : R p) * invAt p k) := by
        calc
          ((p + (k + 1)).choose (k + 1) : R p) =
              invAt p k * (((k + 1 : ℕ) : R p) * ((p + (k + 1)).choose (k + 1) : R p)) := by
            rw [← mul_assoc, hu, one_mul]
          _ = ((p + k).choose k : R p) * (1 + (p : R p) * invAt p k) := by
            rw [hrec, Nat.cast_add p (k + 1)]
            linear_combination ((p + k).choose k : R p) * hu
      rw [hx, ih (by omega), show q0 p (k + 1) = q0 p k + invAt p k from
        Finset.sum_range_succ _ _]
      linear_combination (q0 p k * invAt p k) * q8 p

private def q2 (p k : ℕ) : ℕ := (p + k).choose (k + 1) / p

private theorem q7 (p k : ℕ) [Fact p.Prime] (hk : k + 1 < p) :
    p * q2 p k = (p + k).choose (k + 1) ∧
      (k + 1) * q2 p k = (p + k).choose k := by
  have hp : p.Prime := Fact.out
  have h := Nat.choose_succ_right_eq (p + k) k
  rw [Nat.add_sub_cancel_right] at h
  have hd : p ∣ (p + k).choose (k + 1) := by
    have hd' : p ∣ (p + k).choose (k + 1) * (k + 1) := by rw [h]; exact dvd_mul_left _ _
    exact (hp.dvd_mul.mp hd').resolve_right (Nat.not_dvd_of_pos_of_lt (by omega) hk)
  have eq₁ : p * q2 p k = (p + k).choose (k + 1) := Nat.mul_div_cancel' hd
  refine ⟨eq₁, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
  calc
    p * ((k + 1) * q2 p k) = (p * q2 p k) * (k + 1) := by ac_rfl
    _ = (p + k).choose k * p := by rw [eq₁, h]
    _ = p * (p + k).choose k := mul_comm _ _

private theorem qd (p k : ℕ) [Fact p.Prime] (hk : k + 1 < p) :
    ((k + 1 : ℕ) : R p) * q1 p (k + 1) * (q2 p k : R p) ^ 2 =
      invAt p k + (p : R p) * (invAt p k * q0 p k - invAt p k ^ 2) := by
  have hu : invAt p k * ((k + 1 : ℕ) : R p) = 1 :=
    q3 p (k + 1) (by omega) hk
  have hb : (q2 p k : R p) = invAt p k * ((p + k).choose k : R p) := by
    have h := congrArg (fun x : ℕ => (x : R p)) (q7 p k hk).2
    simp only [Nat.cast_mul] at h
    rw [← h, ← mul_assoc, hu, one_mul]
  have hf : ((1 + (p : R p) * q0 p k) : R p) ^ 2 =
      1 + 2 * (p : R p) * q0 p k := by
    linear_combination q0 p k ^ 2 * q8 p
  calc
    _ = invAt p k * q1 p (k + 1) * ((p + k).choose k : R p) ^ 2 := by
      rw [hb]
      linear_combination
        (invAt p k * q1 p (k + 1) * ((p + k).choose k : R p) ^ 2) * hu
    _ = _ := by
      rw [qf p (k + 1) hk, qh p k (by omega), hf,
        show q0 p (k + 1) = q0 p k + invAt p k from Finset.sum_range_succ _ _]
      linear_combination (-2 * invAt p k * q0 p k * (q0 p k + invAt p k)) * q8 p

private def q4 (p : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (p - 1),
    (-1 : ℤ) ^ (k + 1) * (k + 1 : ℕ) * ((p - 1).choose (k + 1) : ℕ) *
      (q2 p k : ℤ) ^ 2

private theorem qk (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (q4 p : R p) = 0 := by
  have hcast :
      (q4 p : R p) =
        ∑ i ∈ Finset.range (p - 1),
          ((i + 1 : ℕ) : R p) * q1 p (i + 1) * (q2 p i : R p) ^ 2 := by
    unfold q4
    push_cast
    congr 1
    ext i
    simp only [q1]
    ring
  rw [hcast]
  calc
    _ = ∑ i ∈ Finset.range (p - 1),
        (invAt p i + (p : R p) * (invAt p i * q0 p i - invAt p i ^ 2)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact qd p i (by omega)
    _ = q0 p (p - 1) +
        ((p : R p) * (∑ i ∈ Finset.range (p - 1), invAt p i * q0 p i) -
          (p : R p) * q6 p (p - 1)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
      rfl
    _ = 0 := by rw [qa p hp, qn p hp, q5 p hp]; ring

private theorem qp (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    a (p - 1) = (p : ℤ) ^ 2 * q4 p := by
  let summand (k : ℕ) : ℤ :=
    (-1 : ℤ) ^ (p - 1 + k) * (k : ℤ) * ((p - 1).choose k : ℕ) *
      ((p - 1 + k).choose k : ℤ) ^ 2
  change (∑ k ∈ Finset.range (p - 1 + 1), summand k) = (p : ℤ) ^ 2 * q4 p
  rw [Finset.sum_range_succ', show summand 0 = 0 by simp [summand], add_zero,
    q4, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hi := Finset.mem_range.mp hk
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have heven : Even (p - 1) := by obtain ⟨j, hj⟩ := hodd; exact ⟨j, by omega⟩
  simp only [summand, pow_add (-1 : ℤ) (p - 1) (k + 1), heven.neg_one_pow, one_mul]
  rw [show p - 1 + (k + 1) = p + k by omega, ← (q7 p k (by omega)).1,
      Nat.cast_mul]
  ring

private theorem qo (n : ℕ) (hn : 0 < n) : (n : ℤ) ∣ a n := by
  unfold a
  apply Finset.dvd_sum
  intro k _
  cases k with
  | zero => simp
  | succ k =>
      have h := Nat.add_one_mul_choose_eq (n - 1) k
      rw [Nat.sub_add_cancel hn] at h
      have hcast := congrArg (fun j : ℕ => (j : ℤ)) h
      simp only [Nat.cast_mul] at hcast
      refine ⟨(-1 : ℤ) ^ (n + (k + 1)) * ((n - 1).choose k : ℤ) *
        ((n + (k + 1)).choose (k + 1) : ℤ) ^ 2, ?_⟩
      linear_combination (-((-1 : ℤ) ^ (n + (k + 1))) *
        ((n + (k + 1)).choose (k + 1) : ℤ) ^ 2) * hcast

end A357558Proof

open A357558Proof OMA.S_oeis_a357558 in
theorem OMA.solution : type_of% @OMA.S_oeis_a357558.main := by
  intro p hp hp5
  let : Fact p.Prime := ⟨hp⟩
  have hnorm : ((p ^ 2 : ℕ) : ℤ) ∣ q4 p :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (qk p hp5)
  have hp4 : ((p ^ 4 : ℕ) : ℤ) ∣ a (p - 1) := by
    obtain ⟨z, hz⟩ := hnorm
    refine ⟨z, ?_⟩
    rw [qp p hp5, hz, Nat.cast_pow, Nat.cast_pow]
    ring
  have hcNat : (p - 1).Coprime (p ^ 4) := (q9 p (p - 1) (by omega) (by omega)).pow_right 4
  have hc : IsCoprime ((p - 1 : ℕ) : ℤ) ((p ^ 4 : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact hcNat
  simpa only [Nat.cast_mul] using hc.mul_dvd (qo (p - 1) (by omega)) hp4
