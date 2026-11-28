import OMAStatements.S_oeis_a188474
import Mathlib

namespace LTS_A188474

open Finset PowerSeries OMA.S_oeis_a188474

noncomputable def Cat : PowerSeries ℚ := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

theorem cat_eq : Cat^2*X+1=Cat := by
  simpa [Cat] using congrArg (PowerSeries.map (Nat.castRingHom ℚ))
    catalanSeries_sq_mul_X_add_one

theorem cat_coeff (n : ℕ) : coeff n Cat = (OMA.S_oeis_a188474.catalan n : ℚ) := by
  simp [Cat, OMA.S_oeis_a188474.catalan, catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]

def ballot (n k : ℕ) : ℚ :=
  match n with
  | 0 => 1
  | n+1 => (Nat.choose (2*(n+1)+k-1) (n+1) : ℚ) - Nat.choose (2*(n+1)+k-1) n

theorem ballot_zero (n : ℕ) : ballot (n+1) 0 = 0 := by
  simp only [ballot, Nat.add_zero]
  rw [show 2*(n+1)-1=2*n+1 by omega, Nat.choose_symm_half, sub_self]

theorem ballot_step (n k : ℕ) :
    ballot (n+1) (k+1) = ballot (n+1) k + ballot n (k+2) := by
  cases n with
  | zero =>
      simp [ballot, Nat.choose_one_right, show 2*(0+1)+(k+1)-1=k+2 by omega,
        show 2*(0+1)+k-1=k+1 by omega]
      ring
  | succ n =>
      simp only [ballot]
      have h : 2*(n+2)+k-1=2*(n+1)+(k+2)-1 := by omega
      rw [show 2*(n+2)+(k+1)-1=(2*(n+2)+k-1)+1 by omega,
        Nat.choose_succ_succ' _ (n+1), Nat.choose_succ_succ' _ n, ← h]
      push_cast
      ring

theorem cat_power (n k : ℕ) : coeff n (Cat^k) = ballot n k := by
  induction n generalizing k with
  | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, cat_coeff]
      norm_num [ballot, OMA.S_oeis_a188474.catalan]
  | succ n ih =>
      induction k with
      | zero => simp [ballot_zero, coeff_one]
      | succ k ihk =>
          have h : Cat^(k+1)=Cat^k+X*Cat^(k+2) := by
            calc
              _ = Cat^k * Cat := pow_succ _ _
              _ = Cat^k * (Cat^2*X+1) := by rw [cat_eq]
              _ = _ := by rw [pow_add]; ring
          rw [h, map_add, coeff_succ_X_mul, ih, ihk, ballot_step]

theorem ballot_ratio (n k : ℕ) (hk : 0 < k) :
    ballot n k = (k:ℚ)*(Nat.choose (2*n+k) n:ℚ)/(2*(n:ℚ)+k) := by
  cases n with
  | zero =>
      have ht : (k:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
      simp [ballot, ht]
  | succ n =>
      let m := 2*(n+1)+k-1
      have hm : m+1=2*(n+1)+k := by dsimp [m]; omega
      have hp := Nat.choose_succ_succ' m n
      have hq := Nat.add_one_mul_choose_eq m n
      rw [hm] at hp hq
      have hp' : (Nat.choose (2*(n+1)+k) (n+1):ℚ) =
          (Nat.choose m n:ℚ)+Nat.choose m (n+1) := by exact_mod_cast hp
      have hq' : (2*((n:ℚ)+1)+(k:ℚ))*(Nat.choose m n:ℚ) =
          (Nat.choose (2*(n+1)+k) (n+1):ℚ)*((n:ℚ)+1) := by exact_mod_cast hq
      simp only [Nat.cast_add, Nat.cast_one]
      change (Nat.choose m (n+1):ℚ)-Nat.choose m n =
        (k:ℚ)*(Nat.choose (2*(n+1)+k) (n+1):ℚ)/(2*((n:ℚ)+1)+(k:ℚ))
      apply (eq_div_iff (by positivity)).mpr
      linear_combination -(2*((n:ℚ)+1)+(k:ℚ))*hp' - 2*hq'

theorem interval_sum (n : ℕ) (f : ℕ → ℚ) :
    (∑ j ∈ Icc 1 n, f j) = ∑ j ∈ range n, f (j+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega : 1≤n+1), sum_range_succ, ih]

theorem vandermonde (n m : ℕ) (hm : m≤n+1) :
    (∑ k ∈ range (n+1), (Nat.choose m (k+1):ℚ)*Nat.choose m (n-k+1)) =
      Nat.choose (2*m) (n+2) := by
  have h := Nat.add_choose_eq m m (n+2)
  rw [show m+m=2*m by omega, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ (n := n+2), sum_range_succ' (n := n+1)] at h
  simp [Nat.choose_eq_zero_of_lt (show m<n+2 by omega)] at h
  have hs : (∑ k ∈ range (n+1), Nat.choose m (k+1)*Nat.choose m (n-k+1)) =
      ∑ k ∈ range (n+1), Nat.choose m (k+1)*Nat.choose m (n+1-k) := by
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [show n+1-k=n-k+1 by omega]
  exact_mod_cast hs.trans h.symm

def weight (n j : ℕ) : ℚ := (j:ℚ)/((n+2-j:ℕ):ℚ)*2^(j-1)

theorem row_sum (n : ℕ) :
    (∑ k ∈ range (n+1), T n k) =
      ∑ j ∈ Icc 1 (n+1), weight n j * Nat.choose (2*(n+2-j)) (n+2) := by
  have extend (k : ℕ) (hk : k ∈ range (n+1)) :
      T n k = ∑ j ∈ Icc 1 (n+1), weight n j *
          ((Nat.choose (n+2-j) (k+1):ℚ)*Nat.choose (n+2-j) (n-k+1)) := by
    unfold T
    calc
      _ = ∑ j ∈ Icc 1 (n-k+1), weight n j *
          ((Nat.choose (n+2-j) (k+1):ℚ)*Nat.choose (n+2-j) (n-k+1)) := by
        refine sum_congr rfl fun j _ => ?_
        unfold weight
        ring
      _ = _ := by
        refine sum_subset ?_ ?_
        · intro j hj
          have h := mem_Icc.mp hj
          exact mem_Icc.mpr ⟨h.1, by omega⟩
        · intro j hj hnot
          have hk' := mem_range.mp hk
          have h := mem_Icc.mp hj
          simp only [mem_Icc] at hnot
          simp [Nat.choose_eq_zero_of_lt (show n+2-j<k+1 by omega)]
  rw [sum_congr rfl extend, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hj' := (mem_Icc.mp hj).1
  rw [← mul_sum, vandermonde n (n+2-j) (by omega)]

theorem row_term (n j : ℕ) (hj : j∈ Icc 1 (n+1)) :
    weight n j * Nat.choose (2*(n+2-j)) (n+2) =
      (2:ℚ)^(j-1)*coeff n (X^(2*j-2)*Cat^(2*j)) := by
  have hmem := mem_Icc.mp hj
  rw [coeff_X_pow_mul']
  by_cases h : 2*j≤n+2
  · let r := n+2-2*j
    let m := n+2-j
    have hm : 0 < m := by dsimp [m]; omega
    have he : 2*m=(n+2)+r := by dsimp [m,r]; omega
    have ht : 2*r+2*j=2*m := by dsimp [m,r]; omega
    have hd : 2*(r:ℚ)+((2*j:ℕ):ℚ) = 2*(m:ℚ) := by exact_mod_cast ht
    have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    rw [if_pos (by omega : 2*j-2≤n), show n-(2*j-2)=r by dsimp [r]; omega,
      cat_power, ballot_ratio r (2*j) (by omega), ht, hd]
    unfold weight
    change (j:ℚ)/(m:ℚ)*2^(j-1)*Nat.choose (2*m) (n+2) = _
    rw [Nat.choose_symm_of_eq_add he]
    push_cast
    field_simp <;> ring
  · rw [if_neg (by omega : ¬2*j-2≤n), Nat.choose_eq_zero_of_lt (show 2*(n+2-j)<n+2 by omega)]
    simp

noncomputable def U : PowerSeries ℚ := PowerSeries.mk fun n => (A137398 (n+2):ℚ)

theorem u_coeff (n : ℕ) : coeff n U = (A137398 (n+2):ℚ) := by simp [U]

theorem mix_coeff (n : ℕ) : coeff (n+1) (Cat*U) =
    (A137398 (n+3):ℚ) +
      ∑ k ∈ Icc 1 (n+1), (OMA.S_oeis_a188474.catalan k:ℚ)*A137398 (n+3-k) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ' (n := n+1),
    interval_sum]
  have hc : OMA.S_oeis_a188474.catalan 0=1 := by norm_num [OMA.S_oeis_a188474.catalan]
  simp only [cat_coeff, u_coeff, Nat.sub_zero, hc, Nat.cast_one, one_mul]
  have hsum : (∑ k ∈ range (n+1), (OMA.S_oeis_a188474.catalan (k+1):ℚ)*A137398 (n+1-(k+1)+2)) =
      ∑ k ∈ range (n+1), (OMA.S_oeis_a188474.catalan (k+1):ℚ)*A137398 (n+3-(k+1)) := by
    refine sum_congr rfl fun k hk => ?_
    have h := mem_range.mp hk
    rw [show n+1-(k+1)+2=n+3-(k+1) by omega]
  rw [hsum]
  ring

theorem shift (n : ℕ) (s : PowerSeries ℚ) :
    coeff n (X*s) = if 1≤n then coeff (n-1) s else 0 := by
  simpa using coeff_X_pow_mul' s 1 n

theorem u_identity : U = 1 + X*U + (X^2*U+X^2*U) + X*(Cat*U) := by
  have hc : coeff 0 (Cat*U)=1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, cat_coeff, u_coeff]
    norm_num [A137398, OMA.S_oeis_a188474.catalan]
  apply PowerSeries.ext
  intro n
  simp only [map_add, u_coeff, coeff_one, coeff_X_pow_mul', shift]
  rcases n with _ | _ | n
  · norm_num [A137398]
  · norm_num [hc, u_coeff, A137398]
  · simp only [show n+1+1=n+2 by omega, if_pos (by omega : 1≤n+2),
      if_pos (by omega : 2≤n+2), show n+2-1=n+1 by omega, show n+2-2=n by omega,
      u_coeff, mix_coeff, if_neg (by omega : n+2≠0), zero_add]
    rw [show n+2+2=n+4 by omega, A137398]
    push_cast
    ring

noncomputable def B : PowerSeries ℚ := PowerSeries.C 2 * X^2 * Cat^2

theorem u_simple : U = Cat^2+B*U := by
  have hC : (1-X-2*X^2-X*Cat)*Cat^2 = 1-2*X^2*Cat^2 := by
    linear_combination -(1+Cat)*cat_eq
  have hU : U*(1-X-2*X^2-X*Cat)=1 := by linear_combination u_identity
  have h := congrArg (fun q : PowerSeries ℚ => q*Cat^2) hU
  rw [mul_assoc, hC, one_mul] at h
  have hc : (PowerSeries.C (2:ℚ) : PowerSeries ℚ) = 2 :=
    map_natCast (PowerSeries.C (R := ℚ)) 2
  unfold B
  rw [hc]
  linear_combination h

theorem partial_sum (n : ℕ) :
    U = (∑ j ∈ range (n+1), B^j*Cat^2)+B^(n+1)*U := by
  induction n with
  | zero => simpa using u_simple
  | succ n ih =>
      rw [sum_range_succ, pow_succ B (n+1)]
      linear_combination ih+B^(n+1)*u_simple

theorem b_power (j : ℕ) :
    B^j = X^(2*j)*(PowerSeries.C ((2:ℚ)^j)*Cat^(2*j)) := by
  simp only [B, mul_pow, ← pow_mul, ← map_pow]
  ring

theorem b_coeff (n j : ℕ) :
    coeff n (B^j*Cat^2) = (2:ℚ)^j * coeff n (X^(2*j)*Cat^(2*(j+1))) := by
  have h : B^j*Cat^2 = PowerSeries.C ((2:ℚ)^j)*(X^(2*j)*Cat^(2*(j+1))) := by
    rw [b_power, show 2*(j+1)=2*j+2 by omega, pow_add Cat (2*j) 2]
    ring
  rw [h, coeff_C_mul]

theorem exact_row (n : ℕ) : (∑ k ∈ range (n+1), T n k) = (A137398 (n+2):ℚ) := by
  rw [row_sum, sum_congr rfl (row_term n), interval_sum, ← u_coeff]
  have h := congrArg (coeff (R := ℚ) n) (partial_sum n)
  simp only [map_add, map_sum, b_coeff] at h
  have hz : coeff n (B^(n+1)*U)=0 := by
    rw [b_power, mul_assoc, coeff_X_pow_mul', if_neg (by omega : ¬2*(n+1)≤n)]
  rw [hz, add_zero] at h
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  rw [show j+1-1=j by omega, show 2*(j+1)-2=2*j by omega]

end LTS_A188474

open OMA.S_oeis_a188474 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188474.main := by
  exact LTS_A188474.exact_row
