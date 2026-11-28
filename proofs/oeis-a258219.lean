import OMAStatements.S_oeis_a258219

namespace OMA.P258219

open OMA.S_oeis_a258219 PowerSeries

private noncomputable abbrev D := PowerSeries.derivative ℚ

private noncomputable def rhs (u v : ℚ) (P : PowerSeries ℚ) : PowerSeries ℚ :=
  1 + (C u*P)*X + (C v*(P*P))*X + (C 2 * D P)*X^2

private theorem shifted_derivative (c : ℚ) (P : PowerSeries ℚ) (n : ℕ) :
    coeff (n+1) ((C c*D P)*X^2) = c*(n:ℚ)*coeff n P := by
  cases n with
  | zero => simp [coeff_mul_X_pow']
  | succ n =>
    rw [show n+1+1=n+2 by omega, coeff_mul_X_pow (C c*D P) 2 n, coeff_C_mul, coeff_derivative]
    push_cast
    ring

private theorem rhs_zero (u v : ℚ) (P : PowerSeries ℚ) : coeff 0 (rhs u v P) = 1 := by
  simp [rhs]

private theorem rhs_succ (u v : ℚ) (P : PowerSeries ℚ) (n : ℕ) :
    coeff (n+1) (rhs u v P) = (u+2*n)*coeff n P + v * coeff n (P*P) := by
  simp only [rhs,map_add,coeff_one,coeff_succ_mul_X,coeff_C_mul,shifted_derivative]
  simp
  ring

private theorem square_coeff (P : PowerSeries ℚ) (n : ℕ) :
    coeff n (P*P) = ∑ i : Fin (n+1), coeff i.val P * coeff (n-i.val) P := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i P * coeff j P)]
  exact (Fin.sum_univ_eq_sum_range (fun i => coeff i P * coeff (n-i) P) (n+1)).symm

private def moment (u v : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => (u+2*n)*moment u v n +
      v * ∑ i : Fin (n+1), moment u v i.val * moment u v (n-i.val)
termination_by n => n
decreasing_by all_goals omega

private noncomputable def R (u v : ℚ) : PowerSeries ℚ := mk (moment u v)

private theorem model_eq (u v : ℚ) : R u v = rhs u v (R u v) := by
  ext n
  cases n with
  | zero => rw [rhs_zero]; simp [R,moment]
  | succ n =>
    rw [rhs_succ,square_coeff]
    simp only [R,coeff_mk]
    rw [moment]

private theorem unique (u v : ℚ) (P : PowerSeries ℚ) (h : P=rhs u v P) : P=R u v := by
  ext n
  simp only [R,coeff_mk]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [rhs_zero,moment] using congrArg (coeff 0) h
    | succ n =>
      have e := congrArg (coeff (n+1)) h
      rw [rhs_succ,square_coeff] at e
      rw [e,moment,ih n (by omega)]
      apply congrArg (fun s => (u+2*n)*moment u v n + v*s)
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i.val i.isLt, ih (n-i.val) (by omega)]

private theorem flag_weight (k n h : ℕ) :
    paths k n (h+1) true = paths k n (h+1) false +
      ((k:ℚ)+2*n/((h:ℚ)+1))*paths k n h false := by
  have hp : peak k n (h+1) = 1+((k:ℚ)+2*n/((h:ℚ)+1)) := by
    unfold peak
    push_cast
    field_simp
    ring
  have hf : (false : Bool) ≠ true := by decide
  cases n <;> simp only [paths, hp, if_neg hf] <;> simp <;> ring

private theorem initial_paths (k h : ℕ) : paths k 0 h false = 1 := by
  induction h with
  | zero => rw [paths]
  | succ h ih => rw [paths]; simp [ih]

private theorem at_ground (k n : ℕ) :
    paths k (n+1) 0 false = paths k n 1 false +
      ((k:ℚ)+2*n)*paths k n 0 false := by
  rw [paths]
  simpa using flag_weight k n 0

private theorem above_ground (k n h : ℕ) :
    paths k (n+1) (h+1) false = paths k (n+1) h false + paths k n (h+2) false +
      ((k:ℚ)+2*n/((h:ℚ)+2))*paths k n (h+1) false := by
  rw [paths,flag_weight k n (h+1)]
  push_cast
  simp
  ring

private theorem power_eq (u : ℚ) (h : ℕ) :
    let P := R u 1
    P^(h+1) = P^h + (C u*P^(h+1))*X + P^(h+2)*X +
      (C (2/((h:ℚ)+1)) * D (P^(h+1)))*X^2 := by
  dsimp only
  let P := R u 1
  change P^(h+1) = _
  have hm : P = 1+(C u*P)*X + (P*P)*X + (C 2*D P)*X^2 := by simpa [P,rhs] using model_eq u 1
  have hc : (C (2/((h:ℚ)+1)) : PowerSeries ℚ) * ((h+1:ℕ) : PowerSeries ℚ) = C 2 := by
    rw [← map_natCast (C (R := ℚ)) (h+1), ← map_mul]
    congr 1
    push_cast
    field_simp
  rw [derivative_pow, show h+1-1=h by omega, ← mul_assoc, ← mul_assoc, hc]
  rw [pow_succ P (h+1),pow_succ P h]
  linear_combination P^h * hm

private theorem power_step (u : ℚ) (n h : ℕ) :
    let P := R u 1
    coeff (n+1) (P^(h+1)) = coeff (n+1) (P^h) + coeff n (P^(h+2)) +
      (u+2*n/((h:ℚ)+1))*coeff n (P^(h+1)) := by
  dsimp only
  have he := congrArg (coeff (n+1)) (power_eq u h)
  simp only [map_add,coeff_succ_mul_X,coeff_C_mul,shifted_derivative] at he
  rw [he]
  ring

private theorem paths_power (k n : ℕ) : ∀ h : ℕ,
    paths k n h false = coeff n (R (k:ℚ) 1 ^ (h+1)) := by
  induction n with
  | zero =>
    intro h
    rw [initial_paths]
    simp [coeff_zero_eq_constantCoeff,R,moment]
  | succ n ih =>
    intro h
    induction h with
    | zero =>
      rw [at_ground,ih 1,ih 0,power_step (k:ℚ) n 0]
      simp [coeff_one]
    | succ h hh =>
      rw [above_ground,hh,ih (h+2),ih (h+1),power_step (k:ℚ) n (h+1)]
      push_cast
      ring

private theorem original_eq (k : ℕ) : G k = R (k:ℚ) 1 := by
  ext n
  simpa [G] using paths_power k n 0

private theorem tail_step (u v : ℚ) :
    R u v * (1-C (u+v)*X*R (2-u) (u+v)) = 1 := by
  let S := R (2-u) (u+v)
  let d : PowerSeries ℚ := 1-C (u+v)*X*S
  let L : PowerSeries ℚ := d.invOfUnit 1
  have hd : d*L=1 := mul_invOfUnit d 1 (by simp [d])
  have dd : D d = -C (u+v)*(S+X*D S) := by
    simp [d,Derivation.leibniz,smul_eq_mul]
    ring
  have he := congrArg D hd
  have hdL : d*D L = C (u+v)*(S+X*D S)*L := by
    simp only [Derivation.leibniz,smul_eq_mul,dd,Derivation.map_one_eq_zero] at he
    linear_combination he
  have hDL : D L = C (u+v)*(S+X*D S)*L^2 := by
    calc
      D L = L*(d*D L) := by rw [← mul_assoc,mul_comm L d,hd,one_mul]
      _ = C (u+v)*(S+X*D S)*L^2 := by rw [hdL]; ring
  have hS : S=rhs (2-u) (u+v) S := model_eq _ _
  have hx : d^2 + (C u*X-1)*d + C v*X + C 2*C (u+v)*X^2*(S+X*D S) = 0 := by
    unfold rhs at hS
    dsimp only [d]
    simp only [map_sub,map_add,map_ofNat] at hS ⊢
    linear_combination -(C u+C v)*X*hS
  have hL : L=rhs u v L := by
    unfold rhs
    rw [hDL]
    linear_combination -(L^2)*hx + (d*L+1+(C u*X-1)*L)*hd
  have hmodel := unique u v L hL
  change R u v * d=1
  rw [←hmodel,mul_comm]
  exact hd

private noncomputable def level (k i : ℕ) : PowerSeries ℚ :=
  if i%2=0 then R (k:ℚ) ((i:ℚ)+1) else R (2-(k:ℚ)) ((k:ℚ)+i)

private theorem level_eq (k i : ℕ) :
    level k i * (1-C (numer k i:ℚ)*X*level k (i+1))=1 := by
  by_cases h : i%2=0
  · have hh : (i+1)%2 ≠ 0 := by omega
    simpa [level,numer,h,hh,add_assoc] using tail_step (k:ℚ) ((i:ℚ)+1)
  · have hh : (i+1)%2=0 := by omega
    have e := tail_step (2-(k:ℚ)) ((k:ℚ)+i)
    rw [show 2-(2-(k:ℚ))=(k:ℚ) by ring,
        show (2-(k:ℚ))+((k:ℚ)+i)=(i:ℚ)+2 by ring] at e
    simpa [level,numer,h,hh,add_assoc,show (1:ℚ)+1=2 by norm_num] using e

private theorem moment_next (u v : ℚ) (n : ℕ) : moment u v (n+1) =
    (u+2*n)*moment u v n + v * ∑ i ∈ Finset.range (n+1), moment u v i * moment u v (n-i) := by
  rw [moment, Fin.sum_univ_eq_sum_range (fun i => moment u v i * moment u v (n-i)) (n+1)]

private theorem controls :
    [paths 0 0 0 false, paths 1 0 0 false, paths 0 1 0 false,
     paths 2 0 0 false, paths 1 1 0 false, paths 0 2 0 false,
     paths 3 0 0 false, paths 2 1 0 false, paths 1 2 0 false, paths 0 3 0 false,
     paths 4 0 0 false, paths 3 1 0 false, paths 2 2 0 false, paths 1 3 0 false, paths 0 4 0 false] =
    [1,1,1,1,2,4,1,3,10,25,1,4,18,74,208] := by
  have h (k n : ℕ) : paths k n 0 false = moment (k:ℚ) 1 n := by
    simpa [R] using paths_power k n 0
  have z (u v : ℚ) : moment u v 0=1 := by rw [moment]
  simp only [h]
  norm_num [moment_next,Finset.sum_range_succ,z]

theorem solution : type_of% @OMA.S_oeis_a258219.main := by
  intro k
  rw [original_eq]
  constructor
  · have hm := model_eq (k:ℚ) 1
    unfold rhs at hm
    simp only [map_one,map_ofNat,one_mul] at hm
    linear_combination -hm
  · refine ⟨level k, ?_, level_eq k⟩
    simp [level]

end OMA.P258219

theorem OMA.solution : type_of% @OMA.S_oeis_a258219.main := OMA.P258219.solution

