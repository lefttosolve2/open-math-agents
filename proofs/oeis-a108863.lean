import OMAStatements.S_oeis_a108863

namespace OMA.P108863

open OMA.S_oeis_a108863 PowerSeries

private noncomputable def F : PowerSeries ℤ := mk forest

private theorem convolution (f g : ℕ → ℤ) (n : ℕ) :
    coeff n (mk f * mk g) = ∑ i : Fin (n+1), f i.val * g (n-i.val) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk f) * coeff j (mk g))]
  simp only [coeff_mk]
  exact (Fin.sum_univ_eq_sum_range (fun i => f i * g (n-i)) (n+1)).symm

private theorem two_children (f g : ℕ → ℤ) (n : ℕ) :
    coeff (n+1) ((mk f * mk g)*X^2) = ∑ i : Fin n, f i.val * g (n-1-i.val) := by
  cases n with
  | zero => simp [coeff_mul_X_pow']
  | succ n =>
    rw [show n+1+1 = n+2 by omega, coeff_mul_X_pow (mk f * mk g) 2 n, convolution]
    simp

private theorem short_eq : M = 1 + M*X + (M*M)*X^2 := by
  ext n
  cases n with
  | zero => simp [M, short]
  | succ n =>
    simp only [M,map_add,coeff_one,coeff_succ_mul_X,two_children,coeff_mk]
    rw [short]
    simp

private theorem forest_eq : F = 1+(M*F)*X := by
  ext n
  cases n with
  | zero => simp [F, forest]
  | succ n =>
    simp only [M,F,map_add,coeff_one,coeff_succ_mul_X,convolution,coeff_mk]
    rw [forest]
    simp

private theorem marked_eq :
    A = F - M + A*X + ((M*A)*X^2 + (M*A)*X^2) := by
  ext n
  cases n with
  | zero => simp [A,M,F,a,short,forest]
  | succ n =>
    simp only [A,M,F,map_add,map_sub,coeff_succ_mul_X,two_children,coeff_mk]
    rw [a]
    ring

private theorem short_next (n : ℕ) : short (n+1) =
    short n + ∑ i ∈ Finset.range n, short i * short (n-1-i) := by
  rw [short]
  exact congrArg (short n + ·) (Fin.sum_univ_eq_sum_range (fun i => short i * short (n-1-i)) n)

private theorem forest_next (n : ℕ) : forest (n+1) =
    ∑ i ∈ Finset.range (n+1), short i * forest (n-i) := by
  rw [forest]
  exact Fin.sum_univ_eq_sum_range (fun i => short i * forest (n-i)) (n+1)

private theorem a_next (n : ℕ) : a (n+1) = forest (n+1) - short (n+1) + a n +
    2 * ∑ i ∈ Finset.range n, short i * a (n-1-i) := by
  rw [a, Fin.sum_univ_eq_sum_range (fun i => short i * a (n-1-i)) n]

set_option maxRecDepth 8192 in
private theorem controls : [a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7] = [0,0,0,1,5,21,78,274] := by
  have ha : a 0 = 0 := by rw [a]
  have hf : forest 0 = 1 := by rw [forest]
  have hm : short 0 = 1 := by rw [short]
  norm_num [a_next, forest_next, short_next, Finset.sum_range_succ, ha, hf, hm]

theorem solution : type_of% @OMA.S_oeis_a108863.main := by
  have hm : M = 1+t+t^2 := by unfold t; linear_combination short_eq
  have hf : (1-t)*F = 1 := by unfold t; linear_combination forest_eq
  have ha : (1-X-2*X*t)*A = F-M := by unfold t; linear_combination marked_eq
  have hr : (1-t)*(F-M)=t^3 := by linear_combination hf - (1-t)*hm
  have hn : M*(1-X-2*X*t)=1-t^2 := by
    unfold t at hm ⊢
    linear_combination hm
  calc
    A*(1-t)^2*(1+t) = (1-t)*(1-t^2)*A := by ring
    _ = (1-t)*(M*(1-X-2*X*t))*A := by rw [hn]
    _ = M*((1-t)*((1-X-2*X*t)*A)) := by ring
    _ = M*t^3 := by rw [ha,hr]
    _ = t^3*(1+t+t^2) := by rw [hm]; ring

end OMA.P108863

theorem OMA.solution : type_of% @OMA.S_oeis_a108863.main := OMA.P108863.solution
