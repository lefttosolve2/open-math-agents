import OMAStatements.S_mo_26365

open Filter Topology

namespace D8ProjectedJacobi
open OMA.S_mo_26365
abbrev Vec := Fin 3 → ℝ

def mat : Matrix (Fin 3) (Fin 3) ℝ := !![1,-2,-2; -2,1,0; 2,0,1]
def move (x : Vec) : Vec := ![2*x 1+2*x 2,2*x 0,-2*x 0]

lemma diag : ∀ i, mat i i ≠ 0 := by
  intro i;fin_cases i <;> norm_num [mat,Matrix.cons_val_two]

lemma jacobi_move : jacobi mat 0 = move := by
  funext x i
  fin_cases i <;> norm_num [jacobi,mat,move,Fin.sum_univ_succ,Finset.sum_erase,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> try ring
  change x 2 - x 0 * 2 - x 2 = -(x 0 * 2)
  ring

lemma move_zero : move 0=0 := by
  ext i;fin_cases i <;> norm_num [move,Matrix.cons_val_two]

lemma move_three (x : Vec) : move^[3] x=0 := by
  ext i
  fin_cases i <;> norm_num [Function.iterate_succ_apply',move,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail] <;> ring

lemma move_zero_iterate (k : ℕ) : move^[k] 0=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,move_zero]

lemma ordinary_converges (x : Vec) : convergesFrom (jacobi mat 0) x := by
  rw [jacobi_move]
  refine ⟨0,?_⟩
  have he : (fun k : ℕ => move^[k] x) =ᶠ[atTop] fun _ => (0 : Vec) := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    have hk' : k=(k-3)+3 := by omega
    rw [hk',Function.iterate_add_apply,move_three,move_zero_iterate]
  exact tendsto_const_nhds.congr' he.symm

lemma projected_iterate (k : ℕ) :
    (projection ∘ move)^[k] (![1,1,0] : Vec)=![(2:ℝ)^k,(2:ℝ)^k,0] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    ext i
    have hp : 0 ≤ (2:ℝ)^k := by positivity
    fin_cases i <;> simp [Function.comp_apply,projection,move,Matrix.cons_val_two,
      Matrix.vecHead,Matrix.vecTail,pow_succ,max_eq_left (by positivity : 0 ≤ 2*(2:ℝ)^k),
      max_eq_right (by linarith : -2*(2:ℝ)^k ≤ 0)] <;> ring

lemma projected_diverges : ¬ convergesFrom (projection ∘ jacobi mat 0) (![1,1,0] : Vec) := by
  rw [jacobi_move]
  rintro ⟨y,hy⟩
  have ht : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop (𝓝 (y 0)) := by
    have h := (continuous_apply (0 : Fin 3)).tendsto y |>.comp hy
    change Tendsto (fun k : ℕ => ((projection ∘ move)^[k] (![1,1,0] : Vec)) 0)
      atTop (𝓝 (y 0)) at h
    simpa only [projected_iterate,Matrix.cons_val_zero] using h
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)) (y 0) ht

lemma whole : ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
    (∀ i,A i i ≠ 0) → (∀ x,convergesFrom (jacobi A b) x) →
    ∀ x,(∀ i,0 ≤ x i) → convergesFrom (projection ∘ jacobi A b) x) := by
  intro h
  apply projected_diverges
  apply h 3 mat 0 diag ordinary_converges
  intro i;fin_cases i <;> norm_num [Matrix.cons_val_two]

end D8ProjectedJacobi

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main) := D8ProjectedJacobi.whole
