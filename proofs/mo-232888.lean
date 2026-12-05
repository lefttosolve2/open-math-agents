import OMAStatements.S_mo_232888
import Mathlib

/-!
The variation of u uₓ at U is U vₓ + Uₓ v. For a constant background the
second term vanishes and the first changes the transport speed. To test what
this leaves out, take periodic centered differences for transport and the
usual second difference for the regularizing Laplacian. The weak equation below
is the resulting spatial discretization before choosing a time integrator.

Constant backgrounds conserve the discrete H¹ half-energy of a perturbation.
For variable backgrounds with nearest-neighbor slope bounded by L, its absolute
time derivative is at most 3 L times the energy. A four-point example has
strictly positive energy derivative. Thus a neutral constant-background symbol
can miss growth due to the background gradient. The bound is independent of
mesh spacing and the number of grid points.
-/

namespace FrozenStability
noncomputable section
open Finset
variable {ι : Type*} [Fintype ι]

def central (s : Equiv.Perm ι) (d : ℝ) (v : ι → ℝ) (i : ι) :=
  (v (s i)-v (s.symm i))/(2*d)
def forward (s : Equiv.Perm ι) (d : ℝ) (v : ι → ℝ) (i : ι) :=
  (v (s i)-v i)/d
def energy (s : Equiv.Perm ι) (d : ℝ) (v : ι → ℝ) :=
  (∑ i, ((v i)^2 + (forward s d v i)^2))/2
def rate (s : Equiv.Perm ι) (d : ℝ) (U v : ι → ℝ) :=
  -∑ i, v i*((1+U i)*central s d v i+central s d U i*v i)

/-- Weak form of the linearized semidiscrete equation at a given time.
The two terms involving w give the mass form of I minus the discrete Laplacian. -/
def weakStep (s : Equiv.Perm ι) (d : ℝ) (U v w : ι → ℝ) :=
  ∀ η : ι → ℝ, ∑ i, (η i*w i + forward s d η i*forward s d w i +
    η i*((1+U i)*central s d v i+central s d U i*v i)) = 0

theorem energy_rate (s : Equiv.Perm ι) (d t : ℝ) (u : ℝ → ι → ℝ) (U w : ι → ℝ)
    (hu : ∀ i, HasDerivAt (fun x => u x i) (w i) t) (hw : weakStep s d U (u t) w) :
    HasDerivAt (fun x => energy s d (u x)) (rate s d U (u t)) t := by
  have hD (i : ι) : HasDerivAt (fun x => forward s d (u x) i) (forward s d w i) t :=
    ((hu (s i)).sub (hu i)).div_const d
  have he := (HasDerivAt.fun_sum (u := univ) (fun i _ => ((hu i).pow 2).add ((hD i).pow 2))).div_const 2
  have hc := hw (u t)
  simp only [sum_add_distrib] at hc
  have hr : (∑ i, (2*(u t i*w i) + 2*(forward s d (u t) i*forward s d w i)))/2 =
      rate s d U (u t) := by
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    unfold rate
    linarith
  simpa only [Pi.pow_apply,Pi.add_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_assoc,hr,energy] using! he

private theorem shiftSum (s : Equiv.Perm ι) (U v : ι → ℝ) :
    (∑ i, U i*v i*v (s.symm i)) = ∑ i, U (s i)*v (s i)*v i := by
  simpa using (Equiv.sum_comp s (fun i => U i*v i*v (s.symm i))).symm

theorem transport_sum (s : Equiv.Perm ι) (d : ℝ) (U v : ι → ℝ) :
    (∑ i, v i*(1+U i)*central s d v i) =
      (∑ i, (U i-U (s i))*v i*v (s i))/(2*d) := by
  unfold central
  simp_rw [← mul_div_assoc,← Finset.sum_div]
  congr 1
  have h := shiftSum s (fun i => 1+U i) v
  calc
    _ = (∑ i, (1+U i)*v i*v (s i)) - ∑ i, (1+U i)*v i*v (s.symm i) := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intros; ring
    _ = _ := by
      rw [h,← sum_sub_distrib]; apply sum_congr rfl; intros; ring

theorem rate_formula (s : Equiv.Perm ι) (d : ℝ) (U v : ι → ℝ) :
    rate s d U v = -((∑ i, (U i-U (s i))*v i*v (s i))/(2*d)) -
      ∑ i, central s d U i*(v i)^2 := by
  rw [← transport_sum]
  unfold rate
  calc
    _ = -(∑ i, (v i*(1+U i)*central s d v i + central s d U i*(v i)^2)) := by
      congr 1; apply sum_congr rfl; intros; ring
    _ = _ := by rw [sum_add_distrib]; ring

theorem constant_neutral (s : Equiv.Perm ι) (d c : ℝ) (v : ι → ℝ) :
    rate s d (fun _ => c) v = 0 := by simp [rate_formula,central]

theorem mesh_bound (s : Equiv.Perm ι) (d L : ℝ) (hd : 0 < d) (hL : 0 ≤ L)
    (U v : ι → ℝ) (hU : ∀ i, |U (s i)-U i| ≤ L*d) :
    |rate s d U v| ≤ 3*L*energy s d v := by
  let Q := ∑ i, (v i)^2
  have hcenter (i : ι) : |central s d U i| ≤ L := by
    rw [central,abs_div,abs_of_pos (by positivity : 0 < 2*d), div_le_iff₀ (by positivity)]
    have hp := hU (s.symm i)
    rw [s.apply_symm_apply] at hp
    calc
      _ ≤ |U (s i)-U i|+|U i-U (s.symm i)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith [hU i,hp]
  have hlast : abs (∑ i, central s d U i*(v i)^2) ≤ L*Q := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [abs_mul,show |(v i)^2| = (v i)^2 from abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hcenter i) (sq_nonneg _)
  have cross : (∑ i, (abs (v i))*(abs (v (s i)))) ≤ Q := by
    have h : ∀ i, (abs (v i))*(abs (v (s i))) ≤ ((v i)^2+(v (s i))^2)/2 := by
      intro i
      nlinarith [sq_nonneg (abs (v i)-abs (v (s i))),sq_abs (v i),sq_abs (v (s i))]
    refine (sum_le_sum (fun i _ => h i)).trans_eq ?_
    rw [← sum_div,sum_add_distrib,Equiv.sum_comp s (fun i => v i^2)]
    dsimp [Q]; ring
  have hfirst : abs (∑ i, (U i-U (s i))*v i*v (s i)) ≤ L*d*Q := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left cross (mul_nonneg hL hd.le))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_mul,abs_sub_comm (U i),mul_assoc]
    exact mul_le_mul_of_nonneg_right (hU i) (by positivity)
  have hE : Q ≤ 2*energy s d v := by
    unfold energy
    rw [sum_add_distrib]
    dsimp [Q]
    linarith [sum_nonneg (s := (univ : Finset ι)) (fun i _ => sq_nonneg (forward s d v i))]
  rw [rate_formula]
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_div,abs_of_pos (by positivity : 0 < 2*d)]
  have hb : abs (∑ i, (U i-U (s i))*v i*v (s i))/(2*d) ≤ L*Q/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hfirst]
  nlinarith [mul_nonneg hL (sub_nonneg.mpr hE)]

/-- Exact four-site witness. The tangent w solves the linearized semidiscrete
equation and the half-energy increases at unit rate. -/
theorem four_site_growth :
    let s := Equiv.addRight (1 : Fin 4)
    let U : Fin 4 → ℝ := ![0,-1,0,1]
    let v : Fin 4 → ℝ := ![1,0,0,0]
    let w : Fin 4 → ℝ := ![4/15,1/15,-1/15,-4/15]
    weakStep s 1 U v w ∧ rate s 1 U v = 1 := by
  let s := Equiv.addRight (1 : Fin 4)
  let U : Fin 4 → ℝ := ![0,-1,0,1]
  let v : Fin 4 → ℝ := ![1,0,0,0]
  let w : Fin 4 → ℝ := ![4/15,1/15,-1/15,-4/15]
  change weakStep s 1 U v w ∧ rate s 1 U v = 1
  have hs : ∀ i : Fin 4, s i = (![1,2,3,0] : Fin 4 → Fin 4) i := by
    intro i; fin_cases i <;> rfl
  have hs' : ∀ i : Fin 4, s.symm i = (![3,0,1,2] : Fin 4 → Fin 4) i := by
    intro i; fin_cases i <;> rfl
  constructor
  · intro η
    norm_num [Fin.sum_univ_four,forward,central,hs,hs',U,v,w,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
    ring
  · norm_num [rate,Fin.sum_univ_four,central,hs,hs',U,v,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]

end
end FrozenStability

theorem OMA.solution : type_of% @OMA.S_mo_232888.main := by
  intro u v x hu hv
  have he (ε : ℝ) : deriv (fun y => u y+ε*v y) x = deriv u x+ε*deriv v x :=
    (hu.hasDerivAt.add (hv.hasDerivAt.const_mul ε)).deriv
  simp_rw [he]
  have h (a b : ℝ) : HasDerivAt (fun ε : ℝ => a+ε*b) b 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
  simpa [mul_comm,mul_left_comm,add_comm] using ((h (u x) (v x)).mul (h (deriv u x) (deriv v x))).deriv
