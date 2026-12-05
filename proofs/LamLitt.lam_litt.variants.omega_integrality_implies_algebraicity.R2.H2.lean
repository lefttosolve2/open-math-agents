import OMAReductions.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R2
import Mathlib

/-! Lift a regular rational differential equation to an autonomous
polynomial system containing the original solution. Keeping the whole jet
through order n handles the algebraic order-zero case as well. Away from a
finite set of primes the first omega(p)-n coefficients remain integral in
every coordinate, including the reciprocal of the original denominator. -/
-- Credit: @ordinarybob
namespace OMAProof.LamLittLift
open PowerSeries
open LamLitt (IsSolutionOfAlgebraicODE omegaIntegral omegaSuperlinear)
private noncomputable def jet (n : ℕ) (f : PowerSeries ℚ) : Fin (n+1) → PowerSeries ℚ :=
  Fin.cases X (fun i : Fin n => (derivative ℚ)^[i.val] f)
private noncomputable def vector (n : ℕ) (f u : PowerSeries ℚ) : Fin (n+3) → PowerSeries ℚ :=
  Fin.cases u (Fin.cases X (fun i : Fin (n+1) => (derivative ℚ)^[i.val] f))

private theorem constant_eval {ι : Type*} (y : ι → PowerSeries ℚ) (P : MvPolynomial ι ℚ) :
    constantCoeff (MvPolynomial.aeval y P)=P.eval (constantCoeff ∘ y) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp]

private theorem field_derivatives {ι : Type*} (y : ι → PowerSeries ℚ) (P : MvPolynomial ι ℚ)
    (S : Subalgebra ℚ (PowerSeries ℚ)) (ys : ∀ i, y i ∈ S)
    (yd : ∀ i, derivative ℚ (y i) ∈ S) :
    MvPolynomial.aeval y P ∈ S ∧ derivative ℚ (MvPolynomial.aeval y P) ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C,Derivation.map_algebraMap]
    exact ⟨S.algebraMap_mem a,S.zero_mem⟩
  | add p q hp hq =>
    simp only [map_add];exact ⟨S.add_mem hp.1 hq.1,S.add_mem hp.2 hq.2⟩
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X,Derivation.leibniz,smul_eq_mul]
    exact ⟨S.mul_mem hp.1 (ys i),S.add_mem (S.mul_mem hp.1 (yd i)) (S.mul_mem (ys i) hp.2)⟩

private theorem reciprocal_derivative (b : PowerSeries ℚ) (unit : constantCoeff b ≠ 0) :
    derivative ℚ b⁻¹ = -(b⁻¹* (b⁻¹*derivative ℚ b)) := by
  have z := congrArg (derivative ℚ) (PowerSeries.mul_inv_cancel b unit)
  simp only [Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero] at z
  calc
    derivative ℚ b⁻¹ = b⁻¹*(b*derivative ℚ b⁻¹) := by rw [←mul_assoc,PowerSeries.inv_mul_cancel b unit,one_mul]
    _ = _ := by rw [eq_neg_of_add_eq_zero_left z,mul_neg]

private theorem polynomial_system {n : ℕ} (f : PowerSeries ℚ)
    (P Q : MvPolynomial (Fin (n+1)) ℚ)
    (unit : constantCoeff (MvPolynomial.aeval (jet n f) Q)≠0)
    (ode : (derivative ℚ)^[n] f * MvPolynomial.aeval (jet n f) Q = MvPolynomial.aeval (jet n f) P) :
    let y := vector n f (MvPolynomial.aeval (jet n f) Q)⁻¹
    ∃ F : Fin (n+3) → MvPolynomial (Fin (n+3)) ℚ,
      ∀ i, derivative ℚ (y i) = MvPolynomial.aeval y (F i) := by
  intro y
  let b := MvPolynomial.aeval (jet n f) Q
  let S := (MvPolynomial.aeval (R:=ℚ) y).range
  have gen (i : Fin (n+3)) : y i ∈ S := ⟨MvPolynomial.X i,MvPolynomial.aeval_X _ _⟩
  have invs : b⁻¹ ∈ S := gen 0
  have xs : (X:PowerSeries ℚ) ∈ S := gen ((0:Fin (n+2)).succ)
  have ds (i : Fin (n+1)) : (derivative ℚ)^[i.val] f ∈ S := gen i.succ.succ
  have js (i : Fin (n+1)) : jet n f i ∈ S := by
    refine Fin.cases xs (fun j => ?_) i
    exact ds j.castSucc
  have jd (i : Fin (n+1)) : derivative ℚ (jet n f i) ∈ S := by
    refine Fin.cases (by simpa [jet] using S.one_mem) (fun j => ?_) i
    change derivative ℚ ((derivative ℚ)^[j.val] f) ∈ S
    exact (Function.iterate_succ_apply' (derivative ℚ) j.val f) ▸ ds j.succ
  have bp := field_derivatives (jet n f) Q S js jd
  have ap := field_derivatives (jet n f) P S js jd
  have ui : derivative ℚ b⁻¹ ∈ S := by
    rw [reciprocal_derivative b unit]
    exact S.neg_mem (S.mul_mem invs (S.mul_mem invs bp.2))
  have last : derivative ℚ ((derivative ℚ)^[n] f) ∈ S := by
    have eq : (derivative ℚ)^[n] f = MvPolynomial.aeval (jet n f) P * b⁻¹ :=
      (PowerSeries.eq_mul_inv_iff_mul_eq unit).mpr ode
    rw [eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact S.add_mem (S.mul_mem ap.1 ui) (S.mul_mem invs ap.2)
  have dy (i : Fin (n+3)) : derivative ℚ (y i) ∈ S := by
    refine Fin.cases ui (fun j => ?_) i
    refine Fin.cases (by change derivative ℚ (X:PowerSeries ℚ) ∈ S; rw [derivative_X];exact S.one_mem) (fun a => ?_) j
    change derivative ℚ ((derivative ℚ)^[a.val] f) ∈ S
    by_cases e : a.val=n
    · rw [e];exact last
    · have lt := a.isLt
      have hv := ds (⟨a.val+1,by omega⟩ : Fin (n+1))
      simpa [Function.iterate_succ_apply'] using hv
  choose F hF using dy
  exact ⟨F,fun i => (hF i).symm⟩

private def good (p : ℕ) (x : ℚ) : Prop := x.den.Coprime p

private theorem good_add {p : ℕ} {a b : ℚ} (ha : good p a) (hb : good p b) : good p (a+b) :=
  (ha.mul_left hb).coprime_dvd_left (Rat.add_den_dvd _ _)
private theorem good_mul {p : ℕ} {a b : ℚ} (ha : good p a) (hb : good p b) : good p (a*b) :=
  (ha.mul_left hb).coprime_dvd_left (Rat.mul_den_dvd _ _)

private def localRing (p : ℕ) : Subring ℚ where
  carrier := {x | good p x}
  zero_mem' := by simp [good]
  one_mem' := by simp [good]
  add_mem' := good_add
  mul_mem' := good_mul
  neg_mem' := by intro x hx; simpa [good] using hx

private def prefixRing (p n : ℕ) : Subring (PowerSeries ℚ) where
  carrier := {f | ∀ j ≤ n, good p (coeff j f)}
  zero_mem' := by intro j _; simp [good]
  one_mem' := by intro j _; rw [coeff_one]; split <;> simp [good]
  add_mem' := by intro f g hf hg j hj; rw [map_add]; exact good_add (hf j hj) (hg j hj)
  neg_mem' := by intro f hf j hj; rw [map_neg]; simpa [good] using hf j hj
  mul_mem' := by
    intro f g hf hg j hj
    rw [coeff_mul]
    apply (localRing p).sum_mem
    intro z hz
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
    exact good_mul (hf z.1 (by omega)) (hg z.2 (by omega))

private theorem field_prefix {d p n : ℕ} (y : Fin d → PowerSeries ℚ)
    (P : MvPolynomial (Fin d) ℚ)
    (hp : ∀ v ∈ P.support, good p (P.coeff v))
    (hy : ∀ i, y i ∈ prefixRing p n) : MvPolynomial.aeval y P ∈ prefixRing p n := by
  classical
  nth_rw 1 [P.as_sum]
  rw [map_sum]
  apply (prefixRing p n).sum_mem
  intro v hv
  rw [MvPolynomial.aeval_monomial]
  apply (prefixRing p n).mul_mem
  · intro j _
    simp only [PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, coeff_C]
    split
    · exact hp v hv
    · simp [good]
  · exact (prefixRing p n).prod_mem (fun i _ => (prefixRing p n).pow_mem (hy i) _)


private theorem inverse_prefix {p n : ℕ} (φ : PowerSeries ℚ)
    (hφ : φ ∈ prefixRing p n) (h0 : good p (constantCoeff φ)⁻¹) : φ⁻¹ ∈ prefixRing p n := by
  have step (j : ℕ) : j ≤ n → good p (coeff j φ⁻¹) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj;rw [coeff_inv]
      split
      · exact h0
      · apply good_mul ((localRing p).neg_mem h0)
        apply (localRing p).sum_mem
        intro z hz
        split
        · rename_i lt
          have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
          exact good_mul (hφ z.1 (by omega)) (ih z.2 lt (by omega))
        · exact (localRing p).zero_mem
  exact step

private def trim (ω : Nat.Primes → ℤ) (B n : ℕ) (p : Nat.Primes) : ℤ :=
  if (p:ℕ) ≤ B then -1 else ω p - n

private theorem trim_grows {ω : Nat.Primes → ℤ} (g : omegaSuperlinear ω) (B n : ℕ) :
    omegaSuperlinear (trim ω B n) := by
  unfold omegaSuperlinear at g ⊢
  rw [Filter.tendsto_atTop] at g ⊢
  intro b
  filter_upwards [g (b+(n:ℝ)), (Filter.eventually_gt_atTop B).comap ((↑) : Nat.Primes → ℕ)] with p upper large
  change B < (p:ℕ) at large
  have pp : (1:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.2.one_le
  have slack : (n:ℝ)/(p:ℕ) ≤ (n:ℝ) := div_le_self (by positivity) pp
  simp only [trim,if_neg (not_le.mpr large),Int.cast_sub,Int.cast_natCast,sub_div]
  linarith only [upper,slack]

private theorem x_good (p j : ℕ) : good p (coeff j (X:PowerSeries ℚ)) := by
  rw [coeff_X];split <;> simp [good]

private theorem derivative_good {ω : Nat.Primes → ℤ} {f : PowerSeries ℚ}
    (init : omegaIntegral ω (fun j => coeff j f)) (p : Nat.Primes) (m j : ℕ)
    (le : ((j+m:ℕ):ℤ) ≤ ω p) : good (p:ℕ) (coeff j ((derivative ℚ)^[m] f)) := by
  rw [coeff_iterate_derivative]
  exact good_mul (by simp [good]) (init p (j+m) le)

theorem lift_system (n : ℕ) (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n+1)) ℚ)
    (ode : IsSolutionOfAlgebraicODE n f g) (ω : Nat.Primes → ℤ) (growth : omegaSuperlinear ω)
    (init : omegaIntegral ω (fun j => coeff j f)) :
    ∃ (d : ℕ) (y : Fin d → PowerSeries ℚ) (P : Fin d → MvPolynomial (Fin d) ℚ)
      (i : Fin d) (η : Nat.Primes → ℤ), y i = f ∧
      (∀ j, derivative ℚ (y j) = MvPolynomial.aeval y (P j)) ∧
      omegaSuperlinear η ∧ ∀ j, omegaIntegral η (fun k => coeff k (y j)) := by
  classical
  obtain ⟨P,Q,_,regular,eqn⟩ := ode
  let b := MvPolynomial.aeval (jet n f) Q
  have unit : constantCoeff b≠0 := by
    change constantCoeff (MvPolynomial.aeval (jet n f) Q)≠0;rw [constant_eval];exact regular
  let B := max (Q.support.sup (fun v => (Q.coeff v).den)) ((constantCoeff b)⁻¹).den
  let y := vector n f b⁻¹
  obtain ⟨F,equations⟩ := polynomial_system f P Q unit eqn
  refine ⟨n+3,y,F,(0:Fin (n+1)).succ.succ,trim ω B n,rfl,equations,trim_grows growth B n,?_⟩
  intro i p j hj
  by_cases small : (p:ℕ)≤B
  · rw [trim,if_pos small] at hj;omega
  have jl : (j:ℤ) ≤ ω p - n := by simpa [trim,small] using hj
  have hden {x : ℚ} (bnd : x.den ≤ B) : good (p:ℕ) x :=
    (p.2.coprime_iff_not_dvd.mpr (fun dv => small ((Nat.le_of_dvd x.den_pos dv).trans bnd))).symm
  have qc (v) (hv : v ∈ Q.support) : good (p:ℕ) (Q.coeff v) :=
    hden ((Finset.le_sup (f:=fun v => (Q.coeff v).den) hv).trans (le_max_left _ _))
  have q0 : good (p:ℕ) (constantCoeff b)⁻¹ := hden (le_max_right _ _)
  have dyd (m l : ℕ) (hm : m ≤ n) (hl : l ≤ j) :
      good (p:ℕ) (coeff l ((derivative ℚ)^[m] f)) :=
    derivative_good init p m l (by push_cast;omega)
  have jgood (a : Fin (n+1)) : jet n f a ∈ prefixRing (p:ℕ) j := by
    refine Fin.cases (fun l _ => x_good _ _) (fun z => ?_) a
    exact fun l hl => dyd z.val l z.isLt.le hl
  have bgood := field_prefix (jet n f) Q qc jgood
  have igood := inverse_prefix b bgood q0
  change good (p:ℕ) (coeff j (y i))
  refine Fin.cases (igood j le_rfl) (fun u => ?_) i
  refine Fin.cases (by change good (p:ℕ) (coeff j (X:PowerSeries ℚ)); exact x_good _ _) (fun v => ?_) u
  exact dyd v.val j (by omega) le_rfl

end OMAProof.LamLittLift

theorem OMA.solution : OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R2.H2 := OMAProof.LamLittLift.lift_system
