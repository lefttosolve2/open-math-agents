import OMAStatements.S_mo_507046

/-!
A polynomial counterexample to comparison between distinct elliptic operators.
Source: Matías Díaz Vera, MO507046. The construction below works for every
positive dimension and all constant coefficients 0 < a < b.
-/
open scoped ContDiff
noncomputable section
namespace Elliptic507046
open OMA.S_mo_507046

lemma radius_update {n : ℕ} (x : Point n) (i : Fin n) (t : ℝ) :
    radiusSq (Function.update x i (x i+t))=radiusSq x+2*x i*t+t^2 := by
  classical
  have h (j : Fin n) : (Function.update x i (x i+t) j)^2=
      x j^2+(if j=i then 2*x i*t+t^2 else 0) := by
    by_cases hji : j=i
    · subst j;simp;ring
    · simp [Function.update_of_ne hji,hji]
  simp only [radiusSq,h,Finset.sum_add_distrib]
  simp
  ring

lemma line_second {n : ℕ} (x : Point n) (i : Fin n) (c d : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => c*radiusSq (Function.update x i (x i+t))+d) 0=2*c := by
  have heq : (fun t : ℝ => c*radiusSq (Function.update x i (x i+t))+d)=
      (fun t => c*(radiusSq x+2*x i*t+t^2)+d) := by
    funext t;rw [radius_update]
  rw [heq]
  have h1 (t : ℝ) : HasDerivAt (fun t => c*(radiusSq x+2*x i*t+t^2)+d)
      (c*(2*x i+2*t)) t := by
    exact ((((((hasDerivAt_id' t).const_mul (2*x i)).const_add (radiusSq x)).add
      ((hasDerivAt_id' t).pow 2)).const_mul c).add_const d).congr_deriv (by ring)
  have hder : deriv (fun t => c*(radiusSq x+2*x i*t+t^2)+d)=
      (fun t => c*(2*x i+2*t)) := funext (fun t => (h1 t).deriv)
  rw [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,hder]
  have h2 : HasDerivAt (fun t : ℝ => c*(2*x i+2*t)) (2*c) 0 := by
    exact ((((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add (2*x i)).const_mul c).congr_deriv (by ring)
  exact h2.deriv

lemma op_quadratic {n : ℕ} (x : Point n) (A c d : ℝ) :
    ellipticOp A (fun x => c*radiusSq x+d) x= -2*A*c*n := by
  unfold ellipticOp
  simp_rw [line_second]
  simp
  ring

lemma root (n : ℕ) (hn : 0<n) (a b : ℝ) (ha : 0<a) (hab : a<b) :
    ∃ u v : Point n → ℝ,
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      (∀ x,radiusSq x≤1→0≤u x ∧ 0≤v x) ∧
      (∀ x,radiusSq x=1→v x≤u x) ∧
      (∀ x,radiusSq x<1→ellipticOp b v x≤ellipticOp a u x) ∧
      ∃ x,radiusSq x<1 ∧ u x<v x := by
  let u : Point n → ℝ := fun x => b*radiusSq x+0
  let v : Point n → ℝ := fun x => a*radiusSq x+(b-a)
  have hrad : ContDiff ℝ ∞ (radiusSq (n:=n)) := by unfold radiusSq;fun_prop
  refine ⟨u,v,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp[u];fun_prop
  · dsimp[v];fun_prop
  · intro x hx
    have hpos : 0≤radiusSq x := Finset.sum_nonneg (fun i hi => sq_nonneg _)
    dsimp[u,v]
    constructor
    · exact add_nonneg (mul_nonneg (ha.trans hab).le hpos) le_rfl
    · nlinarith [mul_nonneg ha.le hpos]
  · intro x hx
    dsimp[u,v];rw[hx];linarith
  · intro x hx
    dsimp[u,v]
    rw [op_quadratic,op_quadratic]
    nlinarith
  · exact 0
  · constructor
    · simp [radiusSq]
    · dsimp[u,v]
      simp [radiusSq]
      linarith

end Elliptic507046

theorem OMA.solution : type_of% @OMA.S_mo_507046.main := Elliptic507046.root
