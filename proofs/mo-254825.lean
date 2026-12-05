import OMAStatements.S_mo_254825
import Mathlib

/-!
# A real counterexample to the commutator criterion

Take all complex two-by-two matrices as a real associative algebra, with
the real simple Lie subalgebra of traceless matrices. The trace identifies
the quotient with the two-dimensional real space ℂ.

The real and imaginary components of the trace multiply two independent
invariant tensors to define the required module map δ. An explicit
calculation with H, E, F and their imaginary multiples proves invariance.
Multiplying the upper-left entries of the tensor factors distinguishes
the two tensors, so the kernel is exactly the traceless subalgebra.

Every matrix commutator has trace zero. Expanding the bracket of a pure
tensor of traceless matrices with a diagonal action gives two terms. In
each term the first factor has trace zero, so δ kills the whole bracket.
-/

open scoped TensorProduct
namespace RealSpecialLinear
noncomputable section

abbrev A := Matrix (Fin 2) (Fin 2) ℂ
local instance : LieRing A := LieRing.ofAssociativeRing

def P : LieSubalgebra ℝ A :=
  { LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℝ ℂ) with
    lie_mem' := fun {a b} _ _ => by
      change Matrix.trace (a*b-b*a) = 0
      rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self] }

def elt (a b c : ℂ) : P :=
  ⟨!![a,b;c,-a],by change Matrix.trace (!![a,b;c,-a] : A) = 0; simp [Matrix.trace,Fin.sum_univ_two]⟩

theorem ext_entries (x : P) : elt (x.val 0 0) (x.val 0 1) (x.val 1 0) = x := by
  have tr := x.property
  change Matrix.trace x.val = 0 at tr
  simp [Matrix.trace,Fin.sum_univ_two] at tr
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [elt]
  linear_combination -tr

theorem bracket (a b c d e f : ℂ) :
    ⁅elt a b c, elt d e f⁆ = elt (b*f-e*c) (2*(a*e-b*d)) (2*(c*d-a*f)) := by
  apply Subtype.ext
  change _ * _ - _ * _ = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [elt] <;> ring

theorem add_elt (a b c d e f : ℂ) :
    elt a b c + elt d e f = elt (a+d) (b+e) (c+f) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [elt]
  ring

@[simp] theorem elt_zero : elt 0 0 0 = 0 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [elt]

private theorem ideal_of_diag (J : LieIdeal ℝ P) (h : elt 1 0 0 ∈ J) : J = ⊤ := by
  have upper (b : ℂ) : elt 0 b 0 ∈ J := by
    simpa [bracket,show -(2 * (-b / 2)) = b by ring] using J.lie_mem (x:=elt 0 (-b/2) 0) h
  have lower (c : ℂ) : elt 0 0 c ∈ J := by
    simpa [bracket,show 2 * (c / 2) = c by ring] using J.lie_mem (x:=elt 0 0 (c/2)) h
  have diag (a : ℂ) : elt a 0 0 ∈ J := by
    simpa [bracket] using J.lie_mem (x:=elt 0 0 (-a)) (upper 1)
  apply top_unique
  intro x _
  rw [← ext_entries x]
  simpa [add_elt] using J.add_mem (J.add_mem (diag (x.val 0 0)) (upper (x.val 0 1))) (lower (x.val 1 0))

private theorem ideal_of_upper (J : LieIdeal ℝ P) {b : ℂ} (hb : b ≠ 0)
    (h : elt 0 b 0 ∈ J) : J = ⊤ := by
  apply ideal_of_diag
  simpa [bracket,hb] using J.lie_mem (x:=elt 0 0 (-b⁻¹)) h

private theorem ideal_of_lower (J : LieIdeal ℝ P) {c : ℂ} (hc : c ≠ 0)
    (h : elt 0 0 c ∈ J) : J = ⊤ := by
  apply ideal_of_diag
  simpa [bracket,hc] using J.lie_mem (x:=elt 0 c⁻¹ 0) h

theorem simple : LieAlgebra.IsSimple ℝ P where
  eq_bot_or_eq_top J := by
    by_cases ht : J = ⊤
    · exact Or.inr ht
    left
    apply bot_unique
    intro x hx
    obtain ⟨a,b,c,rfl⟩ : ∃ a b c, elt a b c = x := ⟨_,_,_,ext_entries x⟩
    have u := J.lie_mem (x:=elt 0 1 0) (J.lie_mem (x:=elt 0 1 0) hx)
    have l := J.lie_mem (x:=elt 0 0 1) (J.lie_mem (x:=elt 0 0 1) hx)
    simp [bracket] at u l
    by_contra h
    by_cases hc : c = 0
    · subst c
      by_cases hb : b = 0
      · subst b
        by_cases ha : a = 0
        · subst a; simp at h
        · apply ht
          apply ideal_of_upper J (b:=2 * -a) (by simp [ha])
          simpa [bracket] using J.lie_mem (x:=elt 0 1 0) hx
      · apply ht
        exact ideal_of_lower J (by simp [hb]) l
    · apply ht
      exact ideal_of_upper J (by simp [hc]) u
  non_abelian h := by
    have eq := h.trivial (elt 0 1 0) (elt 0 0 1)
    rw [bracket] at eq
    have := congrArg (fun p : P => p.val 0 0) eq
    simp [elt] at this

-- A real basis, in the order H, E, F, iH, iE, iF.
def gen : Fin 6 → P := ![elt 1 0 0,elt 0 1 0,elt 0 0 1,
  elt Complex.I 0 0,elt 0 Complex.I 0,elt 0 0 Complex.I]

private theorem gen0 : gen 0 = elt 1 0 0 := rfl
private theorem gen1 : gen 1 = elt 0 1 0 := rfl
private theorem gen2 : gen 2 = elt 0 0 1 := rfl
private theorem gen3 : gen 3 = elt Complex.I 0 0 := rfl
private theorem gen4 : gen 4 = elt 0 Complex.I 0 := rfl
private theorem gen5 : gen 5 = elt 0 0 Complex.I := rfl

private theorem neg_elt (a b c : ℂ) : -elt a b c = elt (-a) (-b) (-c) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [elt]

private theorem smul_elt (r : ℝ) (a b c : ℂ) :
    r • elt a b c = elt (r*a) (r*b) (r*c) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [elt,Complex.real_smul]

private theorem expand (x : P) :
    x = (x.val 0 0).re • gen 0 + (x.val 0 1).re • gen 1 + (x.val 1 0).re • gen 2 +
        (x.val 0 0).im • gen 3 + (x.val 0 1).im • gen 4 + (x.val 1 0).im • gen 5 := by
  simp [gen,smul_elt,add_elt,ext_entries]

private def brackets : Matrix (Fin 6) (Fin 6) P := !![
  0, (gen 1 + gen 1), -(gen 2 + gen 2), 0, (gen 4 + gen 4), -(gen 5 + gen 5);
  -(gen 1 + gen 1), 0, gen 0, -(gen 4 + gen 4), 0, gen 3;
  (gen 2 + gen 2), -gen 0, 0, (gen 5 + gen 5), -gen 3, 0;
  0, (gen 4 + gen 4), -(gen 5 + gen 5), 0, -(gen 1 + gen 1), (gen 2 + gen 2);
  -(gen 4 + gen 4), 0, gen 3, (gen 1 + gen 1), 0, -gen 0;
  (gen 5 + gen 5), -gen 3, 0, -(gen 2 + gen 2), gen 0, 0]

private theorem gen_bracket (i j : Fin 6) : ⁅gen i,gen j⁆ = brackets i j := by
  fin_cases i <;> fin_cases j <;> change ⁅elt _ _ _,elt _ _ _⁆ = _
  all_goals
    norm_num [gen0,gen1,gen2,gen3,gen4,gen5,brackets,bracket,add_elt,neg_elt,Complex.I_mul_I] <;>
    congr 1 <;> ring

-- The paired tensors are the real and imaginary multiples of the split Casimir.
private def omega : P ⊗[ℝ] P :=
  (gen 0 ⊗ₜ[ℝ] gen 0 - gen 3 ⊗ₜ[ℝ] gen 3) +
  (2:ℝ) • ((gen 1 ⊗ₜ[ℝ] gen 2 - gen 4 ⊗ₜ[ℝ] gen 5) +
            (gen 2 ⊗ₜ[ℝ] gen 1 - gen 5 ⊗ₜ[ℝ] gen 4))

private def iOmega : P ⊗[ℝ] P :=
  (gen 3 ⊗ₜ[ℝ] gen 0 + gen 0 ⊗ₜ[ℝ] gen 3) +
  (2:ℝ) • ((gen 4 ⊗ₜ[ℝ] gen 2 + gen 1 ⊗ₜ[ℝ] gen 5) +
            (gen 5 ⊗ₜ[ℝ] gen 1 + gen 2 ⊗ₜ[ℝ] gen 4))

private theorem fixedOnGenerators (i : Fin 6) :
    ⁅gen i,omega⁆ = 0 ∧ ⁅gen i,iOmega⁆ = 0 := by
  fin_cases i <;> constructor <;>
    simp [omega,iOmega,lie_add,lie_sub,gen_bracket,brackets,
      TensorProduct.add_tmul,TensorProduct.tmul_add,TensorProduct.neg_tmul,TensorProduct.tmul_neg,two_smul] <;> abel

private theorem fixed (x : P) : ⁅x,omega⁆ = 0 ∧ ⁅x,iOmega⁆ = 0 := by
  rw [expand x]
  simp only [add_lie,smul_lie,fun i => (fixedOnGenerators i).1,
    fun i => (fixedOnGenerators i).2,smul_zero,add_zero,and_self]

private def entry : P →ₗ[ℝ] ℂ where
  toFun x := x.val 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem entry_apply (x : P) : entry x = x.val 0 0 := rfl

private def detect : (P ⊗[ℝ] P) →ₗ[ℝ] ℂ :=
  (LinearMap.mul' ℝ ℂ).comp (TensorProduct.map entry entry)

private theorem detected : detect omega = 2 ∧ detect iOmega = 2 * Complex.I := by
  norm_num [detect,omega,iOmega,gen0,gen1,gen2,gen3,gen4,gen5,entry_apply,elt,Complex.real_smul,Complex.I_mul_I]
  ring

private abbrev Q : LieSubmodule ℝ P A := ⊤
private abbrev trA := Matrix.traceLinearMap (Fin 2) ℝ ℂ
private def coeff : ℂ →ₗ[ℝ] (P ⊗[ℝ] P) where
  toFun z := z.re • omega + z.im • iOmega
  map_add' z w := by simp [add_smul]; abel
  map_smul' r z := by simp [Complex.real_smul,smul_add,smul_smul]

private theorem coeff_apply (z : ℂ) : coeff z = z.re • omega + z.im • iOmega := rfl

private theorem coeff_zero (z : ℂ) : coeff z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have eq := congrArg (fun t => detect t) h
    rw [coeff_apply,map_add,map_smul,map_smul,detected.1,detected.2,map_zero] at eq
    apply Complex.ext <;> first
      | have hr := congrArg Complex.re eq; simpa [Complex.real_smul] using hr
      | have hi := congrArg Complex.im eq; simpa [Complex.real_smul] using hi
  · rintro rfl; exact map_zero _

private def dA : A →ₗ[ℝ] (P ⊗[ℝ] P) := coeff.comp trA

private theorem trace_comm (x y : A) : Matrix.trace (x*y-y*x) = 0 := by
  rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]

private def delta : Q →ₗ⁅ℝ,P⁆ (P ⊗[ℝ] P) :=
  { dA.comp Q.toSubmodule.subtype with
    map_lie' := by
      intro x y
      change coeff (Matrix.trace (x.val * y.val - y.val * x.val)) = ⁅x,coeff (Matrix.trace y.val)⁆
      rw [trace_comm,map_zero,coeff_apply,lie_add,lie_smul,lie_smul,(fixed x).1,(fixed x).2]
      simp }

private theorem quotient_dim : 2 ≤ Module.finrank ℝ (Q.toSubmodule ⧸ P.toSubmodule.comap Q.toSubmodule.subtype) := by
  let t := trA.comp Q.toSubmodule.subtype
  have surj : Function.Surjective t := by
    intro z
    refine ⟨⟨!![z,0;0,0],by trivial⟩,?_⟩
    change Matrix.trace (!![z,0;0,0] : A) = z
    simp [Matrix.trace,Fin.sum_univ_two]
  change 2 ≤ Module.finrank ℝ (Q.toSubmodule ⧸ LinearMap.ker t)
  rw [(t.quotKerEquivOfSurjective surj).finrank_eq,Complex.finrank_real_complex]

private def inc : (P ⊗[ℝ] P) →ₗ[ℝ] (A ⊗[ℝ] A) :=
  TensorProduct.map P.toSubmodule.subtype P.toSubmodule.subtype

private def primitive (w : A) : A ⊗[ℝ] A := (1:A) ⊗ₜ[ℝ] w + w ⊗ₜ[ℝ] (1:A)

private def test : (A ⊗[ℝ] A) →ₗ[ℝ] ((A ⊗[ℝ] A) ⊗[ℝ] A) :=
  TensorProduct.map (inc.comp dA) LinearMap.id

private theorem vanishes (w : A) (t : P ⊗[ℝ] P) :
    test (inc t * primitive w - primitive w * inc t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have expand : inc (x ⊗ₜ[ℝ] y) * primitive w - primitive w * inc (x ⊗ₜ[ℝ] y) =
        (x.val*w-w*x.val) ⊗ₜ[ℝ] y.val + x.val ⊗ₜ[ℝ] (y.val*w-w*y.val) := by
      have val (a : P) : P.subtype a = a.val := rfl
      simp [inc,primitive,val,mul_add,add_mul,Algebra.TensorProduct.tmul_mul_tmul,
        TensorProduct.sub_tmul,TensorProduct.tmul_sub]
      abel
    rw [expand,map_add]
    have hx : Matrix.trace x.val = 0 := x.property
    simp [test,dA,hx,Matrix.trace_mul_comm x.val w]
  | add x y hx hy =>
    rw [map_add,add_mul,mul_add,add_sub_add_comm,map_add,hx,hy,add_zero]

theorem counterexample : ¬ (type_of% @OMA.S_mo_254825.main) := by
  intro claim
  let : LieAlgebra.IsSimple ℝ P := simple
  have kernel (q : Q) : delta q = 0 ↔ (q : A) ∈ P := coeff_zero (Matrix.trace q.val)
  obtain ⟨z,w,_,_,_,u,eq,ne⟩ := claim ℝ A P Q (fun _ _ => trivial) quotient_dim delta kernel
  apply ne
  have swap : primitive z.val * inc (delta w) - inc (delta w) * primitive z.val =
      -(inc (delta w) * primitive z.val - primitive z.val * inc (delta w)) := by abel
  change TensorProduct.map Q.toSubmodule.subtype LinearMap.id u =
    (inc (delta z) * primitive w.val - primitive w.val * inc (delta z)) +
    (primitive z.val * inc (delta w) - inc (delta w) * primitive z.val) at eq
  have e := congrArg (fun t => test t) eq
  rw [map_add,swap,map_neg,vanishes,vanishes] at e
  have zero : test (TensorProduct.map Q.toSubmodule.subtype LinearMap.id u) = 0 :=
    e.trans (show (0 : (A ⊗[ℝ] A) ⊗[ℝ] A) + -0 = 0 by
      rw [zero_add]
      exact (TensorProduct.Neg.aux ℝ).map_zero)
  change TensorProduct.map (inc.comp delta.toLinearMap) LinearMap.id u = 0
  refine Eq.trans ?_ zero
  clear zero e eq ne
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add,ha,hb]

end
end RealSpecialLinear

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254825.main) := RealSpecialLinear.counterexample
