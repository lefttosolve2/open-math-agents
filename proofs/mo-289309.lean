import OMAStatements.S_mo_289309
import Mathlib

namespace OMA.Monomial289309

abbrev F := ZMod 2
def A := Fin 16 → F
instance : AddCommGroup A := inferInstanceAs (AddCommGroup (Fin 16 → F))
instance : Module F A := inferInstanceAs (Module F (Fin 16 → F))
instance : FiniteDimensional F A := inferInstanceAs (FiniteDimensional F (Fin 16 → F))
instance : Nontrivial A := inferInstanceAs (Nontrivial (Fin 16 → F))
def e (j : Fin 16) : A := fun i => if i = j then 1 else 0

/- The basis consists of the factors of xyxyyx, ordered by length and then
lexicographically. Products are concatenations, with all other words zero. -/
def prod (a b : A) : A :=
  ![a 0 * b 0,
    a 0 * b 1 + a 1 * b 0,
    a 0 * b 2 + a 2 * b 0,
    a 0 * b 3 + a 1 * b 2 + a 3 * b 0,
    a 0 * b 4 + a 2 * b 1 + a 4 * b 0,
    a 0 * b 5 + a 2 * b 2 + a 5 * b 0,
    a 0 * b 6 + a 1 * b 4 + a 3 * b 1 + a 6 * b 0,
    a 0 * b 7 + a 1 * b 5 + a 3 * b 2 + a 7 * b 0,
    a 0 * b 8 + a 2 * b 3 + a 4 * b 2 + a 8 * b 0,
    a 0 * b 9 + a 2 * b 4 + a 5 * b 1 + a 9 * b 0,
    a 0 * b 10 + a 1 * b 8 + a 3 * b 3 + a 6 * b 2 + a 10 * b 0,
    a 0 * b 11 + a 1 * b 9 + a 3 * b 4 + a 7 * b 1 + a 11 * b 0,
    a 0 * b 12 + a 2 * b 7 + a 4 * b 5 + a 8 * b 2 + a 12 * b 0,
    a 0 * b 13 + a 1 * b 12 + a 3 * b 7 + a 6 * b 5 + a 10 * b 2 + a 13 * b 0,
    a 0 * b 14 + a 2 * b 11 + a 4 * b 9 + a 8 * b 4 + a 12 * b 1 + a 14 * b 0,
    a 0 * b 15 + a 1 * b 14 + a 3 * b 11 + a 6 * b 9 + a 10 * b 4 + a 13 * b 1 + a 15 * b 0]

@[simp] private theorem prod_0 (a b : A) : prod a b 0 = a 0 * b 0 := rfl
@[simp] private theorem prod_1 (a b : A) : prod a b 1 = a 0 * b 1 + a 1 * b 0 := rfl
@[simp] private theorem prod_2 (a b : A) : prod a b 2 = a 0 * b 2 + a 2 * b 0 := rfl
@[simp] private theorem prod_3 (a b : A) : prod a b 3 = a 0 * b 3 + a 1 * b 2 + a 3 * b 0 := rfl
@[simp] private theorem prod_4 (a b : A) : prod a b 4 = a 0 * b 4 + a 2 * b 1 + a 4 * b 0 := rfl
@[simp] private theorem prod_5 (a b : A) : prod a b 5 = a 0 * b 5 + a 2 * b 2 + a 5 * b 0 := rfl
@[simp] private theorem prod_6 (a b : A) : prod a b 6 = a 0 * b 6 + a 1 * b 4 + a 3 * b 1 + a 6 * b 0 := rfl
@[simp] private theorem prod_7 (a b : A) : prod a b 7 = a 0 * b 7 + a 1 * b 5 + a 3 * b 2 + a 7 * b 0 := rfl
@[simp] private theorem prod_8 (a b : A) : prod a b 8 = a 0 * b 8 + a 2 * b 3 + a 4 * b 2 + a 8 * b 0 := rfl
@[simp] private theorem prod_9 (a b : A) : prod a b 9 = a 0 * b 9 + a 2 * b 4 + a 5 * b 1 + a 9 * b 0 := rfl
@[simp] private theorem prod_10 (a b : A) : prod a b 10 = a 0 * b 10 + a 1 * b 8 + a 3 * b 3 + a 6 * b 2 + a 10 * b 0 := rfl
@[simp] private theorem prod_11 (a b : A) : prod a b 11 = a 0 * b 11 + a 1 * b 9 + a 3 * b 4 + a 7 * b 1 + a 11 * b 0 := rfl
@[simp] private theorem prod_12 (a b : A) : prod a b 12 = a 0 * b 12 + a 2 * b 7 + a 4 * b 5 + a 8 * b 2 + a 12 * b 0 := rfl
@[simp] private theorem prod_13 (a b : A) : prod a b 13 = a 0 * b 13 + a 1 * b 12 + a 3 * b 7 + a 6 * b 5 + a 10 * b 2 + a 13 * b 0 := rfl
@[simp] private theorem prod_14 (a b : A) : prod a b 14 = a 0 * b 14 + a 2 * b 11 + a 4 * b 9 + a 8 * b 4 + a 12 * b 1 + a 14 * b 0 := rfl
@[simp] private theorem prod_15 (a b : A) : prod a b 15 = a 0 * b 15 + a 1 * b 14 + a 3 * b 11 + a 6 * b 9 + a 10 * b 4 + a 13 * b 1 + a 15 * b 0 := rfl
private theorem ext {a b : A} (h : ∀ i, a i = b i) : a = b := funext h
@[simp] private theorem add_apply (a b : A) (i : Fin 16) : (a+b) i = a i + b i := rfl
@[simp] private theorem zero_apply (i : Fin 16) : (0 : A) i = 0 := rfl
@[simp] private theorem smul_apply (c : F) (a : A) (i : Fin 16) : (c • a) i = c * a i := rfl
set_option maxHeartbeats 4000000 in
instance : Ring A where
  mul := prod
  one := e 0
  mul_assoc a b c := by change prod (prod a b) c = prod a (prod b c); apply ext; intro i; fin_cases i <;> simp  <;> ring
  one_mul a := by change prod (e 0) a = a; apply ext; intro i; fin_cases i <;> simp [e]
  mul_one a := by change prod a (e 0) = a; apply ext; intro i; fin_cases i <;> simp [e]
  left_distrib a b c := by change prod a (b+c) = prod a b + prod a c; apply ext; intro i; change prod a (b+c) i = prod a b i + prod a c i; fin_cases i <;> simp  <;> ring
  right_distrib a b c := by change prod (a+b) c = prod a c + prod b c; apply ext; intro i; change prod (a+b) c i = prod a c i + prod b c i; fin_cases i <;> simp  <;> ring
  zero_mul a := by change prod 0 a = 0; apply ext; intro i; fin_cases i <;> simp 
  mul_zero a := by change prod a 0 = 0; apply ext; intro i; fin_cases i <;> simp 
  neg_add_cancel := neg_add_cancel
  __ := (inferInstance : AddCommGroup A)

@[simp] private theorem mul_apply (a b : A) (i : Fin 16) : (a*b) i = prod a b i := rfl
@[simp] private theorem one_apply (i : Fin 16) : (1 : A) i = e 0 i := rfl
set_option maxHeartbeats 4000000 in
instance : Algebra F A := Algebra.ofModule
  (by intro r a b; apply ext; intro i; fin_cases i <;> simp  <;> ring)
  (by intro r a b; apply ext; intro i; fin_cases i <;> simp  <;> ring)

set_option maxHeartbeats 4000000 in
private theorem nil (a : A) (h : a 0 = 0) : IsNilpotent a := by
  use 8
  let b := a * a
  let c := b * b
  have hb0 : b 0 = 0 := by simp [b,h]
  have hb1 : b 1 = 0 := by simp [b,h]
  have hb2 : b 2 = 0 := by simp [b,h]
  have hc0 : c 0 = 0 := by simp [c,hb0,hb1,hb2]
  have hc1 : c 1 = 0 := by simp [c,hb0,hb1,hb2]
  have hc2 : c 2 = 0 := by simp [c,hb0,hb1,hb2]
  have hc3 : c 3 = 0 := by simp [c,hb0,hb1,hb2]
  have hc4 : c 4 = 0 := by simp [c,hb0,hb1,hb2]
  have hc5 : c 5 = 0 := by simp [c,hb0,hb1,hb2]
  have hc6 : c 6 = 0 := by simp [c,hb0,hb1,hb2]
  have hc7 : c 7 = 0 := by simp [c,hb0,hb1,hb2]
  have hc8 : c 8 = 0 := by simp [c,hb0,hb1,hb2]
  have hc9 : c 9 = 0 := by simp [c,hb0,hb1,hb2]
  have hc : c*c = 0 := by
    apply ext; intro i; fin_cases i <;> simp [hc0,hc1,hc2,hc3,hc4,hc5,hc6,hc7,hc8,hc9]
  convert hc using 1 <;> simp [c,b,pow_succ,mul_assoc]

private theorem bit (z : F) : z = 0 ∨ z = 1 := (by decide : ∀ x : F, x = 0 ∨ x = 1) z
private theorem unit_of (a : A) (h : a 0 = 1) : IsUnit a := by
  have hz : (a - 1) 0 = 0 := by change a 0 - e 0 0 = 0; simp [h,e]
  simpa using (nil _ hz).isUnit_one_add
instance : IsLocalRing A where
  isUnit_or_isUnit_of_add_one {a b} hab := by
    rcases bit (a 0) with ha|ha
    · right; apply unit_of; simpa [ha,e] using congrFun hab 0
    · exact Or.inl (unit_of a ha)

private def aug : A →+* F where
  toFun a := a 0
  map_one' := by rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := by simp 

instance : Module A F := Module.compHom F aug
private theorem acts (a : A) (s : F) : a • s = a 0 * s := rfl

private theorem simple : IsSimpleModule A F := by
  have hs : ∀ P : Submodule A F, P = ⊥ ∨ P = ⊤ := by
    intro P
    by_cases h : (1 : F) ∈ P
    · right; apply top_unique; intro z _; rcases bit z with rfl | rfl
      · exact P.zero_mem
      · exact h
    · left; apply bot_unique; intro z hz; rcases bit z with rfl | rfl
      · exact Submodule.zero_mem _
      · exact False.elim (h hz)
  letI : IsSimpleOrder (Submodule A F) := { eq_bot_or_eq_top := hs }
  exact {}

private def form (j : Fin 16) (hj : ∀ a : A, a * e j = a 0 • e j) : F →ₗ[A] A where
  toFun s := s • e j
  map_add' _ _ := add_smul _ _ _
  map_smul' a s := by
    change (a 0 * s) • e j = a * (s • e j)
    rw [Algebra.mul_smul_comm, hj, smul_smul, mul_comm]

private def base : F →ₗ[A] A := form 6 (by
  intro a; apply ext; intro i; fin_cases i <;> simp [e])

private def lastForm : F →ₗ[A] A := form 15 (by
  intro a; apply ext; intro i; fin_cases i <;> simp [e])

private theorem at_one (f g : F →ₗ[A] A) (h : f 1 = g 1) : f = g := by
  apply LinearMap.ext; intro s; rcases bit s with rfl|rfl
  · simp
  · exact h

private theorem noninj : ¬ Module.Injective A A := by
  intro h
  have hinj : Function.Injective lastForm := by
    intro a b hab
    have hh := congrFun hab 15
    simpa [lastForm,form,e] using hh
  obtain ⟨g,hg⟩ := h.out lastForm hinj base
  have he : g (e 15) = e 6 := by simpa [lastForm,form,base] using hg 1
  have hv := g.map_smul (e 15) (1 : A)
  change g (e 15 * 1) = e 15 * g 1 at hv
  rw [mul_one,he] at hv
  have hh := congrFun hv 6
  simpa [e] using hh

private def cofactor (z : A) : A :=
  ![z 6, 0, z 10, 0, 0, z 13, 0, 0, 0, z 15, 0, 0, 0, 0, 0, 0]

@[simp] private theorem cofactor_0 (z : A) : cofactor z 0 = z 6 := rfl
@[simp] private theorem cofactor_1 (z : A) : cofactor z 1 = 0 := rfl
@[simp] private theorem cofactor_2 (z : A) : cofactor z 2 = z 10 := rfl
@[simp] private theorem cofactor_3 (z : A) : cofactor z 3 = 0 := rfl
@[simp] private theorem cofactor_4 (z : A) : cofactor z 4 = 0 := rfl
@[simp] private theorem cofactor_5 (z : A) : cofactor z 5 = z 13 := rfl
@[simp] private theorem cofactor_6 (z : A) : cofactor z 6 = 0 := rfl
@[simp] private theorem cofactor_7 (z : A) : cofactor z 7 = 0 := rfl
@[simp] private theorem cofactor_8 (z : A) : cofactor z 8 = 0 := rfl
@[simp] private theorem cofactor_9 (z : A) : cofactor z 9 = z 15 := rfl
@[simp] private theorem cofactor_10 (z : A) : cofactor z 10 = 0 := rfl
@[simp] private theorem cofactor_11 (z : A) : cofactor z 11 = 0 := rfl
@[simp] private theorem cofactor_12 (z : A) : cofactor z 12 = 0 := rfl
@[simp] private theorem cofactor_13 (z : A) : cofactor z 13 = 0 := rfl
@[simp] private theorem cofactor_14 (z : A) : cofactor z 14 = 0 := rfl
@[simp] private theorem cofactor_15 (z : A) : cofactor z 15 = 0 := rfl
set_option maxHeartbeats 4000000 in
private theorem dual_gen (f : F →ₗ[A] A) : f = MulOpposite.op (cofactor (f 1)) • base := by
  apply at_one
  let z := f 1
  have kill (j : Fin 16) (hj : j ≠ 0) : e j * z = 0 := by
    have h := f.map_smul (e j) (1 : F)
    change f (e j 0 * 1) = e j * z at h
    simpa [e,Ne.symm hj] using h.symm
  have hz0 : z 0 = 0 := by simpa [e] using congrFun (kill 1 (by decide)) 1
  have hz1 : z 1 = 0 := by simpa [e] using congrFun (kill 2 (by decide)) 4
  have hz2 : z 2 = 0 := by simpa [e] using congrFun (kill 1 (by decide)) 3
  have hz3 : z 3 = 0 := by simpa [e] using congrFun (kill 2 (by decide)) 8
  have hz4 : z 4 = 0 := by simpa [e] using congrFun (kill 1 (by decide)) 6
  have hz5 : z 5 = 0 := by simpa [e] using congrFun (kill 1 (by decide)) 7
  have hz7 : z 7 = 0 := by simpa [e] using congrFun (kill 2 (by decide)) 12
  have hz8 : z 8 = 0 := by simpa [e] using congrFun (kill 1 (by decide)) 10
  have hz9 : z 9 = 0 := by simpa [e] using congrFun (kill 1 (by decide)) 11
  have hz11 : z 11 = 0 := by simpa [e] using congrFun (kill 2 (by decide)) 14
  have hz12 : z 12 = 0 := by simpa [e] using congrFun (kill 1 (by decide)) 13
  have hz14 : z 14 = 0 := by simpa [e] using congrFun (kill 1 (by decide)) 15
  change z = ((1 : F) • e 6) * cofactor z
  rw [one_smul]
  apply ext; intro i; fin_cases i <;> simp [e,hz0,hz1,hz2,hz3,hz4,hz5,hz7,hz8,hz9,hz11,hz12,hz14]
private def transfer (z : A) : A := e 4 * cofactor z

set_option maxHeartbeats 4000000 in
private def generator : (F →ₗ[A] A) →ₗ[Aᵐᵒᵖ] A where
  toFun f := transfer (f 1)
  map_add' f g := by apply ext; intro i; fin_cases i <;> simp [transfer,e]
  map_smul' a f := by
    obtain ⟨b,rfl⟩ := MulOpposite.op_surjective a
    change transfer (f 1 * b) = transfer (f 1) * b
    have he := congrArg (fun t : F →ₗ[A] A => t 1) (dual_gen f)
    change f 1 = ((1 : F) • e 6) * cofactor (f 1) at he
    rw [one_smul] at he
    generalize hc : cofactor (f 1) = c at he
    rw [he]
    apply ext; intro i; fin_cases i <;> simp [transfer,e]

private theorem gen_eval : generator base = e 4 := by
  change transfer ((1:F) • e 6) = e 4
  apply ext; intro i; fin_cases i <;> simp [transfer,e]

private def leftFactor (z : A) : A :=
  ![z 4, z 6, z 9, z 11, 0, 0, 0, 0, z 14, 0, z 15, 0, 0, 0, 0, 0]

@[simp] private theorem leftFactor_0 (z : A) : leftFactor z 0 = z 4 := rfl
@[simp] private theorem leftFactor_1 (z : A) : leftFactor z 1 = z 6 := rfl
@[simp] private theorem leftFactor_2 (z : A) : leftFactor z 2 = z 9 := rfl
@[simp] private theorem leftFactor_3 (z : A) : leftFactor z 3 = z 11 := rfl
@[simp] private theorem leftFactor_4 (z : A) : leftFactor z 4 = 0 := rfl
@[simp] private theorem leftFactor_5 (z : A) : leftFactor z 5 = 0 := rfl
@[simp] private theorem leftFactor_6 (z : A) : leftFactor z 6 = 0 := rfl
@[simp] private theorem leftFactor_7 (z : A) : leftFactor z 7 = 0 := rfl
@[simp] private theorem leftFactor_8 (z : A) : leftFactor z 8 = z 14 := rfl
@[simp] private theorem leftFactor_9 (z : A) : leftFactor z 9 = 0 := rfl
@[simp] private theorem leftFactor_10 (z : A) : leftFactor z 10 = z 15 := rfl
@[simp] private theorem leftFactor_11 (z : A) : leftFactor z 11 = 0 := rfl
@[simp] private theorem leftFactor_12 (z : A) : leftFactor z 12 = 0 := rfl
@[simp] private theorem leftFactor_13 (z : A) : leftFactor z 13 = 0 := rfl
@[simp] private theorem leftFactor_14 (z : A) : leftFactor z 14 = 0 := rfl
@[simp] private theorem leftFactor_15 (z : A) : leftFactor z 15 = 0 := rfl
set_option maxHeartbeats 4000000 in
private theorem cyclic (g : (F →ₗ[A] A) →ₗ[Aᵐᵒᵖ] A) :
    ∃ a : A, g = a • generator := by
  let z := g base
  have kill (j : Fin 16) (hj : e 6 * e j = 0) : z * e j = 0 := by
    have hv : MulOpposite.op (e j) • base = 0 := by
      apply at_one; change ((1 : F) • e 6) * e j = 0; simpa using hj
    have he := g.map_smul (MulOpposite.op (e j)) base
    rw [hv, map_zero] at he
    exact he.symm
  have hz0 : z 0 = 0 := by
    have he : e 6 * e 1 = 0 := by apply ext; intro i; fin_cases i <;> simp [e]
    simpa [e] using congrFun (kill 1 he) 1
  have hz1 : z 1 = 0 := by
    have he : e 6 * e 4 = 0 := by apply ext; intro i; fin_cases i <;> simp [e]
    simpa [e] using congrFun (kill 4 he) 6
  have hz2 : z 2 = 0 := by
    have he : e 6 * e 1 = 0 := by apply ext; intro i; fin_cases i <;> simp [e]
    simpa [e] using congrFun (kill 1 he) 4
  have hz3 : z 3 = 0 := by
    have he : e 6 * e 1 = 0 := by apply ext; intro i; fin_cases i <;> simp [e]
    simpa [e] using congrFun (kill 1 he) 6
  have hz5 : z 5 = 0 := by
    have he : e 6 * e 1 = 0 := by apply ext; intro i; fin_cases i <;> simp [e]
    simpa [e] using congrFun (kill 1 he) 9
  have hz7 : z 7 = 0 := by
    have he : e 6 * e 1 = 0 := by apply ext; intro i; fin_cases i <;> simp [e]
    simpa [e] using congrFun (kill 1 he) 11
  have hz8 : z 8 = 0 := by
    have he : e 6 * e 4 = 0 := by apply ext; intro i; fin_cases i <;> simp [e]
    simpa [e] using congrFun (kill 4 he) 14
  have hz10 : z 10 = 0 := by
    have he : e 6 * e 4 = 0 := by apply ext; intro i; fin_cases i <;> simp [e]
    simpa [e] using congrFun (kill 4 he) 15
  have hz12 : z 12 = 0 := by
    have he : e 6 * e 1 = 0 := by apply ext; intro i; fin_cases i <;> simp [e]
    simpa [e] using congrFun (kill 1 he) 14
  have hz13 : z 13 = 0 := by
    have he : e 6 * e 1 = 0 := by apply ext; intro i; fin_cases i <;> simp [e]
    simpa [e] using congrFun (kill 1 he) 15
  have hp : z = leftFactor z * e 4 := by
    apply ext; intro i; fin_cases i <;> simp [e,hz0,hz1,hz2,hz3,hz5,hz7,hz8,hz10,hz12,hz13]
  use leftFactor z
  apply LinearMap.ext; intro f
  conv_lhs => rw [dual_gen f]
  conv_rhs => arg 2; rw [dual_gen f]
  simp only [map_smul]
  congr 1

private theorem gennz : generator ≠ 0 := by
  intro h
  have he := gen_eval
  rw [h] at he
  have hv := congrFun he 4
  simpa [e] using hv

end OMA.Monomial289309


open OMA.Monomial289309 in
theorem OMA.solution : type_of% @OMA.S_mo_289309.main := by
  refine ⟨F,A,F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,noninj,simple,⟨generator,0,gennz⟩,?_⟩
  intro P Q h
  have hm : generator ∈ P ⊔ Q := by rw [h.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨a,rfl⟩ := cyclic p
  obtain ⟨b,rfl⟩ := cyclic q
  have hv := congrArg (fun f : OMA.S_mo_289309.DD A F => f base 4) he
  change ((a * generator base) + (b * generator base)) 4 = generator base 4 at hv
  simp [gen_eval,e] at hv
  have full (T : Submodule A (OMA.S_mo_289309.DD A F)) (c : A)
      (hc : c 0 = 1) (ht : c • generator ∈ T) : T = ⊤ := by
    obtain ⟨u,hu⟩ := unit_of c hc
    rw [← hu] at ht
    have hg := T.smul_mem (↑u⁻¹ : A) ht
    rw [smul_smul,Units.inv_mul,one_smul] at hg
    apply top_unique; intro f _
    obtain ⟨d,rfl⟩ := cyclic f
    exact T.smul_mem d hg
  rcases bit (a 0) with ha|ha
  · have hb : b 0 = 1 := by simpa [ha] using hv
    have hh := h.inf_eq_bot
    left
    simpa [full Q b hb hq] using hh
  · have hh := h.inf_eq_bot
    right
    simpa [full P a ha hp] using hh
