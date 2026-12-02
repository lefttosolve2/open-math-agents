import OMAStatements.S_mo_62145
open OMA.S_mo_62145

namespace OddQT
noncomputable def eps (b : ℤ) : ℂ := if Even b then 1 else -1

theorem eps_add (b d : ℤ) : eps (b+d) = eps b * eps d := by
  simp only [eps, Int.even_add]
  split_ifs <;> simp_all

theorem eps_neg (b : ℤ) : eps (-b) = eps b := by simp [eps]

noncomputable def val (A : Operator) := eval (fun _ b _ => eps b) A
noncomputable def deriv (A : Operator) := eval (fun _ b a => eps b * (a:ℂ)) A

@[simp] theorem eval_nil (w : Test) : eval w [] = 0 := rfl
@[simp] theorem eval_cons (w : Test) (x : Term) (A : Operator) :
    eval w (x::A) = x.c*w x.h x.b x.a + eval w A := rfl
@[simp] theorem eval_append (w : Test) (A B : Operator) :
    eval w (A++B)=eval w A+eval w B := by simp [eval]
theorem eval_congr (w v : Test) (A : Operator)
    (H : ∀ x ∈ A, w x.h x.b x.a = v x.h x.b x.a) : eval w A=eval v A := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    simp only [eval_cons]
    rw [H x (by simp),ih (fun y hy => H y (by simp [hy]))]

theorem val_twist (x : Term) (B : Operator) :
    val (B.map (twist x)) = x.c*eps x.b*val B := by
  induction B with
  | nil => simp [val]
  | cons y ys ih =>
    simp only [List.map_cons,val,eval_cons,twist,eps_add] at ih ⊢
    rw [ih]; ring

theorem deriv_twist (x : Term) (B : Operator) :
    deriv (B.map (twist x)) = x.c*eps x.b*((x.a:ℂ)*val B + deriv B) := by
  induction B with
  | nil => simp [val,deriv]
  | cons y ys ih =>
    simp only [List.map_cons,val,deriv,eval_cons,twist,eps_add,Int.cast_add] at ih ⊢
    rw [ih]; ring

theorem left_zero (A B : Operator) (hv : val B=0) (hd : deriv B=0) :
    deriv (prod A B)=0 := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    change eval _ (B.map (twist x) ++ prod xs B)=0
    rw [eval_append]
    change deriv (B.map (twist x))+deriv (prod xs B)=0
    rw [deriv_twist,hv,hd,ih]; ring

theorem deriv_flip (A : Operator) : deriv (flip A) = -deriv A := by
  induction A with
  | nil => simp [deriv,OMA.S_mo_62145.flip]
  | cons x xs ih =>
    change x.c*(eps (-x.b)*((-x.a:ℤ):ℂ))+deriv (flip xs)= -(x.c*(eps x.b*(x.a:ℂ))+deriv xs)
    rw [eps_neg,Int.cast_neg,ih]; ring

theorem bound (A : Operator) : ∃ N : ℤ, 0<N ∧
    ∀ x ∈ A, -N<x.h ∧ x.h<N ∧ -N<x.a := by
  induction A with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons y ys ih =>
    obtain ⟨N,hN,hy⟩ := ih
    refine ⟨max N (max (-y.h) (max y.h (-y.a))) + 1, by omega, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := hy x hx; omega

theorem val_ann (A : Operator) (ha : Annihilates sgn A) : val A=0 := by
  obtain ⟨N,hN,h⟩ := bound A
  have he := ha (2*N) (fun k => eps ((k+N)/(2*N)))
  unfold val
  refine (eval_congr _ _ A ?_).trans he
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := h x hx
  have div0 : (x.h+N)/(2*N)=0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have divb : (x.h+x.b*(2*N)+N)/(2*N)=x.b := by
    rw [show x.h+x.b*(2*N)+N = (x.h+N)+x.b*(2*N) by ring,
      Int.add_mul_ediv_right _ _ (by omega : 2*N ≠ 0),div0,zero_add]
  simp [divb,sgn,show 2*N+x.a>0 by omega]

theorem span_zero (P : Operator) (hp : InSymSpan sgn P) : deriv P=0 := by
  obtain ⟨ps,hs,hP⟩ := hp
  rw [show deriv P = deriv (ps.flatMap fun p => prod p.1 p.2) from hP _]
  clear hP
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hsym,ha⟩ := hs p (by simp)
    have d := hsym (fun _ b a => eps b * (a:ℂ))
    change deriv (flip p.2) = deriv p.2 at d
    rw [deriv_flip] at d
    have dz : deriv p.2=0 := by linear_combination -d/2
    have hz := left_zero p.1 p.2 (val_ann _ ha) dz
    change eval _ (prod p.1 p.2 ++ _) = 0
    rw [eval_append]
    change deriv (prod p.1 p.2) + deriv (ps.flatMap fun q => prod q.1 q.2)=0
    rw [hz,ih (fun q hq => hs q (by simp [hq])),add_zero]

theorem witness_ann : Annihilates sgn witness := by
  intro i v
  by_cases h0 : i=0
  · subst i; norm_num [witness,eval,sgn]
  by_cases hn : i = -1
  · subst i; norm_num [witness,eval,sgn]
  have eq : sgn (i+1)=sgn i := by unfold sgn; split_ifs <;> first | rfl | omega
  simp [witness,eval,eq]

theorem witness_deriv : deriv witness=4 := by norm_num [witness,deriv,eval,eps]

theorem main : (∀ i, sgn i = -sgn (-i)) ∧ Annihilates sgn witness ∧
    ¬InSymSpan sgn witness := by
  refine ⟨?_,witness_ann,fun h => ?_⟩
  · intro i; unfold sgn; split_ifs <;> norm_num <;> omega
  · have h0 := span_zero witness h
    rw [witness_deriv] at h0
    norm_num at h0

end OddQT

theorem OMA.solution : type_of% @OMA.S_mo_62145.main := OddQT.main
