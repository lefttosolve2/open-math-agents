import OMAStatements.S_mo_264738
noncomputable section
namespace OMA.S_mo_264738
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def monom (x : I → ℝ) (S : Finset I) := ∏ i ∈ S, x i

theorem lift_eq (x : I → ℝ) (v : Finset I → ℝ)
    (h : ∀ S j, j ∉ S → x j*v S = v (insert j S)) (S : Finset I) :
    v S = monom x S*v ∅ := by
  induction S using Finset.induction_on with
  | empty => simp [monom]
  | @insert j S hj ih => rw [←h S j hj,ih]; simp [monom,hj,mul_assoc]

theorem pencil (A : I → I → ℝ) (b c x : I → ℝ) :
    original A b c x ↔ (∀ i, x i ≠ 0) ∧
      ∃ v : Finset I → ℝ, v ≠ 0 ∧ kernelSystem A b c x v := by
  constructor
  · rintro ⟨hn,he⟩
    refine ⟨hn,monom x,fun h => ?_,?_,?_⟩
    · have h0 := congrFun h ∅; simpa [monom] using h0
    · intro S j hj; simp [monom,hj]
    · intro S i hi
      have hm : x i*monom x (S.erase i)=monom x S := by
        unfold monom; exact mul_prod_erase S x hi
      have hc : c i*monom x (S.erase i)=(c i/x i)*monom x S := by
        rw [←hm]; field_simp [hn i]
      rw [hc]
      simpa only [add_mul,Finset.sum_mul,mul_assoc,zero_mul] using congrArg (· * monom x S) (he i)
  · rintro ⟨hn,v,hv,hlift,hrel⟩
    have h0 : v ∅ ≠ 0 := by
      intro h; apply hv; funext S; simp [lift_eq x v hlift S,h]
    refine ⟨hn,fun i => ?_⟩
    have h := hrel {i} i (by simp)
    have hi := hlift ∅ i (by simp)
    simp only [insert_empty_eq] at hi
    simp only [erase_singleton,←hi] at h
    have hf : ((∑ j, A i j*x j)*x i + b i*x i + c i)*v ∅ = 0 := by
      simpa only [add_mul,Finset.sum_mul,mul_assoc] using h
    have hz := (mul_eq_zero.mp hf).resolve_right h0
    field_simp [hn i]
    linear_combination hz

theorem select_apply (S : Finset I) (v : Finset I → ℝ) :
    (∑ t, selectRow S t*v t) = v S := by classical simp [selectRow,ite_mul]

theorem rhs_apply (b c : I → ℝ) (S : Finset I) (v : Finset I → ℝ) (i : I) :
    (rhs b c S).mulVec v i = if i ∈ S then -(b i)*v S-c i*v (S.erase i) else v (insert i S) := by
  classical
  unfold Matrix.mulVec dotProduct rhs
  split_ifs with h
  · simp only [if_pos h,sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,select_apply]
  · simpa only [if_neg h] using select_apply (insert i S) v

theorem block_eq (A : I → I → ℝ) (b c x : I → ℝ) (v : Finset I → ℝ) :
    kernelSystem A b c x v ↔
      ∀ S, (block A S).mulVec (fun j => x j*v S) = (rhs b c S).mulVec v := by
  constructor
  · rintro ⟨out,inside⟩ S
    funext i; rw [rhs_apply]
    by_cases h : i∈S
    · rw [if_pos h]; change (∑ j, (block A S) i j*(x j*v S))=_
      simp only [block,if_pos h]; linarith [inside S i h]
    · rw [if_neg h]; change (∑ j, (block A S) i j*(x j*v S))=_
      simpa [block,h,Matrix.one_apply,ite_mul] using out S i h
  · intro H
    constructor
    · intro S j hj
      have he := congrFun (H S) j
      rw [rhs_apply,if_neg hj] at he
      simpa [Matrix.mulVec,dotProduct,block,hj,Matrix.one_apply,ite_mul] using he
    · intro S i hi
      have he := congrFun (H S) i
      rw [rhs_apply,if_pos hi] at he
      change (∑ j, (block A S) i j*(x j*v S))=_ at he
      simp only [block,if_pos hi] at he; linarith

theorem eigenSystem (A : I → I → ℝ) (b c x : I → ℝ)
    (hn : ∀ S, IsUnit (block A S).det) :
    original A b c x ↔ (∀ i, x i ≠ 0) ∧ ∃ v : Finset I → ℝ, v ≠ 0 ∧
      ∀ i, (operator A b c i).mulVec v=x i • v := by
  rw [pencil]; apply and_congr_right; intro _
  apply exists_congr; intro v; apply and_congr_right; intro _
  rw [block_eq]
  have fixed (i : I) (S : Finset I) : (operator A b c i).mulVec v S =
      ((block A S)⁻¹.mulVec ((rhs b c S).mulVec v)) i := by
    rw [Matrix.mulVec_mulVec]; rfl
  constructor
  · intro h i; funext S
    rw [fixed,←h S,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (hn S),Matrix.one_mulVec]
    rfl
  · intro h S
    have he : (block A S)⁻¹.mulVec ((rhs b c S).mulVec v) = fun i => x i*v S := by
      funext i; rw [←fixed]; exact congrFun (h i) S
    rw [←he,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (hn S),Matrix.one_mulVec]

theorem octic_exact (t : ℝ) : (∃ y z, rowCycle t y z) ↔ octic t=0 := by
  let u := t^2-3*t+1
  let w := t^4-2*t^3-2*t+1
  constructor
  · rintro ⟨y,z,ht,hy,hz,h1,h2,h3⟩
    field_simp [ht] at h1
    field_simp [hy] at h2
    field_simp [hz] at h3
    have hu : u = -(y*t) := by dsimp [u]; linarith
    have hu0 : u ≠ 0 := by rw [hu]; exact neg_ne_zero.mpr (mul_ne_zero hy ht)
    have hy' : y = -u/t := by field_simp; linarith
    rw [hy'] at h2
    field_simp [ht] at h2
    have hz' : z=w/(t*u) := by
      apply (eq_div_iff (mul_ne_zero ht hu0)).mpr
      dsimp [u,w] at *; linear_combination -h2
    rw [hz'] at h3
    field_simp [ht,hu0] at h3
    dsimp [u,w] at h3; unfold octic
    linear_combination h3
  · intro hp
    have id1 : w=u^2 + (4*t)*u + t^2 := by dsimp [u,w]; ring
    have id2 : octic t = w^2 + (t-5)*w*(t*u) + (t*u)^2 := by dsimp [octic,w,u]; ring
    have ht : t≠0 := by rintro rfl; norm_num [octic] at hp
    have hu : u≠0 := by
      intro h; rw [id2,h] at hp; simp at hp
      rw [id1,h] at hp; simp [ht] at hp
    have hw : w≠0 := by intro h; rw [id2,h] at hp; simp [ht,hu] at hp
    refine ⟨-u/t,w/(t*u),ht,div_ne_zero (neg_ne_zero.mpr hu) ht,div_ne_zero hw (mul_ne_zero ht hu),?_,?_,?_⟩
    · dsimp [u]; field_simp; ring
    · field_simp [ht,hu]; dsimp [u,w]; ring
    · field_simp [ht,hu,hw]
      dsimp [octic,u,w] at *; linear_combination hp

theorem example_exists : ∃ t ∈ Set.Icc (3/7:ℝ) (1/2), ∃ y z, rowCycle t y z := by
  have hf : Continuous octic := by unfold octic; fun_prop
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' (show (3/7:ℝ) ≤ 1/2 by norm_num)
    hf.continuousOn (show (0:ℝ) ∈ Set.Icc (octic (1/2)) (octic (3/7)) by
      constructor <;> norm_num [octic])
  exact ⟨t,ht,(octic_exact t).mpr hz⟩

end OMA.S_mo_264738

open OMA.S_mo_264738 in
theorem OMA.solution : type_of% @OMA.S_mo_264738.main := by
  exact ⟨fun _ _ _ => pencil, fun _ _ _ => eigenSystem, octic_exact, example_exists⟩
