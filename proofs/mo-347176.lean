import OMAStatements.S_mo_347176
import Mathlib
open OMA.S_mo_347176
namespace MO347
abbrev E := EuclideanSpace ℝ (Fin 6)
noncomputable def L : (Fin 2 → ℝ) →ₗ[ℝ] E where
  toFun u := !₂[u 0,u 1,2*u 0,2*u 1,3*u 0,3*u 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by ext i; fin_cases i <;> simp <;> ring
private theorem injL : Function.Injective L := by
  intro u v h
  funext i
  fin_cases i
  · exact congrArg (fun w : E => w 0) h
  · exact congrArg (fun w : E => w 1) h
noncomputable def p : Fin 4 → E := ![!₂[1,0,0,0,0,0], !₂[0,0,1,0,0,0], !₂[0,0,0,0,1,0], !₂[1,0,1,0,1,0]]
noncomputable def q : Fin 4 → E := ![!₂[0,1,0,0,0,0], !₂[0,0,0,1,0,0], !₂[0,0,0,0,0,1], !₂[0,1,0,1,0,1]]
private theorem gen (i : Fin 4) : p i ∈ planes i ∧ q i ∈ planes i := by
  have h : planes i = Submodule.span ℝ {p i, q i} := by fin_cases i <;> rfl
  rw [h]; constructor <;> apply Submodule.subset_span <;> simp
private theorem pq (x : E) (i : Fin 4) (hp : inner ℝ (p i) x = 0) (hq : inner ℝ (q i) x = 0) :
    ![x 0,x 2,x 4,x 0+x 2+x 4] i = 0 ∧ ![x 1,x 3,x 5,x 1+x 3+x 5] i = 0 := by
  fin_cases i <;> simp_all [p,q,PiLp.inner_apply,Fin.sum_univ_succ,add_assoc]
private theorem lk (x : E) (h : ∀ u, inner ℝ (L u) x = 0) :
    x 0+2*x 2+3*x 4 = 0 ∧ x 1+2*x 3+3*x 5 = 0 := by
  have h₁ := h ![1,0]; have h₂ := h ![0,1]
  simp [L, PiLp.inner_apply, Fin.sum_univ_succ] at h₁ h₂
  constructor <;> linarith
private theorem aux (i j : Fin 4) (hne : i ≠ j) (v w t : ℝ) (hh : v+2*w+3*t=0) (hi : ![v,w,t,v+w+t] i = 0) (hj : ![v,w,t,v+w+t] j = 0) : v=0 ∧ w=0 ∧ t=0 := by
  fin_cases i <;> fin_cases j <;> simp at hi hj hne <;> (repeat' constructor) <;> linarith
private theorem span_all (i j : Fin 4) (hne : i ≠ j) : planes i ⊔ planes j ⊔ L.range = ⊤ := by
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro x hx
  have h := (Submodule.mem_orthogonal _ _).mp hx
  obtain ⟨a,b⟩ := lk x (fun u => h _ (Submodule.mem_sup_right (show L u ∈ L.range from ⟨u,rfl⟩)))
  obtain ⟨c,d⟩ := pq x i (h _ (Submodule.mem_sup_left (Submodule.mem_sup_left (gen i).1))) (h _ (Submodule.mem_sup_left (Submodule.mem_sup_left (gen i).2)))
  obtain ⟨e,f⟩ := pq x j (h _ (Submodule.mem_sup_left (Submodule.mem_sup_right (gen j).1))) (h _ (Submodule.mem_sup_left (Submodule.mem_sup_right (gen j).2)))
  change x = 0
  obtain ⟨h0,h2,h4⟩ := aux i j hne _ _ _ a c e
  obtain ⟨h1,h3,h5⟩ := aux i j hne _ _ _ b d f
  ext k; fin_cases k <;> assumption
end MO347
open MO347
theorem OMA.solution : type_of% @OMA.S_mo_347176.main := by
  refine ⟨fun _ => 0,fun _ => 0,L.rangeᗮ,differentiable_const _,differentiable_const _,?_,?_,?_⟩
  · have h := L.range.finrank_add_finrank_orthogonal
    rw [LinearMap.finrank_range_of_inj injL] at h
    simp [E] at h
    omega
  · rw [Submodule.orthogonal_orthogonal]; exact span_all
  · intro z
    simp only [Complex.exp_zero, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero]
    intro hz
    have hh := (lk _ (fun u => (Submodule.mem_orthogonal L.range _).mp hz _ ⟨u,rfl⟩)).1
    change (1:ℝ)+2*(-1)+3*1 = 0 at hh
    norm_num at hh
