import OMAStatements.S_mo_288103
import Mathlib

open OMA.S_mo_288103
open scoped RealInnerProductSpace
namespace LensExample
private abbrev V := E 3
private abbrev U := V ≃ₗᵢ[ℝ] V
private def v (a b c d : ℝ) : V := WithLp.toLp 2 ![a,b,c,d]
private theorem proj0 (a b c d : ℝ) : v a b c d 0 = a := rfl
private theorem proj1 (a b c d : ℝ) : v a b c d 1 = b := rfl
private theorem proj2 (a b c d : ℝ) : v a b c d 2 = c := rfl
private theorem proj3 (a b c d : ℝ) : v a b c d 3 = d := rfl
private theorem ns (x : V) : ‖x‖^2 = x 0^2+x 1^2+x 2^2+x 3^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Fin.sum_univ_four _
private theorem dot (x y : V) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2+x 3*y 3 := by
  rw [PiLp.inner_apply]; simp only [Real.inner_apply]; exact Fin.sum_univ_four _
private noncomputable def T : U where
  toFun x := v (-x 3) (x 0) (x 1) (x 2)
  invFun x := v (x 1) (x 2) (x 3) (-x 0)
  left_inv x := by ext i; fin_cases i <;> first | rfl | exact neg_neg _
  right_inv x := by ext i; fin_cases i <;> first | rfl | exact neg_neg _
  map_add' x y := by ext i; fin_cases i <;> first | rfl | exact neg_add _ _
  map_smul' s x := by ext i; fin_cases i <;> first | rfl | exact (mul_neg _ _).symm
  norm_map' x := by
    change ‖v (-x 3) (x 0) (x 1) (x 2)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [ns, ns]; simp only [proj0,proj1,proj2,proj3]; ring
private theorem step (a b c d : ℝ) : T (v a b c d) = v (-d) a b c := rfl
private theorem next (k : ℕ) (x : V) : (T ^ (k+1)) x = T ((T^k) x) := by rw [pow_succ']; rfl
private theorem ident (x : V) : (T^0) x = x := by rw [pow_zero]; rfl
private theorem repr (x : V) : v (x 0) (x 1) (x 2) (x 3) = x := by ext i; fin_cases i <;> rfl
private theorem period : T^8 = 1 := by
  apply LinearIsometryEquiv.ext
  intro x
  change (T ^ 8) x = x
  conv => lhs; arg 2; rw [← repr x]
  simp only [next, ident, step, neg_neg]
  exact repr x
private noncomputable abbrev G := Subgroup.zpowers T
private theorem powers {g : U} (hg : g ∈ G) : ∃ k : ℕ, k < 8 ∧ T^k = g := by
  classical
  have hf := isOfFinOrder_iff_pow_eq_one.mpr ⟨8, by decide, period⟩
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (hf.mem_zpowers_iff_mem_range_orderOf.mp hg)
  exact ⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) (orderOf_le_of_pow_eq_one (by decide) period), he⟩
private theorem bounds {g : U} (hg : g ∈ G) (hne : g ≠ 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 7 ∧ g = T^k := by
  obtain ⟨k,h,rfl⟩ := powers hg
  exact ⟨k, by by_contra! hz; simp [show k = 0 by omega] at hne, by omega, rfl⟩
private theorem free {g : U} (hg : g ∈ G) (x : V) (hx : x ∈ Metric.sphere 0 1) (he : g x = x) : g = 1 := by
  by_contra hn
  obtain ⟨k,h1,h2,rfl⟩ := bounds hg hn
  rw [← repr x] at he
  have ha := congrArg (fun y : V => y 0) he
  have hb := congrArg (fun y : V => y 1) he
  have hc := congrArg (fun y : V => y 2) he
  have hd := congrArg (fun y : V => y 3) he
  rw [Metric.mem_sphere, dist_zero_right] at hx
  have hh := ns x
  rw [hx] at hh
  suffices hs : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 by
    norm_num [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2] at hh
  interval_cases k <;> simp only [next, ident, step, proj0, proj1, proj2, proj3, neg_neg] at ha hb hc hd <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩
private def p := v 1 0 0 0
private noncomputable def q := v (1/2) (1/2) (1/2) (1/2)
private theorem nonid : T ≠ 1 := by
  intro h
  have hz := congrArg (fun f : U => (f p) 0) h
  change -(0:ℝ) = 1 at hz
  norm_num at hz
private theorem unit_v (a b c d : ℝ) (h : a^2+b^2+c^2+d^2 = 1) : v a b c d ∈ Metric.sphere 0 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa only [ns, proj0, proj1, proj2, proj3, one_pow] using h
private theorem lower : Real.arccos 0 ≤ r G p := by
  apply le_csInf
  · exact ⟨_,T,Subgroup.mem_zpowers T,nonid,rfl⟩
  · rintro _ ⟨g,hg,hn,rfl⟩
    apply Real.arccos_le_arccos
    obtain ⟨k,h1,h2,rfl⟩ := bounds hg hn
    interval_cases k <;> simp only [p,next,ident,step,dot,proj0,proj1,proj2,proj3] <;> norm_num
private theorem upper : r G q ≤ Real.arccos (1/2) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨g,_,_,rfl⟩
    exact Real.arccos_nonneg _
  · refine ⟨T,Subgroup.mem_zpowers T,nonid,?_⟩
    congr 1
    simp only [q,step,dot,proj0,proj1,proj2,proj3]; norm_num
end LensExample
open LensExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288103.main) := by
  intro h
  have hG : G ≠ ⊥ := by
    intro e
    have hm := Subgroup.mem_zpowers T
    change T ∈ G at hm
    rw [e] at hm
    exact nonid (Subgroup.mem_bot.mp hm)
  have hf : (G : Set U).Finite := by
    apply (Set.finite_range (fun k : Fin 8 => T ^ k.val)).subset
    intro g hg
    obtain ⟨k,hk,rfl⟩ := powers hg
    exact ⟨⟨k,hk⟩,rfl⟩
  have he := h 3 (by decide) G hG hf (fun _ hg x hx he => free hg x hx he) p (unit_v _ _ _ _ (by norm_num)) q (unit_v _ _ _ _ (by norm_num))
  have hl := lower
  rw [he] at hl
  exact (not_le_of_gt (Real.arccos_lt_arccos (x := 0) (y := 1/2) (by norm_num) (by norm_num) (by norm_num))) (hl.trans upper)
