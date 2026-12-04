import OMAStatements.S_arxiv_2106_02111

open Matrix OMA.S_arxiv_2106_02111

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_02111.main := by
  intro d α t hd hα hαd ht ht1
  let N : ℝ := 2*(d:ℝ)
  let c := 1-N*α
  let H := N-1+c*t
  let a := N*c^2*(1-α*t)/(1-α)
  let b := α*(1-c*t)
  let β := α^2/(1-α)*H
  let γ := α/(1-α)*c*H
  have hN : 2 ≤ N := by
    have he : (2:ℝ) ≤ d := by exact_mod_cast hd
    dsimp [N]
    linarith
  have hc : 0 < c := sub_pos.mpr hαd
  have hdα : 0 < 1-α := by
    have he : α ≤ N*α := by nlinarith
    dsimp [c] at hc
    linarith
  have h0 : b-β = α*c*(1-t)/(1-α) := by
    dsimp [a,b,β,H,c]
    field_simp
    <;> ring
  have hdet : a*(b-β+N*β) - N*γ^2 = N*c^2*α*(1-t)/(1-α) := by
    dsimp [a,b,β,γ,H,c]
    field_simp
    <;> ring
  have h0' : b-β ≠ 0 := by rw [h0]; exact ne_of_gt (by positivity)
  have hdet' : a*(b-β+N*β) - N*γ^2 ≠ 0 := by rw [hdet]; exact ne_of_gt (by positivity)
  apply mulVec_injective_iff_isUnit.mp
  have hker (w : Unit ⊕ Fin (2*d) → ℝ) (hw : (jacobian d α t).mulVec w = 0) :
      w = 0 := by
    let x := w (Sum.inl ())
    let v := fun j : Fin (2*d) => w (Sum.inr j)
    let s := ∑ j, v j
    have h₁ : a*x+γ*s=0 := by
      have hh := congrFun hw (Sum.inl ())
      change (∑ j : Unit ⊕ Fin (2*d), jacobian d α t (Sum.inl ()) j * w j) = 0 at hh
      rw [Fintype.sum_sum_type] at hh
      change (∑ j : Unit, a * w (Sum.inl j)) + (∑ j : Fin (2*d), γ * v j) = 0 at hh
      simpa [x,s,Finset.mul_sum] using hh
    have hrow (i : Fin (2*d)) : γ*x+(b-β)*v i+β*s=0 := by
      have hh := congrFun hw (Sum.inr i)
      change (∑ j : Unit ⊕ Fin (2*d), jacobian d α t (Sum.inr i) j * w j) = 0 at hh
      rw [Fintype.sum_sum_type] at hh
      change (∑ j : Unit, γ * w (Sum.inl j)) +
        (∑ j : Fin (2*d), (if i=j then b else β)*v j) = 0 at hh
      have he (j : Fin (2*d)) : (if i=j then b else β)*v j =
          β*v j + (if j=i then (b-β)*v i else 0) := by
        by_cases h : i=j
        · subst j
          simp
          ring
        · simp [h,Ne.symm h]
      simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,
        if_true,Fintype.sum_unique] at hh
      change γ*x+(β*s+(b-β)*v i)=0 at hh
      linarith
    have h₂ : N*γ*x + (b-β+N*β)*s = 0 := by
      have hsum : ∑ j : Fin (2*d), (γ*x+(b-β)*v j+β*s) = 0 :=
        Finset.sum_eq_zero (fun j _ => hrow j)
      simp [Finset.sum_add_distrib,← Finset.mul_sum, nsmul_eq_mul,N,s] at hsum
      linear_combination hsum
    have hz₁ : (a*(b-β+N*β)-N*γ^2)*x=0 := by
      linear_combination (b-β+N*β)*h₁ - γ*h₂
    have hz₂ : (a*(b-β+N*β)-N*γ^2)*s=0 := by
      linear_combination a*h₂ - (N*γ)*h₁
    have hx : x=0 := (mul_eq_zero.mp hz₁).resolve_left hdet'
    have hs : s=0 := (mul_eq_zero.mp hz₂).resolve_left hdet'
    funext i
    cases i with
    | inl i => cases i; exact hx
    | inr i =>
      have he := hrow i
      rw [hx,hs,mul_zero,zero_add,mul_zero,add_zero] at he
      exact (mul_eq_zero.mp he).resolve_left h0'
  intro u v huv
  apply sub_eq_zero.mp
  apply hker
  rw [mulVec_sub,huv,sub_self]
