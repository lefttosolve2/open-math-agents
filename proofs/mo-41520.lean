import OMAStatements.S_mo_41520

open Finset OMA.S_mo_41520

namespace OMA.X_mo_41520

private theorem factor {V W : Type*} [Fintype V] [Fintype W]
    (E : Finset (V×V)) (F : Finset (W×W)) (J h : ℝ) :
    partition (disjoint E F) J h = partition E J h * partition F J h := by
  classical
  let e : (V⊕W → Bool) ≃ (V → Bool) × (W → Bool) := Equiv.sumArrowEquivProdArrow V W Bool
  have hd : Disjoint
      (E.map ((Function.Embedding.inl : V ↪ V⊕W).prodMap Function.Embedding.inl))
      (F.map ((Function.Embedding.inr : W ↪ V⊕W).prodMap Function.Embedding.inr)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hw
    obtain ⟨a,_,rfl⟩ := mem_map.mp hz
    obtain ⟨b,_,hb⟩ := mem_map.mp hw
    have hh : (Sum.inr b.1 : V⊕W) = Sum.inl a.1 := congrArg Prod.fst hb
    cases hh
  have hEn (s : V⊕W → Bool) :
      energy (disjoint E F) s = energy E (e s).1 + energy F (e s).2 := by
    unfold energy disjoint
    rw [sum_union hd,sum_map,sum_map]
    rfl
  have hMa (s : V⊕W → Bool) :
      magnetization s = magnetization (e s).1 + magnetization (e s).2 := by
    unfold magnetization
    rw [Fintype.sum_sum_type]
    rfl
  unfold partition
  calc
    _ = ∑ z : (V → Bool) × (W → Bool),
        Real.exp (J*energy E z.1+h*magnetization z.1) *
          Real.exp (J*energy F z.2+h*magnetization z.2) := by
      refine sum_bij (fun a _ => e a) (fun _ _ => mem_univ _)
        (fun _ _ _ _ he => e.injective he)
        (fun b _ => ⟨e.symm b,by simp only [mem_univ],e.apply_symm_apply b⟩) ?_
      intro s _
      rw [hEn,hMa,← Real.exp_add]
      congr 1
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_mul]
      apply sum_congr rfl
      intro s _
      rw [mul_sum]

private theorem vertex (J h : ℝ) :
    partition (∅ : Finset (Unit×Unit)) J h = Real.exp h+Real.exp (-h) := by
  unfold partition
  calc
    _ = ∑ b : Bool, Real.exp (h*spin b) := by
      let e := Equiv.funUnique Unit Bool
      refine sum_bij (fun a _ => e a) (fun _ _ => mem_univ _)
        (fun _ _ _ _ he => e.injective he)
        (fun b _ => ⟨e.symm b,by simp only [mem_univ],e.apply_symm_apply b⟩) ?_
      intro s _
      simp [energy,magnetization,e,Equiv.funUnique]
    _ = _ := by simp [Fintype.sum_bool,spin,add_comm]

private theorem edge (J : ℝ) :
    partition ({(false,true)} : Finset (Bool×Bool)) J 0 = 2*Real.exp J+2*Real.exp (-J) := by
  unfold partition
  calc
    _ = ∑ z : Bool × Bool, Real.exp (J*(spin z.1*spin z.2)) := by
      let e := Equiv.boolArrowEquivProd Bool
      refine sum_bij (fun a _ => e a) (fun _ _ => mem_univ _)
        (fun _ _ _ _ he => e.injective he)
        (fun b _ => ⟨e.symm b,by simp only [mem_univ],e.apply_symm_apply b⟩) ?_
      intro s _
      simp [energy,e,Equiv.boolArrowEquivProd]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [Fintype.sum_bool,spin]
      ring

private theorem dExpNeg (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
  simpa using (hasDerivAt_id x).neg.exp

end OMA.X_mo_41520

open OMA.X_mo_41520

theorem OMA.solution : type_of% @OMA.S_mo_41520.main := by
  intro V _ E
  have hD (J : ℝ) : Differentiable ℝ (partition E J) := by
    unfold partition
    fun_prop
  have hJ : Differentiable ℝ (fun J => partition E J 0) := by
    unfold partition
    fun_prop
  have hne (x : ℝ) (hx : x≠0) : Real.exp x-Real.exp (-x) ≠ 0 := by
    intro he
    have hh := Real.exp_injective (sub_eq_zero.mp he)
    exact hx (by linarith)
  refine ⟨?_,?_,?_⟩
  · intro J h hh
    have hfun : partition (isolated E) J =
        fun x => (Real.exp x+Real.exp (-x))*partition E J x := by
      funext x
      rw [isolated,factor,vertex,mul_comm]
    have hd : HasDerivAt (fun x => Real.exp x+Real.exp (-x))
        (Real.exp h-Real.exp (-h)) h := by
      change HasDerivAt (Real.exp + (fun x => Real.exp (-x))) _ _
      rw [sub_eq_add_neg]
      exact (Real.hasDerivAt_exp h).add (dExpNeg h)
    apply (eq_div_iff (hne h hh)).mpr
    rw [hfun,deriv_fun_mul hd.differentiableAt (hD J).differentiableAt,hd.deriv]
    ring
  · intro J hJ'
    have hfun : (fun x => partition (oneEdge E) x 0) =
        fun x => (2*Real.exp x+2*Real.exp (-x))*partition E x 0 := by
      funext x
      rw [oneEdge,factor,edge,mul_comm]
    have hd : HasDerivAt (fun x => 2*Real.exp x+2*Real.exp (-x))
        (2*Real.exp J-2*Real.exp (-J)) J := by
      change HasDerivAt ((fun x => 2*Real.exp x) + (fun x => 2*Real.exp (-x))) _ _
      rw [sub_eq_add_neg,← mul_neg]
      exact ((Real.hasDerivAt_exp J).const_mul 2).add ((dExpNeg J).const_mul 2)
    have hdne : 2*Real.exp J-2*Real.exp (-J) ≠ 0 := by
      rw [← mul_sub]
      exact mul_ne_zero two_ne_zero (hne J hJ')
    apply (eq_div_iff hdne).mpr
    rw [hfun,deriv_fun_mul hd.differentiableAt hJ.differentiableAt,hd.deriv]
    ring
  · simp [partition]
