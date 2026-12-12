import OMAStatements.S_mo_378739
import Mathlib

-- Problem: mo-378739
-- Upstream: https://mathoverflow.net/questions/378739
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




namespace OMA.Aux_mo_378739

open OMA.S_mo_378739

noncomputable def p : Jet2 2 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)).comp
      ((ContinuousLinearMap.snd ℝ (Point 2 1) (Fin 1 → Fin 2 → ℝ)).comp
        (ContinuousLinearMap.fst ℝ (Jet1 2 1) (Layer 2 1 2))))

noncomputable def q (I : Sym (Fin 2) 2) : Jet2 2 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj I : (Sym (Fin 2) 2 → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.proj (0 : Fin 1) :
      Layer 2 1 2 →L[ℝ] (Sym (Fin 2) 2 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Jet1 2 1) (Layer 2 1 2)))

noncomputable def lagrangian (z : Jet2 2 1) : ℝ :=
  p z * q (pairIndex 1 1) z

theorem line_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] ℝ) (z v : E) :
    lineDeriv ℝ f z v = f v :=
  (f.hasFDerivAt.hasLineDerivAt v).lineDeriv

theorem line_lagrangian (z v : Jet2 2 1) :
    lineDeriv ℝ lagrangian z v =
      p v * q (pairIndex 1 1) z + p z * q (pairIndex 1 1) v := by
  have h := (p.hasFDerivAt (x := z)).mul ((q (pairIndex 1 1)).hasFDerivAt (x := z))
  change lineDeriv ℝ (⇑p * ⇑(q (pairIndex 1 1))) z v = _
  simpa [add_comm, mul_comm] using (h.hasLineDerivAt v).lineDeriv

theorem pair_diag (i j : Fin 2) :
    pairIndex i j = pairIndex 1 1 ↔ i = 1 ∧ j = 1 := by
  constructor
  · intro h
    have hi : i ∈ pairIndex i j := Sym.mem_cons_self _ _
    have hj : j ∈ pairIndex i j := Sym.mem_cons_of_mem (Sym.mem_cons_self _ _)
    rw [h] at hi hj
    exact ⟨by simpa [pairIndex, Sym.mem_cons] using hi,
      by simpa [pairIndex, Sym.mem_cons] using hj⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem partial_y (z : Jet2 2 1) : partialY 0 lagrangian z = 0 := by
  simp [partialY, line_lagrangian, p, q]

theorem partial_p_zero :
    partialP (0 : Fin 1) (0 : Fin 2) lagrangian = q (pairIndex 1 1) := by
  funext z
  simp [partialP, line_lagrangian, p, q]

theorem partial_p_one :
    partialP (0 : Fin 1) (1 : Fin 2) lagrangian = fun _ => 0 := by
  funext z
  simp [partialP, line_lagrangian, p, q, show (0 : Fin 2) ≠ 1 by decide]

theorem partial_q_diag : partialQ (0 : Fin 1) 1 1 lagrangian = p := by
  classical
  funext z
  simp [partialQ, line_lagrangian, p, q]

theorem partial_q_off (i j : Fin 2) (h : ¬ (i = 1 ∧ j = 1)) :
    partialQ (0 : Fin 1) i j lagrangian = fun _ => 0 := by
  classical
  funext z
  have hne : pairIndex 1 1 ≠ pairIndex i j := Ne.symm (mt (pair_diag i j).mp h)
  simp [partialQ, line_lagrangian, p, q, hne]

theorem total2_p_one :
    total2 (1 : Fin 2) p =
      fun z => q (pairIndex 1 0) z.1 := by
  funext z
  rw [total2, line_linear]
  rfl

theorem total3_q (i : Fin 2) (I : Sym (Fin 2) 2) (z : Jet4 2 1) :
    total3 i (fun w : Jet3 2 1 => q I w.1) z = z.1.2 0 (Sym.cons i I) := by
  unfold total3
  change lineDeriv ℝ ((q I).comp (ContinuousLinearMap.fst ℝ _ _)) _ _ = _
  rw [line_linear]
  rfl

theorem euler_zero (z : Jet4 2 1) : euler lagrangian 0 z = 0 := by
  classical
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hp (i : Fin 2) (w : Jet3 2 1) :
      total2 i (fun _ => (0 : ℝ)) w = 0 := by simp [total2, lineDeriv]
  have hq (i : Fin 2) :
      total2 i (fun _ => (0 : ℝ)) = fun _ => 0 := funext (hp i)
  have ht (i : Fin 2) :
      total3 i (fun _ => (0 : ℝ)) z = 0 := by simp [total3, lineDeriv]
  simp only [euler, partial_y, Fin.sum_univ_two, partial_p_zero, partial_p_one, hp,
    partial_q_diag, partial_q_off 0 0 (fun h => h01 h.1),
    partial_q_off 0 1 (fun h => h01 h.1), partial_q_off 1 0 (fun h => h01 h.2),
    hq, ht, total2_p_one, total3_q, add_zero, zero_add, zero_sub]
  rw [show total2 0 (q (pairIndex 1 1)) z.1 = z.1.2 0 (Sym.cons 0 (pairIndex 1 1)) by
    rw [total2, line_linear]
    rfl]
  have hs : Sym.cons (0 : Fin 2) (pairIndex 1 1) = Sym.cons 1 (pairIndex 1 0) := by
    unfold pairIndex
    rw [Sym.cons_swap (0 : Fin 2) 1, Sym.cons_swap (0 : Fin 2) 1]
  rw [hs, neg_add_cancel]

theorem gms_false : ¬ GMS (jetDomain (Set.univ : Set (Point 2 1))) lagrangian := by
  intro h
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hm := (h 0 (by trivial) 0 0).2 0 1 1
  rw [partial_q_diag, partial_q_off 0 1 (fun h => h01 h.1)] at hm
  rw [partialP, line_linear] at hm
  simp [partialP, p, lineDeriv] at hm

end OMA.Aux_mo_378739

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378739.main) := by
  open OMA.S_mo_378739 OMA.Aux_mo_378739 in
  intro h
  open scoped ContDiff in
  have smooth : ContDiff ℝ ∞ lagrangian :=
    p.contDiff.mul (q (pairIndex 1 1)).contDiff
  apply gms_false
  apply (h 2 1 Set.univ isOpen_univ lagrangian smooth.contDiffOn).mp
  intro z hz σ r r' s s'
  have hσ : σ = 0 := Subsingleton.elim _ _
  subst σ
  rw [euler_zero, euler_zero]
