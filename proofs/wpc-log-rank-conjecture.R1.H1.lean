import OMAReductions.R_wpc_log_rank_conjecture_R1

open OMA.S_wpc_log_rank_conjecture

namespace OMA_LogRank_H1

private def mapProtocol {X Y X' Y' : Type} (φ : X → X') (ψ : Y → Y') :
    Protocol X' Y' → Protocol X Y
  | Protocol.leaf b => Protocol.leaf b
  | Protocol.alice a p q => Protocol.alice (fun x => a (φ x)) (mapProtocol φ ψ p) (mapProtocol φ ψ q)
  | Protocol.bob b p q => Protocol.bob (fun y => b (ψ y)) (mapProtocol φ ψ p) (mapProtocol φ ψ q)

private lemma mapProtocol_depth {X Y X' Y' : Type} (φ : X → X') (ψ : Y → Y')
    (P : Protocol X' Y') : (mapProtocol φ ψ P).depth = P.depth := by
  induction P with
  | leaf b => rfl
  | alice a p q ihp ihq => simp [mapProtocol, Protocol.depth, ihp, ihq]
  | bob b p q ihp ihq => simp [mapProtocol, Protocol.depth, ihp, ihq]

private lemma mapProtocol_eval {X Y X' Y' : Type} (φ : X → X') (ψ : Y → Y')
    (P : Protocol X' Y') (x : X) (y : Y) :
    (mapProtocol φ ψ P).eval x y = P.eval (φ x) (ψ y) := by
  induction P with
  | leaf b => rfl
  | alice a p q ihp ihq =>
    simp only [mapProtocol, Protocol.eval]
    split_ifs <;> [exact ihq; exact ihp]
  | bob b p q ihp ihq =>
    simp only [mapProtocol, Protocol.eval]
    split_ifs <;> [exact ihq; exact ihp]

private lemma commComplexity_le_of_protocol {X Y : Type} (f : X → Y → Bool)
    (P : Protocol X Y) (heval : ∀ x y, P.eval x y = f x y) :
    commComplexity f ≤ P.depth :=
  Nat.sInf_le ⟨P, rfl, heval⟩

private lemma exists_protocol_of_fintype {X Y : Type} [Fintype X] [DecidableEq X]
    (f : X → Y → Bool) :
    ∃ P : Protocol X Y, ∀ x y, P.eval x y = f x y := by
  have haux : ∀ (l : List X), ∃ P : Protocol X Y, ∀ x ∈ l, ∀ y, P.eval x y = f x y := by
    intro l
    induction l with
    | nil => exact ⟨Protocol.leaf false, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons a t ih =>
      obtain ⟨Pt, hPt⟩ := ih
      refine ⟨Protocol.alice (fun x => decide (x = a)) Pt
        (Protocol.bob (fun y => f a y) (Protocol.leaf false) (Protocol.leaf true)), ?_⟩
      intro x hx y
      simp only [Protocol.eval]
      by_cases hxa : x = a
      · subst hxa
        simp only [decide_true, ↓reduceIte]
        by_cases h : f x y = true <;> simp [h]
      · simp only [decide_eq_false hxa, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact absurd rfl hxa
        · exact hPt x hxt y
  obtain ⟨P, hP⟩ := haux (Finset.univ : Finset X).toList
  exact ⟨P, fun x y => hP x (Finset.mem_toList.mpr (Finset.mem_univ x)) y⟩

private lemma commComplexity_le_of_equiv {X Y X' Y' : Type} [Fintype X'] [DecidableEq X']
    (eX : X ≃ X') (eY : Y ≃ Y') (f : X → Y → Bool) :
    commComplexity f ≤ commComplexity (fun i j => f (eX.symm i) (eY.symm j)) := by
  let f' : X' → Y' → Bool := fun i j => f (eX.symm i) (eY.symm j)
  obtain ⟨P0, hP0⟩ := exists_protocol_of_fintype f'
  have hne : {d | ∃ P : Protocol X' Y', P.depth = d ∧ ∀ i j, P.eval i j = f' i j}.Nonempty :=
    ⟨P0.depth, P0, rfl, hP0⟩
  obtain ⟨P', hP'd, hP'e⟩ := Nat.sInf_mem hne
  have hle : commComplexity f ≤ (mapProtocol eX eY P').depth := by
    refine commComplexity_le_of_protocol f (mapProtocol eX eY P') fun x y => ?_
    rw [mapProtocol_eval, hP'e]
    simp [f']
  rwa [mapProtocol_depth, hP'd] at hle

private lemma commComplexity_le_two_of_rank_le_one {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) (hrank : (commMatrix f).rank ≤ 1) :
    commComplexity f ≤ 2 := by
  by_cases hfalse : ∀ x y, f x y = false
  · have h0 : commComplexity f ≤ (Protocol.leaf (X := X) (Y := Y) false).depth :=
      commComplexity_le_of_protocol f (Protocol.leaf false) (fun x y => (hfalse x y).symm)
    exact le_trans (by simpa [Protocol.depth] using h0) (Nat.zero_le 2)
  · push_neg at hfalse
    obtain ⟨x₀, y₀, hxy₀⟩ := hfalse
    have hf₀ : f x₀ y₀ = true := Bool.eq_true_of_not_eq_false hxy₀
    have hrect : ∀ x y, f x y = (f x y₀ && f x₀ y) := by
      have hfin : Module.finrank ℝ (LinearMap.range (commMatrix f).mulVecLin) ≤ 1 := hrank
      let u : X → ℝ := (commMatrix f).mulVecLin (Pi.single y₀ (1 : ℝ))
      have hu_apply : ∀ x, u x = commMatrix f x y₀ := by
        intro x
        simp [u, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      have hu_x0 : u x₀ = 1 := by rw [hu_apply, commMatrix, hf₀]; simp
      have hu_ne : (⟨u, ⟨Pi.single y₀ 1, rfl⟩⟩ : LinearMap.range (commMatrix f).mulVecLin) ≠ 0 := by
        intro h0
        have := congrFun (congrArg Subtype.val h0) x₀
        simp [hu_x0] at this
      intro x y
      let v : X → ℝ := (commMatrix f).mulVecLin (Pi.single y (1 : ℝ))
      have hv_apply : ∀ x', v x' = commMatrix f x' y := by
        intro x'
        simp [v, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      have hsub := finrank_le_one_iff.mp hfin
      obtain ⟨w, hw⟩ := hsub
      obtain ⟨cu, hcu⟩ := hw ⟨u, ⟨Pi.single y₀ 1, rfl⟩⟩
      obtain ⟨cv, hcv⟩ := hw ⟨v, ⟨Pi.single y 1, rfl⟩⟩
      have hcu_ne : cu ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hcu
        exact hu_ne hcu.symm
      have hv_eq : v = (cv / cu) • u := by
        have h1 : (⟨v, ⟨Pi.single y 1, rfl⟩⟩ : LinearMap.range (commMatrix f).mulVecLin) =
            (cv / cu) • ⟨u, ⟨Pi.single y₀ 1, rfl⟩⟩ := by
          rw [← hcv, ← hcu, smul_smul, div_mul_cancel₀ _ hcu_ne]
        exact congrArg Subtype.val h1
      have hval_x0 : commMatrix f x₀ y = cv / cu := by
        have := congrFun hv_eq x₀
        simpa [hv_apply, hu_x0] using this
      have hval_x : commMatrix f x y = commMatrix f x₀ y * commMatrix f x y₀ := by
        have := congrFun hv_eq x
        simpa [hv_apply, hu_apply, hval_x0] using this
      unfold commMatrix at hval_x
      cases h1 : f x y <;> cases h2 : f x y₀ <;> cases h3 : f x₀ y <;> simp_all
    let P : Protocol X Y :=
      Protocol.alice (fun x => f x y₀)
        (Protocol.leaf false)
        (Protocol.bob (fun y => f x₀ y) (Protocol.leaf false) (Protocol.leaf true))
    have hle : commComplexity f ≤ P.depth := by
      refine commComplexity_le_of_protocol f P fun x y => ?_
      rw [hrect x y]
      simp only [P, Protocol.eval]
      by_cases h1 : f x y₀ = true <;> by_cases h2 : f x₀ y = true <;> simp [h1, h2]
    simpa [P, Protocol.depth] using hle

end OMA_LogRank_H1

theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R1.H1 := by
  open OMA_LogRank_H1 in
  rintro ⟨k, C, hC1, hcore⟩
  refine ⟨k, max (C : ℝ) 2, fun X Y _ _ _ _ f => ?_⟩
  have hCmax_ge2 : (2 : ℝ) ≤ max (C : ℝ) 2 := le_max_right _ _
  have hCmax_geC : (C : ℝ) ≤ max (C : ℝ) 2 := le_max_left _ _
  have hCmax_nn : (0 : ℝ) ≤ max (C : ℝ) 2 := by linarith
  by_cases hr : (commMatrix f).rank ≤ 1
  · have hcc : (commComplexity f : ℝ) ≤ 2 := by
      exact_mod_cast commComplexity_le_two_of_rank_le_one f hr
    have hlog_nn : (0 : ℝ) ≤ Real.logb 2 ((commMatrix f).rank : ℝ) ^ k := by
      have hr01 : (commMatrix f).rank = 0 ∨ (commMatrix f).rank = 1 := by omega
      rcases hr01 with h0 | h1
      · rw [h0, Nat.cast_zero, Real.logb_zero]; positivity
      · rw [h1, Nat.cast_one, Real.logb_one]; positivity
    nlinarith
  · have hr2 : 2 ≤ (commMatrix f).rank := by omega
    let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    let eY : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
    let f' : Fin (Fintype.card X) → Fin (Fintype.card Y) → Bool :=
      fun i j => f (eX.symm i) (eY.symm j)
    have hsubm : commMatrix f' = (commMatrix f).submatrix eX.symm eY.symm := rfl
    have hrank_eq : (commMatrix f').rank = (commMatrix f).rank := by
      rw [hsubm]
      exact Matrix.rank_submatrix (commMatrix f) eX.symm eY.symm
    have hcc_le : commComplexity f ≤ commComplexity f' := commComplexity_le_of_equiv eX eY f
    have hbd := hcore (Fintype.card X) (Fintype.card Y) f' (hrank_eq.symm ▸ hr2)
    rw [hrank_eq] at hbd
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((commMatrix f).rank : ℝ) := by
      have hr2R : (2 : ℝ) ≤ ((commMatrix f).rank : ℝ) := by exact_mod_cast hr2
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((commMatrix f).rank : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) hr2R
    have hlog_pow_nn : (0 : ℝ) ≤ Real.logb 2 ((commMatrix f).rank : ℝ) ^ k :=
      pow_nonneg (by linarith) k
    have hcc_leR : (commComplexity f : ℝ) ≤ (commComplexity f' : ℝ) := by exact_mod_cast hcc_le
    nlinarith
