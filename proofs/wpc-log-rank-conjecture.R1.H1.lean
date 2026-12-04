import OMAReductions.R_wpc_log_rank_conjecture_R1

open OMA.S_wpc_log_rank_conjecture

namespace OMA.R_wpc_log_rank_conjecture_R1_proof

/-- Pullback of a protocol along input maps. -/
private def comapProtocol {X Y X' Y' : Type} (eX : X → X') (eY : Y → Y') :
    Protocol X' Y' → Protocol X Y
  | Protocol.leaf b => Protocol.leaf b
  | Protocol.alice a p q =>
      Protocol.alice (a ∘ eX) (comapProtocol eX eY p) (comapProtocol eX eY q)
  | Protocol.bob b p q =>
      Protocol.bob (b ∘ eY) (comapProtocol eX eY p) (comapProtocol eX eY q)

private lemma depth_comapProtocol {X Y X' Y' : Type} (eX : X → X') (eY : Y → Y')
    (P : Protocol X' Y') : (comapProtocol eX eY P).depth = P.depth := by
  induction P with
  | leaf b => rfl
  | alice a p q ihp ihq => simp [comapProtocol, Protocol.depth, ihp, ihq]
  | bob b p q ihp ihq => simp [comapProtocol, Protocol.depth, ihp, ihq]

private lemma eval_comapProtocol {X Y X' Y' : Type} (eX : X → X') (eY : Y → Y')
    (P : Protocol X' Y') (x : X) (y : Y) :
    (comapProtocol eX eY P).eval x y = P.eval (eX x) (eY y) := by
  induction P with
  | leaf b => rfl
  | alice a p q ihp ihq => simp [comapProtocol, Protocol.eval, ihp, ihq]
  | bob b p q ihp ihq => simp [comapProtocol, Protocol.eval, ihp, ihq]

/-- A trivial finite protocol checking Alice's input against a list, then letting Bob answer. -/
private def protocolOfList {X Y : Type} [DecidableEq X] (f : X → Y → Bool) :
    List X → Protocol X Y
  | [] => Protocol.leaf false
  | x₀ :: xs =>
      Protocol.alice (fun x => decide (x = x₀))
        (protocolOfList f xs)
        (Protocol.bob (f x₀) (Protocol.leaf false) (Protocol.leaf true))

private lemma eval_protocolOfList {X Y : Type} [DecidableEq X] (f : X → Y → Bool) :
    ∀ (l : List X) (x : X) (y : Y), x ∈ l → (protocolOfList f l).eval x y = f x y
  | [], _, _, hx => by cases hx
  | x₀ :: xs, x, y, hx => by
      simp only [protocolOfList, Protocol.eval]
      by_cases h : x = x₀
      · subst h
        simp only [decide_true, ite_true]
        cases f x y <;> rfl
      · simp only [decide_eq_false_iff_not.mpr h, Bool.false_eq_true, ite_false]
        exact eval_protocolOfList f xs x y (List.mem_of_ne_of_mem h hx)

private lemma exists_protocol {X Y : Type} [Fintype X] [DecidableEq X] (f : X → Y → Bool) :
    ∃ P : Protocol X Y, ∀ x y, P.eval x y = f x y := by
  refine ⟨protocolOfList f (Finset.univ : Finset X).toList, fun x y => ?_⟩
  exact eval_protocolOfList f _ x y (Finset.mem_toList.mpr (Finset.mem_univ x))

private lemma commComplexity_le_of_protocol {X Y : Type} {f : X → Y → Bool}
    (P : Protocol X Y) (hP : ∀ x y, P.eval x y = f x y) :
    commComplexity f ≤ P.depth :=
  Nat.sInf_le ⟨P, rfl, hP⟩

private lemma commComplexity_le_equiv {X Y X' Y' : Type} [Fintype X'] [DecidableEq X']
    (eX : X ≃ X') (eY : Y ≃ Y') (f : X → Y → Bool) :
    commComplexity f ≤ commComplexity (fun i j => f (eX.symm i) (eY.symm j)) := by
  let f' : X' → Y' → Bool := fun i j => f (eX.symm i) (eY.symm j)
  have hne : {d | ∃ P : Protocol X' Y', P.depth = d ∧ ∀ i j, P.eval i j = f' i j}.Nonempty := by
    obtain ⟨P, hP⟩ := exists_protocol f'
    exact ⟨P.depth, P, rfl, hP⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨P, hPd, hPe⟩ := hmem
  have hle : commComplexity f ≤ (comapProtocol eX eY P).depth := by
    apply commComplexity_le_of_protocol
    intro x y
    rw [eval_comapProtocol, hPe]
    simp [f']
  rw [depth_comapProtocol, hPd] at hle
  exact hle

private lemma rank_commMatrix_equiv {X Y X' Y' : Type} [Fintype Y] [Fintype Y']
    (eX : X ≃ X') (eY : Y ≃ Y') (f : X → Y → Bool) :
    (commMatrix (fun i j => f (eX.symm i) (eY.symm j))).rank = (commMatrix f).rank := by
  have hmat : commMatrix (fun i j => f (eX.symm i) (eY.symm j)) =
      (commMatrix f).submatrix eX.symm eY.symm := rfl
  rw [hmat]
  exact Matrix.rank_submatrix (commMatrix f) eX.symm eY.symm

private lemma rank_le_one_eq_mul {X Y : Type} [Fintype Y] [DecidableEq Y]
    (M : Matrix X Y ℝ) (hrank : M.rank ≤ 1) (x₀ : X) (y₀ : Y) (h1 : M x₀ y₀ = 1) :
    ∀ x y, M x y = M x y₀ * M x₀ y := by
  have : Module.Finite ℝ (LinearMap.range M.mulVecLin) := Module.Finite.range M.mulVecLin
  have hfin : Module.finrank ℝ (LinearMap.range M.mulVecLin) ≤ 1 := hrank
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hfin
  have hcol : ∀ y : Y, ∃ c : ℝ, ∀ x : X, M x y = c * v.1 x := by
    intro y
    have hmem : M.mulVecLin (Pi.single y 1) ∈ LinearMap.range M.mulVecLin :=
      ⟨Pi.single y 1, rfl⟩
    obtain ⟨c, hc⟩ := hv ⟨M.mulVecLin (Pi.single y 1), hmem⟩
    refine ⟨c, fun x => ?_⟩
    have hxc : c * v.1 x = (M.mulVecLin (Pi.single y 1)) x := by
      have := congr_arg (fun w : LinearMap.range M.mulVecLin => w.1 x) hc
      simpa [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using this
    rw [hxc]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  obtain ⟨c₀, hc₀⟩ := hcol y₀
  intro x y
  obtain ⟨c, hc⟩ := hcol y
  have h0 : c₀ * v.1 x₀ = 1 := by
    rw [← hc₀ x₀, h1]
  rw [hc x, hc₀ x, hc x₀]
  calc
    c * v.1 x = (c₀ * v.1 x₀) * (c * v.1 x) := by rw [h0, one_mul]
    _ = (c₀ * v.1 x) * (c * v.1 x₀) := by ring

private lemma commComplexity_le_two_of_rank_le_one {X Y : Type} [Fintype Y] [DecidableEq Y]
    (f : X → Y → Bool) (hrank : (commMatrix f).rank ≤ 1) :
    commComplexity f ≤ 2 := by
  by_cases hne : ∃ x₀ y₀, f x₀ y₀ = true
  · obtain ⟨x₀, y₀, hxy₀⟩ := hne
    have hM1 : commMatrix f x₀ y₀ = 1 := by simp [commMatrix, hxy₀]
    have hmul := rank_le_one_eq_mul (commMatrix f) hrank x₀ y₀ hM1
    have hrect : ∀ x y, f x y = (f x y₀ && f x₀ y) := by
      intro x y
      have h := hmul x y
      cases h1 : f x y <;> cases h2 : f x y₀ <;> cases h3 : f x₀ y <;>
        simp_all [commMatrix]
    let P : Protocol X Y :=
      Protocol.alice (fun x => f x y₀)
        (Protocol.leaf false)
        (Protocol.bob (fun y => f x₀ y) (Protocol.leaf false) (Protocol.leaf true))
    have hP : ∀ x y, P.eval x y = f x y := by
      intro x y
      rw [hrect x y]
      simp only [P, Protocol.eval]
      by_cases h1 : f x y₀ = true <;> by_cases h2 : f x₀ y = true <;> simp [h1, h2]
    have hdepth : P.depth = 2 := rfl
    rw [← hdepth]
    exact commComplexity_le_of_protocol P hP
  · have hfalse : ∀ x y, f x y = false := by
      intro x y
      cases h : f x y
      · rfl
      · exact absurd ⟨x, y, h⟩ hne
    have hP : ∀ x y, (Protocol.leaf false : Protocol X Y).eval x y = f x y := by
      intro x y
      rw [hfalse x y]
      rfl
    have hle := commComplexity_le_of_protocol (Protocol.leaf false) hP
    exact le_trans hle (by simp [Protocol.depth])

end OMA.R_wpc_log_rank_conjecture_R1_proof

theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R1.H1 := by
  intro h
  obtain ⟨k, C, _, hC⟩ := h
  refine ⟨k, (C : ℝ) + 2, ?_⟩
  intro X Y _ _ _ _ f
  let r := (commMatrix f).rank
  by_cases hr : 2 ≤ r
  · let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    let eY : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
    let f' : Fin (Fintype.card X) → Fin (Fintype.card Y) → Bool :=
      fun i j => f (eX.symm i) (eY.symm j)
    have hrank_eq : (commMatrix f').rank = r :=
      OMA.R_wpc_log_rank_conjecture_R1_proof.rank_commMatrix_equiv eX eY f
    have hcc_le : commComplexity f ≤ commComplexity f' :=
      OMA.R_wpc_log_rank_conjecture_R1_proof.commComplexity_le_equiv eX eY f
    have hbound := hC (Fintype.card X) (Fintype.card Y) f' (by rw [hrank_eq]; exact hr)
    rw [hrank_eq] at hbound
    have hlog_nonneg : 0 ≤ Real.logb 2 (r : ℝ) := by
      apply Real.logb_nonneg (by norm_num)
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hpow_nonneg : 0 ≤ Real.logb 2 (r : ℝ) ^ k := pow_nonneg hlog_nonneg k
    have hcc_real : (commComplexity f : ℝ) ≤ (commComplexity f' : ℝ) := by exact_mod_cast hcc_le
    have hC_nonneg : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    nlinarith
  · have hr1 : r ≤ 1 := by omega
    have hcc2 : commComplexity f ≤ 2 :=
      OMA.R_wpc_log_rank_conjecture_R1_proof.commComplexity_le_two_of_rank_le_one f hr1
    have hcc_real : (commComplexity f : ℝ) ≤ 2 := by exact_mod_cast hcc2
    have hlog0 : Real.logb 2 (r : ℝ) = 0 := by
      have : r = 0 ∨ r = 1 := by omega
      rcases this with h0 | h1
      · simp [h0]
      · simp [h1]
    have hpow_nonneg : 0 ≤ Real.logb 2 (r : ℝ) ^ k := by
      rw [hlog0]
      exact pow_nonneg le_rfl k
    have hC_nonneg : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    nlinarith
