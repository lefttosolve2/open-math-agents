import OMAReductions.R_wpc_log_rank_conjecture_R1

open OMA.S_wpc_log_rank_conjecture

private theorem boundOfProtocol {X Y : Type} (f : X → Y → Bool) (P : Protocol X Y)
    (h : ∀ x y, P.eval x y = f x y) : commComplexity f ≤ P.depth :=
  csInf_le (OrderBot.bddBelow _) ⟨P, rfl, h⟩

private def pullProtocol {X Y A B : Type} (u : X → A) (v : Y → B) :
    Protocol A B → Protocol X Y
  | .leaf b => .leaf b
  | .alice a p q => .alice (a ∘ u) (pullProtocol u v p) (pullProtocol u v q)
  | .bob b p q => .bob (b ∘ v) (pullProtocol u v p) (pullProtocol u v q)

private theorem pullDepth {X Y A B : Type} (u : X → A) (v : Y → B) (P : Protocol A B) :
    (pullProtocol u v P).depth = P.depth := by
  induction P <;> simp only [pullProtocol, Protocol.depth, *]

private theorem pullEval {X Y A B : Type} (u : X → A) (v : Y → B) (P : Protocol A B)
    (x : X) (y : Y) : (pullProtocol u v P).eval x y = P.eval (u x) (v y) := by
  induction P <;> simp only [pullProtocol, Protocol.eval, Function.comp_apply, *]

private theorem allProtocols {X Y : Type} [Fintype X] (f : X → Y → Bool) :
    ∃ P : Protocol X Y, ∀ x y, P.eval x y = f x y := by
  classical
  have cover : ∀ l : List X, ∃ P : Protocol X Y, ∀ x ∈ l, ∀ y, P.eval x y = f x y := by
    intro l
    induction l with
    | nil => exact ⟨.leaf false, by simp⟩
    | cons a l ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨.alice (fun x => decide (x = a)) P (.bob (f a) (.leaf false) (.leaf true)), ?_⟩
      intro x hx y
      by_cases h : x = a
      · subst x
        simp [Protocol.eval]
      · simpa [Protocol.eval, h] using hP x ((List.mem_cons.mp hx).resolve_left h) y
  obtain ⟨P, hP⟩ := cover (Finset.univ : Finset X).toList
  exact ⟨P, fun x y => hP x (by simp) y⟩

private theorem smallRank {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ 1) : commComplexity f ≤ 2 := by
  classical
  by_cases h : ∃ x y, f x y = true
  · obtain ⟨a, b, hab⟩ := h
    let P : Protocol X Y :=
      .alice (fun x => f x b) (.leaf false) (.bob (f a) (.leaf false) (.leaf true))
    suffices hc : ∀ x y, P.eval x y = f x y by
      simpa [P, Protocol.depth] using boundOfProtocol f P hc
    intro x y
    let N := (commMatrix f).submatrix (![a, x] : Fin 2 → X) (![b, y] : Fin 2 → Y)
    have hN : N.rank ≤ 1 := (Matrix.rank_submatrix_le _ _ _).trans hr
    have hz : N.det = 0 := by
      by_contra hn
      have := Matrix.rank_of_det_ne_zero hn
      have heq : N.rank = 2 := by simpa using this
      omega
    rw [Matrix.det_fin_two] at hz
    simp [N, commMatrix, hab] at hz
    cases hxb : f x b <;> cases hay : f a y <;> cases hxy : f x y <;>
      norm_num [hxb, hay, hxy] at hz <;> simp [P, Protocol.eval, hxb, hay, hxy]
  · have hf : ∀ x y, f x y = false := fun x y => Bool.eq_false_iff.mpr (fun hxy => h ⟨x,y,hxy⟩)
    have hb := boundOfProtocol f (.leaf false) (fun x y => (hf x y).symm)
    exact hb.trans (Nat.zero_le 2)

theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R1.H1 := by
  classical
  intro h
  obtain ⟨k, C, _, hb⟩ := h
  refine ⟨k, (C : ℝ) + 2, ?_⟩
  intro X Y _ _ _ _ f
  have hn : 0 ≤ Real.logb 2 ((commMatrix f).rank : ℝ) := by
    by_cases h0 : (commMatrix f).rank = 0
    · rw [h0, Nat.cast_zero, Real.logb_zero]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0)
  have hp : 0 ≤ Real.logb 2 ((commMatrix f).rank : ℝ) ^ k := pow_nonneg hn _
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  by_cases hr : 2 ≤ (commMatrix f).rank
  · let ex := Fintype.equivFin X
    let ey := Fintype.equivFin Y
    let g := fun i j => f (ex.symm i) (ey.symm j)
    have heq : (commMatrix g).rank = (commMatrix f).rank :=
      Matrix.rank_submatrix (commMatrix f) ex.symm ey.symm
    obtain ⟨P, hP⟩ := allProtocols g
    have hs : ( {d | ∃ Q : Protocol _ _, Q.depth = d ∧ ∀ x y, Q.eval x y = g x y} : Set ℕ).Nonempty :=
      ⟨P.depth, P, rfl, hP⟩
    obtain ⟨Q, hQd, hQ⟩ := Nat.sInf_mem hs
    have hfg : commComplexity f ≤ commComplexity g := by
      have hQ' := boundOfProtocol f (pullProtocol ex ey Q) (by
        intro x y
        rw [pullEval, hQ]
        simp [g])
      rw [pullDepth] at hQ'
      exact hQ'.trans_eq hQd
    have hgr := hb _ _ g (by rw [heq]; exact hr)
    rw [heq] at hgr
    have hfg' : (commComplexity f : ℝ) ≤ (commComplexity g : ℝ) := by exact_mod_cast hfg
    nlinarith
  · have hs := smallRank f (by omega)
    have hs' : (commComplexity f : ℝ) ≤ 2 := by exact_mod_cast hs
    nlinarith
