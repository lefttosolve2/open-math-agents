import OMAStatements.S_mo_513051

namespace OMA.P_mo_513051

open OMA.S_mo_513051

/-! ### Auxiliary sum and intersection pairing lemmas -/

private theorem sumInt_zero :
    ∀ (k : Nat) (f : Fin k → Int), (∀ i, f i = 0) → sumInt k f = 0
  | 0, _, _ => rfl
  | k + 1, f, hf => by
    dsimp [sumInt]
    rw [hf 0, sumInt_zero k _ (fun i => hf ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), Int.add_zero]

private theorem sumInt_congr :
    ∀ (k : Nat) (f g : Fin k → Int), (∀ i, f i = g i) → sumInt k f = sumInt k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, hfg => by
    dsimp [sumInt]
    rw [hfg 0, sumInt_congr k _ _ (fun i => hfg ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

private theorem sumInt_indicator :
    ∀ (k : Nat) (i : Fin k) (v : Fin k → Int),
      sumInt k (fun j => v j * (if j = i then 1 else 0)) = v i
  | 0, i, _ => Fin.elim0 i
  | k + 1, ⟨0, _⟩, v => by
    dsimp [sumInt]
    rw [Int.mul_one, sumInt_zero k _ (fun j => Int.mul_zero _), Int.add_zero]
  | k + 1, ⟨p + 1, hp⟩, v => by
    dsimp [sumInt]
    rw [Int.mul_zero, Int.zero_add]
    have hcongr :
        sumInt k (fun j => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ *
          if (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (k + 1)) = ⟨p + 1, hp⟩ then 1 else 0) =
        sumInt k (fun j => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ *
          if j = ⟨p, Nat.lt_of_succ_lt_succ hp⟩ then 1 else 0) := by
      apply sumInt_congr
      intro j
      refine Decidable.byCases (p := j = ⟨p, Nat.lt_of_succ_lt_succ hp⟩) (fun h => ?_) (fun h => ?_)
      · subst h
        rw [if_pos rfl, if_pos rfl]
      · have hne : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (k + 1)) ≠ ⟨p + 1, hp⟩ := by
          intro heq
          apply h
          apply Fin.ext
          have hv : j.val + 1 = p + 1 := congrArg Fin.val heq
          exact Nat.succ.inj hv
        rw [if_neg hne, if_neg h]
    rw [hcongr, sumInt_indicator k ⟨p, Nat.lt_of_succ_lt_succ hp⟩
      (fun j => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)]

private theorem interPair_sectionDiv (k : Nat) (γ : RelCycle k) :
    interPair k γ (sectionDiv k) = γ.f := by
  unfold interPair sectionDiv
  dsimp only
  rw [Int.mul_one, sumInt_zero k _ (fun i => Int.mul_zero _), Int.sub_zero]

private theorem interPair_excDiv (k : Nat) (γ : RelCycle k) (i : Fin k) :
    interPair k γ (excClass k i).toDiv = -γ.e i := by
  unfold interPair RelCycle.toDiv excClass
  dsimp only
  rw [Int.mul_zero, sumInt_indicator k i γ.e, Int.zero_sub]

/-! ### Part 1: Exact numerical classification of `N_1(X_k / S)` -/

private theorem numEquiv_iff_eq (k : Nat) (γ1 γ2 : RelCycle k) :
    numEquiv k γ1 γ2 ↔ γ1 = γ2 := by
  constructor
  · intro h
    have hf : γ1.f = γ2.f := by
      have hsec := h (sectionDiv k)
      rw [interPair_sectionDiv, interPair_sectionDiv] at hsec
      exact hsec
    have he : γ1.e = γ2.e := by
      funext i
      have hexc := h (excClass k i).toDiv
      rw [interPair_excDiv, interPair_excDiv] at hexc
      omega
    cases γ1
    cases γ2
    dsimp at hf he
    subst hf
    subst he
    rfl
  · intro h
    subst h
    intro D
    rfl

/-! ### Part 2: Reducible fiber decomposition and exact intersection numbers -/

private theorem reducible_fiber_geometry (k : Nat) (i : Fin k) :
    RelCycle.add (excClass k i) (strictFiberClass k i) = fiberClass k ∧
    interPair k (excClass k i) (excClass k i).toDiv = -1 ∧
    interPair k (strictFiberClass k i) (strictFiberClass k i).toDiv = -1 ∧
    interPair k (excClass k i) (strictFiberClass k i).toDiv = 1 ∧
    interPair k (fiberClass k) (fiberClass k).toDiv = 0 ∧
    interPair k (fiberClass k) (excClass k i).toDiv = 0 ∧
    interPair k (fiberClass k) (strictFiberClass k i).toDiv = 0 ∧
    interPair k (fiberClass k) (sectionDiv k) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold RelCycle.add excClass strictFiberClass fiberClass
    dsimp only
    congr 1
    funext j
    refine Decidable.byCases (p := j = i) (fun h => ?_) (fun h => ?_)
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; rfl
  · rw [interPair_excDiv]
    dsimp [excClass]
    rw [if_pos rfl]
  · unfold interPair RelCycle.toDiv strictFiberClass
    dsimp only
    rw [Int.mul_zero, Int.zero_sub]
    have hsum :
        sumInt k (fun j => (if j = i then (-1 : Int) else 0) * (if j = i then (-1 : Int) else 0)) = 1 := by
      have hfun :
          sumInt k (fun j => (if j = i then (-1 : Int) else 0) * (if j = i then (-1 : Int) else 0)) =
          sumInt k (fun j => (1 : Int) * (if j = i then 1 else 0)) := by
        apply sumInt_congr
        intro j
        refine Decidable.byCases (p := j = i) (fun h => ?_) (fun h => ?_)
        · rw [if_pos h, if_pos h]; rfl
        · rw [if_neg h, if_neg h]; rfl
      rw [hfun, sumInt_indicator k i (fun _ => 1)]
    rw [hsum]
  · unfold interPair RelCycle.toDiv excClass strictFiberClass
    dsimp only
    rw [Int.mul_zero, Int.zero_sub]
    have hsum :
        sumInt k (fun j => (if j = i then (1 : Int) else 0) * (if j = i then (-1 : Int) else 0)) = -1 := by
      have hfun :
          sumInt k (fun j => (if j = i then (1 : Int) else 0) * (if j = i then (-1 : Int) else 0)) =
          sumInt k (fun j => (-1 : Int) * (if j = i then 1 else 0)) := by
        apply sumInt_congr
        intro j
        refine Decidable.byCases (p := j = i) (fun h => ?_) (fun h => ?_)
        · rw [if_pos h, if_pos h]; rfl
        · rw [if_neg h, if_neg h]; rfl
      rw [hfun, sumInt_indicator k i (fun _ => -1)]
    rw [hsum]
    rfl
  · unfold interPair RelCycle.toDiv fiberClass
    dsimp only
    rw [Int.mul_zero, sumInt_zero k _ (fun _ => Int.zero_mul _), Int.sub_zero]
  · rw [interPair_excDiv]
    rfl
  · unfold interPair RelCycle.toDiv fiberClass strictFiberClass
    dsimp only
    rw [Int.mul_zero, sumInt_zero k _ (fun _ => Int.zero_mul _), Int.sub_zero]
  · rw [interPair_sectionDiv]
    rfl

/-! ### Part 3: Negative answer over `Z` and `Q` -/

private theorem linComb_e_zero (k : Nat) :
    ∀ (m : Nat) (a : Fin m → Int) (C : Fin m → RelCycle k),
      (∀ j : Fin m, ∃ n : Int, C j = RelCycle.smul n (fiberClass k)) →
      ∀ i : Fin k, (RelCycle.linComb k m a C).e i = 0
  | 0, _, _, _, _ => rfl
  | m + 1, a, C, hC, i => by
    dsimp [RelCycle.linComb, RelCycle.add, RelCycle.smul]
    rcases hC 0 with ⟨n0, hn0⟩
    have h0 : (C 0).e i = 0 := by
      rw [hn0]
      dsimp [RelCycle.smul, fiberClass]
      exact Int.mul_zero n0
    have ht :
        (RelCycle.linComb k m
          (fun j => a ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          (fun j => C ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)).e i = 0 :=
      linComb_e_zero k m _ _ (fun j => hC ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) i
    rw [h0, Int.mul_zero, ht, Int.add_zero]

private theorem very_general_curves_not_span
    (k : Nat) (i : Fin k) (m : Nat) (a : Fin m → Int) (C : Fin m → RelCycle k)
    (hC : ∀ j : Fin m, ∃ n : Int, C j = RelCycle.smul n (fiberClass k))
    (d : Int) (hd : d ≠ 0) :
    ¬ numEquiv k (RelCycle.smul d (excClass k i)) (RelCycle.linComb k m a C) ∧
    ¬ numEquiv k (RelCycle.smul d (strictFiberClass k i)) (RelCycle.linComb k m a C) := by
  have he0 : (RelCycle.linComb k m a C).e i = 0 := linComb_e_zero k m a C hC i
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hexc := h (excClass k i).toDiv
    rw [interPair_excDiv, interPair_excDiv, he0] at hexc
    dsimp [RelCycle.smul, excClass] at hexc
    rw [if_pos rfl, Int.mul_one] at hexc
    omega
  · have hexc := h (excClass k i).toDiv
    rw [interPair_excDiv, interPair_excDiv, he0] at hexc
    dsimp [RelCycle.smul, strictFiberClass] at hexc
    rw [if_pos rfl, Int.mul_neg, Int.mul_one, Int.neg_neg] at hexc
    omega

/-! ### Part 4: Concrete conic bundle `u v = t w^2` -/

private theorem conic_bundle_fibers :
    (∀ u v w t : Int, t ≠ 0 →
      conicEq u v w t = 0 → v = 0 → u = 0 → (-2) * t * w = 0 →
      u = 0 ∧ v = 0 ∧ w = 0) ∧
    (∀ u v w : Int, conicEq u v w 0 = 0 ↔ u = 0 ∨ v = 0) := by
  refine ⟨fun u v w t ht _ hv hu hw => ⟨hu, hv, ?_⟩, fun u v w => ?_⟩
  · cases Int.mul_eq_zero.mp hw with
    | inl h2t =>
      have ht0 : t = 0 := by omega
      exact False.elim (ht ht0)
    | inr hw0 => exact hw0
  · unfold conicEq
    rw [Int.zero_mul, Int.sub_zero]
    exact Int.mul_eq_zero

end OMA.P_mo_513051

open OMA.S_mo_513051 OMA.P_mo_513051 in
theorem OMA.solution : type_of% @OMA.S_mo_513051.main :=
  ⟨numEquiv_iff_eq,
   reducible_fiber_geometry,
   very_general_curves_not_span,
   conic_bundle_fibers⟩
