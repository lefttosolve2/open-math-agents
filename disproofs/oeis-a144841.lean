import OMAStatements.S_oeis_a144841

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace DisproofA144841

open OMA.S_oeis_a144841

private def P (i : Fin 5) : Point ℤ :=
  match i.1 with
  | 0 => (6, -6, 3)
  | 1 => (-6, -6, -3)
  | 2 => (-8, -1, 4)
  | 3 => (8, -4, -1)
  | _ => (-4, 8, 1)

private def W (t : Fin 42) : Point ℤ :=
  match t.1 with
  | 0 => (-8, -4, 0)
  | 1 => (-8, -3, -2)
  | 2 => (-8, -3, 1)
  | 3 => (-8, -2, -3)
  | 4 => (-8, -1, -3)
  | 5 => (-8, 0, 3)
  | 6 => (-8, 0, 4)
  | 7 => (-8, 3, -1)
  | 8 => (-7, -5, 0)
  | 9 => (-7, -3, 1)
  | 10 => (-7, -2, 4)
  | 11 => (-7, -2, 5)
  | 12 => (-7, -1, 4)
  | 13 => (-7, 0, 3)
  | 14 => (-7, 0, 4)
  | 15 => (-7, 3, -2)
  | 16 => (-6, -4, 0)
  | 17 => (-6, -4, 5)
  | 18 => (-6, 1, 3)
  | 19 => (-6, 6, 2)
  | 20 => (-5, -7, -2)
  | 21 => (-5, -6, -4)
  | 22 => (-5, -6, -3)
  | 23 => (-5, -5, -4)
  | 24 => (-5, -3, -2)
  | 25 => (-5, 4, 6)
  | 26 => (-4, -7, -3)
  | 27 => (-4, -2, 3)
  | 28 => (-4, 1, -1)
  | 29 => (-4, 4, 0)
  | 30 => (-3, -7, -3)
  | 31 => (-3, -6, -2)
  | 32 => (-3, -2, 3)
  | 33 => (-3, 0, 8)
  | 34 => (-3, 7, 1)
  | 35 => (-3, 8, 0)
  | 36 => (-3, 8, 1)
  | 37 => (-2, -5, -1)
  | 38 => (-2, -1, 8)
  | 39 => (-2, 5, 1)
  | 40 => (-2, 7, 1)
  | _ => (-1, -8, 3)

private def bit (b : Bool) (n : Nat) : Nat := if b then n else 0

private def sigCode (t : Fin 42) : Nat :=
  bit (decide (0 < side (P 0) (P 1) (P 2) (W t))) 1 +
  bit (decide (0 < side (P 0) (P 1) (P 3) (W t))) 2 +
  bit (decide (0 < side (P 0) (P 1) (P 4) (W t))) 4 +
  bit (decide (0 < side (P 0) (P 2) (P 3) (W t))) 8 +
  bit (decide (0 < side (P 0) (P 2) (P 4) (W t))) 16 +
  bit (decide (0 < side (P 0) (P 3) (P 4) (W t))) 32 +
  bit (decide (0 < side (P 1) (P 2) (P 3) (W t))) 64 +
  bit (decide (0 < side (P 1) (P 2) (P 4) (W t))) 128 +
  bit (decide (0 < side (P 1) (P 3) (P 4) (W t))) 256 +
  bit (decide (0 < side (P 2) (P 3) (P 4) (W t))) 512

private def sigTable (t : Fin 42) : Nat :=
  match t.1 with
  | 0 => 408
  | 1 => 473
  | 2 => 472
  | 3 => 217
  | 4 => 221
  | 5 => 465
  | 6 => 961
  | 7 => 209
  | 8 => 280
  | 9 => 345
  | 10 => 792
  | 11 => 768
  | 12 => 769
  | 13 => 337
  | 14 => 833
  | 15 => 213
  | 16 => 281
  | 17 => 776
  | 18 => 849
  | 19 => 449
  | 20 => 282
  | 21 => 95
  | 22 => 31
  | 23 => 93
  | 24 => 349
  | 25 => 865
  | 26 => 286
  | 27 => 793
  | 28 => 85
  | 29 => 341
  | 30 => 30
  | 31 => 287
  | 32 => 785
  | 33 => 801
  | 34 => 885
  | 35 => 117
  | 36 => 613
  | 37 => 285
  | 38 => 800
  | 39 => 853
  | 40 => 869
  | _ => 794

private lemma P_inj : ∀ i j : Fin 5, P i = P j → i = j := by decide
private lemma P_sq : ∀ i : Fin 5, OMA.S_oeis_a144841.sq (P i) = 9 ^ 2 := by decide
private lemma P_side :
    ∀ i j k l : Fin 5, i < j → j < k → k < l → side (P i) (P j) (P k) (P l) ≠ 0 := by decide
private lemma W_sq : ∀ t : Fin 42, OMA.S_oeis_a144841.sq (W t) < 9 ^ 2 := by decide
private lemma W_side :
    ∀ t : Fin 42, ∀ i j k : Fin 5, i < j → j < k → side (P i) (P j) (P k) (W t) ≠ 0 := by decide
private lemma sigCode_eq : ∀ t : Fin 42, sigCode t = sigTable t := by decide
private lemma sigTable_inj : ∀ t₁ t₂ : Fin 42, sigTable t₁ = sigTable t₂ → t₁ = t₂ := by decide

private def castPt (a : Point ℤ) : Point ℝ := (a.1, a.2.1, a.2.2)

private lemma castPt_inj : Function.Injective castPt := by
  rintro ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ h
  simp only [castPt, Prod.mk.injEq, Int.cast_inj] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

private lemma sq_castPt (a : Point ℤ) :
    OMA.S_oeis_a144841.sq (castPt a) = ((OMA.S_oeis_a144841.sq a : ℤ) : ℝ) := by
  simp only [OMA.S_oeis_a144841.sq, castPt]
  push_cast
  rfl

private lemma side_castPt (a b c x : Point ℤ) :
    side (castPt a) (castPt b) (castPt c) (castPt x) = ((side a b c x : ℤ) : ℝ) := by
  simp only [side, castPt]
  push_cast
  rfl

private def pR : Fin 5 → Point ℝ := fun i => castPt (P i)

private lemma valid_pR : valid (9 : ℝ) pR := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro i j h
    exact P_inj i j (castPt_inj h)
  · intro i
    have h := P_sq i
    rw [pR, sq_castPt, h]
    norm_num
  · intro i j k l hij hjk hkl
    rw [pR, pR, pR, pR, side_castPt]
    exact_mod_cast P_side i j k l hij hjk hkl

private def wCut (t : Fin 42) : Cut (9 : ℝ) pR :=
  ⟨castPt (W t), by
    have hsq := W_sq t
    rw [sq_castPt]
    exact_mod_cast hsq,
   fun i j k hij hjk => by
    rw [pR, pR, pR, side_castPt]
    exact_mod_cast W_side t i j k hij hjk⟩

private lemma continuous_side (a b c : Point ℝ) : Continuous (fun x : Point ℝ => side a b c x) := by
  unfold side
  fun_prop

private lemma pos_iff_of_mk_eq {x y : Cut (9 : ℝ) pR}
    (hmk : ConnectedComponents.mk x = ConnectedComponents.mk y)
    {i j k : Fin 5} (hij : i < j) (hjk : j < k) :
    0 < side (pR i) (pR j) (pR k) x.1 ↔ 0 < side (pR i) (pR j) (pR k) y.1 := by
  let f : Cut (9 : ℝ) pR → ℝ := fun z => side (pR i) (pR j) (pR k) z.1
  have hf : Continuous f := (continuous_side _ _ _).comp continuous_subtype_val
  have hne : ∀ z : Cut (9 : ℝ) pR, f z ≠ 0 := fun z => z.2.2 i j k hij hjk
  have step : ∀ {u v : Cut (9 : ℝ) pR}, ConnectedComponents.mk u = ConnectedComponents.mk v →
      0 < f u → 0 < f v := by
    intro u v huv hu
    by_contra hv
    have hv' : f v < 0 := lt_of_le_of_ne (not_lt.mp hv) (hne v)
    have hv_mem : v ∈ connectedComponent u := by
      have hcc : connectedComponent u = connectedComponent v := ConnectedComponents.coe_eq_coe.mp huv
      rw [hcc]
      exact mem_connectedComponent
    have hU : IsOpen {z : Cut (9 : ℝ) pR | 0 < f z} := isOpen_lt continuous_const hf
    have hV : IsOpen {z : Cut (9 : ℝ) pR | f z < 0} := isOpen_lt hf continuous_const
    have hsub : connectedComponent u ⊆ {z | 0 < f z} ∪ {z | f z < 0} := fun z _ =>
      (lt_or_gt_of_ne (hne z)).symm
    obtain ⟨z, _, hzU, hzV⟩ := isPreconnected_connectedComponent
      _ _ hU hV hsub ⟨u, mem_connectedComponent, hu⟩ ⟨v, hv_mem, hv'⟩
    exact lt_asymm (show 0 < f z from hzU) (show f z < 0 from hzV)
  exact ⟨step hmk, step hmk.symm⟩

private lemma sigCode_eq_of_iff {t₁ t₂ : Fin 42}
    (h : ∀ i j k : Fin 5, i < j → j < k →
      (0 < side (P i) (P j) (P k) (W t₁) ↔ 0 < side (P i) (P j) (P k) (W t₂))) :
    sigCode t₁ = sigCode t₂ := by
  have hb : ∀ (i j k : Fin 5) (n : Nat), i < j → j < k →
      bit (decide (0 < side (P i) (P j) (P k) (W t₁))) n =
      bit (decide (0 < side (P i) (P j) (P k) (W t₂))) n := by
    intro i j k n hij hjk
    rw [decide_eq_decide.mpr (h i j k hij hjk)]
  unfold sigCode
  rw [hb 0 1 2 1 (by decide) (by decide),
      hb 0 1 3 2 (by decide) (by decide),
      hb 0 1 4 4 (by decide) (by decide),
      hb 0 2 3 8 (by decide) (by decide),
      hb 0 2 4 16 (by decide) (by decide),
      hb 0 3 4 32 (by decide) (by decide),
      hb 1 2 3 64 (by decide) (by decide),
      hb 1 2 4 128 (by decide) (by decide),
      hb 1 3 4 256 (by decide) (by decide),
      hb 2 3 4 512 (by decide) (by decide)]

private lemma attainable_5_42 : attainable 5 42 := by
  refine ⟨9, pR, valid_pR, ⟨⟨fun t => ConnectedComponents.mk (wCut t), ?_⟩⟩⟩
  intro t₁ t₂ hmk
  apply sigTable_inj
  rw [← sigCode_eq, ← sigCode_eq]
  apply sigCode_eq_of_iff
  intro i j k hij hjk
  have hreal := pos_iff_of_mk_eq hmk hij hjk
  simp only [wCut, pR, side_castPt] at hreal
  exact_mod_cast hreal

end DisproofA144841

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a144841.main) := by
  intro hmain
  have hle : 42 ≤ OMA.S_oeis_a144841.formula 5 :=
    (hmain 5).2 DisproofA144841.attainable_5_42
  have h41 : OMA.S_oeis_a144841.formula 5 = 41 := by decide
  omega
