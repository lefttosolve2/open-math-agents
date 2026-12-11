import OMAStatements.S_mo_45584
import Mathlib.Tactic

namespace OMA.P_mo_45584

open Topology Metric Set unitInterval

private abbrev X : Type := PUnit
private abbrev Y : Type := Set.Icc (-1 : ℝ) 1

private def punitMap : PartialEquiv (Fin 0 → ℝ) X where
  toFun _ := PUnit.unit
  invFun _ := Fin.elim0
  source := ball 0 1
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := by
    rw [mem_ball, show (Fin.elim0 : Fin 0 → ℝ) = 0 from Subsingleton.elim _ _, dist_self]
    exact zero_lt_one
  left_inv' x _ := Subsingleton.elim _ _
  right_inv' _ _ := rfl

local instance instCWX : Topology.CWComplex (Set.univ : Set X) where
  cell n := match n with | 0 => PUnit | _ + 1 => PEmpty
  map n i := match n, i with | 0, _ => punitMap | _ + 1, e => e.elim
  source_eq n i := by cases n with | zero => rfl | succ n => exact i.elim
  continuousOn n i := by cases n with | zero => exact continuousOn_const | succ n => exact i.elim
  continuousOn_symm n i := by cases n with | zero => exact continuousOn_const | succ n => exact i.elim
  pairwiseDisjoint' := by
    rintro ⟨n₁, i₁⟩ _ ⟨n₂, i₂⟩ _ hne
    cases n₁ with
    | zero =>
      cases n₂ with
      | zero => exact absurd rfl hne
      | succ => exact i₂.elim
    | succ => exact i₁.elim
  mapsTo' n i := by
    cases n with
    | zero =>
      refine ⟨fun _ => ∅, ?_⟩
      intro x hx
      rw [mem_sphere, show x = 0 from Subsingleton.elim _ _, dist_self] at hx
      norm_num at hx
    | succ => exact i.elim
  closed' A _ _ := isClosed_discrete A
  union' := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨0, PUnit.unit, 0, by simp [mem_closedBall], rfl⟩

private def yNeg : Y := ⟨-1, by norm_num⟩
private def yPos : Y := ⟨1, by norm_num⟩

private def yCell0 (b : Bool) : PartialEquiv (Fin 0 → ℝ) Y where
  toFun _ := if b then yPos else yNeg
  invFun _ := Fin.elim0
  source := ball 0 1
  target := {if b then yPos else yNeg}
  map_source' _ _ := rfl
  map_target' _ _ := by
    rw [mem_ball, show (Fin.elim0 : Fin 0 → ℝ) = 0 from Subsingleton.elim _ _, dist_self]
    exact zero_lt_one
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ hy := hy.symm

private def yCell1 : PartialEquiv (Fin 1 → ℝ) Y where
  toFun x := ⟨max (-1) (min 1 (x 0)), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  invFun y := fun _ => y.1
  source := ball 0 1
  target := {y : Y | -1 < y.1 ∧ y.1 < 1}
  map_source' x hx := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hx
    have h0 := Real.norm_eq_abs (x 0) ▸ hx 0
    rw [abs_lt] at h0
    simp [min_eq_right h0.2.le, max_eq_right h0.1.le, h0.1, h0.2]
  map_target' y hy := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro i; fin_cases i
    rw [Real.norm_eq_abs, abs_lt]
    exact hy
  left_inv' x hx := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hx
    have h0 := Real.norm_eq_abs (x 0) ▸ hx 0
    rw [abs_lt] at h0
    ext i; fin_cases i
    simp [min_eq_right h0.2.le, max_eq_right h0.1.le]
  right_inv' y hy := by
    ext
    simp [min_eq_right hy.2.le, max_eq_right hy.1.le]

local instance instCWY : Topology.CWComplex (Set.univ : Set Y) where
  cell n := match n with | 0 => Bool | 1 => PUnit | _ + 2 => PEmpty
  map n i := match n, i with | 0, b => yCell0 b | 1, _ => yCell1 | _ + 2, e => e.elim
  source_eq n i := by
    cases n with
    | zero => rfl
    | succ n => cases n with | zero => rfl | succ n => exact i.elim
  continuousOn n i := by
    cases n with
    | zero => exact continuousOn_const
    | succ n =>
      cases n with
      | zero =>
        refine Continuous.continuousOn ?_
        refine Continuous.subtype_mk ?_ _
        exact continuous_const.max (continuous_const.min (continuous_apply 0))
      | succ n => exact i.elim
  continuousOn_symm n i := by
    cases n with
    | zero => exact continuousOn_const
    | succ n =>
      cases n with
      | zero =>
        refine Continuous.continuousOn ?_
        exact continuous_pi fun _ => continuous_subtype_val
      | succ n => exact i.elim
  pairwiseDisjoint' := by
    rintro ⟨n₁, i₁⟩ _ ⟨n₂, i₂⟩ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    cases n₁ with
    | zero =>
      cases n₂ with
      | zero =>
        have hb : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
        rcases hy₁ with ⟨_, _, rfl⟩
        rcases hy₂ with ⟨_, _, h⟩
        cases i₁ <;> cases i₂
        · exact hb rfl
        · have hval : (1 : ℝ) = -1 := congrArg Subtype.val h
          norm_num at hval
        · have hval : (-1 : ℝ) = 1 := congrArg Subtype.val h
          norm_num at hval
        · exact hb rfl
      | succ n₂ =>
        cases n₂ with
        | zero =>
          rcases hy₁ with ⟨_, _, rfl⟩
          rcases hy₂ with ⟨x, hx, h⟩
          have hx' : yCell1 x ∈ yCell1.target := yCell1.map_source' hx
          change yCell1 x = yCell0 i₁ _ at h
          rw [h] at hx'
          cases i₁ <;> simp [yCell0, yCell1, yNeg, yPos] at hx'
        | succ => exact i₂.elim
    | succ n₁ =>
      cases n₁ with
      | zero =>
        cases n₂ with
        | zero =>
          rcases hy₁ with ⟨x, hx, h⟩
          rcases hy₂ with ⟨_, _, rfl⟩
          have hx' : yCell1 x ∈ yCell1.target := yCell1.map_source' hx
          change yCell1 x = yCell0 i₂ _ at h
          rw [h] at hx'
          cases i₂ <;> simp [yCell0, yCell1, yNeg, yPos] at hx'
        | succ n₂ =>
          cases n₂ with
          | zero => exact absurd rfl hne
          | succ => exact i₂.elim
      | succ => exact i₁.elim
  mapsTo' n i := by
    cases n with
    | zero =>
      refine ⟨fun _ => ∅, ?_⟩
      intro x hx
      rw [mem_sphere, show x = 0 from Subsingleton.elim _ _, dist_self] at hx
      norm_num at hx
    | succ n =>
      cases n with
      | zero =>
        refine ⟨fun m => match m with | 0 => {false, true} | _ + 1 => ∅, ?_⟩
        intro x hx
        rw [mem_sphere_zero_iff_norm] at hx
        have hnorm : ‖x‖ = |x 0| := by
          rw [Pi.norm_def]
          simp [Real.norm_eq_abs]
        have h0 : |x 0| = 1 := hnorm.symm.trans hx
        rw [abs_eq zero_le_one] at h0
        simp only [Set.mem_iUnion]
        rcases h0 with h1 | hm1
        · refine ⟨0, Nat.zero_lt_one, true, by simp, 0, by simp [mem_closedBall], ?_⟩
          ext; simp [yCell0, yCell1, yPos, h1]
        · refine ⟨0, Nat.zero_lt_one, false, by simp, 0, by simp [mem_closedBall], ?_⟩
          ext; simp [yCell0, yCell1, yNeg, hm1]
      | succ => exact i.elim
  closed' A _ hA := by
    have h1 := hA 1 PUnit.unit
    have hcov : yCell1 '' closedBall 0 1 = Set.univ := by
      ext y
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      refine ⟨fun _ => y.1, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; fin_cases i
        rw [Real.norm_eq_abs, abs_le]
        exact y.2
      · ext; simp [yCell1, min_eq_right y.2.2, max_eq_right y.2.1]
    rw [hcov, Set.inter_univ] at h1
    exact h1
  union' := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨1, PUnit.unit, fun _ => y.1, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i
      rw [Real.norm_eq_abs, abs_le]
      exact y.2
    · ext; simp [yCell1, min_eq_right y.2.2, max_eq_right y.2.1]

private lemma skeleton0_Y (y : Y)
    (hy : y ∈ (Topology.CWComplex.skeleton (Set.univ : Set Y) 0 : Set Y)) :
    y.1 = -1 ∨ y.1 = 1 := by
  rw [SetLike.mem_coe, Topology.RelCWComplex.mem_skeleton_iff] at hy
  rcases hy with hbot | ⟨m, hm, j, hy⟩
  · exact hbot.elim
  have hm0 : m = 0 := Nat.eq_zero_of_le_zero (ENat.natCast_le_natCast.mp hm)
  subst hm0
  rcases hy with ⟨_, _, rfl⟩
  cases j with
  | false => left; rfl
  | true => right; rfl

private lemma skeleton0_X :
    PUnit.unit ∈ (Topology.CWComplex.skeleton (Set.univ : Set X) 0 : Set X) := by
  rw [SetLike.mem_coe, Topology.RelCWComplex.mem_skeleton_iff]
  exact Or.inr ⟨0, le_rfl, PUnit.unit, 0, by simp [mem_ball], rfl⟩

private def fNeg : OMA.S_mo_45584.CellularMap X Y :=
  ⟨ContinuousMap.const X yNeg, fun n _ _ => by
    have h0 : yNeg ∈ (Topology.CWComplex.skeleton (Set.univ : Set Y) 0 : Set Y) := by
      rw [SetLike.mem_coe, Topology.RelCWComplex.mem_skeleton_iff]
      exact Or.inr ⟨0, le_rfl, false, 0, by simp [mem_ball], rfl⟩
    exact Topology.CWComplex.skeleton_mono (bot_le : (0 : ℕ∞) ≤ n) h0⟩

private def fPos : OMA.S_mo_45584.CellularMap X Y :=
  ⟨ContinuousMap.const X yPos, fun n _ _ => by
    have h0 : yPos ∈ (Topology.CWComplex.skeleton (Set.univ : Set Y) 0 : Set Y) := by
      rw [SetLike.mem_coe, Topology.RelCWComplex.mem_skeleton_iff]
      exact Or.inr ⟨0, le_rfl, true, 0, by simp [mem_ball], rfl⟩
    exact Topology.CWComplex.skeleton_mono (bot_le : (0 : ℕ∞) ≤ n) h0⟩

lemma main_disproof : ¬ (type_of% @OMA.S_mo_45584.main) := by
  intro h
  have hwe := h X Y
  have hinj := hwe.1.1
  have hjoined : Joined (fNeg.1) (fPos.1) := by
    refine ⟨{
      toFun := fun t => ContinuousMap.const X ⟨2 * (t : ℝ) - 1, by
        constructor <;> linarith [t.2.1, t.2.2]⟩
      continuous_toFun := by
        apply ContinuousMap.continuous_of_continuous_uncurry
        refine Continuous.subtype_mk ?_ _
        exact (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const
      source' := by ext _; simp [fNeg, yNeg]
      target' := by ext _; simp [fPos, yPos]; norm_num
    }⟩
  have hq : OMA.S_mo_45584.zerothHomotopyMap (OMA.S_mo_45584.incl X Y) ⟦fNeg⟧ =
      OMA.S_mo_45584.zerothHomotopyMap (OMA.S_mo_45584.incl X Y) ⟦fPos⟧ :=
    Quotient.sound hjoined
  have heq : (⟦fNeg⟧ : ZerothHomotopy (OMA.S_mo_45584.CellularMap X Y)) = ⟦fPos⟧ := hinj hq
  rcases Quotient.exact heq with ⟨γ⟩
  let g : I → ℝ := fun t => ((γ t).1 PUnit.unit).1
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun f : C(X, Y) => f PUnit.unit) := continuous_eval_const PUnit.unit
    exact continuous_subtype_val.comp (h1.comp (continuous_subtype_val.comp γ.continuous))
  have hg0 : g 0 = -1 := by
    show ((γ 0).1 PUnit.unit).1 = -1
    rw [γ.source]
    rfl
  have hg1 : g 1 = 1 := by
    show ((γ 1).1 PUnit.unit).1 = 1
    rw [γ.target]
    rfl
  have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := by rw [hg0, hg1]; norm_num
  rcases intermediate_value_Icc zero_le_one hg_cont.continuousOn hmem with ⟨t, _, ht⟩
  have hcell := (γ t).2 0 skeleton0_X
  rcases skeleton0_Y _ hcell with h' | h' <;> linarith [ht, h']

end OMA.P_mo_45584

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_45584.main) :=
  OMA.P_mo_45584.main_disproof
