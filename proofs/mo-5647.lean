import OMAStatements.S_mo_5647
import Mathlib

-- Problem: mo-5647
-- Upstream: https://mathoverflow.net/questions/5647
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_5647
open OMA.S_mo_5647

theorem optbij {A B : Type} (f : A → B) : IsBijective (optionMap f) ↔ IsBijective f := by
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · have h2 : optionMap f (some x) = optionMap f (some y) := congrArg some h
      exact Option.some.inj (hi _ _ h2)
    · obtain ⟨o, ho⟩ := hs (some y)
      cases o with
      | none => simp [optionMap] at ho
      | some x => exact ⟨x, Option.some.inj ho⟩
  · rintro ⟨hi, hs⟩
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · cases x with
      | none =>
        cases y with
        | none => rfl
        | some b => simp [optionMap] at h
      | some a =>
        cases y with
        | none => simp [optionMap] at h
        | some b => exact congrArg some (hi a b (Option.some.inj h))
    · cases y with
      | none => exact ⟨none, rfl⟩
      | some b =>
        obtain ⟨a, ha⟩ := hs b
        exact ⟨some a, congrArg some ha⟩

theorem weq_iff {A B : Type} (f : A → B) :
    IsSimpWeakEquivConst (constSimpMap (optionMap f)) ↔ IsBijective f := by
  constructor
  · intro h
    exact (optbij f).mp (h 0)
  · intro h n
    exact (optbij f).mpr h

theorem xs (n : Nat) (h : Nat → Bool) (hz : ∀ k, 1 ≤ k → h k = false) : xorSum n h = h 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change xor (xorSum m h) (h (m + 1)) = h 0
    rw [ih, hz (m + 1) (Nat.succ_le_succ (Nat.zero_le m)), Bool.xor_false]

theorem one_mul_one : fpsMul fpsOne fpsOne = fpsOne := by
  funext n
  unfold fpsMul
  rw [xs]
  · change (true && fpsOne (n - 0)) = fpsOne n
    rw [Bool.true_and, Nat.sub_zero]
  · intro k hk
    cases k with
    | zero => exact absurd hk (by decide)
    | succ j => rfl

theorem unit_zero (u : FpsUnit) : u.1 0 = true := by
  obtain ⟨f, g, hg⟩ := u
  have h := congrFun hg 0
  change (f 0 && g (0 - 0)) = true at h
  cases hf : f 0 with
  | true => exact hf
  | false =>
    change f 0 = false at hf
    rw [hf] at h
    exact Bool.noConfusion h

theorem ne_T (u : FpsUnit) : gmToA1Fps u ≠ fpsT := by
  intro h
  have h0 := unit_zero u
  have h1 : u.1 0 = fpsT 0 := congrFun h 0
  rw [h0] at h1
  exact Bool.noConfusion h1

end OMA.Aux_mo_5647

open OMA.S_mo_5647 OMA.Aux_mo_5647 in
theorem OMA.solution : type_of% @OMA.S_mo_5647.main := by
  refine ⟨⟨fun A B f => weq_iff f, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ne_T, ?_⟩⟩
  · intro S X Y f
    constructor
    · intro h
      have hb : ∀ p : S.Pt, IsBijective ((S.stalk p).map (S.yoneda.map f)) :=
        fun p => (weq_iff _).mp (h p)
      obtain ⟨g, hfg, hgf⟩ := S.conservative (S.yoneda.map f) hb
      obtain ⟨g', hg'⟩ := S.yoneda_full g
      refine ⟨g', ?_, ?_⟩
      · apply S.yoneda_faithful
        rw [S.yoneda.map_comp, hg', hfg, S.yoneda.map_id]
      · apply S.yoneda_faithful
        rw [S.yoneda.map_comp, hg', hgf, S.yoneda.map_id]
    · rintro ⟨g, h1, h2⟩ p
      apply (weq_iff _).mpr
      have e1 : (S.stalk p).map (S.yoneda.map (S.Sm.comp g f)) =
          (S.stalk p).map (S.yoneda.map (S.Sm.id X)) := by rw [h2]
      rw [S.yoneda.map_comp, (S.stalk p).map_comp, S.yoneda.map_id, (S.stalk p).map_id] at e1
      have e2 : (S.stalk p).map (S.yoneda.map (S.Sm.comp f g)) =
          (S.stalk p).map (S.yoneda.map (S.Sm.id Y)) := by rw [h1]
      rw [S.yoneda.map_comp, (S.stalk p).map_comp, S.yoneda.map_id, (S.stalk p).map_id] at e2
      have k1 : ∀ x, (S.stalk p).map (S.yoneda.map g) ((S.stalk p).map (S.yoneda.map f) x) = x :=
        fun x => congrFun e1 x
      have k2 : ∀ y, (S.stalk p).map (S.yoneda.map f) ((S.stalk p).map (S.yoneda.map g) y) = y :=
        fun y => congrFun e2 y
      refine ⟨fun x y h => ?_, fun y => ⟨_, k2 y⟩⟩
      rw [← k1 x, ← k1 y, h]
  · refine ⟨fun _ => false, fun n => decide (n = 1), ?_, rfl⟩
    intro h
    exact Bool.noConfusion (congrFun h 1)
  · rintro ⟨e⟩
    have inj : ∀ x y, e.toFun x = e.toFun y → x = y := by
      intro x y h
      rw [← e.left_inv x, ← e.left_inv y, h]
    have h3 : e.toFun (fun _ => false) = e.toFun (fun _ => true) ∨
        e.toFun (fun _ => false) = e.toFun (fun n => decide (n = 0)) ∨
        e.toFun (fun _ => true) = e.toFun (fun n => decide (n = 0)) := by
      cases e.toFun (fun _ => false) <;> cases e.toFun (fun _ => true) <;>
        cases e.toFun (fun n => decide (n = 0)) <;> simp
    rcases h3 with h | h | h
    · exact Bool.noConfusion (congrFun (inj _ _ h) 0)
    · exact Bool.noConfusion (congrFun (inj _ _ h) 0)
    · exact Bool.noConfusion (congrFun (inj _ _ h) 1)
  · exact ⟨⟨fpsOne, fpsOne, one_mul_one⟩⟩
  · intro u v h
    exact Subtype.ext h
  · intro h
    obtain ⟨_, hs⟩ := (weq_iff _).mp h
    obtain ⟨u, hu⟩ := hs fpsT
    exact ne_T u hu
