import OMAStatements.S_mo_444289
import Mathlib

/-! The filtration by constant degree kills the product `x·x = x²` (degree 1 ≠ 2), so the bar
differential vanishes and off-diagonal cycles are zero. For `ℚ[x]/(x³)` with the internal grading
the chain `[x, x²]` (length 2, weight 3) is a cycle, while the only weight-3 chains of length 3 are
multiples of `[x,x,x]`, whose boundary is `[x²,x] - [x,x²]`. A graded table equals its own
filtration table. -/

namespace OMA.Helpers

open OMA.S_mo_444289

theorem bar444289_push_zero {B : Type} (x : B) : push x (0 : Chains B) = 0 := by
  simp [push]

theorem bar444289_push_single {B : Type} (x : B) (w : List B) (c : ℚ) :
    push x (Finsupp.single w c) = Finsupp.single (x :: w) c := by
  simp [push, Finsupp.sum_single_index]

theorem bar444289_bd_single {B : Type} (m : MulTable B) (w : List B) (c : ℚ) :
    bd m (Finsupp.single w c) = c • bdWord m w := by
  simp [bd, Finsupp.sum_single_index]

theorem bar444289_triv_word {B : Type} (w : List B) :
    bdWord (fun _ _ => (none : Option B)) w = 0 := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y w =>
      simp only [bdWord]
      rw [ih, bar444289_push_zero, sub_zero]

theorem bar444289_triv_koszul :
    Koszul (fun _ _ => (none : Option Bool)) (fun _ => 1) := by
  intro n j hnj v hv _
  refine ⟨0, by simp [pureDeg], ?_⟩
  have hv0 : v = 0 := by
    ext w
    by_contra hw
    have := hv w (Finsupp.mem_support_iff.mpr hw)
    simp at this
    omega
  rw [hv0]; simp [bd]

theorem bar444289_gr_cubic : gr cubic (fun _ => 1) = fun _ _ => none := by
  funext x y; cases x <;> cases y <;> rfl

theorem bar444289_word3 (w : List Bool) (h : w.length = 3 ∧ (w.map degree).sum = 3) :
    w = [false, false, false] := by
  obtain ⟨hl, hs⟩ := h
  match w, hl with
  | [a, b, c], _ =>
    cases a <;> cases b <;> cases c <;> simp_all [degree]

theorem bar444289_cubic_word3 :
    bdWord cubic [false, false, false] =
      Finsupp.single [true, false] 1 - Finsupp.single [false, true] 1 := by
  have h2 : bdWord cubic [false, false] = Finsupp.single [true] 1 := by
    simp only [bdWord, cubic]
    rw [bar444289_push_zero, sub_zero]
  simp only [bdWord, cubic] at h2 ⊢
  rw [h2, bar444289_push_single]

theorem bar444289_not_koszul : ¬ Koszul cubic degree := by
  intro H
  have hcyc : bd cubic (Finsupp.single [false, true] 1) = 0 := by
    rw [bar444289_bd_single]
    simp only [bdWord, cubic]
    rw [bar444289_push_zero, sub_zero, smul_zero]
  have hpure : pureDeg degree 2 3 (Finsupp.single [false, true] (1 : ℚ)) := by
    intro w hw
    rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hw
    subst hw; simp [degree]
  obtain ⟨u, hu, hbu⟩ := H 2 3 (by decide) _ hpure hcyc
  have hu1 : u = Finsupp.single [false, false, false] (u [false, false, false]) := by
    ext w
    by_cases hw : w = [false, false, false]
    · subst hw; simp
    · rw [Finsupp.single_apply, if_neg (Ne.symm hw)]
      by_contra hne
      exact hw (bar444289_word3 w (hu w (Finsupp.mem_support_iff.mpr hne)))
  rw [hu1, bar444289_bd_single, bar444289_cubic_word3] at hbu
  have e1 := congrArg (fun f => f [true, false]) hbu
  have e2 := congrArg (fun f => f [false, true]) hbu
  simp [Finsupp.single_apply] at e1 e2
  rw [e1] at e2
  norm_num at e2

theorem bar444289_graded (B : Type) (m : MulTable B) (d : B → ℕ)
    (hm : ∀ x y z, m x y = some z → d z = d x + d y) : gr m d = m := by
  funext x y
  simp only [gr]
  cases h : m x y with
  | none => rfl
  | some z => simp [hm x y z h]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_444289.main := by
  refine ⟨⟨?_, bar444289_not_koszul⟩, fun B m d hm hK => ?_⟩
  · rw [bar444289_gr_cubic]; exact bar444289_triv_koszul
  · rwa [bar444289_graded B m d hm] at hK
