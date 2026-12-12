import OMAStatements.S_mse_1558028
import Mathlib.Tactic.SplitIfs

open OMA.S_mse_1558028

namespace OMA.P_mse_1558028

universe u

theorem map_face {H G : Type u} [Group H] [Group G] (f : H →* G)
    {n : ℕ} (k : Fin (n + 2)) (x : BarSimplex H (n + 1)) :
    barMap f (barFace k x) = barFace k (barMap f x) := by
  funext i
  simp only [barMap, barFace]
  split_ifs <;> simp only [map_mul]

end OMA.P_mse_1558028

open OMA.P_mse_1558028

theorem OMA.solution : type_of% @OMA.S_mse_1558028.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H G _ _ f n
    refine ⟨fun k x => map_face f k x, ?_⟩
    intro k x
    funext i
    simp only [barMap, barDegen]
    split_ifs <;> simp only [map_one]
  · intro H G _ _ f hf
    have h : f 1 = f 1 * f 1 := by
      simpa only [one_mul] using hf 1 1
    have hOne : f 1 = 1 := mul_left_cancel (calc
      f 1 * f 1 = f 1 := h.symm
      _ = f 1 * 1 := (mul_one _).symm)
    let φ : H →* G := { toFun := f, map_one' := hOne, map_mul' := hf }
    exact ⟨φ, fun _ => rfl, fun _ k x => map_face φ k x⟩
  · refine ⟨fun _ _ => false, fun a b => a && b, ?_, ?_, ?_⟩
    · intro a b c
      rfl
    · intro a b c
      cases a <;> cases b <;> cases c <;> rfl
    · rintro ⟨h, hh⟩
      have h00 := hh false false
      have h11 := hh true true
      cases hf : h false <;> cases ht : h true <;>
        simp [z2Add, hf, ht] at h00 h11
  · refine ⟨fun a b c => a && b && c, ?_, ?_⟩
    · intro a b c d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    · rintro ⟨μ, hμ⟩
      have h001 := hμ false false true
      have h100 := hμ true false false
      have h111 := hμ true true true
      cases h00 : μ false false <;> cases h01 : μ false true <;>
        cases h10 : μ true false <;> cases h11 : μ true true <;>
        simp [z2Add, h00, h01, h10, h11] at h001 h100 h111
