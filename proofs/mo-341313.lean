import OMAStatements.S_mo_341313
import Mathlib

open DihedralGroup OMA.S_mo_341313

private def idx {p : ℕ} : DihedralGroup p → ZMod p
  | sr a => a
  | r _ => 0

private lemma rel_iff {p : ℕ} (a b c : ZMod p) : sr c = sr a * sr b * (sr a)⁻¹ ↔ 2 * a = b + c := by
  simp only [inv_sr, sr_mul_sr, r_mul_sr, sr.injEq]
  constructor <;> intro h <;> linear_combination -h

theorem OMA.solution : type_of% @OMA.S_mo_341313.main := by
  intro p n m cr
  refine ⟨{ toFun := fun c => ⟨fun i => sr (c.1 i), fun i => ⟨c.1 i, rfl⟩,
              fun k => (rel_iff _ _ _).2 (c.2 k)⟩
            invFun := fun x => ⟨fun i => idx (x.1 i), fun k => ?_⟩
            left_inv := fun c => rfl
            right_inv := fun x => Subtype.ext <| funext fun i => ?_ }, fun c i => rfl⟩
  · have h := x.2.2 k
    obtain ⟨a, ha⟩ := x.2.1 (cr k).1
    obtain ⟨b, hb⟩ := x.2.1 (cr k).2.1
    obtain ⟨c, hc⟩ := x.2.1 (cr k).2.2
    simp only [ha, hb, hc, idx, rel_iff] at h ⊢
    exact h
  · obtain ⟨a, ha⟩ := x.2.1 i
    simp only [ha, idx]
