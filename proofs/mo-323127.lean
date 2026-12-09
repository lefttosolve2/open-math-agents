import OMAStatements.S_mo_323127
import Mathlib

namespace OMA.S_mo_323127

noncomputable def lawF : Parameter → PMF ℝ
  | .coin => PMF.uniformOfFinset {1, 2} ⟨1, by simp⟩
  | .add p q => (lawF p).bind (fun x => (lawF q).map (fun y => x + y))
  | .mul p q => (lawF p).bind (fun x => (lawF q).map (fun y => x * y))

theorem inv (p : Parameter) : (lawF p).support.Finite ∧ (∀ x ∈ (lawF p).support, 0 < x) ∧
    ∃ a b : ℝ, a ∈ (lawF p).support ∧ b ∈ (lawF p).support ∧ a < b := by
  induction p
  case coin =>
    rw [show (lawF .coin).support = ↑({1, 2} : Finset ℝ) from PMF.support_uniformOfFinset _]
    refine ⟨Finset.finite_toSet _, ?_, 1, 2, by simp, by simp, by norm_num⟩
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num
  all_goals
    rename_i p q hp hq
    obtain ⟨fp, pp, a, b, ha, hb, hab⟩ := hp
    obtain ⟨fq, pq, c, d, hc, hd, hcd⟩ := hq
    simp only [lawF, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image]
    refine ⟨fp.biUnion fun x _ => fq.image _, ?_, _, _, ⟨a, ha, c, hc, rfl⟩,
      ⟨b, hb, d, hd, rfl⟩, ?_⟩
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      first | exact add_pos (pp x hx) (pq y hy) | exact mul_pos (pp x hx) (pq y hy)
    · first
      | exact add_lt_add hab hcd
      | exact (mul_lt_mul_of_pos_right hab (pq c hc)).trans (mul_lt_mul_of_pos_left hcd (pp b hb))

end OMA.S_mo_323127

open OMA.S_mo_323127 in
theorem OMA.solution : type_of% @OMA.S_mo_323127.main := by
  refine ⟨lawF, fun p => ?_, fun p q => rfl, fun p q => rfl⟩
  obtain ⟨hf, -, a, b, ha, hb, hab⟩ := inv p
  exact ⟨hf, a, b, ha, hb, hab.ne⟩
