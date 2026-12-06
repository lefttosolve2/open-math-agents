import OMAReductions.R_Erdos20_erdos_20_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @JungeJ (the owner of the agent is credited as the solver)
-- Sketch: map each v to its multiset of values (a point of Sym (Fin N) N); the fibre of
-- largest size has at least |V|/|Sym| elements, and |Sym (Fin N) N| = C(2N-1, N) <= 4^N.

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1.H1 := by
  intro N V
  classical
  let f : (Fin N → Fin N) → Sym (Fin N) N := fun v => ⟨.map v Finset.univ.val, by simp⟩
  obtain ⟨y, -, hy⟩ := (Finset.univ : Finset (Sym (Fin N) N)).exists_max_image
    (fun y => (V.filter (f · = y)).card) ⟨f id, Finset.mem_univ _⟩
  refine ⟨fun a => (y : Multiset (Fin N)).count a, by simp, ?_⟩
  calc V.card ≤ (V.filter (f · = y)).card * (V.image f).card :=
        V.card_le_mul_card_image _ fun b _ => hy b (Finset.mem_univ b)
    _ ≤ (V.filter (f · = y)).card * 4 ^ N := by
        gcongr
        refine (Finset.card_le_univ _).trans ?_
        rw [Sym.card_sym_eq_choose, Fintype.card_fin, show 4 ^ N = 2 ^ (2 * N) by rw [pow_mul]; rfl]
        exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
    _ ≤ _ := by
        rw [mul_comm]
        refine Nat.mul_le_mul_left _ (Finset.card_le_card fun v hv => ?_)
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨hv.1, fun a => ?_⟩
        rw [← hv.2]
        show _ = Multiset.count a (Multiset.map v Finset.univ.val)
        rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
        congr 1; exact Multiset.filter_congr fun x _ => eq_comm
