import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1_H2_R1

-- Credit: @billylubanski
-- Count surviving coloured edges first by the deleted vertex, then by the edge.
open Erdos162 Finset

theorem OMA.solution : OMA.R_Erdos162_erdos_162_R1_H2_R1_H2_R1.H1 := by
  intro n c H b
  let E := H.sym2.filter fun e => ¬ e.IsDiag ∧ c e = b
  have survive (v : Fin n) : colourEdgeCount c (H.erase v) b =
      ∑ e ∈ E, if v ∉ e then (1 : ℕ) else 0 := by
    rw [sum_boole, Nat.cast_id]
    unfold colourEdgeCount
    congr 1
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [E, mem_filter, mk_mem_sym2_iff, mem_erase, Sym2.mem_iff]
      grind
  have count (e : Sym2 (Fin n)) (he : e ∈ E) :
      ∑ v ∈ H, (if v ∉ e then (1 : ℕ) else 0) = H.card - 2 := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [E, mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at he
      have hxy : y ∈ H.erase x := mem_erase.mpr ⟨Ne.symm he.2.1, he.1.2⟩
      have hfilter : H.filter (fun v => v ∉ s(x,y)) = (H.erase x).erase y := by
        ext v
        simp only [mem_filter, Sym2.mem_iff, mem_erase]
        tauto
      rw [sum_boole, Nat.cast_id, hfilter, card_erase_of_mem hxy, card_erase_of_mem he.1.1]
      omega
  simp_rw [survive]
  rw [sum_comm, sum_congr rfl count, sum_const, smul_eq_mul, mul_comm]
  rfl
