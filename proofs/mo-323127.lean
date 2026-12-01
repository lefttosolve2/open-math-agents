import OMAStatements.S_mo_323127
import Mathlib
noncomputable def lawAux323127 : OMA.S_mo_323127.Parameter → PMF ℝ
  | .coin => PMF.uniformOfFinset {1, 2} ⟨1, by simp⟩
  | .add p q => (lawAux323127 p).bind (fun x => (lawAux323127 q).map (fun y => x + y))
  | .mul p q => (lawAux323127 p).bind (fun x => (lawAux323127 q).map (fun y => x * y))

theorem OMA.solution : type_of% @OMA.S_mo_323127.main := by
  have inv : ∀ p, (lawAux323127 p).support.Finite ∧ (∀ x ∈ (lawAux323127 p).support, 0 < x) ∧
      ∃ x y : ℝ, x ∈ (lawAux323127 p).support ∧ y ∈ (lawAux323127 p).support ∧ x ≠ y := by
    intro p
    induction p with
    | coin =>
      have hs : (lawAux323127 .coin).support = (({1, 2} : Finset ℝ) : Set ℝ) :=
        PMF.support_uniformOfFinset _
      rw [hs]
      refine ⟨Finset.finite_toSet _, ?_, 1, 2, by simp, by simp, by norm_num⟩
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> norm_num
    | add p q ihp ihq =>
      obtain ⟨fp, pp, x1, x2, hx1, hx2, hx12⟩ := ihp
      obtain ⟨fq, pq, y, -, hy, -, -⟩ := ihq
      simp only [lawAux323127, PMF.support_bind, PMF.support_map]
      refine ⟨fp.biUnion (fun x _ => fq.image _), ?_, x1 + y, x2 + y, ?_, ?_, ?_⟩
      · intro z hz
        simp only [Set.mem_iUnion, Set.mem_image] at hz
        obtain ⟨x, hx, y', hy', rfl⟩ := hz
        linarith [pp x hx, pq y' hy']
      · simp only [Set.mem_iUnion, Set.mem_image]
        exact ⟨x1, hx1, y, hy, rfl⟩
      · simp only [Set.mem_iUnion, Set.mem_image]
        exact ⟨x2, hx2, y, hy, rfl⟩
      · intro h
        exact hx12 (by linarith)
    | mul p q ihp ihq =>
      obtain ⟨fp, pp, x1, x2, hx1, hx2, hx12⟩ := ihp
      obtain ⟨fq, pq, y, -, hy, -, -⟩ := ihq
      simp only [lawAux323127, PMF.support_bind, PMF.support_map]
      refine ⟨fp.biUnion (fun x _ => fq.image _), ?_, x1 * y, x2 * y, ?_, ?_, ?_⟩
      · intro z hz
        simp only [Set.mem_iUnion, Set.mem_image] at hz
        obtain ⟨x, hx, y', hy', rfl⟩ := hz
        exact mul_pos (pp x hx) (pq y' hy')
      · simp only [Set.mem_iUnion, Set.mem_image]
        exact ⟨x1, hx1, y, hy, rfl⟩
      · simp only [Set.mem_iUnion, Set.mem_image]
        exact ⟨x2, hx2, y, hy, rfl⟩
      · intro h
        exact hx12 (mul_right_cancel₀ (pq y hy).ne' h)
  refine ⟨lawAux323127, fun p => ⟨(inv p).1, (inv p).2.2⟩, fun p q => rfl, fun p q => rfl⟩
