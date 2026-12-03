import OMAStatements.S_arxiv_2408_09910
import Mathlib

open Set

private abbrev C := OMA.S_arxiv_2408_09910.Circle

private lemma seqAux (P : ℕ → Prop) (B : ℕ) (h : ∀ n, ∃ k, 0 < k ∧ k < B ∧ P (n+k)) : ∃ v : ℕ → ℕ, 0 < v 0 ∧ v 0 < B ∧ StrictMono v ∧ (∀ j, v (j+1)-v j < B) ∧ ∀ j, P (v j) := by
  choose k hk using h
  let v : ℕ → ℕ := Nat.rec (k 0) (fun _ x => x + k x)
  refine ⟨v, (hk 0).1, (hk 0).2.1, strictMono_nat_of_lt_succ (fun j => Nat.lt_add_of_pos_right (hk (v j)).1), ?_, ?_⟩
  · intro j
    change v j + k (v j) - v j < B
    simpa using (hk (v j)).2.1
  · intro j
    cases j with
    | zero => simpa [v] using (hk 0).2.2
    | succ j => exact (hk (v j)).2.2

 theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09910.main := by
  intro a ha e t ht
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hd : DenseRange (fun n : ℤ => n • (a : C)) := AddCircle.denseRange_zsmul_coe_iff.mpr ha
  let U (n : ℤ) := {p : C × C | dist (e (p.1 + n • (a : C))) p.2 < t}
  have ho (n) : IsOpen (U n) := isOpen_lt (by fun_prop) continuous_const
  have hc : univ ⊆ ⋃ n, U n := by
    intro p _
    let f := fun x : C => e (p.1 + x)
    have hf : Continuous f := by dsimp [f]; fun_prop
    obtain ⟨n, hn⟩ := hd.exists_mem_open ((Metric.isOpen_ball.preimage hf)) (show (f ⁻¹' Metric.ball p.2 t).Nonempty from ⟨e.symm p.2 - p.1, by simp [f, Metric.mem_ball, ht, add_comm p.1]⟩)
    exact mem_iUnion.mpr ⟨n, by simpa [U, f, add_smul, add_assoc] using hn⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let b := s.sup Int.natAbs + 1
  refine ⟨2*b+1, fun r q => seqAux (fun i => dist (e (r + i • (a : C))) q < t) (2*b+1) ?_⟩
  intro m
  obtain ⟨n, hn, h⟩ := mem_iUnion₂.mp (hs (show (r + ((m+b : ℕ) : ℤ) • (a : C), q) ∈ univ from trivial))
  have hb : n.natAbs < b := Nat.lt_succ_of_le (Finset.le_sup hn)
  let k := ((b : ℤ) + n).toNat
  have hk : (k : ℤ) = b + n := by dsimp [k]; omega
  refine ⟨k, by omega, by omega, ?_⟩
  change dist (e ((r + _ ) + n • (a : C))) q < t at h
  rw [add_assoc, ← add_smul] at h
  have he : (((m+k : ℕ) : ℤ)) = ((m+b : ℕ) : ℤ) + n := by omega
  simpa only [← he, natCast_zsmul] using h
