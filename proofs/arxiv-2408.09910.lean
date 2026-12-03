import OMAStatements.S_arxiv_2408_09910

open Set Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09910.main := by
  classical
  intro a ha e τ hτ
  letI : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  let c : OMA.S_arxiv_2408_09910.Circle := a
  have hd : DenseRange (fun i : ℤ => i • c) := AddCircle.denseRange_zsmul_coe_iff.mpr ha
  let U (i : ℤ) : Set (OMA.S_arxiv_2408_09910.Circle × OMA.S_arxiv_2408_09910.Circle) := {p | dist (e (p.1+i • c)) p.2 < τ}
  have hU (i : ℤ) : IsOpen (U i) :=
    isOpen_lt ((e.continuous.comp (continuous_fst.add continuous_const)).dist continuous_snd) continuous_const
  have hall : (univ : Set (OMA.S_arxiv_2408_09910.Circle × OMA.S_arxiv_2408_09910.Circle)) ⊆ ⋃ i, U i := by
    rintro ⟨r,s⟩ _
    let V : Set OMA.S_arxiv_2408_09910.Circle := (fun z => e (r+z)) ⁻¹' Metric.ball s τ
    have ho : IsOpen V := Metric.isOpen_ball.preimage (e.continuous.comp (continuous_const.add continuous_id))
    have he : V.Nonempty := by
      refine ⟨e.symm s-r,?_⟩
      change dist (e (r+(e.symm s-r))) s < τ
      rw [show r+(e.symm s-r) = e.symm s by abel,e.apply_symm_apply,dist_self]
      exact hτ
    obtain ⟨i,hi⟩ := hd.exists_mem_open ho he
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U hU hall
  let M := ∑ i ∈ I, i.natAbs
  let J : ℤ := (M:ℤ)+1
  let N := 2*M+2
  have hvis (r s : OMA.S_arxiv_2408_09910.Circle) : ∃ k : ℕ, 0 < k ∧ k < N ∧ dist (e (r+k • c)) s < τ := by
    have h := hI (mem_univ (r+J • c,s))
    obtain ⟨i,hi,hUi⟩ := mem_iUnion₂.mp h
    have habs : i.natAbs ≤ M := single_le_sum (fun _ _ => Nat.zero_le _) hi
    have hlo : -((i.natAbs : ℕ):ℤ) ≤ i := by omega
    have hhi : i ≤ (i.natAbs:ℤ) := by omega
    let k := (J+i).toNat
    have hk : (k:ℤ) = J+i := by dsimp [k,J]; omega
    have hpos : 0 < k := by dsimp [J] at hk; omega
    have hN : k < N := by dsimp [N,J] at *; omega
    refine ⟨k,hpos,hN,?_⟩
    change dist (e ((r+J • c)+i • c)) s < τ at hUi
    rw [add_assoc,← add_zsmul,← hk,natCast_zsmul] at hUi
    exact hUi
  refine ⟨N,fun r s => ?_⟩
  let v (w : OMA.S_arxiv_2408_09910.Circle) := (hvis w s).choose
  have hv (w : OMA.S_arxiv_2408_09910.Circle) : 0 < v w ∧ v w < N ∧ dist (e (w+v w • c)) s < τ :=
    (hvis w s).choose_spec
  let visits : ℕ → ℕ := Nat.rec (v r) (fun _ t => t+v (r+t • c))
  have hs (j : ℕ) : visits (j+1) = visits j+v (r+visits j • c) := rfl
  refine ⟨visits,(hv r).1,(hv r).2.1,strictMono_nat_of_lt_succ (fun j => ?_),
    fun j => ?_,?_⟩
  · rw [hs]
    exact Nat.lt_add_of_pos_right (hv _).1
  · rw [hs,Nat.add_sub_cancel_left]
    exact (hv _).2.1
  · intro j
    cases j with
    | zero => exact (hv r).2.2
    | succ j =>
      change dist (e (r+visits (j+1) • c)) s < τ
      rw [hs,add_nsmul,← add_assoc]
      exact (hv _).2.2
