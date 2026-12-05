import OMAStatements.S_arxiv_2408_09910

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09910.main := by
  classical
  intro a ha e τ hτ
  let C := OMA.S_arxiv_2408_09910.Circle
  let θ : C := (a : C)
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hDense : DenseRange (fun k : ℤ => k • θ) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr ha
  let U (k : ℤ) : Set (C × C) :=
    {p | dist (e (p.1 + k • θ)) p.2 < τ}
  have hOpen (k : ℤ) : IsOpen (U k) :=
    isOpen_lt ((e.continuous.comp (continuous_fst.add continuous_const)).dist continuous_snd)
      continuous_const
  have hCover : (univ : Set (C × C)) ⊆ ⋃ k, U k := by
    rintro ⟨r, s⟩ _
    let f : C ≃ₜ C := (Homeomorph.addLeft r).trans e
    have hOrbit := f.surjective.denseRange.comp hDense f.continuous
    obtain ⟨k, hk⟩ := hOrbit.exists_dist_lt s hτ
    refine mem_iUnion.mpr ⟨k, ?_⟩
    change dist (e (r + k • θ)) s < τ
    rw [dist_comm]
    exact hk
  obtain ⟨indices, hFinite⟩ := isCompact_univ.elim_finite_subcover U hOpen hCover
  let B := indices.sup Int.natAbs
  -- Shifting the start by more than B makes each selected time positive.
  let shift := B + 1
  let N := B + B + 2
  have hPositive (r s : C) :
      ∃ n : ℕ, 0 < n ∧ n < N ∧ dist (e (r + n • θ)) s < τ := by
    obtain ⟨k, hk, hHit⟩ := mem_iUnion₂.mp (hFinite (mem_univ (r + shift • θ, s)))
    have hBound : k.natAbs ≤ B := Finset.le_sup hk
    have hAbs : |k| ≤ (B : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hBound
    obtain ⟨hLower, hUpper⟩ := abs_le.mp hAbs
    let m : ℤ := (shift : ℤ) + k
    have hm : 0 < m := by
      dsimp [m, shift]
      omega
    let n := m.toNat
    have hn : (n : ℤ) = m := Int.toNat_of_nonneg hm.le
    refine ⟨n, by omega, ?_, ?_⟩
    · dsimp [m, shift] at hn
      dsimp [N]
      omega
    · have hSmul : n • θ = shift • θ + k • θ := by
        rw [← natCast_zsmul θ n, hn]
        change ((shift : ℤ) + k) • θ = _
        rw [add_zsmul, natCast_zsmul]
      rw [hSmul, ← add_assoc]
      exact hHit
  choose step hStepPos hStepLt hStepHit using hPositive
  refine ⟨N, ?_⟩
  intro r s
  let visits : ℕ → ℕ :=
    Nat.rec (step r s) (fun _ t => t + step (r + t • θ) s)
  have hSucc (j : ℕ) :
      visits (j + 1) = visits j + step (r + visits j • θ) s := rfl
  refine ⟨visits, hStepPos r s, hStepLt r s, strictMono_nat_of_lt_succ ?_, ?_, ?_⟩
  · intro j
    rw [hSucc]
    exact Nat.lt_add_of_pos_right (hStepPos _ _)
  · intro j
    rw [hSucc, Nat.add_sub_cancel_left]
    exact hStepLt _ _
  · intro j
    change dist (e (r + visits j • θ)) s < τ
    cases j with
    | zero => exact hStepHit r s
    | succ j =>
      rw [hSucc, add_nsmul, ← add_assoc]
      exact hStepHit _ _
