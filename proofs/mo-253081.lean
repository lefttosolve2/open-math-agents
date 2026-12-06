import OMAStatements.S_mo_253081

open OMA.S_mo_253081

noncomputable section

private theorem torusCoords_mul (g h : Torus) (i : Fin 4) :
    torusCoords (g * h) i = torusCoords g i * torusCoords h i := by
  fin_cases i <;> simp [torusCoords, mul_comm]

private theorem torusCoords_range : Set.range torusCoords = TorusPoints := by
  ext z
  constructor
  · rintro ⟨g, rfl⟩
    simp [TorusPoints, torusCoords]
  · rintro ⟨h₁, h₂⟩
    have h₀ : z 0 ≠ 0 := by
      intro h
      simp [h] at h₁
    have h₃ : z 2 ≠ 0 := by
      intro h
      simp [h] at h₂
    let g₁ : ℂˣ := Units.mk0 (z 0) h₀
    let g₂ : ℂˣ := Units.mk0 (z 2) h₃
    have hv : ((g₁⁻¹ : ℂˣ) : ℂ) = z 1 := by
      apply mul_left_cancel₀ h₀
      calc
        z 0 * ((g₁⁻¹ : ℂˣ) : ℂ) = 1 := by change (g₁ : ℂ) * _ = _; simp
        _ = z 0 * z 1 := h₁.symm
    have ht : ((g₂⁻¹ : ℂˣ) : ℂ) = z 3 := by
      apply mul_left_cancel₀ h₃
      calc
        z 2 * ((g₂⁻¹ : ℂˣ) : ℂ) = 1 := by change (g₂ : ℂ) * _ = _; simp
        _ = z 2 * z 3 := h₂.symm
    refine ⟨(g₁, g₂), ?_⟩
    funext i
    fin_cases i <;> first | rfl | exact hv | exact ht

private theorem algebraicAction_and_characters :
    (∀ g h p, act (g * h) p = act g (act h p)) ∧
    (∀ p, act 1 p = p) ∧
    (∀ i : Fin 4, ∃ f : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ, ∀ (g : Torus) (p : Affine4),
      MvPolynomial.eval (Sum.elim (torusCoords g) p) f = act g p i) ∧
    (∀ g, MvPolynomial.eval (torusCoords g) (MvPolynomial.X 0) = (character g : ℂ)) ∧
    (∀ g, MvPolynomial.eval (torusCoords g) (MvPolynomial.X 1) = (oppositeCharacter g : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g h p
    funext i
    simp [act, torusCoords_mul, mul_assoc]
  · intro p
    funext i
    fin_cases i <;> simp [act, torusCoords]
  · intro i
    exact ⟨MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i), by
      intro g p
      simp [act]⟩
  · intro g
    simp [torusCoords, character]
  · intro g
    simp [torusCoords, character, oppositeCharacter]

/-- A diagonal element of this split torus can be unipotent only at the identity. -/
private theorem identity_of_unipotent (g : Torus)
    (h : IsNilpotent (Matrix.diagonal (torusCoords g) - 1)) : g = 1 := by
  obtain ⟨n, hn⟩ := h
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_pow] at hn
  have coords (i : Fin 4) : torusCoords g i = 1 := by
    have hpow : (torusCoords g i - 1) ^ n = 0 := by
      simpa using congrArg (fun m : Matrix (Fin 4) (Fin 4) ℂ => m i i) hn
    apply sub_eq_zero.mp
    by_contra hne
    exact (pow_ne_zero n hne) hpow
  apply Prod.ext
  · apply Units.ext
    simpa [torusCoords] using coords 0
  · apply Units.ext
    simpa [torusCoords] using coords 2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253081.main) := by
  intro claimed
  let curve : ℝ → Affine4 := fun r => ![1, 1, (r : ℂ), 0]
  let p : Affine4 := curve 1
  have hplus : Semistable character p := by
    refine ⟨1, Nat.one_pos, MvPolynomial.X 0, ?_, ?_⟩
    · simp [p, curve]
    · intro g q
      simp [act, torusCoords, character]
  have hminus : Semistable oppositeCharacter p := by
    refine ⟨1, Nat.one_pos, MvPolynomial.X 1, ?_, ?_⟩
    · simp [p, curve]
    · intro g q
      simp [act, torusCoords, character, oppositeCharacter]
  obtain ⟨I, hI⟩ := claimed p hplus hminus
  have hcurve : Continuous curve := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [curve, Complex.continuous_ofReal] <;> exact continuous_const
  have hp_r {r : ℝ} (hr : 0 < r) :
      curve r ∈ Set.range (fun g : Torus => act g p) := by
    let u : ℂˣ := Units.mk0 (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')
    refine ⟨(1, u), ?_⟩
    funext i
    fin_cases i <;> simp [act, torusCoords, u, p, curve]
  have hzero : curve 0 ∈ MvPolynomial.zeroLocus ℂ I := by
    rw [MvPolynomial.mem_zeroLocus_iff]
    simp only [MvPolynomial.aeval_eq_eval]
    intro f hf
    let zeros : Set ℝ := {r | MvPolynomial.eval (curve r) f = 0}
    have hclosed : IsClosed zeros :=
      isClosed_singleton.preimage ((MvPolynomial.continuous_eval f).comp hcurve)
    have hin : Set.Ioi (0 : ℝ) ⊆ zeros := by
      intro r hr
      have hz : curve r ∈ MvPolynomial.zeroLocus ℂ I := hI ▸ hp_r hr
      change MvPolynomial.eval (curve r) f = 0
      exact (MvPolynomial.mem_zeroLocus_iff.mp hz) f hf
    have h0 : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
      rw [closure_Ioi]
      exact Set.mem_Ici.mpr le_rfl
    exact (closure_minimal hin hclosed) h0
  have hone : curve 0 ∈ Set.range (fun g : Torus => act g p) := by rw [hI]; exact hzero
  obtain ⟨g, hg⟩ := hone
  have hbad : (g.2 : ℂ) = 0 := by
    simpa [act, torusCoords, p, curve] using congrFun hg (2 : Fin 4)
  exact (Units.ne_zero g.2) hbad

end
