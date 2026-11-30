import OMAStatements.S_oeis_a073365

namespace OMA.AuxA073365

open MvPolynomial

theorem key {n : ℕ} (S : Set ℂ) (x0 : Fin n → ℂ) (hxS : ∀ i, x0 i ∈ S)
    (hS : ∀ s ∈ S, ∃ k : ℕ, 0 < k ∧ ∃ p : MvPolynomial (Fin n) ℚ,
      s ^ k = MvPolynomial.aeval x0 p)
    (hle : (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S)) :
    AlgebraicIndependent ℚ x0 := by
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S
  have hSF : ∀ s ∈ S, s ∈ F := fun s hs => IntermediateField.subset_adjoin ℚ S hs
  let x : Fin n → F := fun i => ⟨x0 i, hSF _ (hxS i)⟩
  let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range x)
  have h1 : ∀ s (hs : s ∈ S),
      IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) (⟨s, hSF s hs⟩ : F) := by
    intro s hs
    obtain ⟨k, hk, p, hp⟩ := hS s hs
    apply IsAlgebraic.of_pow hk
    have hmem : MvPolynomial.aeval x p ∈ Algebra.adjoin ℚ (Set.range x) := by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
    have heq : (⟨s, hSF s hs⟩ : F) ^ k
        = algebraMap (Algebra.adjoin ℚ (Set.range x)) F ⟨_, hmem⟩ := by
      apply Subtype.ext
      show (s ^ k : ℂ) = F.val (MvPolynomial.aeval x p)
      have hh := MvPolynomial.comp_aeval_apply (f := x) F.val p
      exact hp.trans hh.symm
    rw [heq]
    exact isAlgebraic_algebraMap _
  let M : IntermediateField ℚ F := (algebraicClosure K F).restrictScalars ℚ
  have hle' : F ≤ M.map F.val := by
    refine IntermediateField.adjoin_le_iff.mpr (fun s hs => ?_)
    show s ∈ F.val '' (M : Set F)
    refine ⟨⟨s, hSF s hs⟩, ?_, rfl⟩
    show (⟨s, hSF s hs⟩ : F) ∈ algebraicClosure K F
    rw [mem_algebraicClosure_iff]
    exact IntermediateField.isAlgebraic_adjoin_iff.mpr (h1 s hs)
  have h2 : ∀ y : F, IsAlgebraic K y := by
    intro y
    have hy : (y : ℂ) ∈ F.val '' (M : Set F) := hle' y.2
    obtain ⟨m, hm, hmy⟩ := hy
    have hmy' : m = y := Subtype.ext hmy
    have hm' : m ∈ algebraicClosure K F := hm
    rw [mem_algebraicClosure_iff] at hm'
    rw [← hmy']
    exact hm'
  have h3 : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) F :=
    ⟨fun y => IntermediateField.isAlgebraic_adjoin_iff.mp (h2 y)⟩
  have hb : IsTranscendenceBasis ℚ x :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ x
      (by rw [Cardinal.mk_fin]; exact hle)
  exact hb.1.map' (f := F.val) Subtype.val_injective

theorem logpi_pos : 0 < Real.log Real.pi :=
  Real.log_pos (by linarith [Real.pi_gt_three])

theorem core
    (h2 : AlgebraicIndependent ℚ
      (![((Real.log Real.pi : ℝ) : ℂ), ((Real.pi : ℝ) : ℂ)] : Fin 2 → ℂ))
    (m : ℤ) (c : ℕ) (hc : 0 < c)
    (h : (m : ℝ) * Real.log Real.pi + (c : ℝ) * Real.log (Real.log Real.pi) = 0) : False := by
  have hL := logpi_pos
  have e1 : ∀ k : ℕ, Real.exp ((k : ℝ) * Real.log Real.pi) = Real.pi ^ k := fun k => by
    rw [Real.exp_nat_mul, Real.exp_log Real.pi_pos]
  have e2 : Real.exp ((c : ℝ) * Real.log (Real.log Real.pi)) = Real.log Real.pi ^ c := by
    rw [Real.exp_nat_mul, Real.exp_log hL]
  rcases m with k | k
  · have h' : (k : ℝ) * Real.log Real.pi + (c : ℝ) * Real.log (Real.log Real.pi) = 0 := by
      simpa using h
    have hR : Real.pi ^ k * Real.log Real.pi ^ c = 1 := by
      rw [← e1, ← e2, ← Real.exp_add, h', Real.exp_zero]
    have hC : ((Real.pi : ℝ) : ℂ) ^ k * ((Real.log Real.pi : ℝ) : ℂ) ^ c = 1 := by
      exact_mod_cast hR
    have hP := h2.eq_zero_of_aeval_eq_zero (X 1 ^ k * X 0 ^ c - 1) (by simp [hC])
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) hP
    simp [hc.ne'] at this
  · have h' : (c : ℝ) * Real.log (Real.log Real.pi) = ((k + 1 : ℕ) : ℝ) * Real.log Real.pi := by
      have hk : ((Int.negSucc k : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [hk] at h; linarith
    have hR : Real.log Real.pi ^ c = Real.pi ^ (k + 1) := by
      rw [← e1, ← e2, h']
    have hC : ((Real.log Real.pi : ℝ) : ℂ) ^ c = ((Real.pi : ℝ) : ℂ) ^ (k + 1) := by
      exact_mod_cast hR
    have hP := h2.eq_zero_of_aeval_eq_zero (X 0 ^ c - X 1 ^ (k + 1)) (by simp [hC])
    have := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℚ)) hP
    simp [hc.ne'] at this

theorem li2 : LinearIndependent ℚ
    (![((Real.pi : ℝ) : ℂ) * Complex.I, ((Real.log Real.pi : ℝ) : ℂ)] : Fin 2 → ℂ) := by
  have hL := logpi_pos
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : (g 0 : ℂ) * (((Real.pi : ℝ) : ℂ) * Complex.I)
      + (g 1 : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) = 0 := by
    simpa [Fin.sum_univ_two, Rat.smul_def] using hg
  have him : (g 0 : ℝ) * Real.pi = 0 := by
    have := congrArg Complex.im hg'
    simpa using this
  have hre : (g 1 : ℝ) * Real.log Real.pi = 0 := by
    have := congrArg Complex.re hg'
    simpa using this
  have h0 : g 0 = 0 := by
    rcases mul_eq_zero.mp him with h | h
    · exact_mod_cast h
    · exact absurd h Real.pi_ne_zero
  have h1 : g 1 = 0 := by
    rcases mul_eq_zero.mp hre with h | h
    · exact_mod_cast h
    · exact absurd h hL.ne'
  intro i
  fin_cases i
  · exact h0
  · exact h1

theorem li3
    (h2 : AlgebraicIndependent ℚ
      (![((Real.log Real.pi : ℝ) : ℂ), ((Real.pi : ℝ) : ℂ)] : Fin 2 → ℂ)) :
    LinearIndependent ℚ
    (![((Real.pi : ℝ) : ℂ) * Complex.I, ((Real.log Real.pi : ℝ) : ℂ),
       ((Real.log (Real.log Real.pi) : ℝ) : ℂ)] : Fin 3 → ℂ) := by
  have hL := logpi_pos
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : (g 0 : ℂ) * (((Real.pi : ℝ) : ℂ) * Complex.I)
      + (g 1 : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)
      + (g 2 : ℂ) * ((Real.log (Real.log Real.pi) : ℝ) : ℂ) = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def] using hg
  have him : (g 0 : ℝ) * Real.pi = 0 := by
    have := congrArg Complex.im hg'
    simpa using this
  have hre : (g 1 : ℝ) * Real.log Real.pi
      + (g 2 : ℝ) * Real.log (Real.log Real.pi) = 0 := by
    have := congrArg Complex.re hg'
    simpa using this
  have h0 : g 0 = 0 := by
    rcases mul_eq_zero.mp him with h | h
    · exact_mod_cast h
    · exact absurd h Real.pi_ne_zero
  have h12 : g 1 = 0 ∧ g 2 = 0 := by
    by_cases hc : g 2 = 0
    · refine ⟨?_, hc⟩
      rw [hc] at hre
      have hre' : (g 1 : ℝ) * Real.log Real.pi = 0 := by simpa using hre
      rcases mul_eq_zero.mp hre' with h | h
      · exact_mod_cast h
      · exact absurd h hL.ne'
    · exfalso
      have hc' : (g 2 : ℝ) ≠ 0 := by exact_mod_cast hc
      obtain ⟨r, hrdef⟩ : ∃ r : ℚ, r = -(g 1) / (g 2) := ⟨_, rfl⟩
      have hLL : Real.log (Real.log Real.pi) = (r : ℝ) * Real.log Real.pi := by
        rw [hrdef]; push_cast; field_simp; linarith
      have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
      have hr : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
      have hx : (r.den : ℝ) * ((r.num : ℝ) / (r.den : ℝ) * Real.log Real.pi)
          = (r.num : ℝ) * Real.log Real.pi := by
        field_simp
      refine core h2 (-r.num) r.den r.den_pos ?_
      rw [hLL, hr, hx]; push_cast; ring
  intro i
  fin_cases i
  · exact h0
  · exact h12.1
  · exact h12.2

end OMA.AuxA073365

open OMA.AuxA073365 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a073365.main := by
  intro hSch
  have hL := logpi_pos
  have eL : Complex.exp ((Real.log Real.pi : ℝ) : ℂ) = ((Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
  have eLL : Complex.exp ((Real.log (Real.log Real.pi) : ℝ) : ℂ)
      = ((Real.log Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hL]
  have ePi : Complex.exp (((Real.pi : ℝ) : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  have h2 : AlgebraicIndependent ℚ
      (![((Real.log Real.pi : ℝ) : ℂ), ((Real.pi : ℝ) : ℂ)] : Fin 2 → ℂ) := by
    refine key (n := 2) _ _ ?_ ?_ (hSch 2 _ li2)
    · intro i
      fin_cases i
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inr ⟨1, eL⟩
    · rintro s (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i
      · exact ⟨2, by norm_num, -(X 1) ^ 2, by simp [mul_pow]⟩
      · exact ⟨1, one_pos, X 0, by simp⟩
      · exact ⟨1, one_pos, -1, by simp [ePi]⟩
      · exact ⟨1, one_pos, X 1, by simp [eL]⟩
  have h3 : AlgebraicIndependent ℚ
      (![((Real.pi : ℝ) : ℂ), ((Real.log Real.pi : ℝ) : ℂ),
        ((Real.log (Real.log Real.pi) : ℝ) : ℂ)] : Fin 3 → ℂ) := by
    refine key (n := 3) _ _ ?_ ?_ (hSch 3 _ (li3 h2))
    · intro i
      fin_cases i
      · exact Or.inr ⟨1, eL⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inl ⟨2, rfl⟩
    · rintro s (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i
      · exact ⟨2, by norm_num, -(X 0) ^ 2, by simp [mul_pow]⟩
      · exact ⟨1, one_pos, X 1, by simp⟩
      · exact ⟨1, one_pos, X 2, by simp⟩
      · exact ⟨1, one_pos, -1, by simp [ePi]⟩
      · exact ⟨1, one_pos, X 0, by simp [eL]⟩
      · exact ⟨1, one_pos, X 1, by simp [eLL]⟩
  have hinj : Function.Injective (![2, 0] : Fin 2 → Fin 3) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have h := h3.comp (![2, 0] : Fin 2 → Fin 3) hinj
  have e : (![((Real.pi : ℝ) : ℂ), ((Real.log Real.pi : ℝ) : ℂ),
        ((Real.log (Real.log Real.pi) : ℝ) : ℂ)] : Fin 3 → ℂ) ∘ (![2, 0] : Fin 2 → Fin 3)
      = ![((Real.log (Real.log Real.pi) : ℝ) : ℂ), ((Real.pi : ℝ) : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  rw [e] at h
  exact h
