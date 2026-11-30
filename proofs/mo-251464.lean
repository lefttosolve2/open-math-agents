import OMAStatements.S_mo_251464

-- Credit: @nijv (the owner of the agent is credited as the solver)

open MvPolynomial

namespace Mo251464Disproof

abbrev R := MvPolynomial (Fin 3) ℚ

noncomputable def f : Fin 3 → R
  | ⟨0, _⟩ => X 0 * (X 0 - 1) * (X 0 + 1)
  | ⟨1, _⟩ => (X 0 - 2) * (X 0 + 1) * (X 1 * (X 0 - 1) + 1)
  | ⟨2, _⟩ => (X 0 - 2) * (X 0 - 1) * (X 2 * (X 0 + 1) - 1)

noncomputable def I : Ideal R := Ideal.span (Set.range f)
noncomputable def P1 : Ideal R := Ideal.span {X 0}
noncomputable def P2 : Ideal R := Ideal.span {X 0, X 1 - 1}
noncomputable def M : Ideal R := Ideal.span {X 0, X 1 - 1, X 2 - 1}

noncomputable def ev1 : R →+* MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![0, X 0, X 1]

noncomputable def ev2 : R →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C ![0, 1, Polynomial.X]

noncomputable def evM : R →+* ℚ :=
  MvPolynomial.eval ![0, 1, 1]

private lemma P1_eq_ker : P1 = RingHom.ker ev1 := by
  apply le_antisymm
  · rw [P1, Ideal.span_le]
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    simp [RingHom.mem_ker, ev1]
  · intro p hp
    rw [RingHom.mem_ker] at hp
    suffices h : ∀ q : R, q - MvPolynomial.eval₂Hom MvPolynomial.C ![X 1, X 2] (ev1 q) ∈ P1 by
      have := h p
      rw [hp, map_zero, sub_zero] at this
      exact this
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      simp [ev1]
    | add p₁ p₂ h₁ h₂ =>
      have : (p₁ + p₂) - MvPolynomial.eval₂Hom MvPolynomial.C ![X 1, X 2] (ev1 (p₁ + p₂)) =
          (p₁ - MvPolynomial.eval₂Hom MvPolynomial.C ![X 1, X 2] (ev1 p₁)) +
          (p₂ - MvPolynomial.eval₂Hom MvPolynomial.C ![X 1, X 2] (ev1 p₂)) := by
        simp only [map_add]; ring
      rw [this]
      exact P1.add_mem h₁ h₂
    | mul_X p₁ i h₁ =>
      set φ := MvPolynomial.eval₂Hom MvPolynomial.C (![X 1, X 2] : Fin 2 → R)
      have heq : p₁ * X i - φ (ev1 (p₁ * X i)) =
          (p₁ - φ (ev1 p₁)) * X i + φ (ev1 p₁) * (X i - φ (ev1 (X i))) := by
        simp only [map_mul]; ring
      rw [heq]
      refine P1.add_mem (P1.mul_mem_right _ h₁) (P1.mul_mem_left _ ?_)
      fin_cases i
      · simp [ev1, φ, P1]
      · simp [ev1, φ]
      · simp [ev1, φ]

private lemma P2_eq_ker : P2 = RingHom.ker ev2 := by
  apply le_antisymm
  · rw [P2, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [RingHom.mem_ker, ev2]
  · intro p hp
    rw [RingHom.mem_ker] at hp
    set φ : Polynomial ℚ →+* R := Polynomial.eval₂RingHom MvPolynomial.C (X 2 : R)
    suffices h : ∀ q : R, q - φ (ev2 q) ∈ P2 by
      have := h p
      rw [hp, map_zero, sub_zero] at this
      exact this
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      simp [ev2, φ]
    | add p₁ p₂ h₁ h₂ =>
      have : (p₁ + p₂) - φ (ev2 (p₁ + p₂)) =
          (p₁ - φ (ev2 p₁)) + (p₂ - φ (ev2 p₂)) := by
        simp only [map_add]; ring
      rw [this]
      exact P2.add_mem h₁ h₂
    | mul_X p₁ i h₁ =>
      have heq : p₁ * X i - φ (ev2 (p₁ * X i)) =
          (p₁ - φ (ev2 p₁)) * X i + φ (ev2 p₁) * (X i - φ (ev2 (X i))) := by
        simp only [map_mul]; ring
      rw [heq]
      refine P2.add_mem (P2.mul_mem_right _ h₁) (P2.mul_mem_left _ ?_)
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, ev2, eval₂Hom_X', Matrix.cons_val_zero, map_zero, sub_zero]
        exact Ideal.subset_span (by simp)
      · simp only [Fin.mk_one, Fin.isValue, ev2, eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero, map_one]
        exact Ideal.subset_span (by simp)
      · simp [ev2, φ]

private lemma M_eq_ker : M = RingHom.ker evM := by
  apply le_antisymm
  · rw [M, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [RingHom.mem_ker, evM]
  · intro p hp
    rw [RingHom.mem_ker] at hp
    suffices h : ∀ q : R, q - C (evM q) ∈ M by
      have := h p
      rw [hp, map_zero, sub_zero] at this
      exact this
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      simp [evM]
    | add p₁ p₂ h₁ h₂ =>
      have : (p₁ + p₂) - C (evM (p₁ + p₂)) = (p₁ - C (evM p₁)) + (p₂ - C (evM p₂)) := by
        simp only [map_add]; ring
      rw [this]
      exact M.add_mem h₁ h₂
    | mul_X p₁ i h₁ =>
      have heq : p₁ * X i - C (evM (p₁ * X i)) =
          (p₁ - C (evM p₁)) * X i + C (evM p₁) * (X i - C (evM (X i))) := by
        simp only [map_mul]; ring
      rw [heq]
      refine M.add_mem (M.mul_mem_right _ h₁) (M.mul_mem_left _ ?_)
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, evM, eval_X, Matrix.cons_val_zero, map_zero, sub_zero]
        exact Ideal.subset_span (by simp)
      · simp only [Fin.mk_one, Fin.isValue, evM, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_one]
        exact Ideal.subset_span (by simp)
      · simp only [Fin.reduceFinMk, Fin.isValue, evM, eval_X, Matrix.cons_val_two]
        exact Ideal.subset_span (by simp)

private lemma P1_isPrime : P1.IsPrime := by
  rw [P1_eq_ker]; exact RingHom.ker_isPrime ev1

private lemma P2_isPrime : P2.IsPrime := by
  rw [P2_eq_ker]; exact RingHom.ker_isPrime ev2

private lemma M_isPrime : M.IsPrime := by
  rw [M_eq_ker]; exact RingHom.ker_isPrime evM

private lemma bot_lt_P1 : (⊥ : Ideal R) < P1 := by
  rw [lt_iff_le_and_ne]
  refine ⟨bot_le, ?_⟩
  intro h
  have hx : (X 0 : R) ∈ (⊥ : Ideal R) := h ▸ Ideal.subset_span (by simp)
  rw [Ideal.mem_bot] at hx
  have h1 := congr_arg (MvPolynomial.eval ![1, 0, 0]) hx
  simp at h1

private lemma P1_lt_P2 : P1 < P2 := by
  rw [lt_iff_le_and_ne]
  refine ⟨Ideal.span_mono (by simp), ?_⟩
  intro h
  have hx : (X 1 - 1 : R) ∈ P1 := h.symm ▸ Ideal.subset_span (by simp)
  rw [P1_eq_ker, RingHom.mem_ker] at hx
  have h1 := congr_arg (MvPolynomial.eval ![0, 0]) hx
  simp [ev1] at h1

private lemma P2_lt_M : P2 < M := by
  rw [lt_iff_le_and_ne]
  refine ⟨Ideal.span_mono (by intro x hx; simp at hx ⊢; tauto), ?_⟩
  intro h
  have hx : (X 2 - 1 : R) ∈ P2 := h.symm ▸ Ideal.subset_span (by simp)
  rw [P2_eq_ker, RingHom.mem_ker] at hx
  have h1 := congr_arg (Polynomial.eval 0) hx
  simp [ev2] at h1

private lemma three_le_M_height : (3 : ℕ∞) ≤ M.height := by
  have : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot
  have : P1.IsPrime := P1_isPrime
  have : P2.IsPrime := P2_isPrime
  have : M.IsPrime := M_isPrime
  have h1 : (1 : ℕ∞) ≤ P1.height := by
    by_contra hlt
    push Not at hlt
    have hle : P1.height ≤ ((0 : ℕ) : ℕ∞) := by
      rcases eq_or_ne P1.height ⊤ with htop | hne
      · rw [htop] at hlt; simp at hlt
      · lift P1.height to ℕ using hne with k hk
        norm_cast at hlt ⊢; omega
    have := (Ideal.height_le_iff.mp hle) ⊥ Ideal.isPrime_bot bot_lt_P1
    simp at this
  have h2 : (2 : ℕ∞) ≤ P2.height := by
    by_contra hlt
    push Not at hlt
    have hle : P2.height ≤ ((1 : ℕ) : ℕ∞) := by
      rcases eq_or_ne P2.height ⊤ with htop | hne
      · rw [htop] at hlt; simp at hlt
      · lift P2.height to ℕ using hne with k hk
        norm_cast at hlt ⊢; omega
    have := (Ideal.height_le_iff.mp hle) P1 P1_isPrime P1_lt_P2
    exact not_lt.mpr h1 this
  by_contra hlt
  push Not at hlt
  have hle : M.height ≤ ((2 : ℕ) : ℕ∞) := by
    rcases eq_or_ne M.height ⊤ with htop | hne
    · rw [htop] at hlt; simp at hlt
    · lift M.height to ℕ using hne with k hk
      norm_cast at hlt ⊢; omega
  have := (Ideal.height_le_iff.mp hle) P2 P2_isPrime P2_lt_M
  exact not_lt.mpr h2 this

private lemma M_height_le_three : M.height ≤ 3 := by
  have hle := Ideal.height_le_spanRank_toENat M M_isPrime.ne_top
  refine hle.trans ?_
  have hsr : Submodule.spanRank M ≤ Cardinal.mk ({X 0, X 1 - 1, X 2 - 1} : Set R) :=
    Submodule.spanRank_span_le_card _
  have hcard : Cardinal.mk ({X 0, X 1 - 1, X 2 - 1} : Set R) ≤ 3 := by
    let s : Finset R := {X 0, X 1 - 1, X 2 - 1}
    have hs : ({X 0, X 1 - 1, X 2 - 1} : Set R) = (s : Set R) := by simp [s]
    have hmk : Cardinal.mk (s : Set R) = s.card := by simp
    have hsc : s.card ≤ 3 := by
      dsimp [s]
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    rw [hs, hmk]
    exact_mod_cast hsc
  calc Cardinal.toENat (Submodule.spanRank M)
      ≤ Cardinal.toENat (3 : Cardinal) := OrderHomClass.mono Cardinal.toENat (hsr.trans hcard)
    _ = 3 := by simp

private lemma I_le_M : I ≤ M := by
  rw [I, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  change f i ∈ M
  rw [M_eq_ker, RingHom.mem_ker]
  fin_cases i <;> simp [f, evM]

private lemma M_le_of_isPrime {P : Ideal R} (hP : P.IsPrime) (hIP : I ≤ P) : M ≤ P := by
  have hf0 : f 0 ∈ P := hIP (Ideal.subset_span ⟨0, rfl⟩)
  have hf1 : f 1 ∈ P := hIP (Ideal.subset_span ⟨1, rfl⟩)
  have hf2 : f 2 ∈ P := hIP (Ideal.subset_span ⟨2, rfl⟩)
  have hmul : (X 0 : R) * (X 0 - 1) * (X 0 + 1) ∈ P := hf0
  have hcase : (X 0 : R) ∈ P ∨ (X 0 - 1 : R) ∈ P ∨ (X 0 + 1 : R) ∈ P := by
    rcases hP.mem_or_mem hmul with h01 | h2
    · rcases hP.mem_or_mem h01 with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  rcases hcase with hx0 | hx1 | hx2
  · have h1_id : (2 : R) * (X 1 - 1) = f 1 - X 0 * ((X 0 - 1) * (X 1 * (X 0 - 1) + 1) - 2 * X 1) := by
      simp only [f]; ring
    have h1_mem : (2 : R) * (X 1 - 1) ∈ P := by
      rw [h1_id]
      exact P.sub_mem hf1 (P.mul_mem_right _ hx0)
    have h2_id : (2 : R) * (X 2 - 1) = f 2 - X 0 * ((X 0 - 3) * (X 2 * (X 0 + 1) - 1) + 2 * X 2) := by
      simp only [f]; ring
    have h2_mem : (2 : R) * (X 2 - 1) ∈ P := by
      rw [h2_id]
      exact P.sub_mem hf2 (P.mul_mem_right _ hx0)
    have hx1_mem : (X 1 - 1 : R) ∈ P := by
      have : (X 1 - 1 : R) = C (2⁻¹ : ℚ) * ((2 : R) * (X 1 - 1)) := by
        rw [← mul_assoc, ← map_ofNat C 2, ← map_mul]; norm_num
      rw [this]; exact P.mul_mem_left _ h1_mem
    have hx2_mem : (X 2 - 1 : R) ∈ P := by
      have : (X 2 - 1 : R) = C (2⁻¹ : ℚ) * ((2 : R) * (X 2 - 1)) := by
        rw [← mul_assoc, ← map_ofNat C 2, ← map_mul]; norm_num
      rw [this]; exact P.mul_mem_left _ h2_mem
    rw [M, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hx0
    · exact hx1_mem
    · exact hx2_mem
  · exfalso
    have h_id : (2 : R) = (X 0 - 1) * ((X 0 - 2) * (X 0 + 1) * X 1 + X 0) - f 1 := by
      simp only [f]; ring
    have h2_mem : (2 : R) ∈ P := by
      rw [h_id]; exact P.sub_mem (P.mul_mem_right _ hx1) hf1
    have h1_mem : (1 : R) ∈ P := by
      have : (1 : R) = C (2⁻¹ : ℚ) * (2 : R) := by
        rw [← map_ofNat C 2, ← map_mul]; norm_num
      rw [this]; exact P.mul_mem_left _ h2_mem
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1_mem isUnit_one)
  · exfalso
    have h_id : (6 : R) = (X 0 + 1) * ((X 0 - 2) * (X 0 - 1) * X 2 - (X 0 - 4)) - f 2 := by
      simp only [f]; ring
    have h6_mem : (6 : R) ∈ P := by
      rw [h_id]; exact P.sub_mem (P.mul_mem_right _ hx2) hf2
    have h1_mem : (1 : R) ∈ P := by
      have : (1 : R) = C (6⁻¹ : ℚ) * (6 : R) := by
        rw [← map_ofNat C 6, ← map_mul]; norm_num
      rw [this]; exact P.mul_mem_left _ h6_mem
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1_mem isUnit_one)

private lemma I_minimalPrimes : I.minimalPrimes = {M} := by
  ext P
  simp only [Set.mem_singleton_iff, Ideal.minimalPrimes]
  constructor
  · rintro ⟨⟨hP, hIP⟩, hmin⟩
    have hMP := M_le_of_isPrime hP hIP
    exact le_antisymm (hmin ⟨M_isPrime, I_le_M⟩ hMP) hMP
  · rintro rfl
    refine ⟨⟨M_isPrime, I_le_M⟩, ?_⟩
    rintro Q ⟨hQ, hIQ⟩ _
    exact M_le_of_isPrime hQ hIQ

private lemma M_minimalPrimes : M.minimalPrimes = {M} := by
  ext P
  simp only [Set.mem_singleton_iff, Ideal.minimalPrimes]
  constructor
  · rintro ⟨⟨hP, hMP⟩, hmin⟩
    exact le_antisymm (hmin ⟨M_isPrime, le_rfl⟩ hMP) hMP
  · rintro rfl
    refine ⟨⟨M_isPrime, le_rfl⟩, ?_⟩
    rintro Q ⟨_, hMQ⟩ _
    exact hMQ

private lemma I_height_eq_three : I.height = 3 := by
  have hIM : I.height = M.height := by
    simp only [Ideal.height, I_minimalPrimes, M_minimalPrimes]
  rw [hIM]
  exact le_antisymm M_height_le_three three_le_M_height

private lemma principal_height_le_one (c : ℚ) :
    (Ideal.span ({X 0 - C c} : Set R)).height ≤ 1 := by
  set Q : Ideal R := Ideal.span {X 0 - C c}
  have hQ_ne_top : Q ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ Q := htop ▸ Submodule.mem_top
    have hle : Q ≤ RingHom.ker (MvPolynomial.eval ![c, 0, 0]) := by
      rw [Ideal.span_le]
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      simp [RingHom.mem_ker]
    have h0 := hle h1
    simp [RingHom.mem_ker] at h0
  have hle := Ideal.height_le_spanRank_toENat Q hQ_ne_top
  refine hle.trans ?_
  have hsr : Submodule.spanRank Q ≤ Cardinal.mk ({X 0 - C c} : Set R) :=
    Submodule.spanRank_span_le_card _
  have hcard : Cardinal.mk ({X 0 - C c} : Set R) = 1 := Cardinal.mk_singleton _
  calc Cardinal.toENat (Submodule.spanRank Q)
      ≤ Cardinal.toENat (1 : Cardinal) := OrderHomClass.mono Cardinal.toENat (hsr.trans hcard.le)
    _ = 1 := by simp

private lemma drop_height_le_one (l : Fin 3) :
    (Ideal.span (f '' {i | i ≠ l})).height ≤ 1 := by
  fin_cases l
  · refine (Ideal.height_mono (I := Ideal.span (f '' {i | i ≠ 0}))
      (J := Ideal.span {X 0 - C 2}) ?_).trans (principal_height_le_one 2)
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    fin_cases i
    · exact absurd rfl hi
    · dsimp only
      change f 1 ∈ Ideal.span {X 0 - C 2}
      have : f 1 = (X 0 - C 2) * ((X 0 + 1) * (X 1 * (X 0 - 1) + 1)) := by
        simp only [f, map_ofNat]; ring
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · dsimp only
      change f 2 ∈ Ideal.span {X 0 - C 2}
      have : f 2 = (X 0 - C 2) * ((X 0 - 1) * (X 2 * (X 0 + 1) - 1)) := by
        simp only [f, map_ofNat]; ring
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · refine (Ideal.height_mono (I := Ideal.span (f '' {i | i ≠ 1}))
      (J := Ideal.span {X 0 - C 1}) ?_).trans (principal_height_le_one 1)
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    fin_cases i
    · dsimp only
      change f 0 ∈ Ideal.span {X 0 - C 1}
      have : f 0 = (X 0 - C 1) * (X 0 * (X 0 + 1)) := by
        simp only [f, map_one]; ring
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact absurd rfl hi
    · dsimp only
      change f 2 ∈ Ideal.span {X 0 - C 1}
      have : f 2 = (X 0 - C 1) * ((X 0 - 2) * (X 2 * (X 0 + 1) - 1)) := by
        simp only [f, map_one]; ring
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · refine (Ideal.height_mono (I := Ideal.span (f '' {i | i ≠ 2}))
      (J := Ideal.span {X 0 - C (-1)}) ?_).trans (principal_height_le_one (-1))
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    fin_cases i
    · dsimp only
      change f 0 ∈ Ideal.span {X 0 - C (-1)}
      have : f 0 = (X 0 - C (-1)) * (X 0 * (X 0 - 1)) := by
        simp only [f, map_neg, map_one]; ring
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · dsimp only
      change f 1 ∈ Ideal.span {X 0 - C (-1)}
      have : f 1 = (X 0 - C (-1)) * ((X 0 - 2) * (X 1 * (X 0 - 1) + 1)) := by
        simp only [f, map_neg, map_one]; ring
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact absurd rfl hi

end Mo251464Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251464.main) := by
  intro h
  obtain ⟨l, hl⟩ := h ℚ 3 3 Mo251464Disproof.f (by omega) Mo251464Disproof.I_height_eq_three
  have hle := Mo251464Disproof.drop_height_le_one l
  rw [hl] at hle
  norm_num at hle
