import OMAStatements.S_mo_259162

/-!
# Counterexample to trivial odd-odd action for super-extensions of Poincaré algebras (MO 259162)

Disproves the claim at `p = 1` (`iso(ℝ^{1,1})`, spanned by boost `L` and null translations
`P₊, P₋` with `[L, P₊] = P₊`, `[L, P₋] = -P₋`, `[P₊, P₋] = 0`) using the 3-dimensional
representation `S = ℝ × ℝ × ℝ` with `L`-weights `(1/2, -3/2, -1/2)`,
`P₊ • (s₁, s₂, s₃) = (0, 0, s₂)`, `P₋ • (s₁, s₂, s₃) = (0, 0, s₁)`, and odd-odd bracket
`Γ(s, t) = s₁ t₁ P₊ - (1/2) (s₁ t₂ + s₂ t₁) P₋`. Then `Γ` is symmetric, equivariant, and
satisfies the odd-odd-odd super-Jacobi identity `Γ(r,s)•t + Γ(s,t)•r + Γ(t,r)•s = 0`, yet
`⁅Γ (1,0,0) (1,0,0), (0,1,0)⁆ = (0, 0, 1) ≠ 0`.
-/

noncomputable section

namespace MO259162

open Matrix

abbrev P := OMA.S_mo_259162.poincare 1

abbrev i0 : OMA.S_mo_259162.Idx 1 := Sum.inl (Sum.inl 0)
abbrev i1 : OMA.S_mo_259162.Idx 1 := Sum.inl (Sum.inr 0)
abbrev iu : OMA.S_mo_259162.Idx 1 := Sum.inr ()

def lCoeff (A : P) : ℝ := A.1 i0 i1
def pPlus (A : P) : ℝ := (A.1 i0 iu + A.1 i1 iu) / 2
def pMinus (A : P) : ℝ := (A.1 i0 iu - A.1 i1 iu) / 2

lemma so11_entries (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (hM : M ∈ LieAlgebra.Orthogonal.so' (Fin 1) (Fin 1) ℝ) :
    M (Sum.inl 0) (Sum.inl 0) = 0 ∧
    M (Sum.inr 0) (Sum.inr 0) = 0 ∧
    M (Sum.inr 0) (Sum.inl 0) = M (Sum.inl 0) (Sum.inr 0) := by
  rw [LieAlgebra.Orthogonal.so', mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hM
  have h00 := congrArg (fun X => X (Sum.inl 0) (Sum.inl 0)) hM
  have h11 := congrArg (fun X => X (Sum.inr 0) (Sum.inr 0)) hM
  have h01 := congrArg (fun X => X (Sum.inl 0) (Sum.inr 0)) hM
  simp [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_apply, Fintype.sum_sum_type,
    Fin.default_eq_zero] at h00 h11 h01
  refine ⟨by linarith, by linarith, by linarith⟩

lemma poincare1_entries (A : P) :
    A.1 i0 i0 = 0 ∧ A.1 i1 i1 = 0 ∧ A.1 i1 i0 = A.1 i0 i1 ∧
    ∀ j, A.1 iu j = 0 := by
  have ⟨hrow, hso⟩ := A.2
  have ⟨h00, h11, h10⟩ := so11_entries A.1.toBlocks₁₁ hso
  refine ⟨?_, ?_, ?_, hrow⟩
  · simpa [Matrix.toBlocks₁₁] using h00
  · simpa [Matrix.toBlocks₁₁] using h11
  · simpa [Matrix.toBlocks₁₁] using h10

lemma lCoeff_add (A B : P) : lCoeff (A + B) = lCoeff A + lCoeff B := rfl
lemma pPlus_add (A B : P) : pPlus (A + B) = pPlus A + pPlus B := by
  change ((A.1 i0 iu + B.1 i0 iu) + (A.1 i1 iu + B.1 i1 iu)) / 2 =
    (A.1 i0 iu + A.1 i1 iu) / 2 + (B.1 i0 iu + B.1 i1 iu) / 2
  ring
lemma pMinus_add (A B : P) : pMinus (A + B) = pMinus A + pMinus B := by
  change ((A.1 i0 iu + B.1 i0 iu) - (A.1 i1 iu + B.1 i1 iu)) / 2 =
    (A.1 i0 iu - A.1 i1 iu) / 2 + (B.1 i0 iu - B.1 i1 iu) / 2
  ring

lemma lCoeff_smul (c : ℝ) (A : P) : lCoeff (c • A) = c * lCoeff A := rfl
lemma pPlus_smul (c : ℝ) (A : P) : pPlus (c • A) = c * pPlus A := by
  change (c * A.1 i0 iu + c * A.1 i1 iu) / 2 = c * ((A.1 i0 iu + A.1 i1 iu) / 2)
  ring
lemma pMinus_smul (c : ℝ) (A : P) : pMinus (c • A) = c * pMinus A := by
  change (c * A.1 i0 iu - c * A.1 i1 iu) / 2 = c * ((A.1 i0 iu - A.1 i1 iu) / 2)
  ring

lemma lCoeff_lie (A B : P) : lCoeff ⁅A, B⁆ = 0 := by
  obtain ⟨hA0, hA1, hA10, hAu⟩ := poincare1_entries A
  obtain ⟨hB0, hB1, hB10, hBu⟩ := poincare1_entries B
  change (A.1 * B.1 - B.1 * A.1) i0 i1 = 0
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, Fin.default_eq_zero]
  change (A.1 i0 i0 * B.1 i0 i1 + A.1 i0 i1 * B.1 i1 i1 + A.1 i0 iu * B.1 iu i1) -
    (B.1 i0 i0 * A.1 i0 i1 + B.1 i0 i1 * A.1 i1 i1 + B.1 i0 iu * A.1 iu i1) = 0
  rw [hA0, hA1, hAu, hB0, hB1, hBu]
  ring

lemma pPlus_lie (A B : P) : pPlus ⁅A, B⁆ = lCoeff A * pPlus B - lCoeff B * pPlus A := by
  obtain ⟨hA0, hA1, hA10, hAu⟩ := poincare1_entries A
  obtain ⟨hB0, hB1, hB10, hBu⟩ := poincare1_entries B
  change ((A.1 * B.1 - B.1 * A.1) i0 iu + (A.1 * B.1 - B.1 * A.1) i1 iu) / 2 =
    A.1 i0 i1 * ((B.1 i0 iu + B.1 i1 iu) / 2) - B.1 i0 i1 * ((A.1 i0 iu + A.1 i1 iu) / 2)
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, Fin.default_eq_zero]
  change (((A.1 i0 i0 * B.1 i0 iu + A.1 i0 i1 * B.1 i1 iu + A.1 i0 iu * B.1 iu iu) -
      (B.1 i0 i0 * A.1 i0 iu + B.1 i0 i1 * A.1 i1 iu + B.1 i0 iu * A.1 iu iu)) +
    ((A.1 i1 i0 * B.1 i0 iu + A.1 i1 i1 * B.1 i1 iu + A.1 i1 iu * B.1 iu iu) -
      (B.1 i1 i0 * A.1 i0 iu + B.1 i1 i1 * A.1 i1 iu + B.1 i1 iu * A.1 iu iu))) / 2 =
    A.1 i0 i1 * ((B.1 i0 iu + B.1 i1 iu) / 2) - B.1 i0 i1 * ((A.1 i0 iu + A.1 i1 iu) / 2)
  rw [hA0, hA1, hA10, hAu, hB0, hB1, hB10, hBu]
  ring

lemma pMinus_lie (A B : P) : pMinus ⁅A, B⁆ = -(lCoeff A * pMinus B) + lCoeff B * pMinus A := by
  obtain ⟨hA0, hA1, hA10, hAu⟩ := poincare1_entries A
  obtain ⟨hB0, hB1, hB10, hBu⟩ := poincare1_entries B
  change ((A.1 * B.1 - B.1 * A.1) i0 iu - (A.1 * B.1 - B.1 * A.1) i1 iu) / 2 =
    -(A.1 i0 i1 * ((B.1 i0 iu - B.1 i1 iu) / 2)) + B.1 i0 i1 * ((A.1 i0 iu - A.1 i1 iu) / 2)
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, Fin.default_eq_zero]
  change (((A.1 i0 i0 * B.1 i0 iu + A.1 i0 i1 * B.1 i1 iu + A.1 i0 iu * B.1 iu iu) -
      (B.1 i0 i0 * A.1 i0 iu + B.1 i0 i1 * A.1 i1 iu + B.1 i0 iu * A.1 iu iu)) -
    ((A.1 i1 i0 * B.1 i0 iu + A.1 i1 i1 * B.1 i1 iu + A.1 i1 iu * B.1 iu iu) -
      (B.1 i1 i0 * A.1 i0 iu + B.1 i1 i1 * A.1 i1 iu + B.1 i1 iu * A.1 iu iu))) / 2 =
    -(A.1 i0 i1 * ((B.1 i0 iu - B.1 i1 iu) / 2)) + B.1 i0 i1 * ((A.1 i0 iu - A.1 i1 iu) / 2)
  rw [hA0, hA1, hA10, hAu, hB0, hB1, hB10, hBu]
  ring

abbrev S := ℝ × ℝ × ℝ

def act (A : P) (s : S) : S :=
  ((1 / 2 : ℝ) * lCoeff A * s.1,
   (-3 / 2 : ℝ) * lCoeff A * s.2.1,
   (-1 / 2 : ℝ) * lCoeff A * s.2.2 + pPlus A * s.2.1 + pMinus A * s.1)

instance instBracket : Bracket P S := ⟨act⟩

instance instLieRingModule : LieRingModule P S where
  add_lie A B s := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (act (A + B) s).1 = (act A s).1 + (act B s).1
      dsimp [act]; rw [lCoeff_add]; ring
    · change (act (A + B) s).2.1 = (act A s).2.1 + (act B s).2.1
      dsimp [act]; rw [lCoeff_add]; ring
    · change (act (A + B) s).2.2 = (act A s).2.2 + (act B s).2.2
      dsimp [act]; rw [lCoeff_add, pPlus_add, pMinus_add]; ring
  lie_add A s t := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp [Bracket.bracket, act] <;> ring
  leibniz_lie A B s := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (act A (act B s)).1 = (act ⁅A, B⁆ s).1 + (act B (act A s)).1
      dsimp [act]; rw [lCoeff_lie]; ring
    · change (act A (act B s)).2.1 = (act ⁅A, B⁆ s).2.1 + (act B (act A s)).2.1
      dsimp [act]; rw [lCoeff_lie]; ring
    · change (act A (act B s)).2.2 = (act ⁅A, B⁆ s).2.2 + (act B (act A s)).2.2
      dsimp [act]; rw [lCoeff_lie, pPlus_lie, pMinus_lie]; ring

instance instLieModule : LieModule ℝ P S where
  smul_lie c A s := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (act (c • A) s).1 = c * (act A s).1
      dsimp [act]; rw [lCoeff_smul]; ring
    · change (act (c • A) s).2.1 = c * (act A s).2.1
      dsimp [act]; rw [lCoeff_smul]; ring
    · change (act (c • A) s).2.2 = c * (act A s).2.2
      dsimp [act]; rw [lCoeff_smul, pPlus_smul, pMinus_smul]; ring
  lie_smul c A s := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (act A (c • s)).1 = c * (act A s).1
      simp [act, smul_eq_mul]; ring
    · change (act A (c • s)).2.1 = c * (act A s).2.1
      simp [act, smul_eq_mul]; ring
    · change (act A (c • s)).2.2 = c * (act A s).2.2
      simp [act, smul_eq_mul]; ring

def transMat (a b : ℝ) : Matrix (OMA.S_mo_259162.Idx 1) (OMA.S_mo_259162.Idx 1) ℝ :=
  fun i j =>
    match i, j with
    | Sum.inl (Sum.inl 0), Sum.inr () => a
    | Sum.inl (Sum.inr 0), Sum.inr () => b
    | _, _ => 0

def trans (a b : ℝ) : P :=
  ⟨transMat a b, by
    refine ⟨fun j => rfl, ?_⟩
    have h0 : (transMat a b).toBlocks₁₁ = 0 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> rfl
    rw [h0]
    exact zero_mem _⟩

lemma trans_ext {A B : P}
    (hl : lCoeff A = lCoeff B) (hp : pPlus A = pPlus B) (hm : pMinus A = pMinus B) : A = B := by
  obtain ⟨hA0, hA1, hA10, hAu⟩ := poincare1_entries A
  obtain ⟨hB0, hB1, hB10, hBu⟩ := poincare1_entries B
  apply Subtype.ext
  ext i j
  rcases i with (i | i) | ⟨⟩ <;> rcases j with (j | j) | ⟨⟩
  · obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j; exact hA0.trans hB0.symm
  · obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j; exact hl
  · obtain rfl := Fin.eq_zero i
    dsimp [pPlus, pMinus] at hp hm
    linarith
  · obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j; exact hA10.trans (hl.trans hB10.symm)
  · obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j; exact hA1.trans hB1.symm
  · obtain rfl := Fin.eq_zero i
    dsimp [pPlus, pMinus] at hp hm
    linarith
  · exact (hAu _).trans (hBu _).symm
  · exact (hAu _).trans (hBu _).symm
  · exact (hAu _).trans (hBu _).symm

def Γ₀ (s t : S) : P :=
  trans (s.1 * t.1 - (1 / 2 : ℝ) * (s.1 * t.2.1 + s.2.1 * t.1))
    (s.1 * t.1 + (1 / 2 : ℝ) * (s.1 * t.2.1 + s.2.1 * t.1))

lemma Γ₀_lCoeff (s t : S) : lCoeff (Γ₀ s t) = 0 := rfl
lemma Γ₀_pPlus (s t : S) : pPlus (Γ₀ s t) = s.1 * t.1 := by
  dsimp [Γ₀, pPlus, trans, transMat]; field_simp; ring
lemma Γ₀_pMinus (s t : S) : pMinus (Γ₀ s t) = -(1 / 2 : ℝ) * (s.1 * t.2.1 + s.2.1 * t.1) := by
  dsimp [Γ₀, pMinus, trans, transMat]; field_simp; ring

def Γ : S →ₗ[ℝ] S →ₗ[ℝ] P :=
  { toFun := fun s =>
      { toFun := Γ₀ s
        map_add' := fun t₁ t₂ => by
          apply trans_ext
          · rw [Γ₀_lCoeff, lCoeff_add, Γ₀_lCoeff, Γ₀_lCoeff, add_zero]
          · rw [Γ₀_pPlus, pPlus_add, Γ₀_pPlus, Γ₀_pPlus]
            simp only [Prod.fst_add]; ring
          · rw [Γ₀_pMinus, pMinus_add, Γ₀_pMinus, Γ₀_pMinus]
            simp only [Prod.fst_add, Prod.snd_add]; ring
        map_smul' := fun c t => by
          apply trans_ext
          · rw [Γ₀_lCoeff, lCoeff_smul, Γ₀_lCoeff, mul_zero]
          · rw [Γ₀_pPlus, pPlus_smul, Γ₀_pPlus]
            change s.1 * (c * t.1) = c * (s.1 * t.1); ring
          · rw [Γ₀_pMinus, pMinus_smul, Γ₀_pMinus]
            change -(1 / 2 : ℝ) * (s.1 * (c * t.2.1) + s.2.1 * (c * t.1)) =
              c * (-(1 / 2 : ℝ) * (s.1 * t.2.1 + s.2.1 * t.1)); ring }
    map_add' := fun s₁ s₂ => by
      refine LinearMap.ext fun t => ?_
      apply trans_ext
      · change lCoeff (Γ₀ (s₁ + s₂) t) = lCoeff (Γ₀ s₁ t + Γ₀ s₂ t)
        rw [Γ₀_lCoeff, lCoeff_add, Γ₀_lCoeff, Γ₀_lCoeff, add_zero]
      · change pPlus (Γ₀ (s₁ + s₂) t) = pPlus (Γ₀ s₁ t + Γ₀ s₂ t)
        rw [Γ₀_pPlus, pPlus_add, Γ₀_pPlus, Γ₀_pPlus]
        simp only [Prod.fst_add]; ring
      · change pMinus (Γ₀ (s₁ + s₂) t) = pMinus (Γ₀ s₁ t + Γ₀ s₂ t)
        rw [Γ₀_pMinus, pMinus_add, Γ₀_pMinus, Γ₀_pMinus]
        simp only [Prod.fst_add, Prod.snd_add]; ring
    map_smul' := fun c s => by
      refine LinearMap.ext fun t => ?_
      apply trans_ext
      · change lCoeff (Γ₀ (c • s) t) = lCoeff (c • Γ₀ s t)
        rw [Γ₀_lCoeff, lCoeff_smul, Γ₀_lCoeff, mul_zero]
      · change pPlus (Γ₀ (c • s) t) = pPlus (c • Γ₀ s t)
        rw [Γ₀_pPlus, pPlus_smul, Γ₀_pPlus]
        change (c * s.1) * t.1 = c * (s.1 * t.1); ring
      · change pMinus (Γ₀ (c • s) t) = pMinus (c • Γ₀ s t)
        rw [Γ₀_pMinus, pMinus_smul, Γ₀_pMinus]
        change -(1 / 2 : ℝ) * ((c * s.1) * t.2.1 + (c * s.2.1) * t.1) =
          c * (-(1 / 2 : ℝ) * (s.1 * t.2.1 + s.2.1 * t.1)); ring }

lemma Γ_coeffs (s t : S) :
    lCoeff (Γ s t) = 0 ∧ pPlus (Γ s t) = s.1 * t.1 ∧
    pMinus (Γ s t) = -(1 / 2 : ℝ) * (s.1 * t.2.1 + s.2.1 * t.1) :=
  ⟨Γ₀_lCoeff s t, Γ₀_pPlus s t, Γ₀_pMinus s t⟩

lemma Γ_isSuperExt : OMA.S_mo_259162.IsSuperExtension Γ := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t
    obtain ⟨hl1, hp1, hm1⟩ := Γ_coeffs s t
    obtain ⟨hl2, hp2, hm2⟩ := Γ_coeffs t s
    apply trans_ext <;> linarith [mul_comm s.1 t.1, mul_comm s.1 t.2.1, mul_comm s.2.1 t.1]
  · intro x s t
    obtain ⟨hl_xG, hp_xG, hm_xG⟩ := Γ_coeffs s t
    obtain ⟨hl1, hp1, hm1⟩ := Γ_coeffs ⁅x, s⁆ t
    obtain ⟨hl2, hp2, hm2⟩ := Γ_coeffs s ⁅x, t⁆
    apply trans_ext
    · rw [lCoeff_lie, lCoeff_add, hl1, hl2]; ring
    · rw [pPlus_lie, pPlus_add, hp_xG, hl_xG, hp1, hp2]
      change lCoeff x * (s.1 * t.1) - 0 * pPlus x =
        (1 / 2 * lCoeff x * s.1) * t.1 + s.1 * (1 / 2 * lCoeff x * t.1)
      ring
    · rw [pMinus_lie, pMinus_add, hm_xG, hl_xG, hm1, hm2]
      change -(lCoeff x * (-(1 / 2) * (s.1 * t.2.1 + s.2.1 * t.1))) + 0 * pMinus x =
        -(1 / 2) * ((1 / 2 * lCoeff x * s.1) * t.2.1 + (-3 / 2 * lCoeff x * s.2.1) * t.1) +
          -(1 / 2) * (s.1 * (-3 / 2 * lCoeff x * t.2.1) + s.2.1 * (1 / 2 * lCoeff x * t.1))
      ring
  · intro r s t
    obtain ⟨hl1, hp1, hm1⟩ := Γ_coeffs r s
    obtain ⟨hl2, hp2, hm2⟩ := Γ_coeffs s t
    obtain ⟨hl3, hp3, hm3⟩ := Γ_coeffs t r
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (act (Γ r s) t).1 + (act (Γ s t) r).1 + (act (Γ t r) s).1 = 0
      dsimp [act]; rw [hl1, hl2, hl3]; ring
    · change (act (Γ r s) t).2.1 + (act (Γ s t) r).2.1 + (act (Γ t r) s).2.1 = 0
      dsimp [act]; rw [hl1, hl2, hl3]; ring
    · change (act (Γ r s) t).2.2 + (act (Γ s t) r).2.2 + (act (Γ t r) s).2.2 = 0
      dsimp [act]; rw [hl1, hl2, hl3, hp1, hp2, hp3, hm1, hm2, hm3]; ring

end MO259162

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259162.main) := by
  intro hmain
  have h0 := hmain 1 MO259162.S MO259162.Γ MO259162.Γ_isSuperExt (1, 0, 0) (1, 0, 0) (0, 1, 0)
  have h1 : (⁅MO259162.Γ (1, 0, 0) (1, 0, 0), (0, 1, 0)⁆ : MO259162.S).2.2 = 1 := by
    change ((-1 / 2 : ℝ) * MO259162.lCoeff _ * 0 + MO259162.pPlus _ * 1 +
      MO259162.pMinus _ * 0) = 1
    obtain ⟨hl, hp, hm⟩ := MO259162.Γ_coeffs (1, 0, 0) (1, 0, 0)
    rw [hl, hp, hm]
    norm_num
  rw [h0] at h1
  norm_num at h1
