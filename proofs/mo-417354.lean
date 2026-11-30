import OMAStatements.S_mo_417354

-- Problem: a representation with traces in a finite subfield need not be defined over it
-- (MathOverflow 417354)
-- Disproof: F = 𝔽₄, K = 𝔽₂, G = (𝔽₄, +) acting by the unipotent matrices [[1, s], [0, 1]]; all
-- traces are 1 + 1 ∈ K. A conjugate with entries in K would give three distinct nontrivial
-- pairwise commuting involutions in GL₂(𝔽₂) ≅ S₃ (images of 1 and ω ∉ 𝔽₂), which do not exist:
-- two commuting involutions of GL₂(𝔽₂) are equal (finite check).

namespace OMA.P417354

/-- The field with four elements. -/
abbrev F := GaloisField 2 2

/-- Its prime subfield. -/
noncomputable def K : Subfield F := (algebraMap (ZMod 2) F).fieldRange

/-- The unipotent matrix [[1, s], [0, 1]]. -/
noncomputable def ρmat (s : F) : Matrix (Fin 2) (Fin 2) F := !![1, s; 0, 1]

theorem ρmat_mul (s t : F) : ρmat s * ρmat t = ρmat (s + t) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ρmat, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem ρmat_zero : ρmat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ρmat]

/-- The representation of `(F, +)`. -/
noncomputable def ρ : Multiplicative F →* GL (Fin 2) F where
  toFun x := ⟨ρmat x.toAdd, ρmat (-x.toAdd), by rw [ρmat_mul, add_neg_cancel, ρmat_zero],
    by rw [ρmat_mul, neg_add_cancel, ρmat_zero]⟩
  map_one' := Units.ext (by simp [ρmat_zero])
  map_mul' x y := Units.ext (by simp [ρmat_mul])

theorem klein : ∀ B₁ B₂ : Matrix (Fin 2) (Fin 2) (ZMod 2), B₁ * B₁ = 1 → B₂ * B₂ = 1 →
    B₁ * B₂ = B₂ * B₁ → B₁ ≠ 1 → B₂ ≠ 1 → B₁ = B₂ := by decide

end OMA.P417354

open OMA.P417354 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417354.main) := by
  intro H
  obtain ⟨ω, hω⟩ : ∃ ω : F, ω ∉ K := by
    by_contra h
    push Not at h
    have hs : Function.Surjective (algebraMap (ZMod 2) F) := fun y =>
      RingHom.mem_fieldRange.1 (h y)
    have := Nat.card_le_card_of_surjective _ hs
    rw [GaloisField.card 2 2 (by norm_num), Nat.card_zmod] at this
    norm_num at this
  have hω0 : ω ≠ 0 := fun h => hω (h ▸ K.zero_mem)
  have hω1 : ω ≠ 1 := fun h => hω (h ▸ K.one_mem)
  obtain ⟨g, hg⟩ := H (Multiplicative F) F K inferInstance 2 ρ (fun x => by
    show Matrix.trace (ρmat x.toAdd) ∈ K
    rw [Matrix.trace_fin_two]
    have e0 : ρmat x.toAdd 0 0 = 1 := rfl
    have e1 : ρmat x.toAdd 1 1 = 1 := rfl
    rw [e0, e1]
    exact K.add_mem K.one_mem K.one_mem)
  set c : Multiplicative F → GL (Fin 2) F := fun x => g * ρ x * g⁻¹ with hc
  have hc_mul : ∀ x y, c (x * y) = c x * c y := fun x y => by
    simp only [hc, map_mul]; group
  have hc_one : c 1 = 1 := by simp [hc]
  have hc_sq : ∀ x, c x * c x = 1 := fun x => by
    rw [← hc_mul, ← hc_one]
    congr 1
    apply Multiplicative.toAdd.injective
    simp [CharTwo.add_self_eq_zero]
  have hc_ne : ∀ s : F, s ≠ 0 → c (Multiplicative.ofAdd s) ≠ 1 := fun s hs h => by
    have h2 : ρ (Multiplicative.ofAdd s) = 1 := by
      have : g⁻¹ * c (Multiplicative.ofAdd s) * g = ρ (Multiplicative.ofAdd s) := by
        simp only [hc]; group
      rw [← this, h]; group
    have h3 := congrArg (fun M : GL (Fin 2) F => (M : Matrix (Fin 2) (Fin 2) F) 0 1) h2
    simp [ρ, ρmat] at h3
    exact hs h3
  -- lift the conjugated matrices to 𝔽₂
  let B : Multiplicative F → Matrix (Fin 2) (Fin 2) (ZMod 2) := fun x =>
    Matrix.of fun i j => Classical.choose (RingHom.mem_fieldRange.1 (hg x i j))
  have hB : ∀ x, (algebraMap (ZMod 2) F).mapMatrix (B x) = (c x : Matrix (Fin 2) (Fin 2) F) :=
    fun x => by
      ext i j
      exact Classical.choose_spec (RingHom.mem_fieldRange.1 (hg x i j))
  have hinj : Function.Injective ((algebraMap (ZMod 2) F).mapMatrix :
      Matrix (Fin 2) (Fin 2) (ZMod 2) → Matrix (Fin 2) (Fin 2) F) := fun M N h => by
    ext i j
    exact (algebraMap (ZMod 2) F).injective (congrFun (congrFun h i) j)
  have hBsq : ∀ x, B x * B x = 1 := fun x => hinj (by
    rw [map_mul, hB, map_one, ← Units.val_mul, hc_sq, Units.val_one])
  have hBne : ∀ s : F, s ≠ 0 → B (Multiplicative.ofAdd s) ≠ 1 := fun s hs h => by
    apply hc_ne s hs
    apply Units.ext
    rw [← hB, h, map_one, Units.val_one]
  have hBcomm : B (Multiplicative.ofAdd 1) * B (Multiplicative.ofAdd ω) =
      B (Multiplicative.ofAdd ω) * B (Multiplicative.ofAdd 1) := hinj (by
    rw [map_mul, map_mul, hB, hB, ← Units.val_mul, ← Units.val_mul, ← hc_mul, ← hc_mul,
      mul_comm (Multiplicative.ofAdd (1 : F))])
  have heq := klein _ _ (hBsq _) (hBsq _) hBcomm (hBne 1 one_ne_zero) (hBne ω hω0)
  have hceq : c (Multiplicative.ofAdd 1) = c (Multiplicative.ofAdd ω) :=
    Units.ext (by rw [← hB, ← hB, heq])
  have hρeq : ρ (Multiplicative.ofAdd 1) = ρ (Multiplicative.ofAdd ω) := by
    simpa [hc] using hceq
  have h3 := congrArg (fun M : GL (Fin 2) F => (M : Matrix (Fin 2) (Fin 2) F) 0 1) hρeq
  simp [ρ, ρmat] at h3
  exact hω1 h3.symm
