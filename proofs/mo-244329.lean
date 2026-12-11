import OMAStatements.S_mo_244329
import Mathlib

-- Problem: mo-244329
-- Upstream: https://mathoverflow.net/questions/244329
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_244329

open OMA.S_mo_244329

variable {k : Type} [Field k]

theorem formScale (g : ℕ) (f : Fin (2 * g + 3) → k) (x z t : k) :
    evalBinaryForm g f (t * x, t * z) =
      t ^ (2 * g + 2) * evalBinaryForm g f (x, z) := by
  simp only [evalBinaryForm, Finset.mul_sum, mul_pow]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val ≤ 2 * g + 2 := by have := i.isLt; omega
  have he : i.val + (2 * g + 2 - i.val) = 2 * g + 2 := by omega
  rw [← he, pow_add]
  rw [he]
  ring

theorem negNeOne (h2 : (2 : k) ≠ 0) : (-1 : k) ≠ 1 := by
  intro h
  apply h2
  linear_combination -h

theorem negScale (p : k × k × k) :
    sl2ActWProj (mat2NegOne k) p = (-p.1, -p.2.1, p.2.2) := by
  simp [sl2ActWProj, mat2NegOne]

theorem oddPower {g : ℕ} (hg : Odd g) : (-1 : k) ^ (g + 1) = 1 := by
  have he : Even (g + 1) := by obtain ⟨n, hn⟩ := hg; exact ⟨n + 1, by omega⟩
  exact he.neg_one_pow

theorem evenPower {g : ℕ} (hg : Even g) : (-1 : k) ^ (g + 1) = -1 := by
  have ho : Odd (g + 1) := by obtain ⟨n, hn⟩ := hg; exact ⟨n, by omega⟩
  exact ho.neg_one_pow

theorem evenNontrivial (h2 : (2 : k) ≠ 0) {g : ℕ} (hg : Even g) (p : k × k × k)
    (hp : p.1 ≠ 0 ∨ p.2.1 ≠ 0) (hy : p.2.2 ≠ 0) :
    ¬ WProjEq g p (sl2ActWProj (mat2NegOne k) p) := by
  rw [negScale]
  rintro ⟨t, _, hx, hz, h⟩
  change -p.1 = t * p.1 at hx
  change -p.2.1 = t * p.2.1 at hz
  have ht : t = -1 := by
    rcases hp with hp | hp
    · apply mul_right_cancel₀ hp
      simpa using hx.symm
    · apply mul_right_cancel₀ hp
      simpa using hz.symm
  change p.2.2 = t ^ (g + 1) * p.2.2 at h
  rw [ht, evenPower hg] at h
  apply negNeOne h2
  apply mul_right_cancel₀ hy
  simpa using h.symm

theorem evenInvol (g : ℕ) (hg : Even g) (p : k × k × k) :
    WProjEq g (hyperellInv p) (sl2ActWProj (mat2NegOne k) p) := by
  rw [negScale]
  refine ⟨-1, by simp, ?_⟩
  simp [hyperellInv, evenPower hg]

def upper (t : k) : Mat2 k := ⟨1, t, 0, 1⟩
def lower (t : k) : Mat2 k := ⟨1, 0, t, 1⟩
def diag (t : k) : Mat2 k := ⟨t, 0, 0, t⁻¹⟩
def invMat (A : Mat2 k) : Mat2 k := ⟨A.d, -A.b, -A.c, A.a⟩

theorem slUpper (t : k) : IsSL2 (upper t) := by simp [IsSL2, upper]
theorem slLower (t : k) : IsSL2 (lower t) := by simp [IsSL2, lower]
theorem slDiag {t : k} (ht : t ≠ 0) : IsSL2 (diag t) := by simp [IsSL2, diag, ht]

theorem slMul {A B : Mat2 k} (hA : IsSL2 A) (hB : IsSL2 B) :
    IsSL2 (mat2Mul A B) := by
  unfold IsSL2 at *
  simp only [mat2Mul]
  calc
    _ = (A.a * A.d - A.b * A.c) * (B.a * B.d - B.b * B.c) := by ring
    _ = 1 := by rw [hA, hB, one_mul]

theorem slInv {A : Mat2 k} (hA : IsSL2 A) : IsSL2 (invMat A) := by
  unfold IsSL2 at *
  simp only [invMat]
  linear_combination hA

theorem mulInv {A : Mat2 k} (hA : IsSL2 A) : mat2Mul A (invMat A) = mat2One k := by
  unfold IsSL2 at hA
  simp only [mat2Mul, invMat, mat2One, Mat2.mk.injEq]
  constructor
  · linear_combination hA
  constructor
  · ring
  constructor
  · ring
  · linear_combination hA

theorem charNonzero {χ : Mat2 k → k} (hχ : IsSL2Char χ) {A : Mat2 k}
    (hA : IsSL2 A) : χ A ≠ 0 := by
  have h := hχ.2 A (invMat A) hA (slInv hA)
  rw [mulInv hA, hχ.1] at h
  intro hz
  rw [hz, zero_mul] at h
  exact one_ne_zero h

theorem charUpper (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    {χ : Mat2 k → k} (hχ : IsSL2Char χ) (t : k) : χ (upper t) = 1 := by
  have hD := slDiag h2
  have hu := slUpper (t / 3)
  have ht := slUpper t
  have he : mat2Mul (diag (2 : k)) (upper (t / 3)) =
      mat2Mul (upper t) (mat2Mul (upper (t / 3)) (diag (2 : k))) := by
    simp [mat2Mul, upper, diag]
    field_simp
    ring
  have hc := congrArg χ he
  rw [hχ.2 _ _ hD hu, hχ.2 _ _ ht (slMul hu hD), hχ.2 _ _ hu hD] at hc
  have hn := mul_ne_zero (charNonzero hχ hu) (charNonzero hχ hD)
  apply mul_right_cancel₀ hn
  simpa [mul_comm (χ (diag (2 : k))) (χ (upper (t / 3)))] using hc.symm

theorem charLower (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    {χ : Mat2 k → k} (hχ : IsSL2Char χ) (t : k) : χ (lower t) = 1 := by
  have hD := slDiag (inv_ne_zero h2)
  have hu := slLower (t / 3)
  have ht := slLower t
  have he : mat2Mul (diag ((2 : k)⁻¹)) (lower (t / 3)) =
      mat2Mul (lower t) (mat2Mul (lower (t / 3)) (diag ((2 : k)⁻¹))) := by
    simp [mat2Mul, lower, diag]
    field_simp
    ring
  have hc := congrArg χ he
  rw [hχ.2 _ _ hD hu, hχ.2 _ _ ht (slMul hu hD), hχ.2 _ _ hu hD] at hc
  have hn := mul_ne_zero (charNonzero hχ hu) (charNonzero hχ hD)
  apply mul_right_cancel₀ hn
  simpa [mul_comm (χ (diag ((2 : k)⁻¹))) (χ (lower (t / 3)))] using hc.symm

theorem charDiag (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    {χ : Mat2 k → k} (hχ : IsSL2Char χ) {t : k} (ht : t ≠ 0) : χ (diag t) = 1 := by
  have he : diag t =
      mat2Mul (mat2Mul (upper (t - 1)) (lower 1))
        (mat2Mul (upper (t⁻¹ - 1)) (lower (-t))) := by
    simp [mat2Mul, upper, lower, diag]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  rw [he, hχ.2 _ _ (slMul (slUpper _) (slLower _)) (slMul (slUpper _) (slLower _)),
    hχ.2 _ _ (slUpper _) (slLower _), hχ.2 _ _ (slUpper _) (slLower _)]
  simp [charUpper h2 h3 hχ, charLower h2 h3 hχ]

theorem charA (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    {χ : Mat2 k → k} (hχ : IsSL2Char χ) {A : Mat2 k}
    (hA : IsSL2 A) (ha : A.a ≠ 0) : χ A = 1 := by
  have he : A = mat2Mul (lower (A.c / A.a))
      (mat2Mul (diag A.a) (upper (A.b / A.a))) := by
    obtain ⟨a,b,c,d⟩ := A
    unfold IsSL2 at hA
    simp only [mat2Mul, lower, diag, upper, Mat2.mk.injEq] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · ring
    · field_simp
      ring
    · field_simp
      ring
    · field_simp
      linear_combination hA
  rw [he, hχ.2 _ _ (slLower _) (slMul (slDiag ha) (slUpper _)),
    hχ.2 _ _ (slDiag ha) (slUpper _)]
  simp [charUpper h2 h3 hχ, charLower h2 h3 hχ, charDiag h2 h3 hχ ha]

theorem charTrivial (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    {χ : Mat2 k → k} (hχ : IsSL2Char χ) (A : Mat2 k) (hA : IsSL2 A) :
    χ A = 1 := by
  by_cases ha : A.a = 0
  · have hc : A.c ≠ 0 := by
      intro hc
      have h := hA
      simp [IsSL2, ha, hc] at h
    have hnon : (mat2Mul (upper (1 : k)) A).a ≠ 0 := by
      simpa [mat2Mul, upper, ha] using hc
    have h := charA h2 h3 hχ (slMul (slUpper 1) hA) hnon
    rw [hχ.2 _ _ (slUpper 1) hA, charUpper h2 h3 hχ, one_mul] at h
    exact h
  · exact charA h2 h3 hχ hA ha

end OMA.Aux_mo_244329

theorem OMA.solution : type_of% @OMA.S_mo_244329.main := by
  intro k _ _ h2
  open OMA.S_mo_244329 OMA.Aux_mo_244329 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g f
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q hq hp
      obtain ⟨t, ht, hx, hz, hy⟩ := hq
      obtain ⟨hp, hf⟩ := hp
      refine ⟨?_, ?_⟩
      · rcases hp with h | h
        · exact Or.inl (hx.symm ▸ mul_ne_zero ht h)
        · exact Or.inr (hz.symm ▸ mul_ne_zero ht h)
      · rw [hx, hz, hy, formScale, mul_pow, hf, ← pow_mul]
        congr 2
        omega
    · intro p hp
      simpa [OnHyperellCurve, hyperellInv, neg_sq] using hp
    · intro p
      simp [hyperellInv]
    · intro p hp hy
      rintro ⟨t, _, hx, hz, hh⟩
      change p.1 = t * p.1 at hx
      change p.2.1 = t * p.2.1 at hz
      have ht : t = 1 := by
        rcases hp with hx' | hz'
        · apply mul_right_cancel₀ hx'
          simpa using hx.symm
        · apply mul_right_cancel₀ hz'
          simpa using hz.symm
      change -p.2.2 = t ^ (g + 1) * p.2.2 at hh
      rw [ht, one_pow, one_mul] at hh
      apply negNeOne h2
      apply mul_right_cancel₀ hy
      simpa using hh
  · intro g f p
    have h := formScale g f p.1 p.2 (-1)
    have he : Even (2 * g + 2) := ⟨g + 1, by omega⟩
    simpa [he.neg_one_pow] using h
  · intro g
    refine ⟨?_, ?_, evenInvol g, evenNontrivial h2⟩
    · constructor
      · intro hg p
        rw [negScale]
        exact ⟨-1, by simp, by simp, by simp, by simp [oddPower hg]⟩
      · intro h
        rcases Nat.even_or_odd g with hg | hg
        · exfalso
          exact evenNontrivial h2 hg (1, 0, 1) (Or.inl one_ne_zero) one_ne_zero (h (1, 0, 1))
        · exact hg
    · intro hg A p
      refine ⟨-1, by simp, ?_⟩
      simp [mat2Mul, mat2NegOne, sl2ActWProj, oddPower hg, add_comm]
  · intro h3
    refine ⟨fun χ hχ A hA => charTrivial h2 h3 hχ A hA, ?_⟩
    intro g hg χ hχ p hp hy
    have hn : IsSL2 (mat2NegOne k) := by simp [IsSL2, mat2NegOne]
    have h := charTrivial h2 h3 hχ (mat2NegOne k) hn
    have he : sl2TwistedAct χ (mat2NegOne k) p = sl2ActWProj (mat2NegOne k) p := by
      simp [sl2TwistedAct, sl2ActWProj, h]
    rw [he]
    exact ⟨evenInvol g hg p, evenNontrivial h2 hg p hp hy⟩
