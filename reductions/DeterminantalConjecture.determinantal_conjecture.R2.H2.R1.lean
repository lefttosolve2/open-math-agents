import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R2
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
The Cayley inequalities admit homogeneous tests entirely over Gaussian integers.
A single positive common denominator for the chart, spectra, and direction
scales both sides by the same positive factor. Separate the tests through
size four from those in larger dimensions.
-/

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R2_H2_R1

open Matrix

private lemma int_multiple (q : ℚ) {m : ℕ} (hm : q.den ∣ m) :
    ∃ z : ℤ, (z : ℝ) = (m : ℝ) * q := by
  obtain ⟨k, rfl⟩ := hm
  refine ⟨(k : ℤ) * q.num, ?_⟩
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    exact Rat.cast_def q
  push_cast
  rw [hq]
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  field_simp

private lemma common_gaussian_denominator {ι : Type} [Fintype ι] (q : ι → ℚ × ℚ) :
    ∃ (m : ℕ), 0 < m ∧ ∃ z : ι → GaussianInt,
      ∀ i, (z i : ℂ) = (m : ℂ) * ⟨(q i).1, (q i).2⟩ := by
  classical
  let m := ∏ i, ((q i).1.den * (q i).2.den)
  have hm : 0 < m := Finset.prod_pos fun i _ => Nat.mul_pos (q i).1.pos (q i).2.pos
  have h i : (q i).1.den * (q i).2.den ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have heach (i : ι) : ∃ z : GaussianInt, (z : ℂ) = (m : ℂ) * ⟨(q i).1, (q i).2⟩ := by
    obtain ⟨x, hx⟩ := int_multiple (q i).1 ((dvd_mul_right _ _).trans (h i))
    obtain ⟨y, hy⟩ := int_multiple (q i).2 ((dvd_mul_left _ _).trans (h i))
    refine ⟨⟨x, y⟩, ?_⟩
    apply Complex.ext
    · simpa [Complex.mul_re] using hx
    · simpa [Complex.mul_im] using hy
  choose z hz using heach
  exact ⟨m, hm, z, hz⟩

private lemma map_conj {n : Type} (A : Matrix n n GaussianInt) :
    (star A).map GaussianInt.toComplex = star (A.map GaussianInt.toComplex) := by
  ext i j
  exact GaussianInt.toComplex_star (A j i)

private lemma project_scale (m : ℝ) (z : ℂ) : ((m : ℂ) * z).re = m * z.re := by
  simp [Complex.mul_re]

private lemma integer_test_implies {n : Type} [Fintype n] [DecidableEq n]
    (h : ∀ (m : ℕ), 0 < m → ∀ (x : Matrix n n GaussianInt) (a b : n → GaussianInt)
      (t : GaussianInt),
      let K := x - star x
      let D := (m : GaussianInt) • (1 : Matrix n n GaussianInt) + K
      let B := (m : GaussianInt) • (1 : Matrix n n GaussianInt) - K
      ∃ σ : Equiv.Perm n,
        (t * (D * diagonal a * star D + B * diagonal b * star B).det).re ≤
        (t * (D.det * (star D).det) * ∏ i, (a i + b (σ i))).re)
    (x : Matrix n n (ℚ × ℚ)) (a b : n → ℚ × ℚ) (t : ℚ × ℚ) :
    let asComplex (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩
    let X : Matrix n n ℂ := fun i j => asComplex (x i j)
    let K := X - star X
    let D := 1 + K
    let B := 1 - K
    ∃ σ : Equiv.Perm n,
      (asComplex t * (D * diagonal (asComplex ∘ a) * star D +
        B * diagonal (asComplex ∘ b) * star B).det).re ≤
      (asComplex t * (D.det * (star D).det) * ∏ i, (asComplex (a i) + asComplex (b (σ i)))).re := by
  classical
  let asComplex (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩
  let q : (n × n) ⊕ ((n ⊕ n) ⊕ Unit) → ℚ × ℚ :=
    Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim (Sum.elim a b) (fun _ => t))
  obtain ⟨m, hm, z, hz⟩ := common_gaussian_denominator q
  let r : ℂ := m
  have hr : star r = r := by simp [r]
  let xi : Matrix n n GaussianInt := fun i j => z (.inl (i, j))
  let ai : n → GaussianInt := fun i => z (.inr (.inl (.inl i)))
  let bi : n → GaussianInt := fun i => z (.inr (.inl (.inr i)))
  let ti : GaussianInt := z (.inr (.inr ()))
  let X : Matrix n n ℂ := fun i j => asComplex (x i j)
  let K := X - star X
  let D := 1 + K
  let B := 1 - K
  let Ki := xi - star xi
  let Di := (m : GaussianInt) • (1 : Matrix n n GaussianInt) + Ki
  let Bi := (m : GaussianInt) • (1 : Matrix n n GaussianInt) - Ki
  have hx : xi.map GaussianInt.toComplex = r • X := by
    ext i j
    exact hz (.inl (i, j))
  have ha (i : n) : (ai i : ℂ) = r * asComplex (a i) := hz (.inr (.inl (.inl i)))
  have hb (i : n) : (bi i : ℂ) = r * asComplex (b i) := hz (.inr (.inl (.inr i)))
  have ht : (ti : ℂ) = r * asComplex t := hz (.inr (.inr ()))
  have hk : Ki.map GaussianInt.toComplex = r • K := by
    simp [Ki, K, Matrix.map_sub, map_conj, hx, star_smul, hr, smul_sub]
  have hId : ((m : GaussianInt) • (1 : Matrix n n GaussianInt)).map GaussianInt.toComplex =
      r • (1 : Matrix n n ℂ) := by
    ext i j
    change GaussianInt.toComplex ((m : GaussianInt) * (1 : Matrix n n GaussianInt) i j) =
      r * (1 : Matrix n n ℂ) i j
    rw [map_mul, map_natCast GaussianInt.toComplex]
    by_cases e : i = j <;> simp [Matrix.one_apply, e, r]
  have hD : Di.map GaussianInt.toComplex = r • D := by
    dsimp only [Di, D]
    rw [Matrix.map_add GaussianInt.toComplex (map_add _), hId, hk, smul_add]
  have hB : Bi.map GaussianInt.toComplex = r • B := by
    dsimp only [Bi, B]
    rw [Matrix.map_sub GaussianInt.toComplex (map_sub _), hId, hk,
      smul_sub r (1 : Matrix n n ℂ) K]
  have hDa : (diagonal ai).map GaussianInt.toComplex = r • diagonal (asComplex ∘ a) := by
    ext i j
    by_cases e : i = j <;> simp [e, ha, Matrix.smul_apply, smul_eq_mul]
  have hDb : (diagonal bi).map GaussianInt.toComplex = r • diagonal (asComplex ∘ b) := by
    ext i j
    by_cases e : i = j <;> simp [e, hb, Matrix.smul_apply, smul_eq_mul]
  obtain ⟨σ, hσ⟩ := h m hm xi ai bi ti
  change (ti * (Di * diagonal ai * star Di + Bi * diagonal bi * star Bi).det).re ≤
      (ti * (Di.det * (star Di).det) * ∏ i, (ai i + bi (σ i))).re at hσ
  have hσ' :
      (((ti * (Di * diagonal ai * star Di + Bi * diagonal bi * star Bi).det : GaussianInt) : ℂ)).re ≤
      (((ti * (Di.det * (star Di).det) * ∏ i, (ai i + bi (σ i)) : GaussianInt) : ℂ)).re := by
    rw [← GaussianInt.intCast_re, ← GaussianInt.intCast_re]
    exact_mod_cast hσ
  let M := D * diagonal (asComplex ∘ a) * star D + B * diagonal (asComplex ∘ b) * star B
  let P := ∏ i, (asComplex (a i) + asComplex (b (σ i)))
  have hM : (Di * diagonal ai * star Di + Bi * diagonal bi * star Bi).map GaussianInt.toComplex =
      (r * r * r) • M := by
    change (GaussianInt.toComplex.mapMatrix : Matrix n n GaussianInt →+* Matrix n n ℂ)
      (Di * diagonal ai * star Di + Bi * diagonal bi * star Bi) = (r * r * r) • M
    simp only [map_add, map_mul, RingHom.mapMatrix_apply, map_conj, hD, hB, hDa, hDb,
      star_smul, hr, smul_mul_assoc, mul_smul_comm, smul_smul, M, smul_add, mul_assoc]
  have hP : GaussianInt.toComplex (∏ i, (ai i + bi (σ i))) = r ^ Fintype.card n * P := by
    rw [map_prod, show Fintype.card n = (Finset.univ : Finset n).card from rfl,
      Finset.pow_card_mul_prod]
    simp only [map_add, ha, hb, mul_add]
  change ((GaussianInt.toComplex (ti * _)).re) ≤
    ((GaussianInt.toComplex (ti * _ * _)).re) at hσ'
  simp only [map_mul, RingHom.map_det, RingHom.mapMatrix_apply, hM, map_conj, hD,
    star_smul, hr, hP, ht, det_smul] at hσ'
  let s : ℝ := (m : ℝ) * ((m : ℝ) * m * m) ^ Fintype.card n
  have hs : 0 < s := by dsimp [s]; positivity
  have he : (s : ℂ) = r * (r * r * r) ^ Fintype.card n := by simp [s, r]
  have hpow : (r * r * r) ^ Fintype.card n =
      r ^ Fintype.card n * r ^ Fintype.card n * r ^ Fintype.card n := by simp only [mul_pow]
  have hleft : r * asComplex t * ((r * r * r) ^ Fintype.card n * M.det) =
      (s : ℂ) * (asComplex t * M.det) := by rw [he]; ring
  have hright : r * asComplex t *
      ((r ^ Fintype.card n * D.det) * (r ^ Fintype.card n * (star D).det)) *
      (r ^ Fintype.card n * P) = (s : ℂ) * (asComplex t * (D.det * (star D).det) * P) := by
    rw [he, hpow]
    ring
  rw [hleft, hright, project_scale, project_scale] at hσ'
  exact ⟨σ, le_of_mul_le_mul_left hσ' hs⟩

/-- The integer Cayley test through dimension four. -/
def H1 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n], Fintype.card n ≤ 4 →
    ∀ (m : ℕ), 0 < m → ∀ (x : Matrix n n GaussianInt) (a b : n → GaussianInt)
    (t : GaussianInt),
    let K := x - star x
    let D := (m : GaussianInt) • (1 : Matrix n n GaussianInt) + K
    let B := (m : GaussianInt) • (1 : Matrix n n GaussianInt) - K
    ∃ σ : Equiv.Perm n,
      (t * (D * diagonal a * star D + B * diagonal b * star B).det).re ≤
      (t * (D.det * (star D).det) * ∏ i, (a i + b (σ i))).re

/-- The integer Cayley test in dimensions at least five. -/
def H2 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n], 5 ≤ Fintype.card n →
    ∀ (m : ℕ), 0 < m → ∀ (x : Matrix n n GaussianInt) (a b : n → GaussianInt)
    (t : GaussianInt),
    let K := x - star x
    let D := (m : GaussianInt) • (1 : Matrix n n GaussianInt) + K
    let B := (m : GaussianInt) • (1 : Matrix n n GaussianInt) - K
    ∃ σ : Equiv.Perm n,
      (t * (D * diagonal a * star D + B * diagonal b * star B).det).re ≤
      (t * (D.det * (star D).det) * ∏ i, (a i + b (σ i))).re

theorem main : H1 → H2 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R2.H2 := by
  intro small large n _ _ x a b t
  apply integer_test_implies _ x a b t
  by_cases h : Fintype.card n ≤ 4
  · exact small n h
  · exact large n (by omega)

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R2_H2_R1
