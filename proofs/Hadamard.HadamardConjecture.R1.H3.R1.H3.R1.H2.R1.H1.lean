import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1

/-!
# Spence's Hadamard matrices

For a prime power `q ≡ 3 (mod 4)`, a skew conference matrix gives a
Hadamard matrix of order `q^t * (q + 1)` for every `t`. See Edward Spence,
*An infinite family of Williamson matrices*, J. Austral. Math. Soc. 24
(1977), 252–256, Theorem 6, https://doi.org/10.1017/S1446788700020255.

The recurrence starts with `A = I` and `B` the skew conference matrix.
If `Q` is the quadratic-character core and `J` is the all-ones matrix,
the next pair is `B ⊗ I`, `A ⊗ J + B ⊗ Q`. The sign supports partition
the array at every step. The two Gram weights grow by a factor of `q`,
and the sum of the mixed products stays zero.

The character sums, conference identities, and integer-to-real transport
come from @Dugongue's accepted Paley II proof of
`Hadamard.HadamardConjecture.R1.H2`.
-/

open Matrix
open scoped Matrix Kronecker

namespace OMA_Hadamard_Spence

section RecurrenceData

/-- The square all-ones matrix. -/
def allOnes (F : Type*) : Matrix F F ℤ := fun _ _ => 1

@[simp] theorem allOnes_apply {F : Type*} (i j : F) : allOnes F i j = 1 := rfl

@[simp] theorem allOnes_transpose (F : Type*) : (allOnes F)ᵀ = allOnes F := rfl

private theorem allOnes_mul (F : Type*) [Fintype F] :
    allOnes F * allOnes F = (Fintype.card F : ℤ) • allOnes F := by
  ext i j
  simp [Matrix.mul_apply, Matrix.smul_apply]

/-- The data supplied by the core of Paley's skew conference matrix. -/
structure Core (F : Type*) [Fintype F] [DecidableEq F] (q : ℤ) where
  Q : Matrix F F ℤ
  card : (Fintype.card F : ℤ) = q
  skew : Qᵀ = -Q
  gram : Q * Qᵀ = q • 1 - allOnes F
  mul_ones : Q * allOnes F = 0
  diag : ∀ i, Q i i = 0
  signs : ∀ i j, i ≠ j → Q i j = 1 ∨ Q i j = -1

/-- Two matrices whose sign supports partition the full array. Their row Gram
weights are in the ratio `q`, with zero symmetrized mixed product. -/
structure Pair (I : Type*) [Fintype I] [DecidableEq I] (q s : ℤ) where
  A : Matrix I I ℤ
  B : Matrix I I ℤ
  disjoint : ∀ i j, (A i j = 0 ∧ (B i j = 1 ∨ B i j = -1)) ∨
    (B i j = 0 ∧ (A i j = 1 ∨ A i j = -1))
  gram_A : A * Aᵀ = s • 1
  gram_B : B * Bᵀ = (q * s) • 1
  cross : A * Bᵀ + B * Aᵀ = 0

section Recurrence

variable {I F : Type*}

private theorem tensor_transpose (A : Matrix I I ℤ) (B : Matrix F F ℤ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl

private theorem tensor_sub (A : Matrix I I ℤ) (B C : Matrix F F ℤ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp [Matrix.sub_apply, mul_sub]

private theorem tensor_neg (A : Matrix I I ℤ) (B : Matrix F F ℤ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp [Matrix.neg_apply]

variable [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F] {q s : ℤ}

namespace Pair

/-- Take one Kronecker step, multiplying both row Gram weights by `q`. -/
def step (p : Pair I q s) (c : Core F q) : Pair (I × F) q (q * s) where
  A := p.B ⊗ₖ (1 : Matrix F F ℤ)
  B := p.A ⊗ₖ allOnes F + p.B ⊗ₖ c.Q
  disjoint := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.kronecker_apply, Matrix.add_apply, allOnes_apply, mul_one]
    rcases p.disjoint i j with ⟨ha, hb | hb⟩ | ⟨hb, ha | ha⟩
    · by_cases h : x = y
      · subst y; simp [ha, hb, c.diag]
      · rcases c.signs x y h with hs | hs <;> simp [ha, hb, hs, h]
    · by_cases h : x = y
      · subst y; simp [ha, hb, c.diag]
      · rcases c.signs x y h with hs | hs <;> simp [ha, hb, hs, h]
    · simp [ha, hb]
    · simp [ha, hb]
  gram_A := by
    rw [tensor_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, p.gram_B, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  gram_B := by
    have hz : allOnes F * c.Qᵀ = 0 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_zero, allOnes_transpose] using
        congrArg Matrix.transpose c.mul_ones
    simp only [Matrix.transpose_add, tensor_transpose, Matrix.add_mul, Matrix.mul_add,
      ← Matrix.mul_kronecker_mul, allOnes_transpose, allOnes_mul, c.card, hz, c.mul_ones,
      Matrix.kronecker_zero, add_zero, zero_add, p.gram_A, p.gram_B, c.gram,
      tensor_sub, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
    rw [smul_sub, smul_smul, show (q * s) * q = q * (q * s) by ring]
    abel
  cross := by
    simp only [Matrix.transpose_add, tensor_transpose, Matrix.transpose_one, Matrix.add_mul,
      Matrix.mul_add, ← Matrix.mul_kronecker_mul, allOnes_transpose, Matrix.one_mul,
      Matrix.mul_one]
    rw [c.skew, tensor_neg]
    have mixed : (p.B * p.Aᵀ) ⊗ₖ allOnes F + (p.A * p.Bᵀ) ⊗ₖ allOnes F = 0 := by
      rw [← Matrix.add_kronecker, add_comm, p.cross, Matrix.zero_kronecker]
    calc
      _ = ((p.B * p.Aᵀ) ⊗ₖ allOnes F + (p.A * p.Bᵀ) ⊗ₖ allOnes F) := by abel
      _ = 0 := mixed

/-- The sum of the two disjoint sign matrices is a sign matrix. -/
def matrix (p : Pair I q s) : Matrix I I ℤ := p.A + p.B

theorem matrix_signs (p : Pair I q s) (i j : I) : p.matrix i j = 1 ∨ p.matrix i j = -1 := by
  rcases p.disjoint i j with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · simpa [matrix, ha] using hb
  · simpa [matrix, hb] using ha

theorem matrix_gram (p : Pair I q s) : p.matrix * p.matrixᵀ = ((q+1)*s) • 1 := by
  simp only [matrix, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, p.gram_A, p.gram_B]
  calc
    _ = (s • (1 : Matrix I I ℤ) + (q*s) • 1) + (p.A * p.Bᵀ + p.B * p.Aᵀ) := by abel
    _ = _ := by
      rw [p.cross, add_zero, ← add_smul]
      congr 1
      ring

end Pair

end Recurrence

universe u

/-- The index set after `r` steps. -/
def Tower (I F : Type u) : Nat → Type u
  | 0 => I
  | r+1 => Tower I F r × F

instance towerFintype (I F : Type u) [Fintype I] [Fintype F] (r : Nat) : Fintype (Tower I F r) := by
  induction r with
  | zero => exact ‹Fintype I›
  | succ r ih =>
    letI : Fintype (Tower I F r) := ih
    change Fintype (Tower I F r × F)
    infer_instance

instance towerDecidableEq (I F : Type u) [DecidableEq I] [DecidableEq F] (r : Nat) :
    DecidableEq (Tower I F r) := by
  induction r with
  | zero => exact ‹DecidableEq I›
  | succ r ih =>
    letI : DecidableEq (Tower I F r) := ih
    change DecidableEq (Tower I F r × F)
    infer_instance

variable {I F : Type u} [Fintype I] [Fintype F]

theorem tower_card (r : ℕ) : Fintype.card (Tower I F r) =
    Fintype.card I * (Fintype.card F) ^ r := by
  induction r with
  | zero => simp <;> rfl
  | succ r ih =>
    rw [show Fintype.card (Tower I F (r+1)) =
      Fintype.card (Tower I F r) * Fintype.card F from Fintype.card_prod _ _, ih, pow_succ,
      Nat.mul_assoc]

/-- Iterate the construction from a weight-one conference seed. -/
def Pair.iterate [DecidableEq I] [DecidableEq F] {q : ℤ} (seed : Pair I q 1)
    (core : Core F q) (r : ℕ) : Pair (Tower I F r) q (q ^ r) := by
  induction r with
  | zero => simpa [Tower] using seed
  | succ r ih =>
    rw [pow_succ, mul_comm]
    exact ih.step core

end RecurrenceData

section PaleyHelpers

open Finset

section CharSums

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The basic character sum: `∑_c χ(c) χ(c + d) = -1` for `d ≠ 0`. -/
lemma sum_chi_mul_chi_add (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ c : F, quadraticChar F c * quadraticChar F (c + d) = -1 := by
  have h1 : ∀ c : F, quadraticChar F c * quadraticChar F (c + d) =
      quadraticChar F (1 + d * c⁻¹) - (if c = 0 then 1 else 0) := by
    intro c
    by_cases hc : c = 0
    · subst hc
      simp [quadraticChar_zero]
    · have hcd : c + d = c * (1 + d * c⁻¹) := by field_simp
      rw [hcd, map_mul, ← mul_assoc, if_neg hc, sub_zero]
      have hsq : quadraticChar F c * quadraticChar F c = 1 := by
        rw [← sq]; exact quadraticChar_sq_one hc
      rw [hsq, one_mul]
  have hbij : Function.Bijective (fun c : F => 1 + d * c⁻¹) := by
    rw [← Finite.injective_iff_bijective]
    intro a b hab
    have : d * a⁻¹ = d * b⁻¹ := by simpa using hab
    have : a⁻¹ = b⁻¹ := mul_left_cancel₀ hd this
    exact inv_injective this
  have h2 : ∑ c : F, quadraticChar F (1 + d * c⁻¹) = 0 := by
    rw [Fintype.sum_bijective _ hbij (fun c => quadraticChar F (1 + d * c⁻¹))
      (fun e => quadraticChar F e) (fun _ => rfl)]
    exact quadraticChar_sum_zero hF
  rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_sub_distrib, h2]
  simp

lemma sum_chi_sub (hF : ringChar F ≠ 2) (a : F) : ∑ x : F, quadraticChar F (a - x) = 0 := by
  rw [Fintype.sum_equiv (Equiv.subLeft a) (fun x => quadraticChar F (a - x))
    (fun c => quadraticChar F c) (fun _ => rfl)]
  exact quadraticChar_sum_zero hF

lemma sum_chi_sub_mul_ne (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ x : F, quadraticChar F (a - x) * quadraticChar F (b - x) = -1 := by
  rw [Fintype.sum_equiv (Equiv.subLeft a)
    (fun x => quadraticChar F (a - x) * quadraticChar F (b - x))
    (fun c => quadraticChar F c * quadraticChar F (c + (b - a))) (fun x => by
      simp only [Equiv.subLeft_apply]; congr 2; ring)]
  exact sum_chi_mul_chi_add hF (sub_ne_zero.mpr (Ne.symm hab))

lemma sum_chi_sub_sq (a : F) :
    ∑ x : F, quadraticChar F (a - x) * quadraticChar F (a - x) = (Fintype.card F : ℤ) - 1 := by
  have h : ∀ x : F, quadraticChar F (a - x) * quadraticChar F (a - x) =
      1 - (if x = a then 1 else 0) := by
    intro x
    by_cases hx : x = a
    · subst hx; simp [quadraticChar_zero]
    · rw [if_neg hx, sub_zero, ← sq]
      exact quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm hx))
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_sub_distrib]
  simp

end CharSums

section Conference

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- The Paley conference matrix on `Option F`. -/
def conf (ε : ℤ) : Matrix (Option F) (Option F) ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => ε
  | some a, some b => quadraticChar F (a - b)

variable {F}

lemma conf_mul_transpose (hF : ringChar F ≠ 2) {ε : ℤ} (hε : ε * ε = 1) :
    conf F ε * (conf F ε)ᵀ = (Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
  ext x y
  rw [mul_apply, Fintype.sum_option]
  rcases x with _ | a <;> rcases y with _ | b
  · simp [conf]
  · simp only [conf, transpose_apply, zero_mul, one_mul, zero_add, Matrix.smul_apply, one_apply,
      reduceCtorEq, if_false, smul_zero]
    exact sum_chi_sub hF b
  · simp only [conf, transpose_apply, mul_zero, mul_one, zero_add, Matrix.smul_apply, one_apply,
      reduceCtorEq, if_false, smul_zero]
    exact sum_chi_sub hF a
  · simp only [conf, transpose_apply, Matrix.smul_apply, one_apply, Option.some.injEq, hε]
    by_cases hab : a = b
    · subst hab
      rw [sum_chi_sub_sq, if_pos rfl]
      simp
    · rw [sum_chi_sub_mul_ne hF hab, if_neg hab]
      simp

lemma conf_transpose {ε : ℤ} (hε : ε = quadraticChar F (-1)) (hε2 : ε * ε = 1) :
    (conf F ε)ᵀ = ε • conf F ε := by
  ext x y
  rcases x with _ | a <;> rcases y with _ | b
  · simp [conf]
  · simp [conf]
  · simp [conf, hε2]
  · simp only [conf, transpose_apply, Matrix.smul_apply, smul_eq_mul, hε]
    rw [← map_mul]
    congr 1
    ring

lemma conf_entries (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (x y : Option F) :
    (x = y ∧ conf F ε x y = 0) ∨ (x ≠ y ∧ (conf F ε x y = 1 ∨ conf F ε x y = -1)) := by
  rcases x with _ | a <;> rcases y with _ | b
  · left; simp [conf]
  · right; simp [conf]
  · right; simp [conf, hε]
  · by_cases hab : a = b
    · left; subst hab; simp [conf, quadraticChar_zero]
    · right
      refine ⟨by simpa using hab, ?_⟩
      exact quadraticChar_dichotomy (sub_ne_zero.mpr hab)

end Conference


/-- Transport an integer `±1` matrix with `Mᵀ M = n` to a real Hadamard matrix on `Fin n`. -/
lemma pack {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : Fin n ≃ ι) (M : Matrix ι ι ℤ)
    (entries : ∀ i j, M i j = 1 ∨ M i j = -1)
    (gram : Mᵀ * M = (n : ℤ) • (1 : Matrix ι ι ℤ)) :
    ∃ W, Hadamard.IsHadamard' (n := n) W := by
  refine ⟨Matrix.of fun i j => (M (e i) (e j) : ℝ), ?_, ?_⟩
  · intro i j
    rcases entries (e i) (e j) with h | h <;> simp [h, Matrix.of_apply]
  · ext i j
    have hg := congrFun (congrFun gram (e i)) (e j)
    rw [mul_apply] at hg
    simp only [transpose_apply, Matrix.smul_apply, one_apply, EmbeddingLike.apply_eq_iff_eq,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at hg
    rw [mul_apply, Matrix.natCast_apply]
    simp only [transpose_apply, Matrix.of_apply]
    have : (∑ k : Fin n, (M (e k) (e i) : ℝ) * (M (e k) (e j) : ℝ)) =
        ((∑ k : ι, M k (e i) * M k (e j) : ℤ) : ℝ) := by
      push_cast
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [this, hg]
    split_ifs <;> simp

end PaleyHelpers

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
private theorem odd_char (r : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := by
  intro h
  have := FiniteField.even_card_of_char_two h
  omega

private theorem skew_conf (r : Fintype.card F % 4 = 3) : (conf F (-1))ᵀ = -conf F (-1) := by
  have hχ : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one (odd_char F r)]
    exact ZMod.χ₄_nat_three_mod_four r
  simpa using conf_transpose (F := F) (ε := -1) hχ.symm (by norm_num)

def paleyCore (r : Fintype.card F % 4 = 3) : Core F (Fintype.card F : ℤ) where
  Q := Matrix.of fun i j => quadraticChar F (i - j)
  card := rfl
  skew := by
    ext i j
    exact congrFun (congrFun (skew_conf F r) (some i)) (some j)
  gram := by
    ext i j
    change (∑ x : F, quadraticChar F (i - x) * quadraticChar F (j - x)) = _
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, allOnes]
    by_cases h : i = j
    · subst j
      rw [sum_chi_sub_sq, if_pos rfl, mul_one]
    · rw [sum_chi_sub_mul_ne (odd_char F r) h, if_neg h, mul_zero, zero_sub]
  mul_ones := by
    ext i j
    change (∑ x : F, quadraticChar F (i - x) * 1) = 0
    simp only [mul_one]
    exact sum_chi_sub (odd_char F r) i
  diag := by simp
  signs := fun _ _ h => quadraticChar_dichotomy (sub_ne_zero.mpr h)

def paleySeed (r : Fintype.card F % 4 = 3) : Pair (Option F) (Fintype.card F : ℤ) 1 where
  A := 1
  B := conf F (-1)
  disjoint := by
    intro i j
    rcases conf_entries (F := F) (-1) (Or.inr rfl) i j with ⟨rfl,h⟩ | ⟨hne,h⟩
    · exact Or.inr ⟨h, Or.inl (by simp)⟩
    · exact Or.inl ⟨by simp [hne], h⟩
  gram_A := by simp
  gram_B := by simpa using conf_mul_transpose (F := F) (ε := -1) (odd_char F r) (by norm_num)
  cross := by simp [skew_conf F r]

/-- Every stage of the skew-conference recursion is a real Hadamard matrix. -/
theorem field_tower (r : Fintype.card F % 4 = 3) (t : ℕ) :
    ∃ M, Hadamard.IsHadamard' (n := (Fintype.card F)^t * (Fintype.card F+1)) M := by
  let P := (paleySeed F r).iterate (paleyCore F r) t
  let e : Fin ((Fintype.card F)^t * (Fintype.card F+1)) ≃ Tower (Option F) F t :=
    (Fintype.equivFinOfCardEq (by rw [tower_card]; simp [Nat.mul_comm])).symm
  apply pack e P.matrixᵀ (fun i j => P.matrix_signs j i)
  rw [transpose_transpose, P.matrix_gram]
  push_cast
  rw [mul_comm]

/-- Spence's construction at every odd prime power congruent to three modulo four. -/
theorem primePower_tower {q : ℕ} (power : IsPrimePow q) (r : q%4=3) (t : ℕ) :
    ∃ M, Hadamard.IsHadamard' (n := q^t * (q+1)) M := by
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).mp power
  have : Fact p.Prime := ⟨hp⟩
  classical
  let : Fintype (GaloisField p a) := Fintype.ofFinite _
  have card : Fintype.card (GaloisField p a) = p ^ a := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p a (by omega)]
  have h := field_tower (GaloisField p a) (by rwa [card]) t
  rwa [card] at h

end OMA_Hadamard_Spence

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro q hq hmod t
  exact OMA_Hadamard_Spence.primePower_tower hq hmod t
