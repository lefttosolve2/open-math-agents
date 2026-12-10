import OMAStatements.S_mo_248438

namespace OMA.P_mo_248438

open OMA.S_mo_248438

private lemma coeff_C_mul_T {R : Type*} [CommRing R] (r : R) (k m : ℤ) :
    (LaurentPolynomial.C r * LaurentPolynomial.T k).coeff m = if k = m then r else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  change (Finsupp.single k r) m = if k = m then r else 0
  exact Finsupp.single_apply

private lemma laurentDeriv_coeff {R : Type*} [CommRing R] (f : LaurentPolynomial R) (m : ℤ) :
    (laurentDeriv f).coeff m = ((m + 1 : ℤ) : R) * f.coeff (m + 1) := by
  unfold laurentDeriv
  rw [Finsupp.sum]
  change (∑ k ∈ f.coeff.support,
    LaurentPolynomial.C ((k : R) * f.coeff k) * LaurentPolynomial.T (k - 1)).coeff m =
    ((m + 1 : ℤ) : R) * f.coeff (m + 1)
  have hsum : ∀ (s : Finset ℤ) (g : ℤ → LaurentPolynomial R),
      (∑ k ∈ s, g k).coeff m = ∑ k ∈ s, (g k).coeff m := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change (g a).coeff m + (∑ k ∈ s, g k).coeff m = (g a).coeff m + ∑ k ∈ s, (g k).coeff m
      rw [ih]
  rw [hsum]
  have hterm : ∀ k ∈ f.coeff.support,
      (LaurentPolynomial.C ((k : R) * f.coeff k) * LaurentPolynomial.T (k - 1)).coeff m =
      if k = m + 1 then ((k : ℤ) : R) * f.coeff k else 0 := by
    intro k _
    rw [coeff_C_mul_T]
    have hiff : (k - 1 = m) ↔ (k = m + 1) := sub_eq_iff_eq_add
    by_cases h : k = m + 1
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hm : m + 1 ∈ f.coeff.support
  · rw [if_pos hm]
  · rw [if_neg hm]
    have hz : f.coeff (m + 1) = 0 := Finsupp.notMem_support_iff.mp hm
    rw [hz, mul_zero]

private lemma laurentDeriv_zero {R : Type*} [CommRing R] :
    laurentDeriv (0 : LaurentPolynomial R) = 0 := by
  apply LaurentPolynomial.ext; intro m
  rw [laurentDeriv_coeff]
  change ((m + 1 : ℤ) : R) * 0 = 0
  exact mul_zero _

private lemma laurentDeriv_one {R : Type*} [CommRing R] :
    laurentDeriv (1 : LaurentPolynomial R) = 0 := by
  apply LaurentPolynomial.ext; intro m
  rw [laurentDeriv_coeff]
  have h1 : (1 : LaurentPolynomial R).coeff (m + 1) = if (0 : ℤ) = m + 1 then 1 else 0 := by
    rw [← LaurentPolynomial.single_zero_one_eq_one]
    change (Finsupp.single (0 : ℤ) (1 : R)) (m + 1) = if (0 : ℤ) = m + 1 then 1 else 0
    exact Finsupp.single_apply
  rw [h1]
  by_cases h : (0 : ℤ) = m + 1
  · rw [if_pos h, ← h, Int.cast_zero, zero_mul]; rfl
  · rw [if_neg h, mul_zero]; rfl

private lemma laurentDeriv_add {R : Type*} [CommRing R] (f g : LaurentPolynomial R) :
    laurentDeriv (f + g) = laurentDeriv f + laurentDeriv g := by
  apply LaurentPolynomial.ext; intro m
  rw [laurentDeriv_coeff]
  change ((m + 1 : ℤ) : R) * (f.coeff (m + 1) + g.coeff (m + 1)) =
    (laurentDeriv f).coeff m + (laurentDeriv g).coeff m
  rw [laurentDeriv_coeff, laurentDeriv_coeff, mul_add]

private lemma laurentDeriv_smul {R : Type*} [CommRing R] (c : R) (h : LaurentPolynomial R) :
    laurentDeriv (c • h) = c • laurentDeriv h := by
  apply LaurentPolynomial.ext; intro m
  rw [laurentDeriv_coeff]
  change ((m + 1 : ℤ) : R) * (c * h.coeff (m + 1)) = c * (laurentDeriv h).coeff m
  rw [laurentDeriv_coeff, mul_left_comm]

private lemma laurentDeriv_T {R : Type*} [CommRing R] (k : ℤ) :
    laurentDeriv (LaurentPolynomial.T k : LaurentPolynomial R) =
      LaurentPolynomial.C (k : R) * LaurentPolynomial.T (k - 1) := by
  apply LaurentPolynomial.ext; intro m
  rw [laurentDeriv_coeff, coeff_C_mul_T]
  have hT : (LaurentPolynomial.T k : LaurentPolynomial R).coeff (m + 1) =
      if k = m + 1 then 1 else 0 := by
    change (Finsupp.single k (1 : R)) (m + 1) = if k = m + 1 then 1 else 0
    exact Finsupp.single_apply
  rw [hT]
  have hiff : (k - 1 = m) ↔ (k = m + 1) := sub_eq_iff_eq_add
  by_cases h : k = m + 1
  · rw [if_pos h, if_pos (hiff.mpr h), h, mul_one]
  · rw [if_neg h, if_neg (fun hc => h (hiff.mp hc)), mul_zero]

private lemma laurentDeriv_mul_T {R : Type*} [CommRing R] (k l : ℤ) :
    laurentDeriv ((LaurentPolynomial.T k : LaurentPolynomial R) * LaurentPolynomial.T l) =
      laurentDeriv (LaurentPolynomial.T k : LaurentPolynomial R) * LaurentPolynomial.T l +
      (LaurentPolynomial.T k : LaurentPolynomial R) * laurentDeriv (LaurentPolynomial.T l) := by
  rw [← LaurentPolynomial.T_add, laurentDeriv_T, laurentDeriv_T, laurentDeriv_T]
  rw [mul_assoc, ← LaurentPolynomial.T_add, ← mul_assoc, LaurentPolynomial.T_mul,
      mul_assoc, ← LaurentPolynomial.T_add]
  have h1 : k - 1 + l = k + l - 1 := by omega
  have h2 : k + (l - 1) = k + l - 1 := by omega
  rw [h1, h2, ← add_mul, ← map_add, Int.cast_add]

private lemma laurentDeriv_mul {R : Type*} [CommRing R] (f g : LaurentPolynomial R) :
    laurentDeriv (f * g) = laurentDeriv f * g + f * laurentDeriv g := by
  induction f using AddMonoidAlgebra.induction_on with
  | of k =>
    change laurentDeriv ((LaurentPolynomial.T k : LaurentPolynomial R) * g) = _
    induction g using AddMonoidAlgebra.induction_on with
    | of l =>
      exact laurentDeriv_mul_T k l
    | add g₁ g₂ ih₁ ih₂ =>
      rw [mul_add, laurentDeriv_add, ih₁, ih₂, laurentDeriv_add, mul_add, mul_add]
      abel
    | smul c g ih =>
      rw [mul_smul_comm, laurentDeriv_smul, ih, laurentDeriv_smul, smul_add, mul_smul_comm,
          mul_smul_comm]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, laurentDeriv_add, ih₁, ih₂, laurentDeriv_add, add_mul, add_mul]
    abel
  | smul c f ih =>
    rw [smul_mul_assoc, laurentDeriv_smul, ih, laurentDeriv_smul, smul_add, smul_mul_assoc,
        smul_mul_assoc]

private lemma matDeriv_one {R : Type*} [CommRing R] {n : ℕ} :
    matDeriv (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) = 0 := by
  apply Matrix.ext; intro i j
  change laurentDeriv (if i = j then (1 : LaurentPolynomial R) else 0) = 0
  split_ifs
  · exact laurentDeriv_one
  · exact laurentDeriv_zero

private lemma matDeriv_mul {R : Type*} [CommRing R] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) :
    matDeriv (M * N) = matDeriv M * N + M * matDeriv N := by
  apply Matrix.ext; intro i j
  change laurentDeriv (∑ k : Fin n, M i k * N k j) =
    (∑ k : Fin n, laurentDeriv (M i k) * N k j) + (∑ k : Fin n, M i k * laurentDeriv (N k j))
  rw [← Finset.sum_add_distrib]
  have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → LaurentPolynomial R),
      laurentDeriv (∑ k ∈ s, f k) = ∑ k ∈ s, laurentDeriv (f k) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [laurentDeriv_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, laurentDeriv_add, ih]
  rw [hsum]
  exact Finset.sum_congr rfl fun k _ => laurentDeriv_mul (M i k) (N k j)

private lemma gaugeAct_one {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) :
    gaugeAct (1 : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ) A = A := by
  unfold gaugeAct
  simp [matDeriv_one]

private lemma gaugeAct_mul {R : Type*} [CommRing R] {n : ℕ}
    (g₁ g₂ : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ)
    (A : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) :
    gaugeAct (g₁ * g₂) A = gaugeAct g₁ (gaugeAct g₂ A) := by
  unfold gaugeAct
  set M₁ : Matrix (Fin n) (Fin n) (LaurentPolynomial R) := g₁.val
  set M₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial R) := g₂.val
  set I₁ : Matrix (Fin n) (Fin n) (LaurentPolynomial R) := g₁⁻¹.val
  set I₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial R) := g₂⁻¹.val
  have hmul : (g₁ * g₂).val = M₁ * M₂ := Units.val_mul g₁ g₂
  have hinv : (g₁ * g₂)⁻¹.val = I₂ * I₁ := by
    rw [mul_inv_rev, Units.val_mul]
  have h22 : M₂ * I₂ = 1 := Units.mul_inv g₂
  rw [hmul, hinv, matDeriv_mul, add_mul, mul_sub, sub_mul]
  have hterm1 : M₁ * M₂ * A * (I₂ * I₁) = M₁ * (M₂ * A * I₂) * I₁ := by
    simp only [Matrix.mul_assoc]
  have hterm2 : matDeriv M₁ * M₂ * (I₂ * I₁) = matDeriv M₁ * I₁ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M₂, h22, Matrix.one_mul]
  have hterm3 : M₁ * matDeriv M₂ * (I₂ * I₁) = M₁ * (matDeriv M₂ * I₂) * I₁ := by
    simp only [Matrix.mul_assoc]
  rw [hterm1, hterm2, hterm3]
  abel

private lemma gaugeAct_eq_iff {R : Type*} [CommRing R] {n : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial R))
    (g : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ) :
    gaugeAct g A₁ = A₂ ↔
      matDeriv (g : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) +
        A₂ * (g : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) =
        (g : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) * A₁ := by
  set M : Matrix (Fin n) (Fin n) (LaurentPolynomial R) := g.val
  set I : Matrix (Fin n) (Fin n) (LaurentPolynomial R) := g⁻¹.val
  have hgi : I * M = 1 := Units.inv_mul g
  have hgg : M * I = 1 := Units.mul_inv g
  constructor
  · intro h
    have hmul := congrArg (fun X => X * M) h
    change (M * A₁ * I - matDeriv M * I) * M = A₂ * M at hmul
    rw [sub_mul, Matrix.mul_assoc (M * A₁) I M, hgi, Matrix.mul_one,
        Matrix.mul_assoc (matDeriv M) I M, hgi, Matrix.mul_one] at hmul
    rw [← hmul]
    abel
  · intro h
    have hmul := congrArg (fun X => X * I) h
    change (matDeriv M + A₂ * M) * I = (M * A₁) * I at hmul
    rw [add_mul, Matrix.mul_assoc A₂ M I, hgg, Matrix.mul_one] at hmul
    change M * A₁ * I - matDeriv M * I = A₂
    rw [← hmul]
    abel

private lemma gaugeAct_inv_fix {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (LaurentPolynomial R)}
    {h : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ}
    (hh : gaugeAct h A = A) : gaugeAct h⁻¹ A = A := by
  calc
    gaugeAct h⁻¹ A = gaugeAct h⁻¹ (gaugeAct h A) := by rw [hh]
    _ = gaugeAct (h⁻¹ * h) A := (gaugeAct_mul h⁻¹ h A).symm
    _ = gaugeAct 1 A := by rw [inv_mul_cancel]
    _ = A := gaugeAct_one A

private lemma isRegU1_zero {R : Type*} [CommRing R] : IsRegU1 (0 : LaurentPolynomial R) :=
  fun _ _ => rfl

private lemma isRegU1_one {R : Type*} [CommRing R] : IsRegU1 (1 : LaurentPolynomial R) := by
  intro k hk
  rw [← LaurentPolynomial.single_zero_one_eq_one]
  change (Finsupp.single (0 : ℤ) (1 : R)) k = 0
  rw [Finsupp.single_apply, if_neg (ne_of_gt hk)]

private lemma isRegU1_add {R : Type*} [CommRing R] {f g : LaurentPolynomial R}
    (hf : IsRegU1 f) (hg : IsRegU1 g) : IsRegU1 (f + g) := by
  intro k hk
  change f.coeff k + g.coeff k = 0
  rw [hf k hk, hg k hk, add_zero]

private lemma isRegU1_mul {R : Type*} [CommRing R] {f g : LaurentPolynomial R}
    (hf : IsRegU1 f) (hg : IsRegU1 g) : IsRegU1 (f * g) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  apply Finset.sum_eq_zero; intro a _
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero; intro b _
  by_cases hab : a + b = k
  · have hor : a < 0 ∨ b < 0 := by omega
    rcases hor with ha' | hb'
    · rw [if_pos hab, hf a ha', zero_mul]
    · rw [if_pos hab, hg b hb', mul_zero]
  · rw [if_neg hab]

private lemma isRegU2_zero {R : Type*} [CommRing R] : IsRegU2 (0 : LaurentPolynomial R) :=
  fun _ _ => rfl

private lemma isRegU2_one {R : Type*} [CommRing R] : IsRegU2 (1 : LaurentPolynomial R) := by
  intro k hk
  rw [← LaurentPolynomial.single_zero_one_eq_one]
  change (Finsupp.single (0 : ℤ) (1 : R)) k = 0
  rw [Finsupp.single_apply, if_neg (ne_of_lt hk)]

private lemma isRegU2_add {R : Type*} [CommRing R] {f g : LaurentPolynomial R}
    (hf : IsRegU2 f) (hg : IsRegU2 g) : IsRegU2 (f + g) := by
  intro k hk
  change f.coeff k + g.coeff k = 0
  rw [hf k hk, hg k hk, add_zero]

private lemma isRegU2_mul {R : Type*} [CommRing R] {f g : LaurentPolynomial R}
    (hf : IsRegU2 f) (hg : IsRegU2 g) : IsRegU2 (f * g) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  apply Finset.sum_eq_zero; intro a _
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero; intro b _
  by_cases hab : a + b = k
  · have hor : 0 < a ∨ 0 < b := by omega
    rcases hor with ha' | hb'
    · rw [if_pos hab, hf a ha', zero_mul]
    · rw [if_pos hab, hg b hb', mul_zero]
  · rw [if_neg hab]

private lemma isRegU1_sum {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → LaurentPolynomial R) (hf : ∀ i ∈ s, IsRegU1 (f i)) :
    IsRegU1 (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact isRegU1_zero
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact isRegU1_add (hf a (Finset.mem_cons_self a s))
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma isRegU2_sum {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → LaurentPolynomial R) (hf : ∀ i ∈ s, IsRegU2 (f i)) :
    IsRegU2 (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact isRegU2_zero
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact isRegU2_add (hf a (Finset.mem_cons_self a s))
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma isRegUnitU1_one {R : Type*} [CommRing R] {n : ℕ} :
    IsRegUnitU1 (1 : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · change IsRegU1 (if i = j then 1 else 0)
    split_ifs
    · exact isRegU1_one
    · exact isRegU1_zero
  · change IsRegU1 (if i = j then 1 else 0)
    split_ifs
    · exact isRegU1_one
    · exact isRegU1_zero

private lemma isRegUnitU2_one {R : Type*} [CommRing R] {n : ℕ} :
    IsRegUnitU2 (1 : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · change IsRegU2 (if i = j then 1 else 0)
    split_ifs
    · exact isRegU2_one
    · exact isRegU2_zero
  · change IsRegU2 (if i = j then 1 else 0)
    split_ifs
    · exact isRegU2_one
    · exact isRegU2_zero

private lemma isRegUnitU1_inv {R : Type*} [CommRing R] {n : ℕ}
    {h : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ}
    (hh : IsRegUnitU1 h) : IsRegUnitU1 h⁻¹ := by
  refine ⟨hh.2, ?_⟩
  simpa only [inv_inv] using hh.1

private lemma isRegUnitU2_inv {R : Type*} [CommRing R] {n : ℕ}
    {h : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ}
    (hh : IsRegUnitU2 h) : IsRegUnitU2 h⁻¹ := by
  refine ⟨hh.2, ?_⟩
  simpa only [inv_inv] using hh.1

private lemma isRegUnitU1_mul {R : Type*} [CommRing R] {n : ℕ}
    {h₁ h₂ : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ}
    (hh₁ : IsRegUnitU1 h₁) (hh₂ : IsRegUnitU1 h₂) : IsRegUnitU1 (h₁ * h₂) := by
  have hinv : (h₁ * h₂)⁻¹.val = h₂⁻¹.val * h₁⁻¹.val := by
    rw [mul_inv_rev, Units.val_mul]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · change IsRegU1 ((h₁.val * h₂.val) i j)
    exact isRegU1_sum Finset.univ _ fun k _ => isRegU1_mul (hh₁.1 i k) (hh₂.1 k j)
  · rw [hinv]
    exact isRegU1_sum Finset.univ _ fun k _ => isRegU1_mul (hh₂.2 i k) (hh₁.2 k j)

private lemma isRegUnitU2_mul {R : Type*} [CommRing R] {n : ℕ}
    {h₁ h₂ : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ}
    (hh₁ : IsRegUnitU2 h₁) (hh₂ : IsRegUnitU2 h₂) : IsRegUnitU2 (h₁ * h₂) := by
  have hinv : (h₁ * h₂)⁻¹.val = h₂⁻¹.val * h₁⁻¹.val := by
    rw [mul_inv_rev, Units.val_mul]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · change IsRegU2 ((h₁.val * h₂.val) i j)
    exact isRegU2_sum Finset.univ _ fun k _ => isRegU2_mul (hh₁.1 i k) (hh₂.1 k j)
  · rw [hinv]
    exact isRegU2_sum Finset.univ _ fun k _ => isRegU2_mul (hh₂.2 i k) (hh₁.2 k j)

private lemma gluingIso_equiv {R : Type*} [CommRing R] {n : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) :
    Equivalence (GluingIso A₁ A₂) where
  refl g := ⟨1, 1, isRegUnitU1_one, gaugeAct_one A₁, isRegUnitU2_one, gaugeAct_one A₂,
    by simp only [one_mul, inv_one, mul_one]⟩
  symm := by
    rintro g g' ⟨h₁, h₂, h1r, h1a, h2r, h2a, heq⟩
    refine ⟨h₁⁻¹, h₂⁻¹, isRegUnitU1_inv h1r, gaugeAct_inv_fix h1a,
      isRegUnitU2_inv h2r, gaugeAct_inv_fix h2a, ?_⟩
    rw [heq]
    simp only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  trans := by
    rintro g₁ g₂ g₃ ⟨h₁, h₂, h1r, h1a, h2r, h2a, heq1⟩ ⟨k₁, k₂, k1r, k1a, k2r, k2a, heq2⟩
    refine ⟨k₁ * h₁, k₂ * h₂, isRegUnitU1_mul k1r h1r, by rw [gaugeAct_mul, h1a, k1a],
      isRegUnitU2_mul k2r h2r, by rw [gaugeAct_mul, h2a, k2a], ?_⟩
    rw [heq2, heq1, mul_inv_rev]
    simp only [mul_assoc]

private lemma doubleCosetRel_equiv {R : Type*} [CommRing R] {n : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial R))
    (g₀ : Gluing A₁ A₂) :
    Equivalence (DoubleCosetRel A₁ A₂ g₀) where
  refl γ := ⟨1, 1, isRegUnitU1_one, gaugeAct_one A₁, isRegUnitU2_one, gaugeAct_one A₂,
    by simp only [mul_one, inv_mul_cancel, one_mul, inv_one]⟩
  symm := by
    rintro γ γ' ⟨h₁, h₂, h1r, h1a, h2r, h2a, heq⟩
    refine ⟨h₁⁻¹, h₂⁻¹, isRegUnitU1_inv h1r, gaugeAct_inv_fix h1a,
      isRegUnitU2_inv h2r, gaugeAct_inv_fix h2a, ?_⟩
    rw [heq]
    simp only [inv_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  trans := by
    rintro γ₁ γ₂ γ₃ ⟨h₁, h₂, h1r, h1a, h2r, h2a, heq1⟩ ⟨k₁, k₂, k1r, k1a, k2r, k2a, heq2⟩
    refine ⟨k₁ * h₁, k₂ * h₂, isRegUnitU1_mul k1r h1r, by rw [gaugeAct_mul, h1a, k1a],
      isRegUnitU2_mul k2r h2r, by rw [gaugeAct_mul, h2a, k2a], ?_⟩
    rw [heq2, heq1, mul_inv_rev]
    simp only [mul_assoc, mul_inv_cancel_left]

private noncomputable def gluingToAut {R : Type*} [CommRing R] {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial R)}
    (g₀ : Gluing A₁ A₂) (g : Gluing A₁ A₂) : Aut12 A₁ :=
  ⟨g₀.1⁻¹ * g.1, by
    calc
      gaugeAct (g₀.1⁻¹ * g.1) A₁ = gaugeAct g₀.1⁻¹ (gaugeAct g.1 A₁) := gaugeAct_mul _ _ _
      _ = gaugeAct g₀.1⁻¹ A₂ := by rw [g.2]
      _ = gaugeAct g₀.1⁻¹ (gaugeAct g₀.1 A₁) := congrArg (gaugeAct g₀.1⁻¹) g₀.2.symm
      _ = gaugeAct (g₀.1⁻¹ * g₀.1) A₁ := (gaugeAct_mul _ _ _).symm
      _ = A₁ := by rw [inv_mul_cancel, gaugeAct_one]⟩

private noncomputable def autToGluing {R : Type*} [CommRing R] {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial R)}
    (g₀ : Gluing A₁ A₂) (γ : Aut12 A₁) : Gluing A₁ A₂ :=
  ⟨g₀.1 * γ.1, by rw [gaugeAct_mul, γ.2, g₀.2]⟩

private noncomputable def gluingQuotEquiv {R : Type*} [CommRing R] {n : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial R))
    (g₀ : Gluing A₁ A₂) :
    Quot (GluingIso A₁ A₂) ≃ Quot (DoubleCosetRel A₁ A₂ g₀) where
  toFun := Quot.lift (fun g => Quot.mk _ (gluingToAut g₀ g)) (by
    rintro g g' ⟨h₁, h₂, h1r, h1a, h2r, h2a, heq⟩
    apply Quot.sound
    refine ⟨h₁, h₂, h1r, h1a, h2r, h2a, ?_⟩
    change g₀.1⁻¹ * g'.1 = g₀.1⁻¹ * h₂ * g₀.1 * (g₀.1⁻¹ * g.1) * h₁⁻¹
    rw [heq]
    simp only [mul_assoc, mul_inv_cancel_left])
  invFun := Quot.lift (fun γ => Quot.mk _ (autToGluing g₀ γ)) (by
    rintro γ γ' ⟨h₁, h₂, h1r, h1a, h2r, h2a, heq⟩
    apply Quot.sound
    refine ⟨h₁, h₂, h1r, h1a, h2r, h2a, ?_⟩
    change g₀.1 * γ'.1 = h₂ * (g₀.1 * γ.1) * h₁⁻¹
    rw [heq]
    simp only [mul_assoc, mul_inv_cancel_left])
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ g =>
      change Quot.mk _ (autToGluing g₀ (gluingToAut g₀ g)) = Quot.mk _ g
      congr 1
      apply Subtype.ext
      change g₀.1 * (g₀.1⁻¹ * g.1) = g.1
      simp only [mul_inv_cancel_left]
  right_inv := by
    intro q
    induction q using Quot.ind with
    | _ γ =>
      change Quot.mk _ (gluingToAut g₀ (autToGluing g₀ γ)) = Quot.mk _ γ
      congr 1
      apply Subtype.ext
      change g₀.1⁻¹ * (g₀.1 * γ.1) = γ.1
      simp only [inv_mul_cancel_left]

private lemma aut12_zero_const {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (γ : Aut12 (0 : Matrix (Fin n) (Fin n) (LaurentPolynomial K))) :
    (∀ i j (k : ℤ), k ≠ 0 →
      ((γ.1 : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) i j).coeff k = 0) ∧
    IsRegUnitU1 γ.1 ∧ IsRegUnitU2 γ.1 := by
  have hconst : ∀ (u : (Matrix (Fin n) (Fin n) (LaurentPolynomial K))ˣ),
      gaugeAct u 0 = 0 →
      ∀ i j (k : ℤ), k ≠ 0 →
        ((u : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) i j).coeff k = 0 := by
    intro u hu i j k hk
    have hd : matDeriv (u : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) = 0 := by
      have hiff := (gaugeAct_eq_iff 0 0 u).mp hu
      simpa only [Matrix.zero_mul, Matrix.mul_zero, add_zero] using hiff
    have hij : laurentDeriv ((u : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) i j) = 0 :=
      congrFun (congrFun hd i) j
    have hc := congrArg (fun p : LaurentPolynomial K => p.coeff (k - 1)) hij
    rw [laurentDeriv_coeff] at hc
    have hkm : k - 1 + 1 = k := sub_add_cancel k 1
    rw [hkm] at hc
    have hkz : ((k : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hk
    exact (mul_eq_zero.mp hc).resolve_left hkz
  have hγ := hconst γ.1 γ.2
  have hγi := hconst γ.1⁻¹ (gaugeAct_inv_fix γ.2)
  refine ⟨hγ, ⟨fun i j k hk => hγ i j k (ne_of_lt hk), fun i j k hk => hγi i j k (ne_of_lt hk)⟩,
    ⟨fun i j k hk => hγ i j k (ne_of_gt hk), fun i j k hk => hγi i j k (ne_of_gt hk)⟩⟩

private lemma gluing_zero_subsingleton {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    Subsingleton (Quot (GluingIso (0 : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) 0)) := by
  constructor
  intro q₁ q₂
  induction q₁ using Quot.ind with
  | _ g₁ =>
    induction q₂ using Quot.ind with
    | _ g₂ =>
      apply Quot.sound
      let h₂ : (Matrix (Fin n) (Fin n) (LaurentPolynomial K))ˣ := g₂.1 * g₁.1⁻¹
      have hh₂ : gaugeAct h₂ 0 = 0 := by
        rw [gaugeAct_mul, gaugeAct_inv_fix g₁.2, g₂.2]
      have h2r : IsRegUnitU2 h₂ := (aut12_zero_const ⟨h₂, hh₂⟩).2.2
      refine ⟨1, h₂, isRegUnitU1_one, gaugeAct_one 0, h2r, hh₂, ?_⟩
      change g₂.1 = g₂.1 * g₁.1⁻¹ * g₁.1 * 1⁻¹
      simp only [inv_one, mul_one, inv_mul_cancel_right]

end OMA.P_mo_248438

open OMA.P_mo_248438 OMA.S_mo_248438 in
theorem OMA.solution : type_of% @OMA.S_mo_248438.main := by
  refine ⟨fun A₁ A₂ g g₁ g₂ => ⟨gaugeAct_one A₁, gaugeAct_mul g₁ g₂ A₁, gaugeAct_eq_iff A₁ A₂ g⟩,
    fun A₁ A₂ g₀ => ⟨gluingIso_equiv A₁ A₂, doubleCosetRel_equiv A₁ A₂ g₀,
      ⟨gluingQuotEquiv A₁ A₂ g₀⟩⟩,
    fun n => ⟨fun γ => aut12_zero_const γ,
      ⟨Quot.mk _ ⟨1, gaugeAct_one 0⟩⟩,
      gluing_zero_subsingleton n⟩⟩
