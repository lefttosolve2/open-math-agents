import OMAStatements.S_mo_38011

/-!
# Proof for MO 38011: Compatible Iwasawa decomposition for `O(n, ℂ)` in `GL(n, ℂ)`

We prove `OMA.S_mo_38011.main` with `m = n`:
1. Construct an explicit unitary matrix `Pmat n` (`star P * P = 1`) satisfying `Pᵀ * J * P = 1`,
   where `J = Jmat n` is the anti-diagonal involution `J_{i,j} = δ_{i+j+1, n}`. Conjugating
   `O(n, ℂ)` by `P` yields a continuous injective homomorphism `φ` into `GL(n, ℂ)` whose image is
   `{X : Matrix (Fin n) (Fin n) ℂ | Xᵀ * J * X = J}`.
2. Prove existence and uniqueness of the QR (Iwasawa) decomposition `A = U * R` for every
   invertible `A : Matrix (Fin n) (Fin n) ℂ` (`U ∈ U(n)`, `IsUpperPosReal n R`) by direct
   columnwise Gram-Schmidt orthonormalization and triangular uniqueness.
3. For any `X = φ g = U * R`, the involution `M ↦ J * (M⁻¹)ᵀ * J` sends `(U, R)` to another
   Iwasawa pair `(U', R')` with `U' = J * (star U)ᵀ * J`, `R' = J * (R⁻¹)ᵀ * J`, and
   `U' * R' = X`. Uniqueness gives `U = U'` and `R = R'`, whence `Uᵀ * J * U = J` and
   `Rᵀ * J * R = J`, so both `U` and `R` lie in the image of `φ`.
-/

namespace OMA.P_mo_38011

open OMA.S_mo_38011

noncomputable section

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private lemma mat_mul_eq_one_comm {n : ℕ} {A B : Mat n} (h : B * A = 1) : A * B = 1 := by
  have hdet : A.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse h
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hdet)
  have hB : B = (u⁻¹ : (Mat n)ˣ) := by
    calc
      B = B * 1 := (Matrix.mul_one B).symm
      _ = B * (A * (u⁻¹ : (Mat n)ˣ)) := by rw [← hu, u.mul_inv]
      _ = (B * A) * (u⁻¹ : (Mat n)ˣ) := by rw [Matrix.mul_assoc]
      _ = (u⁻¹ : (Mat n)ˣ) := by rw [h, Matrix.one_mul]
  rw [hB, ← hu]
  exact u.mul_inv

private def revFin {n : ℕ} (i : Fin n) : Fin n :=
  ⟨n - 1 - i.1, by omega⟩

private lemma revFin_revFin {n : ℕ} (i : Fin n) : revFin (revFin i) = i := by
  apply Fin.ext
  change n - 1 - (n - 1 - i.1) = i.1
  omega

private lemma revFin_iff {n : ℕ} (i j : Fin n) : i = revFin j ↔ j = revFin i := by
  constructor
  · rintro rfl; exact (revFin_revFin j).symm
  · rintro rfl; exact (revFin_revFin i).symm

private def Jmat (n : ℕ) : Mat n :=
  Matrix.of fun i j => if j = revFin i then 1 else 0

private lemma Jmat_transpose (n : ℕ) : (Jmat n).transpose = Jmat n := by
  ext i j
  simp only [Matrix.transpose_apply, Jmat, Matrix.of_apply]
  by_cases hij : j = revFin i
  · rw [if_pos hij, if_pos ((revFin_iff i j).mpr hij)]
  · rw [if_neg hij, if_neg (fun h => hij ((revFin_iff i j).mp h))]

private lemma Jmat_star (n : ℕ) : star (Jmat n) = Jmat n := by
  ext i j
  simp only [Matrix.star_apply, Jmat, Matrix.of_apply]
  by_cases hij : j = revFin i
  · rw [if_pos hij, if_pos ((revFin_iff i j).mpr hij), star_one]
  · rw [if_neg hij, if_neg (fun h => hij ((revFin_iff i j).mp h)), star_zero]

private lemma Jmat_mul_self (n : ℕ) : Jmat n * Jmat n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Jmat, Matrix.of_apply, Matrix.one_apply]
  have hterm : ∀ r : Fin n,
      (if r = revFin i then (1 : ℂ) else 0) * (if j = revFin r then (1 : ℂ) else 0) =
      if r = revFin i then (if i = j then 1 else 0) else 0 := by
    intro r
    by_cases hr : r = revFin i
    · subst hr
      rw [if_pos rfl, one_mul, if_pos rfl]
      by_cases hij : i = j
      · subst hij; rw [if_pos (revFin_revFin i).symm, if_pos rfl]
      · have hjr : j ≠ revFin (revFin i) := fun h => hij (by rw [revFin_revFin] at h; exact h.symm)
        rw [if_neg hjr, if_neg hij]
    · rw [if_neg hr, zero_mul, if_neg hr]
  simp_rw [hterm]
  simp

private lemma Jmat_mul_left_apply (n : ℕ) (M : Mat n) (i j : Fin n) :
    (Jmat n * M) i j = M (revFin i) j := by
  simp only [Matrix.mul_apply, Jmat, Matrix.of_apply]
  have hterm : ∀ r : Fin n,
      (if r = revFin i then (1 : ℂ) else 0) * M r j = if r = revFin i then M (revFin i) j else 0 := by
    intro r
    by_cases hr : r = revFin i
    · subst hr; simp
    · simp [hr]
  simp_rw [hterm]
  simp

private lemma mul_Jmat_right_apply (n : ℕ) (M : Mat n) (i j : Fin n) :
    (M * Jmat n) i j = M i (revFin j) := by
  simp only [Matrix.mul_apply, Jmat, Matrix.of_apply]
  have hterm : ∀ r : Fin n,
      M i r * (if j = revFin r then (1 : ℂ) else 0) = if r = revFin j then M i (revFin j) else 0 := by
    intro r
    by_cases hr : r = revFin j
    · subst hr
      rw [if_pos rfl, if_pos (revFin_revFin j).symm, mul_one]
    · have hnr : j ≠ revFin r := fun h => hr ((revFin_iff j r).mp h)
      rw [if_neg hr, if_neg hnr, mul_zero]
  simp_rw [hterm]
  simp

private lemma Jmat_conj_apply (n : ℕ) (M : Mat n) (i j : Fin n) :
    (Jmat n * M * Jmat n) i j = M (revFin i) (revFin j) := by
  rw [Matrix.mul_assoc, Jmat_mul_left_apply, mul_Jmat_right_apply]

private def s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private lemma s2_sq : s2 * s2 = (1 / 2 : ℂ) := by
  dsimp [s2]
  rw [← mul_inv]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [h2]
  norm_num

private lemma star_s2 : star s2 = s2 := by
  dsimp [s2]
  simp

private def Pmat (n : ℕ) : Mat n :=
  Matrix.of fun i j =>
    if i = revFin i then
      if j = i then 1 else 0
    else if i < revFin i then
      if j = i then s2 else if j = revFin i then Complex.I * s2 else 0
    else
      if j = revFin i then s2 else if j = i then -Complex.I * s2 else 0

private lemma Pmat_mem_pair {n : ℕ} (i j : Fin n) (h1 : i ≠ j) (h2 : i ≠ revFin j) :
    Pmat n i j = 0 := by
  simp only [Pmat, Matrix.of_apply]
  have hji : j ≠ i := h1.symm
  have hjrev : j ≠ revFin i := fun h => h2 ((revFin_iff i j).mpr h)
  by_cases hmid : i = revFin i
  · rw [if_pos hmid, if_neg hji]
  · rw [if_neg hmid]
    by_cases hlt : i < revFin i
    · rw [if_pos hlt, if_neg hji, if_neg hjrev]
    · rw [if_neg hlt, if_neg hjrev, if_neg hji]

private lemma Pmat_apply_self {n : ℕ} (a : Fin n) :
    Pmat n a a = if a = revFin a then 1 else if a < revFin a then s2 else -Complex.I * s2 := by
  simp only [Pmat, Matrix.of_apply]
  by_cases hmid : a = revFin a
  · simp only [if_pos hmid, ↓reduceIte]
  · by_cases hlt : a < revFin a
    · simp only [if_neg hmid, if_pos hlt, ↓reduceIte]
    · simp only [if_neg hmid, if_neg hlt, ↓reduceIte]

private lemma Pmat_apply_rev {n : ℕ} (a : Fin n) (hne : a ≠ revFin a) :
    Pmat n a (revFin a) = if a < revFin a then Complex.I * s2 else s2 := by
  simp only [Pmat, Matrix.of_apply]
  by_cases hlt : a < revFin a <;> simp [hne, hne.symm, hlt]

private lemma Pmat_unitary (n : ℕ) : Pmat n ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
  have hsum : (∑ i : Fin n, star (Pmat n i j₁) * Pmat n i j₂) =
      ∑ i ∈ ({j₁, revFin j₁} : Finset (Fin n)), star (Pmat n i j₁) * Pmat n i j₂ := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [Pmat_mem_pair i j₁ hi.1 hi.2, star_zero, zero_mul]
  rw [hsum]
  by_cases hmid : j₁ = revFin j₁
  · have hpair : ({j₁, revFin j₁} : Finset (Fin n)) = {j₁} := by
      rw [← hmid, Finset.insert_eq_self.mpr (Finset.mem_singleton_self _)]
    rw [hpair, Finset.sum_singleton]
    by_cases heq : j₁ = j₂
    · subst heq
      rw [if_pos rfl, Pmat_apply_self, if_pos hmid, star_one, one_mul]
    · rw [if_neg heq]
      have hj2 : j₁ ≠ revFin j₂ := fun h => heq (by rw [hmid]; exact ((revFin_iff j₁ j₂).mp h).symm)
      rw [Pmat_mem_pair j₁ j₂ heq hj2, mul_zero]
  · rw [Finset.sum_pair hmid]
    have hmid' : revFin j₁ ≠ revFin (revFin j₁) := by
      rw [revFin_revFin]; exact Ne.symm hmid
    by_cases hlt : j₁ < revFin j₁
    · have hgt : ¬ revFin j₁ < j₁ := not_lt_of_gt hlt
      have hlt_rev : ¬ revFin j₁ < revFin (revFin j₁) := by
        rw [revFin_revFin]; exact hgt
      by_cases heq : j₁ = j₂
      · subst heq
        rw [if_pos rfl, Pmat_apply_self, if_neg hmid, if_pos hlt]
        have h2 := Pmat_apply_rev (revFin j₁) hmid'
        rw [revFin_revFin, if_neg hgt] at h2
        rw [h2, star_s2, ← two_mul, s2_sq]
        norm_num
      · by_cases hrev : j₂ = revFin j₁
        · subst hrev
          rw [if_neg heq, Pmat_apply_rev j₁ hmid, if_pos hlt, Pmat_apply_self j₁,
            if_neg hmid, if_pos hlt]
          have h3 := Pmat_apply_rev (revFin j₁) hmid'
          rw [revFin_revFin, if_neg hgt] at h3
          have h4 := Pmat_apply_self (revFin j₁)
          rw [if_neg hmid', if_neg hlt_rev] at h4
          rw [h3, h4, star_s2]
          ring
        · rw [if_neg heq]
          have hj2 : j₁ ≠ revFin j₂ := fun h => hrev ((revFin_iff j₁ j₂).mp h)
          have hrev2 : revFin j₁ ≠ revFin j₂ := fun h => heq (by
            have := congrArg revFin h; simpa [revFin_revFin] using this)
          rw [Pmat_mem_pair j₁ j₂ heq hj2, Pmat_mem_pair (revFin j₁) j₂ (Ne.symm hrev) hrev2,
            mul_zero, mul_zero, add_zero]
    · have hgt : revFin j₁ < j₁ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hmid)
      have hlt_rev : revFin j₁ < revFin (revFin j₁) := by
        rw [revFin_revFin]; exact hgt
      by_cases heq : j₁ = j₂
      · subst heq
        rw [if_pos rfl, Pmat_apply_self, if_neg hmid, if_neg hlt]
        have h2 := Pmat_apply_rev (revFin j₁) hmid'
        rw [revFin_revFin, if_pos hgt] at h2
        have hst : (starRingEnd ℂ) s2 = s2 := by rw [← Complex.star_def]; exact star_s2
        rw [h2]
        simp only [Complex.star_def, map_mul, map_neg, hst, Complex.conj_I, neg_neg]
        have hsq : s2 ^ 2 = (1 / 2 : ℂ) := by rw [sq, s2_sq]
        ring_nf
        rw [Complex.I_sq, hsq]
        norm_num
      · by_cases hrev : j₂ = revFin j₁
        · subst hrev
          rw [if_neg heq, Pmat_apply_rev j₁ hmid, if_neg hlt, Pmat_apply_self j₁,
            if_neg hmid, if_neg hlt]
          have h3 := Pmat_apply_rev (revFin j₁) hmid'
          rw [revFin_revFin, if_pos hgt] at h3
          have h4 := Pmat_apply_self (revFin j₁)
          rw [if_neg hmid', if_pos hlt_rev] at h4
          have hst : (starRingEnd ℂ) s2 = s2 := by rw [← Complex.star_def]; exact star_s2
          rw [h3, h4]
          simp only [Complex.star_def, map_mul, map_neg, hst, Complex.conj_I, neg_neg]
          ring
        · rw [if_neg heq]
          have hj2 : j₁ ≠ revFin j₂ := fun h => hrev ((revFin_iff j₁ j₂).mp h)
          have hrev2 : revFin j₁ ≠ revFin j₂ := fun h => heq (by
            have := congrArg revFin h; simpa [revFin_revFin] using this)
          rw [Pmat_mem_pair j₁ j₂ heq hj2, Pmat_mem_pair (revFin j₁) j₂ (Ne.symm hrev) hrev2,
            mul_zero, mul_zero, add_zero]

private lemma Pmat_mul_star (n : ℕ) : Pmat n * star (Pmat n) = 1 :=
  mat_mul_eq_one_comm (Matrix.mem_unitaryGroup_iff'.mp (Pmat_unitary n))

private lemma Pmat_transpose_J_Pmat (n : ℕ) : (Pmat n).transpose * Jmat n * Pmat n = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.one_apply]
  have hL : (∑ x : Fin n, Pmat n x j₁ * (Jmat n * Pmat n) x j₂) =
      ∑ i : Fin n, Pmat n i j₁ * Pmat n (revFin i) j₂ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Jmat_mul_left_apply]
  rw [hL]
  have hsum : (∑ i : Fin n, Pmat n i j₁ * Pmat n (revFin i) j₂) =
      ∑ i ∈ ({j₁, revFin j₁} : Finset (Fin n)), Pmat n i j₁ * Pmat n (revFin i) j₂ := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [Pmat_mem_pair i j₁ hi.1 hi.2, zero_mul]
  rw [hsum]
  by_cases hmid : j₁ = revFin j₁
  · have hpair : ({j₁, revFin j₁} : Finset (Fin n)) = {j₁} := by
      rw [← hmid, Finset.insert_eq_self.mpr (Finset.mem_singleton_self _)]
    rw [hpair, Finset.sum_singleton, ← hmid]
    by_cases heq : j₁ = j₂
    · subst heq
      rw [if_pos rfl, Pmat_apply_self, if_pos hmid, mul_one]
    · rw [if_neg heq]
      have hj2 : j₁ ≠ revFin j₂ := fun h => heq (by rw [hmid]; exact ((revFin_iff j₁ j₂).mp h).symm)
      rw [Pmat_mem_pair j₁ j₂ heq hj2, mul_zero]
  · rw [Finset.sum_pair hmid]
    have hmid' : revFin j₁ ≠ revFin (revFin j₁) := by
      rw [revFin_revFin]; exact Ne.symm hmid
    by_cases hlt : j₁ < revFin j₁
    · have hgt : ¬ revFin j₁ < j₁ := not_lt_of_gt hlt
      have hlt_rev : ¬ revFin j₁ < revFin (revFin j₁) := by
        rw [revFin_revFin]; exact hgt
      by_cases heq : j₁ = j₂
      · subst heq
        rw [if_pos rfl, revFin_revFin, Pmat_apply_self j₁, if_neg hmid, if_pos hlt]
        have h3 := Pmat_apply_rev (revFin j₁) hmid'
        rw [revFin_revFin, if_neg hgt] at h3
        rw [h3, ← two_mul, s2_sq]
        norm_num
      · by_cases hrev : j₂ = revFin j₁
        · subst hrev
          rw [if_neg heq, revFin_revFin, Pmat_apply_self j₁, if_neg hmid, if_pos hlt]
          have h2 := Pmat_apply_rev j₁ hmid
          rw [if_pos hlt] at h2
          have h3 := Pmat_apply_rev (revFin j₁) hmid'
          rw [revFin_revFin, if_neg hgt] at h3
          have h4 := Pmat_apply_self (revFin j₁)
          rw [if_neg hmid', if_neg hlt_rev] at h4
          rw [h3, h4, h2]
          ring
        · rw [if_neg heq, revFin_revFin]
          have hj2 : j₁ ≠ revFin j₂ := fun h => hrev ((revFin_iff j₁ j₂).mp h)
          have hrev2 : revFin j₁ ≠ revFin j₂ := fun h => heq (by
            have := congrArg revFin h; simpa [revFin_revFin] using this)
          rw [Pmat_mem_pair (revFin j₁) j₂ (Ne.symm hrev) hrev2, Pmat_mem_pair j₁ j₂ heq hj2,
            mul_zero, mul_zero, add_zero]
    · have hgt : revFin j₁ < j₁ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hmid)
      have hlt_rev : revFin j₁ < revFin (revFin j₁) := by
        rw [revFin_revFin]; exact hgt
      by_cases heq : j₁ = j₂
      · subst heq
        rw [if_pos rfl, revFin_revFin, Pmat_apply_self j₁, if_neg hmid, if_neg hlt]
        have h3 := Pmat_apply_rev (revFin j₁) hmid'
        rw [revFin_revFin, if_pos hgt] at h3
        rw [h3]
        have hsq : s2 ^ 2 = (1 / 2 : ℂ) := by rw [sq, s2_sq]
        ring_nf
        rw [Complex.I_sq, hsq]
        norm_num
      · by_cases hrev : j₂ = revFin j₁
        · subst hrev
          rw [if_neg heq, revFin_revFin, Pmat_apply_self j₁, if_neg hmid, if_neg hlt]
          have h2 := Pmat_apply_rev j₁ hmid
          rw [if_neg hlt] at h2
          have h3 := Pmat_apply_rev (revFin j₁) hmid'
          rw [revFin_revFin, if_pos hgt] at h3
          have h4 := Pmat_apply_self (revFin j₁)
          rw [if_neg hmid', if_pos hlt_rev] at h4
          rw [h3, h4, h2]
          ring
        · rw [if_neg heq, revFin_revFin]
          have hj2 : j₁ ≠ revFin j₂ := fun h => hrev ((revFin_iff j₁ j₂).mp h)
          have hrev2 : revFin j₁ ≠ revFin j₂ := fun h => heq (by
            have := congrArg revFin h; simpa [revFin_revFin] using this)
          rw [Pmat_mem_pair (revFin j₁) j₂ (Ne.symm hrev) hrev2, Pmat_mem_pair j₁ j₂ heq hj2,
            mul_zero, mul_zero, add_zero]

private def ip {n : ℕ} (x y : Fin n → ℂ) : ℂ := ∑ i : Fin n, star (x i) * y i

private lemma ip_symm {n : ℕ} (x y : Fin n → ℂ) : ip x y = star (ip y x) := by
  simp only [ip, star_sum, star_mul, star_star]

private lemma ip_add_right {n : ℕ} (x y z : Fin n → ℂ) : ip x (y + z) = ip x y + ip x z := by
  simp [ip, mul_add, Finset.sum_add_distrib]

private lemma ip_sub_right {n : ℕ} (x y z : Fin n → ℂ) : ip x (y - z) = ip x y - ip x z := by
  simp [ip, mul_sub, Finset.sum_sub_distrib]

private lemma ip_smul_right {n : ℕ} (c : ℂ) (x y : Fin n → ℂ) : ip x (c • y) = c * ip x y := by
  simp [ip, Finset.mul_sum, mul_left_comm]

private lemma ip_smul_left {n : ℕ} (c : ℂ) (x y : Fin n → ℂ) :
    ip (c • x) y = star c * ip x y := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma ip_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (x : Fin n → ℂ) (f : ι → Fin n → ℂ) :
    ip x (∑ i ∈ s, f i) = ∑ i ∈ s, ip x (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ip]
  | insert a s ha ih => simp [Finset.sum_insert ha, ip_add_right, ih]

private lemma complex_sum_re {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma complex_sum_im {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma ip_self_im {n : ℕ} (x : Fin n → ℂ) : (ip x x).im = 0 := by
  simp only [ip, complex_sum_im]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private lemma ip_self_pos_of_ne_zero {n : ℕ} {x : Fin n → ℂ} (hx : x ≠ 0) :
    0 < (ip x x).re := by
  have hre : (ip x x).re = ∑ i : Fin n, ‖x i‖ ^ 2 := by
    simp only [ip, complex_sum_re]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [hre]
  have hex : ∃ i : Fin n, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos : 0 < ‖x i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun i _ => sq_nonneg (‖x i‖)) (Finset.mem_univ i₀))

private lemma col_linIndep_of_left_inv {n : ℕ} (A B : Mat n) (hBA : B * A = 1)
    (c : Fin n → ℂ) (hc : (∑ j : Fin n, c j • fun i => A i j) = 0) : ∀ j : Fin n, c j = 0 := by
  have hAc : Matrix.mulVec A c = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    have hi := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    calc
      (∑ j : Fin n, A i j * c j) = ∑ j : Fin n, c j * A i j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = 0 := hi
  have hBc : c = 0 := by
    calc
      c = Matrix.mulVec (1 : Mat n) c := by simp
      _ = Matrix.mulVec (B * A) c := by rw [hBA]
      _ = Matrix.mulVec B (Matrix.mulVec A c) := by
        ext k
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hAc, Matrix.mulVec_zero]
  intro j
  exact congrFun hBc j

private noncomputable def gsQ {n : ℕ} (A : Mat n) : ℕ → (Fin n → ℂ)
  | k =>
    if hk : k < n then
      let w := (fun i => A i ⟨k, hk⟩) -
        ∑ j : Fin k, ip (gsQ A j.1) (fun i => A i ⟨k, hk⟩) • gsQ A j.1
      (((Real.sqrt (ip w w).re : ℝ) : ℂ)⁻¹) • w
    else 0
  termination_by k => k
  decreasing_by exact j.2

private noncomputable def gsW {n : ℕ} (A : Mat n) (k : ℕ) : Fin n → ℂ :=
  if hk : k < n then
    (fun i => A i ⟨k, hk⟩) -
      ∑ j ∈ Finset.range k, ip (gsQ A j) (fun i => A i ⟨k, hk⟩) • gsQ A j
  else 0

private lemma gsQ_def_lt {n : ℕ} (A : Mat n) {k : ℕ} (hk : k < n) :
    gsQ A k = (((Real.sqrt (ip (gsW A k) (gsW A k)).re : ℝ) : ℂ)⁻¹) • gsW A k := by
  conv_lhs => rw [gsQ]
  rw [dif_pos hk]
  dsimp [gsW]
  rw [dif_pos hk]
  have hsum_eq : (∑ j : Fin k, ip (gsQ A j.1) (fun i => A i ⟨k, hk⟩) • gsQ A j.1) =
      ∑ j ∈ Finset.range k, ip (gsQ A j) (fun i => A i ⟨k, hk⟩) • gsQ A j :=
    Fin.sum_univ_eq_sum_range (fun j => ip (gsQ A j) (fun i => A i ⟨k, hk⟩) • gsQ A j) k
  rw [hsum_eq]

private lemma gsW_lt {n : ℕ} (A : Mat n) {k : ℕ} (hk : k < n) :
    gsW A k = (fun i => A i ⟨k, hk⟩) -
      ∑ j ∈ Finset.range k, ip (gsQ A j) (fun i => A i ⟨k, hk⟩) • gsQ A j := by
  unfold gsW
  exact dif_pos hk

private lemma gsW_fin {n : ℕ} (A : Mat n) (j : Fin n) :
    gsW A j.1 = (fun r => A r j) -
      ∑ i ∈ Finset.range j.1, ip (gsQ A i) (fun r => A r j) • gsQ A i :=
  gsW_lt A j.2

private lemma col_eq_gsW_add {n : ℕ} (A : Mat n) (j : Fin n) :
    (fun r => A r j) =
      (∑ i ∈ Finset.range j.1, ip (gsQ A i) (fun r => A r j) • gsQ A i) + gsW A j.1 := by
  rw [gsW_fin, add_sub_cancel]

private lemma gs_props {n : ℕ} (A B : Mat n) (hBA : B * A = 1) :
    ∀ (k : ℕ) (hk : k < n),
      (∃ c : Fin n → ℂ, c ⟨k, hk⟩ = 1 ∧ (∀ r : Fin n, k < r.1 → c r = 0) ∧
        gsW A k = ∑ r : Fin n, c r • fun i => A i r) ∧
      (0 < (ip (gsW A k) (gsW A k)).re) ∧
      (∀ j : ℕ, j ≤ k → ip (gsQ A j) (gsQ A k) = if j = k then 1 else 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hq_span : ∀ j : ℕ, j < k →
        ∃ d : Fin n → ℂ, (∀ r : Fin n, j < r.1 → d r = 0) ∧
          gsQ A j = ∑ r : Fin n, d r • fun i => A i r := by
      intro j hj
      obtain ⟨⟨c, _, hcz, hcw⟩, _, _⟩ := ih j hj (lt_trans hj hk)
      let sc : ℂ := ((Real.sqrt (ip (gsW A j) (gsW A j)).re : ℝ) : ℂ)⁻¹
      refine ⟨fun r => sc * c r, fun r hr => ?_, ?_⟩
      · dsimp; rw [hcz r hr, mul_zero]
      · have hq : gsQ A j = sc • gsW A j := gsQ_def_lt A (lt_trans hj hk)
        rw [hq, hcw, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_smul]
    have hsum_span : ∃ s : Fin n → ℂ, (∀ r : Fin n, k ≤ r.1 → s r = 0) ∧
        (∑ j ∈ Finset.range k, ip (gsQ A j) (fun i => A i ⟨k, hk⟩) • gsQ A j) =
          ∑ r : Fin n, s r • fun i => A i r := by
      choose d hdz hdw using hq_span
      have hex : ∀ sfin : Finset ℕ, (∀ j ∈ sfin, j < k) →
          ∃ s : Fin n → ℂ, (∀ r : Fin n, k ≤ r.1 → s r = 0) ∧
            (∑ j ∈ sfin, ip (gsQ A j) (fun i => A i ⟨k, hk⟩) • gsQ A j) =
              ∑ r : Fin n, s r • fun i => A i r := by
        intro sfin
        classical
        induction sfin using Finset.induction with
        | empty =>
          intro _
          exact ⟨0, fun _ _ => rfl, by simp⟩
        | insert a sfin ha ihs =>
          intro hlt
          have hak : a < k := hlt a (Finset.mem_insert_self a sfin)
          have hsub : ∀ j ∈ sfin, j < k := fun j hj => hlt j (Finset.mem_insert_of_mem hj)
          obtain ⟨s0, hs0z, hs0eq⟩ := ihs hsub
          let αa : ℂ := ip (gsQ A a) (fun i => A i ⟨k, hk⟩)
          refine ⟨fun r => αa * d a hak r + s0 r, fun r hr => ?_, ?_⟩
          · have har : a < r.1 := lt_of_lt_of_le hak hr
            dsimp
            rw [hdz a hak r har, hs0z r hr, mul_zero, add_zero]
          · have hdwa := hdw a hak
            rw [Finset.sum_insert ha, hs0eq]
            change αa • gsQ A a + ∑ r, s0 r • (fun i => A i r) = _
            rw [hdwa, Finset.smul_sum]
            simp only [add_smul, Finset.sum_add_distrib, smul_smul]
      exact hex (Finset.range k) fun j hj => Finset.mem_range.mp hj
    obtain ⟨s, hsz, hseq⟩ := hsum_span
    let c : Fin n → ℂ := fun r => (if r = ⟨k, hk⟩ then 1 else 0) - s r
    have hcw : gsW A k = ∑ r : Fin n, c r • fun i => A i r := by
      dsimp [gsW]
      rw [dif_pos hk, hseq]
      have ha : (fun i => A i ⟨k, hk⟩) = ∑ r : Fin n, (if r = ⟨k, hk⟩ then (1 : ℂ) else 0) •
          fun i => A i r := by
        simp
      conv_lhs => rw [ha, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sub_smul]
    have hck : c ⟨k, hk⟩ = 1 := by
      simp [c, hsz ⟨k, hk⟩ le_rfl]
    have hcz : ∀ r : Fin n, k < r.1 → c r = 0 := by
      intro r hr
      have hne : r ≠ ⟨k, hk⟩ := fun h => by rw [h] at hr; exact Nat.lt_irrefl k hr
      simp [c, hne, hsz r (le_of_lt hr)]
    have hw_ne : gsW A k ≠ 0 := by
      intro hw0
      rw [hw0] at hcw
      have h0 := col_linIndep_of_left_inv A B hBA c hcw.symm ⟨k, hk⟩
      rw [hck] at h0
      exact one_ne_zero h0
    have hw_pos : 0 < (ip (gsW A k) (gsW A k)).re := ip_self_pos_of_ne_zero hw_ne
    have hortho : ∀ j : ℕ, j < k → ip (gsQ A j) (gsW A k) = 0 := by
      intro j hj
      dsimp [gsW]
      rw [dif_pos hk, ip_sub_right, ip_sum_right]
      have hterm : ∀ m ∈ Finset.range k,
          ip (gsQ A j) (ip (gsQ A m) (fun i => A i ⟨k, hk⟩) • gsQ A m) =
            if m = j then ip (gsQ A j) (fun i => A i ⟨k, hk⟩) else 0 := by
        intro m hm
        have hmk : m < k := Finset.mem_range.mp hm
        rw [ip_smul_right]
        by_cases hjm : j ≤ m
        · obtain ⟨_, _, hip⟩ := ih m hmk (lt_trans hmk hk)
          rw [hip j hjm]
          by_cases hmj : m = j
          · subst hmj; simp
          · have hjmn : j ≠ m := fun h => hmj h.symm
            simp [hmj, hjmn]
        · obtain ⟨_, _, hip⟩ := ih j hj (lt_trans hj hk)
          have hmj : m ≤ j := le_of_not_ge hjm
          have hip0 := hip m hmj
          have hmj_ne : m ≠ j := fun h => hjm (le_of_eq h.symm)
          rw [if_neg hmj_ne] at hip0
          rw [ip_symm (gsQ A j) (gsQ A m), hip0, star_zero, mul_zero, if_neg hmj_ne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hj), sub_self]
    refine ⟨⟨c, hck, hcz, hcw⟩, hw_pos, fun j hj => ?_⟩
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, gsQ_def_lt A hk, ip_smul_left, ip_smul_right]
      have hreal : ip (gsW A j) (gsW A j) = ((ip (gsW A j) (gsW A j)).re : ℂ) := by
        apply Complex.ext <;> simp [ip_self_im]
      let r : ℝ := (ip (gsW A j) (gsW A j)).re
      have hr : 0 < r := hw_pos
      have hstar : star (((Real.sqrt r : ℝ) : ℂ)⁻¹) = (((Real.sqrt r : ℝ) : ℂ)⁻¹) := by
        simp
      rw [hstar, hreal]
      have hsq : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hr)]
      calc
        ((Real.sqrt r : ℝ) : ℂ)⁻¹ * (((Real.sqrt r : ℝ) : ℂ)⁻¹ * (r : ℂ))
          = (((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ))⁻¹ * (r : ℂ) := by
            rw [← mul_assoc, ← mul_inv]
        _ = (r : ℂ)⁻¹ * (r : ℂ) := by rw [hsq]
        _ = 1 := inv_mul_cancel₀ (by exact_mod_cast hr.ne')
    · rw [if_neg hjk, gsQ_def_lt A hk, ip_smul_right, hortho j (lt_of_le_of_ne hj hjk), mul_zero]

private lemma qr_exists {n : ℕ} (A B : Mat n) (hBA : B * A = 1) :
    ∃ U R : Mat n, U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ IsUpperPosReal n R ∧ A = U * R := by
  let U : Mat n := Matrix.of fun i j => gsQ A j.1 i
  let R : Mat n := Matrix.of fun i j => ip (gsQ A i.1) (fun r => A r j)
  have horth_all : ∀ i j : Fin n, ip (gsQ A i.1) (gsQ A j.1) = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      obtain ⟨_, _, hip⟩ := gs_props A B hBA i.1 i.2
      simpa using hip i.1 le_rfl
    · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      rw [if_neg hij]
      by_cases hle : i.1 ≤ j.1
      · obtain ⟨_, _, hip⟩ := gs_props A B hBA j.1 j.2
        have h := hip i.1 hle
        rwa [if_neg hne] at h
      · obtain ⟨_, _, hip⟩ := gs_props A B hBA i.1 i.2
        have h := hip j.1 (le_of_not_ge hle)
        rw [if_neg hne.symm] at h
        rw [ip_symm, h, star_zero]
  have hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.star_apply, U, Matrix.of_apply, Matrix.one_apply]
    exact horth_all j₁ j₂
  have hws_fn : ∀ j : Fin n,
      gsW A j.1 = ((Real.sqrt (ip (gsW A j.1) (gsW A j.1)).re : ℝ) : ℂ) • gsQ A j.1 := by
    intro j
    obtain ⟨_, hpos, _⟩ := gs_props A B hBA j.1 j.2
    have hsq : ((Real.sqrt (ip (gsW A j.1) (gsW A j.1)).re : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    rw [gsQ_def_lt A j.2, smul_smul, mul_inv_cancel₀ hsq, one_smul]
  have hcol_exp : ∀ j : Fin n,
      (fun r => A r j) = ∑ i : Fin n, R i j • gsQ A i.1 := by
    intro j
    obtain ⟨_, hpos, _⟩ := gs_props A B hBA j.1 j.2
    let rval : ℝ := (ip (gsW A j.1) (gsW A j.1)).re
    have hws : gsW A j.1 = ((Real.sqrt rval : ℝ) : ℂ) • gsQ A j.1 := hws_fn j
    have ha : (fun r => A r j) =
        (∑ i ∈ Finset.range j.1, ip (gsQ A i) (fun r => A r j) • gsQ A i) +
          ((Real.sqrt rval : ℝ) : ℂ) • gsQ A j.1 := by
      rw [← hws]; exact col_eq_gsW_add A j
    have hcoeff : R j j = ((Real.sqrt rval : ℝ) : ℂ) := by
      simp only [R, Matrix.of_apply]
      conv_lhs => rw [ha]
      rw [ip_add_right, ip_sum_right, ip_smul_right]
      have h1 : (∑ m ∈ Finset.range j.1,
          ip (gsQ A j.1) (ip (gsQ A m) (fun r => A r j) • gsQ A m)) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmj : m < j.1 := Finset.mem_range.mp hm
        have hm' : m < n := lt_trans hmj j.2
        have ho := horth_all j ⟨m, hm'⟩
        have hne : j ≠ ⟨m, hm'⟩ := fun h => by rw [h] at hmj; exact Nat.lt_irrefl _ hmj
        rw [if_neg hne] at ho
        rw [ip_smul_right, ho, mul_zero]
      have hd := horth_all j j
      rw [if_pos rfl] at hd
      rw [h1, hd, mul_one, zero_add]
    have hzero : ∀ i : Fin n, j.1 < i.1 → R i j = 0 := by
      intro i hi
      simp only [R, Matrix.of_apply]
      conv_lhs => rw [ha]
      rw [ip_add_right, ip_sum_right, ip_smul_right]
      have h1 : (∑ m ∈ Finset.range j.1,
          ip (gsQ A i.1) (ip (gsQ A m) (fun r => A r j) • gsQ A m)) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmj : m < j.1 := Finset.mem_range.mp hm
        have hm' : m < n := lt_trans hmj j.2
        have ho := horth_all i ⟨m, hm'⟩
        have hne : i ≠ ⟨m, hm'⟩ := fun h => by
          rw [h] at hi; exact Nat.lt_irrefl _ (lt_trans hi hmj)
        rw [if_neg hne] at ho
        rw [ip_smul_right, ho, mul_zero]
      have hoj := horth_all i j
      rw [if_neg (Fin.ne_of_gt hi)] at hoj
      rw [h1, hoj, mul_zero, zero_add]
    have ha_sum : (∑ i : Fin n, R i j • gsQ A i.1) =
        (∑ i ∈ Finset.range j.1, ip (gsQ A i) (fun r => A r j) • gsQ A i) +
          ((Real.sqrt rval : ℝ) : ℂ) • gsQ A j.1 := by
      have hsplit : (∑ i : Fin n, R i j • gsQ A i.1) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j.1), R i j • gsQ A i.1) +
            R j j • gsQ A j.1 := by
        have hle : (∑ i : Fin n, R i j • gsQ A i.1) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 ≤ j.1), R i j • gsQ A i.1 := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin n => i.1 ≤ j.1) Finset.univ)]
          intro i _ hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
          rw [hzero i hi, zero_smul]
        rw [hle]
        have hpart : Finset.univ.filter (fun i : Fin n => i.1 ≤ j.1) =
            insert j (Finset.univ.filter (fun i : Fin n => i.1 < j.1)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        rw [hpart, Finset.sum_insert (by simp), add_comm]
      rw [hsplit, hcoeff]
      congr 1
      refine Finset.sum_bij (fun i _ => i.1) (fun i hi => by
          simpa using (Finset.mem_filter.mp hi).2)
        (fun i₁ _ i₂ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.mp hk) j.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        (fun i _ => rfl)
    rw [ha, ← ha_sum]
  have hR_upper : IsUpperPosReal n R := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simp only [R, Matrix.of_apply]
      have ha : (fun r => A r j) =
          (∑ k ∈ Finset.range j.1, ip (gsQ A k) (fun r => A r j) • gsQ A k) +
            ((Real.sqrt (ip (gsW A j.1) (gsW A j.1)).re : ℝ) : ℂ) • gsQ A j.1 := by
        rw [← hws_fn j]; exact col_eq_gsW_add A j
      conv_lhs => rw [ha]
      rw [ip_add_right, ip_sum_right, ip_smul_right]
      have h1 : (∑ k ∈ Finset.range j.1,
          ip (gsQ A i.1) (ip (gsQ A k) (fun r => A r j) • gsQ A k)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hki : k < i.1 := lt_trans (Finset.mem_range.mp hk) hij
        have hklt : k < n := lt_trans hki i.2
        have hh := horth_all i ⟨k, hklt⟩
        have hne : i ≠ ⟨k, hklt⟩ := fun h => by rw [h] at hki; exact Nat.lt_irrefl _ hki
        rw [if_neg hne] at hh
        rw [ip_smul_right, hh, mul_zero]
      have hh2 := horth_all i j
      rw [if_neg (ne_of_gt hij)] at hh2
      rw [h1, hh2, mul_zero, add_zero]
    · obtain ⟨_, hpos, _⟩ := gs_props A B hBA i.1 i.2
      let rval : ℝ := (ip (gsW A i.1) (gsW A i.1)).re
      have ha : (fun r => A r i) =
          (∑ k ∈ Finset.range i.1, ip (gsQ A k) (fun r => A r i) • gsQ A k) +
            ((Real.sqrt rval : ℝ) : ℂ) • gsQ A i.1 := by
        rw [← hws_fn i]; exact col_eq_gsW_add A i
      refine ⟨Real.sqrt rval, Real.sqrt_pos.mpr hpos, ?_⟩
      simp only [R, Matrix.of_apply]
      conv_lhs => rw [ha]
      rw [ip_add_right, ip_sum_right, ip_smul_right]
      have h1 : (∑ k ∈ Finset.range i.1,
          ip (gsQ A i.1) (ip (gsQ A k) (fun r => A r i) • gsQ A k)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hki : k < i.1 := Finset.mem_range.mp hk
        have hklt : k < n := lt_trans hki i.2
        have hh := horth_all i ⟨k, hklt⟩
        have hne : i ≠ ⟨k, hklt⟩ := fun h => by rw [h] at hki; exact Nat.lt_irrefl _ hki
        rw [if_neg hne] at hh
        rw [ip_smul_right, hh, mul_zero]
      have hd := horth_all i i
      rw [if_pos rfl] at hd
      rw [h1, hd, mul_one, zero_add]
  have hUR : A = U * R := by
    ext r c
    have hc := congrFun (hcol_exp c) r
    simpa [U, Matrix.mul_apply, Finset.sum_apply, mul_comm] using hc
  exact ⟨U, R, hU, hR_upper, hUR⟩

private lemma qr_unique {n : ℕ} {U₁ U₂ R₁ R₂ : Mat n}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n) ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hR₁ : IsUpperPosReal n R₁) (hR₂ : IsUpperPosReal n R₂)
    (heq : U₁ * R₁ = U₂ * R₂) : U₁ = U₂ ∧ R₁ = R₂ := by
  let W : Mat n := star U₂ * U₁
  have hW_unitary : W ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    calc
      star W * W = (star U₁ * star (star U₂)) * (star U₂ * U₁) := by simp [W, star_mul]
      _ = star U₁ * (U₂ * star U₂) * U₁ := by simp [mul_assoc]
      _ = star U₁ * 1 * U₁ := by rw [Matrix.mem_unitaryGroup_iff.mp hU₂]
      _ = 1 := by simp [Matrix.mem_unitaryGroup_iff'.mp hU₁]
  have hWR : W * R₁ = R₂ := by
    calc
      W * R₁ = star U₂ * (U₁ * R₁) := by simp [W, mul_assoc]
      _ = star U₂ * (U₂ * R₂) := by rw [heq]
      _ = (star U₂ * U₂) * R₂ := by rw [← mul_assoc]
      _ = R₂ := by rw [Matrix.mem_unitaryGroup_iff'.mp hU₂, Matrix.one_mul]
  have hW_id : ∀ (j : ℕ) (hj : j < n) (i : Fin n),
      W i ⟨j, hj⟩ = if i = ⟨j, hj⟩ then 1 else 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hcol_prev : ∀ (k : Fin n), k.1 < j → W k ⟨j, hj⟩ = 0 := by
        intro k hk
        have horth := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hW_unitary) k) ⟨j, hj⟩
        have hne : k ≠ ⟨j, hj⟩ := Fin.ne_of_lt hk
        rw [Matrix.one_apply, if_neg hne] at horth
        simp only [Matrix.mul_apply, Matrix.star_apply] at horth
        have hterm : ∀ r : Fin n, star (W r k) * W r ⟨j, hj⟩ =
            if r = k then W k ⟨j, hj⟩ else 0 := by
          intro r
          have hr := ih k.1 hk (lt_trans hk hj) r
          have hk' : (⟨k.1, lt_trans hk hj⟩ : Fin n) = k := Fin.eta k _
          rw [hk'] at hr
          by_cases hrk : r = k
          · subst hrk; simp [hr]
          · simp [hr, hrk]
        rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_ite_eq',
          if_pos (Finset.mem_univ _)] at horth
        exact horth
      have hcol_gt : ∀ i : Fin n, j < i.1 → W i ⟨j, hj⟩ = 0 := by
        intro i hi
        have hwr := congrFun (congrFun hWR i) ⟨j, hj⟩
        rw [hR₂.1 i ⟨j, hj⟩ hi, Matrix.mul_apply] at hwr
        have hterm : ∀ k : Fin n, W i k * R₁ k ⟨j, hj⟩ =
            if k = ⟨j, hj⟩ then W i ⟨j, hj⟩ * R₁ ⟨j, hj⟩ ⟨j, hj⟩ else 0 := by
          intro k
          by_cases hkj : k = ⟨j, hj⟩
          · subst hkj; simp
          · have hne : k.1 ≠ j := Fin.val_ne_of_ne hkj
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hk_val := ih k.1 hlt (lt_trans hlt hj) i
              have hk' : (⟨k.1, lt_trans hlt hj⟩ : Fin n) = k := Fin.eta k _
              rw [hk'] at hk_val
              have hik : i ≠ k := fun h => by rw [h] at hi; exact Nat.lt_irrefl _ (lt_trans hi hlt)
              rw [if_neg hik] at hk_val
              rw [hk_val, zero_mul, if_neg hkj]
            · rw [hR₁.1 k ⟨j, hj⟩ hgt, mul_zero, if_neg hkj]
        rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_eq',
          if_pos (Finset.mem_univ _)] at hwr
        obtain ⟨r₁, hr₁pos, hr₁eq⟩ := hR₁.2 ⟨j, hj⟩
        rw [hr₁eq] at hwr
        have hr₁ne : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁pos.ne'
        exact mul_eq_zero.mp hwr |>.resolve_right hr₁ne
      have hdiag : W ⟨j, hj⟩ ⟨j, hj⟩ = 1 := by
        have hnorm1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hW_unitary) ⟨j, hj⟩) ⟨j, hj⟩
        rw [Matrix.one_apply, if_pos rfl] at hnorm1
        simp only [Matrix.mul_apply, Matrix.star_apply] at hnorm1
        have honly : ∀ r : Fin n, star (W r ⟨j, hj⟩) * W r ⟨j, hj⟩ =
            if r = ⟨j, hj⟩ then star (W ⟨j, hj⟩ ⟨j, hj⟩) * W ⟨j, hj⟩ ⟨j, hj⟩ else 0 := by
          intro r
          by_cases hr : r = ⟨j, hj⟩
          · subst hr; simp
          · have hne : r.1 ≠ j := Fin.val_ne_of_ne hr
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [hcol_prev r hlt, star_zero, zero_mul, if_neg hr]
            · rw [hcol_gt r hgt, star_zero, zero_mul, if_neg hr]
        rw [Finset.sum_congr rfl fun r _ => honly r, Finset.sum_ite_eq',
          if_pos (Finset.mem_univ _)] at hnorm1
        have hnorm_w : ‖W ⟨j, hj⟩ ⟨j, hj⟩‖ = 1 := by
          have hc : star (W ⟨j, hj⟩ ⟨j, hj⟩) * W ⟨j, hj⟩ ⟨j, hj⟩ =
              ((‖W ⟨j, hj⟩ ⟨j, hj⟩‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
          rw [hc] at hnorm1
          have hsq : ‖W ⟨j, hj⟩ ⟨j, hj⟩‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hnorm1)
          nlinarith [norm_nonneg (W ⟨j, hj⟩ ⟨j, hj⟩)]
        have hwr := congrFun (congrFun hWR ⟨j, hj⟩) ⟨j, hj⟩
        rw [Matrix.mul_apply] at hwr
        have hterm : ∀ k : Fin n, W ⟨j, hj⟩ k * R₁ k ⟨j, hj⟩ =
            if k = ⟨j, hj⟩ then W ⟨j, hj⟩ ⟨j, hj⟩ * R₁ ⟨j, hj⟩ ⟨j, hj⟩ else 0 := by
          intro k
          by_cases hkj : k = ⟨j, hj⟩
          · subst hkj; simp
          · have hne : k.1 ≠ j := Fin.val_ne_of_ne hkj
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hk_val := ih k.1 hlt (lt_trans hlt hj) ⟨j, hj⟩
              have hk' : (⟨k.1, lt_trans hlt hj⟩ : Fin n) = k := Fin.eta k _
              rw [hk'] at hk_val
              have hjk : (⟨j, hj⟩ : Fin n) ≠ k := Fin.ne_of_gt hlt
              rw [if_neg hjk] at hk_val
              rw [hk_val, zero_mul, if_neg hkj]
            · rw [hR₁.1 k ⟨j, hj⟩ hgt, mul_zero, if_neg hkj]
        rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_eq',
          if_pos (Finset.mem_univ _)] at hwr
        obtain ⟨r₁, hr₁pos, hr₁eq⟩ := hR₁.2 ⟨j, hj⟩
        obtain ⟨r₂, hr₂pos, hr₂eq⟩ := hR₂.2 ⟨j, hj⟩
        rw [hr₁eq, hr₂eq] at hwr
        have hdiv : W ⟨j, hj⟩ ⟨j, hj⟩ = ((r₂ / r₁ : ℝ) : ℂ) := by
          have hr₁ne : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁pos.ne'
          calc
            W ⟨j, hj⟩ ⟨j, hj⟩ = (W ⟨j, hj⟩ ⟨j, hj⟩ * (r₁ : ℂ)) * (r₁ : ℂ)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hr₁ne, mul_one]
            _ = (r₂ : ℂ) * (r₁ : ℂ)⁻¹ := by rw [hwr]
            _ = ((r₂ / r₁ : ℝ) : ℂ) := by push_cast; rw [div_eq_mul_inv]
        have hpos_div : 0 < r₂ / r₁ := div_pos hr₂pos hr₁pos
        rw [hdiv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos_div)] at hnorm_w
        rw [hdiv, hnorm_w, Complex.ofReal_one]
      intro i
      by_cases hij : i = ⟨j, hj⟩
      · subst hij; simpa using hdiag
      · rw [if_neg hij]
        have hne : i.1 ≠ j := Fin.val_ne_of_ne hij
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hcol_prev i hlt
        · exact hcol_gt i hgt
  have hW1 : W = 1 := by
    ext i j
    simpa [Matrix.one_apply] using hW_id j.1 j.2 i
  have hUeq : U₁ = U₂ := by
    calc
      U₁ = 1 * U₁ := (Matrix.one_mul _).symm
      _ = (U₂ * star U₂) * U₁ := by rw [Matrix.mem_unitaryGroup_iff.mp hU₂]
      _ = U₂ * W := by simp [W, mul_assoc]
      _ = U₂ := by rw [hW1, Matrix.mul_one]
  refine ⟨hUeq, ?_⟩
  rw [hW1, Matrix.one_mul] at hWR
  exact hWR

private lemma upper_pos_real_inv {n : ℕ} {R : Mat n} (hR : IsUpperPosReal n R) :
    ∃ Rinv : Mat n, R * Rinv = 1 ∧ Rinv * R = 1 ∧ IsUpperPosReal n Rinv := by
  have hdet : R.det = ∏ i : Fin n, R i i :=
    Matrix.det_of_isUpperTriangular fun i j hij => hR.1 i j hij
  have hdet_ne : R.det ≠ 0 := by
    rw [hdet, Finset.prod_ne_zero_iff]
    intro i _
    obtain ⟨r, hr, hri⟩ := hR.2 i
    rw [hri]
    exact_mod_cast hr.ne'
  have hunit : IsUnit R := Matrix.isUnit_iff_isUnit_det R |>.mpr (Ne.isUnit hdet_ne)
  obtain ⟨uR, huR⟩ := hunit
  let Rinv : Mat n := (uR⁻¹ : (Mat n)ˣ)
  have hRR : R * Rinv = 1 := by rw [← huR]; exact uR.mul_inv
  have hRR' : Rinv * R = 1 := by rw [← huR]; exact uR.inv_mul
  have hrow : ∀ (i : Fin n) (j : ℕ) (hj : j < n), j ≤ i.1 →
      Rinv i ⟨j, hj⟩ = if i = ⟨j, hj⟩ then (R i i)⁻¹ else 0 := by
    intro i j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj hji
      have he := congrFun (congrFun hRR' i) ⟨j, hj⟩
      rw [Matrix.one_apply, Matrix.mul_apply] at he
      have hterm : ∀ k : Fin n, Rinv i k * R k ⟨j, hj⟩ =
          if k = ⟨j, hj⟩ then Rinv i ⟨j, hj⟩ * R ⟨j, hj⟩ ⟨j, hj⟩ else 0 := by
        intro k
        by_cases hkj : k = ⟨j, hj⟩
        · subst hkj; simp
        · have hne : k.1 ≠ j := Fin.val_ne_of_ne hkj
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hk := ih k.1 hlt (lt_trans hlt hj) (le_trans (le_of_lt hlt) hji)
            have hk' : (⟨k.1, lt_trans hlt hj⟩ : Fin n) = k := Fin.eta k _
            rw [hk'] at hk
            have hik : i ≠ k := Fin.ne_of_gt (Fin.lt_def.mpr (lt_of_lt_of_le hlt hji))
            rw [if_neg hik] at hk
            rw [hk, zero_mul, if_neg hkj]
          · rw [hR.1 k ⟨j, hj⟩ hgt, mul_zero, if_neg hkj]
      rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ _)] at he
      obtain ⟨r, hrpos, hreq⟩ := hR.2 ⟨j, hj⟩
      have hrne : R ⟨j, hj⟩ ⟨j, hj⟩ ≠ 0 := by rw [hreq]; exact_mod_cast hrpos.ne'
      by_cases hij : i = ⟨j, hj⟩
      · subst hij
        rw [if_pos rfl] at he ⊢
        exact eq_inv_of_mul_eq_one_left he
      · rw [if_neg hij] at he ⊢
        exact mul_eq_zero.mp he |>.resolve_right hrne
  refine ⟨Rinv, hRR, hRR', fun i j hij => ?_, fun i => ?_⟩
  · have hj : (⟨j.1, j.2⟩ : Fin n) = j := Fin.eta j _
    simpa [hj, ne_of_gt hij] using hrow i j.1 j.2 (le_of_lt hij)
  · have hi : (⟨i.1, i.2⟩ : Fin n) = i := Fin.eta i _
    have hdiag := hrow i i.1 i.2 le_rfl
    rw [hi, if_pos rfl] at hdiag
    obtain ⟨r, hrpos, hreq⟩ := hR.2 i
    refine ⟨r⁻¹, inv_pos.mpr hrpos, ?_⟩
    rw [hdiag, hreq]
    push_cast
    rfl

end

end OMA.P_mo_38011

theorem OMA.solution : type_of% @OMA.S_mo_38011.main := by
  intro n
  let P := OMA.P_mo_38011.Pmat n
  let J := OMA.P_mo_38011.Jmat n
  let Pgl : Matrix.GeneralLinearGroup (Fin n) ℂ :=
    { val := P
      inv := star P
      val_inv := OMA.P_mo_38011.Pmat_mul_star n
      inv_val := Matrix.mem_unitaryGroup_iff'.mp (OMA.P_mo_38011.Pmat_unitary n) }
  let φ : OMA.S_mo_38011.ComplexOrthogonalGroup n →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
    { toFun := fun g => Pgl * g.1 * Pgl⁻¹
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by simp [mul_assoc] }
  have himg_iff : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      (∃ g : OMA.S_mo_38011.ComplexOrthogonalGroup n, (φ g : Matrix (Fin n) (Fin n) ℂ) = X) ↔
        X.transpose * J * X = J := by
    intro X
    constructor
    · rintro ⟨g, rfl⟩
      have hg : g.1.1.transpose * g.1.1 = 1 := g.2
      have hPJ : P.transpose * J * P = 1 := OMA.P_mo_38011.Pmat_transpose_J_Pmat n
      have hJ_eq : J = (star P).transpose * star P := by
        have hP1 : P * star P = 1 := OMA.P_mo_38011.Pmat_mul_star n
        have hPT : (star P).transpose * P.transpose = 1 := by
          rw [← Matrix.transpose_mul, hP1, Matrix.transpose_one]
        calc
          J = 1 * J * 1 := by simp
          _ = ((star P).transpose * P.transpose) * J * (P * star P) := by rw [hPT, hP1]
          _ = (star P).transpose * (P.transpose * J * P) * star P := by simp [mul_assoc]
          _ = (star P).transpose * 1 * star P := by rw [hPJ]
          _ = (star P).transpose * star P := by simp
      change (P * g.1.1 * star P).transpose * J * (P * g.1.1 * star P) = J
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      calc
        (star P).transpose * (g.1.1.transpose * P.transpose) * J * (P * g.1.1 * star P)
          = (star P).transpose * g.1.1.transpose * (P.transpose * J * P) * g.1.1 * star P := by
            simp [mul_assoc]
        _ = (star P).transpose * (g.1.1.transpose * g.1.1) * star P := by
            rw [hPJ]; simp [mul_assoc]
        _ = (star P).transpose * star P := by rw [hg]; simp
        _ = J := hJ_eq.symm
    · intro hXJ
      have hJJ : J * J = 1 := OMA.P_mo_38011.Jmat_mul_self n
      have hX_invL : (J * X.transpose * J) * X = 1 := by
        calc
          (J * X.transpose * J) * X = J * (X.transpose * J * X) := by simp [mul_assoc]
          _ = J * J := by rw [hXJ]
          _ = 1 := hJJ
      have hX_invR : X * (J * X.transpose * J) = 1 := OMA.P_mo_38011.mat_mul_eq_one_comm hX_invL
      let Xgl : Matrix.GeneralLinearGroup (Fin n) ℂ :=
        { val := X
          inv := J * X.transpose * J
          val_inv := hX_invR
          inv_val := hX_invL }
      let g₀ : Matrix.GeneralLinearGroup (Fin n) ℂ := Pgl⁻¹ * Xgl * Pgl
      have hg₀ : g₀ ∈ OMA.S_mo_38011.ComplexOrthogonalGroup n := by
        change (star P * X * P).transpose * (star P * X * P) = 1
        have hJ_eq : J = (star P).transpose * star P := by
          have hPJ := OMA.P_mo_38011.Pmat_transpose_J_Pmat n
          have hPT' : (star P).transpose * P.transpose = 1 := by
            rw [← Matrix.transpose_mul, OMA.P_mo_38011.Pmat_mul_star n, Matrix.transpose_one]
          calc
            J = 1 * J * 1 := by simp
            _ = ((star P).transpose * P.transpose) * J * (P * star P) := by
              rw [hPT', OMA.P_mo_38011.Pmat_mul_star n]
            _ = (star P).transpose * (P.transpose * J * P) * star P := by simp [mul_assoc]
            _ = (star P).transpose * star P := by rw [hPJ]; simp
        have hPXT : (star P * X * P).transpose = P.transpose * X.transpose * (star P).transpose := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hPXT]
        have hmid : (star P).transpose * star P = J := hJ_eq.symm
        calc
          P.transpose * X.transpose * (star P).transpose * (star P * X * P)
            = P.transpose * (X.transpose * ((star P).transpose * star P) * X) * P := by
              simp only [Matrix.mul_assoc]
          _ = P.transpose * (X.transpose * J * X) * P := by rw [hmid]
          _ = P.transpose * J * P := by rw [hXJ]
          _ = 1 := OMA.P_mo_38011.Pmat_transpose_J_Pmat n
      refine ⟨⟨g₀, hg₀⟩, ?_⟩
      change P * (star P * X * P) * star P = X
      calc
        P * (star P * X * P) * star P = (P * star P) * X * (P * star P) := by simp [mul_assoc]
        _ = X := by rw [OMA.P_mo_38011.Pmat_mul_star n]; simp
  refine ⟨n, φ, ?_, ?_, ?_, ?_⟩
  · intro g₁ g₂ h
    have h1 : Pgl⁻¹ * (Pgl * g₁.1 * Pgl⁻¹) * Pgl = Pgl⁻¹ * (Pgl * g₂.1 * Pgl⁻¹) * Pgl := by
      rw [show Pgl * g₁.1 * Pgl⁻¹ = φ g₁ from rfl, show Pgl * g₂.1 * Pgl⁻¹ = φ g₂ from rfl, h]
    simp only [mul_assoc, inv_mul_cancel, mul_one] at h1
    rw [← mul_assoc Pgl⁻¹ Pgl g₁.1, inv_mul_cancel, one_mul,
      ← mul_assoc Pgl⁻¹ Pgl g₂.1, inv_mul_cancel, one_mul] at h1
    exact Subtype.ext h1
  · have hval : Continuous (fun g : OMA.S_mo_38011.ComplexOrthogonalGroup n => (g.1 : Matrix (Fin n) (Fin n) ℂ)) :=
      Units.continuous_val.comp continuous_subtype_val
    change Continuous (fun g : OMA.S_mo_38011.ComplexOrthogonalGroup n => P * g.1.1 * star P)
    exact (continuous_const.mul hval).mul continuous_const
  · intro g
    let X : Matrix (Fin n) (Fin n) ℂ := (φ g : Matrix (Fin n) (Fin n) ℂ)
    let Xinv : Matrix (Fin n) (Fin n) ℂ := (φ g).inv
    have hinv : Xinv * X = 1 := (φ g).inv_val
    obtain ⟨U, R, hU, hR, hUR⟩ := OMA.P_mo_38011.qr_exists X Xinv hinv
    refine ⟨(U, R), ⟨hU, hR, hUR⟩, ?_⟩
    rintro ⟨U', R'⟩ ⟨hU', hR', hUR'⟩
    have huniq := OMA.P_mo_38011.qr_unique hU' hU hR' hR (hUR'.symm.trans hUR)
    exact Prod.ext huniq.1 huniq.2
  · intro g U R hU hR hUR
    let X : Matrix (Fin n) (Fin n) ℂ := (φ g : Matrix (Fin n) (Fin n) ℂ)
    have hXJ : X.transpose * J * X = J := (himg_iff X).mp ⟨g, rfl⟩
    obtain ⟨Rinv, hRR, hRR', hRinv⟩ := OMA.P_mo_38011.upper_pos_real_inv hR
    let U' : Matrix (Fin n) (Fin n) ℂ := J * (star U).transpose * J
    let R' : Matrix (Fin n) (Fin n) ℂ := J * Rinv.transpose * J
    have hU' : U' ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      have hUt : (star U).transpose ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff']
        have hstarT : star ((star U).transpose) = U.transpose := by
          ext i j; simp
        rw [hstarT, ← Matrix.transpose_mul, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.transpose_one]
      have hJJ : J * J = 1 := OMA.P_mo_38011.Jmat_mul_self n
      have hJst : star J = J := OMA.P_mo_38011.Jmat_star n
      calc
        star U' * U' = (star J * star ((star U).transpose) * star J) * (J * (star U).transpose * J) := by
          simp [U', star_mul, mul_assoc]
        _ = J * star ((star U).transpose) * (J * J) * (star U).transpose * J := by
          rw [hJst]; simp [mul_assoc]
        _ = J * (star ((star U).transpose) * (star U).transpose) * J := by
          rw [hJJ]; simp [mul_assoc]
        _ = J * 1 * J := by rw [Matrix.mem_unitaryGroup_iff'.mp hUt]
        _ = 1 := by simp [hJJ]
    have hR' : OMA.S_mo_38011.IsUpperPosReal n R' := by
      refine ⟨fun i j hij => ?_, fun i => ?_⟩
      · have hrev : OMA.P_mo_38011.revFin i < OMA.P_mo_38011.revFin j := by
          change n - 1 - i.1 < n - 1 - j.1
          omega
        change (J * Rinv.transpose * J) i j = 0
        rw [OMA.P_mo_38011.Jmat_conj_apply, Matrix.transpose_apply]
        exact hRinv.1 (OMA.P_mo_38011.revFin j) (OMA.P_mo_38011.revFin i) hrev
      · obtain ⟨r, hrpos, hreq⟩ := hRinv.2 (OMA.P_mo_38011.revFin i)
        refine ⟨r, hrpos, ?_⟩
        change (J * Rinv.transpose * J) i i = (r : ℂ)
        rw [OMA.P_mo_38011.Jmat_conj_apply, Matrix.transpose_apply, hreq]
    have hX_UR' : U' * R' = X := by
      have hJJ : J * J = 1 := OMA.P_mo_38011.Jmat_mul_self n
      have hXeq : X = U * R := hUR
      have hRU : X * (Rinv * star U) = 1 := by
        calc
          X * (Rinv * star U) = U * (R * Rinv) * star U := by rw [hXeq]; simp [mul_assoc]
          _ = U * star U := by rw [hRR, Matrix.mul_one]
          _ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
      have hT1 : (Rinv * star U).transpose * X.transpose = 1 := by
        rw [← Matrix.transpose_mul, hRU, Matrix.transpose_one]
      calc
        U' * R' = J * (star U).transpose * (J * J) * Rinv.transpose * J := by
          simp [U', R', mul_assoc]
        _ = J * ((star U).transpose * Rinv.transpose) * J := by
          rw [hJJ]; simp [mul_assoc]
        _ = J * (Rinv * star U).transpose * J := by
          rw [← Matrix.transpose_mul]
        _ = J * (Rinv * star U).transpose * (X.transpose * J * X) := by
          rw [hXJ]
        _ = J * ((Rinv * star U).transpose * X.transpose) * J * X := by
          simp [mul_assoc]
        _ = (J * J) * X := by rw [hT1]; simp [mul_assoc]
        _ = X := by rw [hJJ, Matrix.one_mul]
    obtain ⟨hUeq, hReq⟩ := OMA.P_mo_38011.qr_unique hU hU' hR hR' (hUR.symm.trans hX_UR'.symm)
    have hUJ : U.transpose * J * U = J := by
      have hUTU : U.transpose * (star U).transpose = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.transpose_one]
      have hJJ : J * J = 1 := OMA.P_mo_38011.Jmat_mul_self n
      calc
        U.transpose * J * U = U.transpose * J * U' := by rw [← hUeq]
        _ = U.transpose * (J * J) * (star U).transpose * J := by simp [U', mul_assoc]
        _ = (U.transpose * (star U).transpose) * J := by rw [hJJ]; simp [mul_assoc]
        _ = J := by rw [hUTU, Matrix.one_mul]
    have hRJ : R.transpose * J * R = J := by
      have hRTR : R.transpose * Rinv.transpose = 1 := by
        rw [← Matrix.transpose_mul, hRR', Matrix.transpose_one]
      have hJJ : J * J = 1 := OMA.P_mo_38011.Jmat_mul_self n
      calc
        R.transpose * J * R = R.transpose * J * R' := by rw [← hReq]
        _ = R.transpose * (J * J) * Rinv.transpose * J := by simp [R', mul_assoc]
        _ = (R.transpose * Rinv.transpose) * J := by rw [hJJ]; simp [mul_assoc]
        _ = J := by rw [hRTR, Matrix.one_mul]
    exact ⟨(himg_iff U).mpr hUJ, (himg_iff R).mpr hRJ⟩
