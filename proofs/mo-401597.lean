import OMAStatements.S_mo_401597
import Mathlib

namespace OMA.P_mo_401597

open OMA.S_mo_401597

/-- Integer structure constants for Poonen's 8-dimensional commutative unital algebra
`C[x1,x2,x3,x4]/(x1^2, x1*x2, x2^2, x3^2, x3*x4, x4^2, x1*x4 - x2*x3)`,
with basis `0=1, 1=x1, 2=x2, 3=x3, 4=x4, 5=y1, 6=y2, 7=y3`. -/
private def poonenMulZ (i j m : Fin 8) : ℤ :=
  if i = 0 then (if j = m then 1 else 0)
  else if j = 0 then (if i = m then 1 else 0)
  else if m = 5 ∧ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) then 1
  else if m = 6 ∧ ((i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) then 1
  else if m = 7 ∧ ((i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2)) then 1
  else 0

private def poonenMul (i j m : Fin 8) : ℂ :=
  (poonenMulZ i j m : ℂ)

private lemma poonenMulZ_comm : ∀ i j m : Fin 8, poonenMulZ i j m = poonenMulZ j i m := by
  decide

private lemma poonenMul_comm (i j m : Fin 8) : poonenMul i j m = poonenMul j i m := by
  simp only [poonenMul, poonenMulZ_comm]

private lemma poonenMul_zero_left (j m : Fin 8) :
    poonenMul 0 j m = if j = m then 1 else 0 := by
  simp only [poonenMul, poonenMulZ, ↓reduceIte]
  split_ifs <;> simp

private lemma poonenMul_zero_right (i m : Fin 8) :
    poonenMul i 0 m = if i = m then 1 else 0 := by
  rw [poonenMul_comm, poonenMul_zero_left]

private lemma poonenMulZ_prod_zero_of_ne_zero :
    ∀ i j k l m : Fin 8, i ≠ 0 → j ≠ 0 → k ≠ 0 →
      poonenMulZ i j m * poonenMulZ m k l = 0 := by
  decide

private lemma poonenMul_assoc (i j k l : Fin 8) :
    ∑ m : Fin 8, poonenMul i j m * poonenMul m k l =
      ∑ m : Fin 8, poonenMul j k m * poonenMul i m l := by
  by_cases hi : i = 0
  · subst hi
    simp only [poonenMul_zero_left, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  by_cases hj : j = 0
  · subst hj
    simp only [poonenMul_zero_right, poonenMul_zero_left, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hk : k = 0
  · subst hk
    simp only [poonenMul_zero_right, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  · have hL : ∀ m : Fin 8, poonenMul i j m * poonenMul m k l = 0 := fun m => by
      have h := poonenMulZ_prod_zero_of_ne_zero i j k l m hi hj hk
      unfold poonenMul
      exact_mod_cast h
    have hR : ∀ m : Fin 8, poonenMul j k m * poonenMul i m l = 0 := fun m => by
      rw [poonenMul_comm i m l]
      have h := poonenMulZ_prod_zero_of_ne_zero j k i l m hj hk hi
      unfold poonenMul
      exact_mod_cast h
    simp [hL, hR]

/-- Iterated multiplication 4th-order tensor of Poonen's 8-dimensional algebra. -/
private def poonenA : Tensor4 8 :=
  fun idx => ∑ m : Fin 8, poonenMul (idx 0) (idx 1) m * poonenMul m (idx 2) (idx 3)

private lemma poonenA_eq_02_13 (idx : Fin 4 → Fin 8) :
    poonenA idx = ∑ m : Fin 8, poonenMul (idx 0) (idx 2) m * poonenMul m (idx 1) (idx 3) := by
  dsimp only [poonenA]
  rw [poonenMul_assoc]
  have h1 : ∀ m : Fin 8, poonenMul (idx 1) (idx 2) m * poonenMul (idx 0) m (idx 3) =
      poonenMul (idx 2) (idx 1) m * poonenMul (idx 0) m (idx 3) := fun m => by
    rw [poonenMul_comm (idx 1) (idx 2) m]
  simp_rw [h1]
  rw [← poonenMul_assoc]

private lemma poonenA_eq_12_03 (idx : Fin 4 → Fin 8) :
    poonenA idx = ∑ m : Fin 8, poonenMul (idx 1) (idx 2) m * poonenMul (idx 0) m (idx 3) :=
  poonenMul_assoc (idx 0) (idx 1) (idx 2) (idx 3)

private lemma poonenA_unit_slice (p : Fin 4) (hp : p ≠ 3) (a b : Fin 8) (idx : Fin 4 → Fin 8)
    (hidx_p : idx p = a) (hidx_3 : idx 3 = b)
    (hidx_other : ∀ k : Fin 4, k ≠ p → k ≠ 3 → idx k = 0) :
    poonenA idx = if a = b then 1 else 0 := by
  fin_cases p
  · change idx 0 = a at hidx_p
    have h1 : idx 1 = 0 := hidx_other 1 (by decide) (by decide)
    have h2 : idx 2 = 0 := hidx_other 2 (by decide) (by decide)
    simp [poonenA, hidx_p, hidx_3, h1, h2, poonenMul_zero_right]
  · change idx 1 = a at hidx_p
    have h0 : idx 0 = 0 := hidx_other 0 (by decide) (by decide)
    have h2 : idx 2 = 0 := hidx_other 2 (by decide) (by decide)
    simp [poonenA, hidx_p, hidx_3, h0, h2, poonenMul_zero_left, poonenMul_zero_right]
  · change idx 2 = a at hidx_p
    have h0 : idx 0 = 0 := hidx_other 0 (by decide) (by decide)
    have h1 : idx 1 = 0 := hidx_other 1 (by decide) (by decide)
    simp [poonenA, hidx_p, hidx_3, h0, h1, poonenMul_zero_left]
  · exact absurd rfl hp

private lemma poonenA_matricization_rank_ge (J : Finset (Fin 4))
    (hJ0 : J.card ≠ 0) (hJ4 : J.card ≠ 4) :
    8 ≤ (matricization poonenA J).rank := by
  by_cases h3 : (3 : Fin 4) ∈ J
  · have hne : Jᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hc : J.card + Jᶜ.card = 4 := by
        have := Finset.card_add_card_compl J
        simp only [Fintype.card_fin] at this
        exact this
      rw [hempty, Finset.card_empty] at hc
      omega
    obtain ⟨p, hp⟩ := hne
    have hpJ : p ∉ J := Finset.mem_compl.mp hp
    have hp3 : p ≠ 3 := fun h => hpJ (h ▸ h3)
    let rMap : Fin 8 → ({k : Fin 4 // k ∈ J} → Fin 8) :=
      fun a k => if k.1 = 3 then a else 0
    let cMap : Fin 8 → ({k : Fin 4 // k ∉ J} → Fin 8) :=
      fun b k => if k.1 = p then b else 0
    have hsub : (matricization poonenA J).submatrix rMap cMap = (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
      ext a b
      simp only [Matrix.submatrix_apply, matricization, Matrix.one_apply]
      rw [poonenA_unit_slice p hp3 b a]
      · split_ifs with h1 h2 h2
        · rfl
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · rfl
      · simp [hpJ, cMap]
      · simp [h3, rMap]
      · intro k hkp hk3
        by_cases hk : k ∈ J
        · simp [hk, rMap, hk3]
        · simp [hk, cMap, hkp]
    have h1 : (1 : Matrix (Fin 8) (Fin 8) ℂ).rank = 8 := by simp
    calc
      8 = (1 : Matrix (Fin 8) (Fin 8) ℂ).rank := h1.symm
      _ = ((matricization poonenA J).submatrix rMap cMap).rank := by rw [hsub]
      _ ≤ (matricization poonenA J).rank := Matrix.rank_submatrix_le _ _ _
  · have hne : J.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hJ0)
    obtain ⟨p, hp⟩ := hne
    have hp3 : p ≠ 3 := fun h => h3 (h ▸ hp)
    let rMap : Fin 8 → ({k : Fin 4 // k ∈ J} → Fin 8) :=
      fun a k => if k.1 = p then a else 0
    let cMap : Fin 8 → ({k : Fin 4 // k ∉ J} → Fin 8) :=
      fun b k => if k.1 = 3 then b else 0
    have hsub : (matricization poonenA J).submatrix rMap cMap = (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
      ext a b
      simp only [Matrix.submatrix_apply, matricization, Matrix.one_apply]
      rw [poonenA_unit_slice p hp3 a b]
      · simp [hp, rMap]
      · simp [h3, cMap]
      · intro k hkp hk3
        by_cases hk : k ∈ J
        · simp [hk, rMap, hkp]
        · simp [hk, cMap, hk3]
    have h1 : (1 : Matrix (Fin 8) (Fin 8) ℂ).rank = 8 := by simp
    calc
      8 = (1 : Matrix (Fin 8) (Fin 8) ℂ).rank := h1.symm
      _ = ((matricization poonenA J).submatrix rMap cMap).rank := by rw [hsub]
      _ ≤ (matricization poonenA J).rank := Matrix.rank_submatrix_le _ _ _

private lemma matricization_rank_compl {n : ℕ} (A : Tensor4 n) (J : Finset (Fin 4)) :
    (matricization A Jᶜ).rank = (matricization A J).rank := by
  let e1 : {k : Fin 4 // k ∈ Jᶜ} ≃ {k : Fin 4 // k ∉ J} :=
    Equiv.subtypeEquivRight fun _ => Finset.mem_compl
  let e2 : {k : Fin 4 // k ∉ Jᶜ} ≃ {k : Fin 4 // k ∈ J} :=
    Equiv.subtypeEquivRight fun _ => by simp
  let eRow : ({k : Fin 4 // k ∈ Jᶜ} → Fin n) ≃ ({k : Fin 4 // k ∉ J} → Fin n) :=
    Equiv.arrowCongr e1 (Equiv.refl _)
  let eCol : ({k : Fin 4 // k ∉ Jᶜ} → Fin n) ≃ ({k : Fin 4 // k ∈ J} → Fin n) :=
    Equiv.arrowCongr e2 (Equiv.refl _)
  have h : matricization A Jᶜ = (Matrix.transpose (matricization A J)).submatrix eRow eCol := by
    ext p q
    simp only [matricization, Matrix.submatrix_apply, Matrix.transpose_apply]
    congr 1
    ext k
    by_cases hk : k ∈ J
    · have hkc : k ∉ Jᶜ := by simp [hk]
      simp [hk, hkc, eCol, e2]
      rfl
    · have hkc : k ∈ Jᶜ := Finset.mem_compl.mpr hk
      simp [hk, hkc, eRow, e1]
      rfl
  rw [h, Matrix.rank_submatrix, Matrix.rank_transpose]

private lemma rank_le_eight_of_factor {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (L : Matrix m (Fin 8) ℂ) (R : Matrix (Fin 8) n ℂ)
    (h : M = L * R) : M.rank ≤ 8 := by
  rw [h]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using Matrix.rank_le_card_width L)

private lemma poonenA_matricization_rank_le_of_card_two (J : Finset (Fin 4))
    (hcard : J.card = 2) (h3 : (3 : Fin 4) ∉ J) :
    (matricization poonenA J).rank ≤ 8 := by
  have hsub : J ⊆ {0, 1, 2} := by
    intro k hk
    have hk3 : k ≠ 3 := fun h => h3 (h ▸ hk)
    fin_cases k <;> simp_all
  have hcases : J = {0, 1} ∨ J = {0, 2} ∨ J = {1, 2} := by
    have h012 : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    have hdiff : ({0, 1, 2} \ J : Finset (Fin 4)).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, h012, hcard]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
    have hx_mem : x ∈ ({0, 1, 2} : Finset (Fin 4)) := by
      have : x ∈ ({0, 1, 2} \ J : Finset (Fin 4)) := by rw [hx]; exact Finset.mem_singleton_self x
      exact (Finset.mem_sdiff.mp this).1
    have hJeq : J = {0, 1, 2} \ {x} := by
      rw [← hx, Finset.sdiff_sdiff_eq_self hsub]
    rw [hJeq]
    fin_cases x
    · right; right; decide
    · right; left; decide
    · left; decide
    · simp at hx_mem
  rcases hcases with rfl | rfl | rfl
  · refine rank_le_eight_of_factor _
      (Matrix.of fun p m => poonenMul (p ⟨0, by decide⟩) (p ⟨1, by decide⟩) m)
      (Matrix.of fun m q => poonenMul m (q ⟨2, by decide⟩) (q ⟨3, by decide⟩)) ?_
    ext p q
    simp [matricization, poonenA, Matrix.mul_apply]
  · refine rank_le_eight_of_factor _
      (Matrix.of fun p m => poonenMul (p ⟨0, by decide⟩) (p ⟨2, by decide⟩) m)
      (Matrix.of fun m q => poonenMul m (q ⟨1, by decide⟩) (q ⟨3, by decide⟩)) ?_
    ext p q
    simp [matricization, poonenA_eq_02_13, Matrix.mul_apply]
  · refine rank_le_eight_of_factor _
      (Matrix.of fun p m => poonenMul (p ⟨1, by decide⟩) (p ⟨2, by decide⟩) m)
      (Matrix.of fun m q => poonenMul (q ⟨0, by decide⟩) m (q ⟨3, by decide⟩)) ?_
    ext p q
    simp [matricization, poonenA_eq_12_03, Matrix.mul_apply]

private lemma poonenA_matricization_rank_eq (J : Finset (Fin 4))
    (hJ0 : J.card ≠ 0) (hJ4 : J.card ≠ 4) :
    (matricization poonenA J).rank = 8 := by
  refine le_antisymm ?_ (poonenA_matricization_rank_ge J hJ0 hJ4)
  have hle4 : J.card ≤ 4 := by
    simpa using Finset.card_le_univ J
  have hcases : J.card = 1 ∨ J.card = 2 ∨ J.card = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · calc
      (matricization poonenA J).rank ≤ Fintype.card ({k : Fin 4 // k ∈ J} → Fin 8) :=
        Matrix.rank_le_card_height _
      _ = 8 ^ J.card := by simp [Fintype.card_pi]
      _ = 8 := by rw [h1]; norm_num
  · by_cases hmem : (3 : Fin 4) ∈ J
    · rw [← matricization_rank_compl]
      have hc : Jᶜ.card = 2 := by
        have := Finset.card_add_card_compl J
        simp only [Fintype.card_fin] at this
        omega
      exact poonenA_matricization_rank_le_of_card_two Jᶜ hc (by simp [hmem])
    · exact poonenA_matricization_rank_le_of_card_two J h2 hmem
  · have hc : (Jᶜ : Finset (Fin 4)).card = 1 := by
      have := Finset.card_add_card_compl J
      simp only [Fintype.card_fin] at this
      omega
    calc
      (matricization poonenA J).rank ≤ Fintype.card ({k : Fin 4 // k ∉ J} → Fin 8) :=
        Matrix.rank_le_card_width _
      _ = 8 ^ Jᶜ.card := by
        have e : {k : Fin 4 // k ∉ J} ≃ {k : Fin 4 // k ∈ Jᶜ} :=
          Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm
        rw [Fintype.card_fun, Fintype.card_congr e, Fintype.card_coe, Fintype.card_fin]
      _ = 8 := by rw [hc]; norm_num

private lemma matrix_rank_add_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  let S : Submodule ℂ (m → ℂ) := LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin
  have hsub : LinearMap.range (A + B).mulVecLin ≤ S := by
    rintro y ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  calc
    (A + B).rank ≤ Module.finrank ℂ S := Submodule.finrank_mono hsub
    _ ≤ A.rank + B.rank := by
      have h : Module.finrank ℂ S +
          Module.finrank ℂ ↥(LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin) =
          A.rank + B.rank :=
        Submodule.finrank_sup_add_finrank_inf_eq
          (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
      omega

private lemma matrix_rank_sum_le {m n ι : Type*} [Fintype m] [Fintype n]
    (s : Finset ι) (F : ι → Matrix m n ℂ) :
    (∑ i ∈ s, F i).rank ≤ ∑ i ∈ s, (F i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Skew-symmetric 3x3 matrix associated to a vector in `C^3`. -/
private def skewMat (α : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -α 2, α 1; α 2, 0, -α 0; -α 1, α 0, 0]

/-- The 24x24 Koszul flattening built from three slices `B(*, *, 0, 5)`, `B(*, *, 0, 6)`,
`B(*, *, 0, 7)` of a 4th-order tensor `B : Tensor4 8`. -/
private def koszul (B : Tensor4 8) : Matrix (Fin 3 × Fin 8) (Fin 3 × Fin 8) ℂ :=
  fun p q =>
    match p.1, q.1 with
    | 0, 1 => -B ![p.2, q.2, 0, 7]
    | 0, 2 =>  B ![p.2, q.2, 0, 6]
    | 1, 0 =>  B ![p.2, q.2, 0, 7]
    | 1, 2 => -B ![p.2, q.2, 0, 5]
    | 2, 0 => -B ![p.2, q.2, 0, 6]
    | 2, 1 =>  B ![p.2, q.2, 0, 5]
    | _, _ => 0

private lemma koszul_sum {ι : Type*} (s : Finset ι) (F : ι → Tensor4 8) :
    koszul (fun idx => ∑ t ∈ s, F t idx) = ∑ t ∈ s, koszul (F t) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.sum_apply, koszul]
  fin_cases a <;> fin_cases b <;> simp [Finset.sum_neg_distrib]

private lemma koszul_rank1_le_two (v : Fin 4 → Fin 8 → ℂ) :
    (koszul (fun idx => ∏ k : Fin 4, v k (idx k))).rank ≤ 2 := by
  let α : Fin 3 → ℂ := fun m => v 2 0 * v 3 ⟨m.val + 5, by omega⟩
  let P : Tensor4 8 := fun idx => ∏ k : Fin 4, v k (idx k)
  have hP : ∀ p q : Fin 3 × Fin 8,
      koszul P p q = skewMat α p.1 q.1 * v 0 p.2 * v 1 q.2 := by
    rintro ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b <;>
      simp [koszul, skewMat, P, α, Fin.prod_univ_four] <;> ring
  let Φ : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 × Fin 8 → ℂ) :=
    { toFun := fun c p => (∑ b : Fin 3, skewMat α p.1 b * c b) * v 0 p.2
      map_add' := fun c1 c2 => by
        ext p
        simp [mul_add, Finset.sum_add_distrib, add_mul]
      map_smul' := fun r c => by
        ext p
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 : ∀ b : Fin 3, skewMat α p.1 b * (r * c b) = r * (skewMat α p.1 b * c b) :=
          fun b => by ring
        simp_rw [h1, ← Finset.mul_sum, mul_assoc] }
  have hrange : LinearMap.range (koszul P).mulVecLin ≤ LinearMap.range Φ := by
    rintro y ⟨x, rfl⟩
    refine ⟨fun b => ∑ j : Fin 8, v 1 j * x (b, j), ?_⟩
    ext ⟨a, i⟩
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, hP, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hΦ : Module.finrank ℂ (LinearMap.range Φ) ≤ 2 := by
    by_cases hα : α = 0
    · have hzero : Φ = 0 := by
        ext c ⟨a, i⟩
        fin_cases a <;> simp [Φ, skewMat, hα, Fin.sum_univ_three]
      rw [hzero, LinearMap.range_zero, finrank_bot]
      exact Nat.zero_le 2
    · have hker : α ∈ LinearMap.ker Φ := by
        rw [LinearMap.mem_ker]
        ext ⟨a, i⟩
        have hsum : ∑ b : Fin 3, skewMat α a b * α b = 0 := by
          fin_cases a <;> simp [skewMat, Fin.sum_univ_three] <;> ring
        simp [Φ, hsum]
      have hker_pos : 1 ≤ Module.finrank ℂ (LinearMap.ker Φ) := by
        have hpos : 0 < Module.finrank ℂ (LinearMap.ker Φ) :=
          Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨α, hker⟩, by simp [hα]⟩
        omega
      have hrn := LinearMap.finrank_range_add_finrank_ker Φ
      simp only [Module.finrank_pi, Fintype.card_fin] at hrn
      omega
  exact (Submodule.finrank_mono hrange).trans hΦ

private lemma koszul_rank_le_sixteen {B : Tensor4 8} (hB : HasRankLe B 8) :
    (koszul B).rank ≤ 16 := by
  obtain ⟨u, hu⟩ := hB
  have hBeq : B = fun idx => ∑ t : Fin 8, ∏ k : Fin 4, u t k (idx k) := funext hu
  rw [hBeq, koszul_sum]
  calc
    (∑ t : Fin 8, koszul (fun idx => ∏ k : Fin 4, u t k (idx k))).rank
      ≤ ∑ t : Fin 8, (koszul (fun idx => ∏ k : Fin 4, u t k (idx k))).rank :=
        matrix_rank_sum_le _ _
    _ ≤ ∑ _t : Fin 8, 2 := Finset.sum_le_sum fun t _ => koszul_rank1_le_two (u t)
    _ = 16 := by norm_num

private def decode24 (k : Fin 24) : Fin 3 × Fin 8 :=
  (⟨k.val / 8, by omega⟩, ⟨k.val % 8, by omega⟩)

private def rowIdx : Fin 18 → Fin 3 × Fin 8 :=
  fun i => decode24 (![20, 19, 18, 17, 15, 12, 4, 11, 10, 2, 9, 7, 6, 3, 1, 0, 8, 16] i)

private def colIdx : Fin 18 → Fin 3 × Fin 8 :=
  fun j => decode24 (![1, 9, 3, 11, 0, 2, 10, 17, 4, 12, 19, 8, 16, 18, 20, 15, 7, 6] j)

private def subMat (B : Tensor4 8) : Matrix (Fin 18) (Fin 18) ℂ :=
  (koszul B).submatrix rowIdx colIdx

private lemma subMat_det_eq_zero_of_hasRankLe {B : Tensor4 8} (hB : HasRankLe B 8) :
    (subMat B).det = 0 := by
  by_contra hdet
  have h18 : (subMat B).rank = 18 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hle : (subMat B).rank ≤ (koszul B).rank := Matrix.rank_submatrix_le _ _ _
  have h16 : (koszul B).rank ≤ 16 := koszul_rank_le_sixteen hB
  omega

private lemma continuous_subMat_det : Continuous (fun B : Tensor4 8 => (subMat B).det) := by
  have hmat : Continuous (fun B : Tensor4 8 => subMat B) := by
    refine continuous_matrix fun i j => ?_
    simp only [subMat, Matrix.submatrix_apply, koszul]
    generalize (rowIdx i).1 = a
    generalize (colIdx j).1 = b
    fin_cases a <;> fin_cases b
    · exact continuous_const
    · exact (continuous_apply _).neg
    · exact continuous_apply _
    · exact continuous_apply _
    · exact continuous_const
    · exact (continuous_apply _).neg
    · exact (continuous_apply _).neg
    · exact continuous_apply _
    · exact continuous_const
  exact hmat.matrix_det

private lemma subMat_det_eq_zero_of_hasBorderRankLe {B : Tensor4 8} (hB : HasBorderRankLe B 8) :
    (subMat B).det = 0 := by
  have hclosed : IsClosed {X : Tensor4 8 | (subMat X).det = 0} :=
    isClosed_eq continuous_subMat_det continuous_const
  have hsub : {X : Tensor4 8 | HasRankLe X 8} ⊆ {X : Tensor4 8 | (subMat X).det = 0} :=
    fun _ hX => subMat_det_eq_zero_of_hasRankLe hX
  exact closure_minimal hsub hclosed hB

private def koszulZ : Matrix (Fin 3 × Fin 8) (Fin 3 × Fin 8) ℤ :=
  fun p q =>
    match p.1, q.1 with
    | 0, 1 => -poonenMulZ p.2 q.2 7
    | 0, 2 =>  poonenMulZ p.2 q.2 6
    | 1, 0 =>  poonenMulZ p.2 q.2 7
    | 1, 2 => -poonenMulZ p.2 q.2 5
    | 2, 0 => -poonenMulZ p.2 q.2 6
    | 2, 1 =>  poonenMulZ p.2 q.2 5
    | _, _ => 0

private def subMatZ : Matrix (Fin 18) (Fin 18) ℤ :=
  koszulZ.submatrix rowIdx colIdx

private lemma poonenA_zero_third (i j l : Fin 8) :
    poonenA ![i, j, 0, l] = poonenMul i j l := by
  simp [poonenA, poonenMul_zero_right]

private lemma subMat_poonenA_eq_cast (i j : Fin 18) :
    subMat poonenA i j = (subMatZ i j : ℂ) := by
  simp only [subMat, subMatZ, Matrix.submatrix_apply, koszul, koszulZ, poonenA_zero_third,
    poonenMul]
  generalize (rowIdx i).1 = a
  generalize (colIdx j).1 = b
  fin_cases a <;> fin_cases b <;> simp

private lemma subMatZ_upper_aux :
    ∀ i j : Fin 18, (if j.val < i.val then subMatZ i j else 0) = 0 := by
  decide

private lemma subMatZ_upper (i j : Fin 18) (hij : j < i) : subMatZ i j = 0 := by
  have h := subMatZ_upper_aux i j
  rwa [if_pos (Fin.lt_def.mp hij)] at h

private lemma subMatZ_diag_ne_zero : ∀ i : Fin 18, subMatZ i i ≠ 0 := by
  decide

private lemma subMat_poonenA_det_ne_zero : (subMat poonenA).det ≠ 0 := by
  have htri : (subMat poonenA).IsUpperTriangular := by
    intro i j hij
    rw [subMat_poonenA_eq_cast, subMatZ_upper i j hij, Int.cast_zero]
  rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_ne_zero_iff]
  intro i _
  rw [subMat_poonenA_eq_cast]
  exact Int.cast_ne_zero.mpr (subMatZ_diag_ne_zero i)

private lemma not_hasBorderRankLe_poonenA : ¬ HasBorderRankLe poonenA 8 :=
  fun h => subMat_poonenA_det_ne_zero (subMat_det_eq_zero_of_hasBorderRankLe h)

private lemma not_hasRankLe_poonenA : ¬ HasRankLe poonenA 8 :=
  fun h => not_hasBorderRankLe_poonenA (subset_closure h)

end OMA.P_mo_401597

theorem OMA.solution : type_of% @OMA.S_mo_401597.main :=
  ⟨8, 8, OMA.P_mo_401597.poonenA, by norm_num, by norm_num,
    OMA.P_mo_401597.poonenA_matricization_rank_eq,
    OMA.P_mo_401597.not_hasRankLe_poonenA,
    OMA.P_mo_401597.not_hasBorderRankLe_poonenA⟩
