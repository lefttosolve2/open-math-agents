import OMAStatements.S_arxiv_2206_12057

-- Proof of pending statement arxiv-2206.12057 (pull request 142910), faithful to
-- Nurdin Takenov, Sections 2.1 and 3.1 (cubic skein relation for ADO-3 R-matrix).
-- 1. radical^2 = -3 and root^2 = (-1 + radical) / 2.
-- 2. The cubic relation factors as (R - t^2 * 1) * (R + 1) * (R - (root^2 / t^2) * 1) = 0.
-- 3. R is block-diagonal on {0}, {1,3}, {2,4,6}, {5,7}, {8}; each block is annihilated
--    by the corresponding factors using s^2 = -3.

namespace Arxiv220612057Proof

open OMA.S_arxiv_2206_12057

lemma radical_sq : radical ^ 2 = -3 := by
  unfold radical
  rw [mul_pow, Complex.I_sq]
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = (3 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h3]
  ring

lemma root_sq : root ^ 2 = (-1 + radical) / 2 := by
  have hr : root = (1 + radical) / 2 := by
    unfold root radical
    rw [Complex.exp_mul_I]
    have hcos : Complex.cos ((Real.pi / 3 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_three]
      norm_num
    have hsin : Complex.sin ((Real.pi / 3 : ℝ) : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_three]
    rw [hcos, hsin]
    push_cast
    ring
  rw [hr]
  linear_combination (1 / 4 : ℂ) * radical_sq

def blk : Fin 9 → Fin 5 := ![0, 1, 2, 1, 2, 3, 2, 3, 4]

lemma adoMatrix_blk_zero (t s : ℂ) :
    ∀ i j : Fin 9, blk i ≠ blk j → adoMatrix t s i j = 0 := by
  intro i j hne
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | rfl

lemma one_blk_zero : ∀ i j : Fin 9, blk i ≠ blk j → (1 : Matrix (Fin 9) (Fin 9) ℂ) i j = 0 := by
  intro i j hne
  have hij : i ≠ j := fun h => hne (congrArg blk h)
  simp [Matrix.one_apply_ne hij]

lemma add_blk_zero {A B : Matrix (Fin 9) (Fin 9) ℂ}
    (hA : ∀ i j, blk i ≠ blk j → A i j = 0)
    (hB : ∀ i j, blk i ≠ blk j → B i j = 0) :
    ∀ i j, blk i ≠ blk j → (A + B) i j = 0 := by
  intro i j h
  simp [hA i j h, hB i j h]

lemma sub_blk_zero {A B : Matrix (Fin 9) (Fin 9) ℂ}
    (hA : ∀ i j, blk i ≠ blk j → A i j = 0)
    (hB : ∀ i j, blk i ≠ blk j → B i j = 0) :
    ∀ i j, blk i ≠ blk j → (A - B) i j = 0 := by
  intro i j h
  simp [hA i j h, hB i j h]

lemma smul_blk_zero (c : ℂ) {A : Matrix (Fin 9) (Fin 9) ℂ}
    (hA : ∀ i j, blk i ≠ blk j → A i j = 0) :
    ∀ i j, blk i ≠ blk j → (c • A) i j = 0 := by
  intro i j h
  simp [hA i j h]

lemma mul_blk_zero {A B : Matrix (Fin 9) (Fin 9) ℂ}
    (hA : ∀ i j, blk i ≠ blk j → A i j = 0)
    (hB : ∀ i j, blk i ≠ blk j → B i j = 0) :
    ∀ i j, blk i ≠ blk j → (A * B) i j = 0 := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : blk i = blk k
  · have hkj : blk k ≠ blk j := by rw [← hik]; exact h
    rw [hB k j hkj, mul_zero]
  · rw [hA i k hik, zero_mul]

lemma submatrix_mul_of_blk {m : ℕ} (ι : Fin m → Fin 9) (b : Fin 5)
    (hι_mem : ∀ r, blk (ι r) = b)
    (hι_surj : ∀ k, blk k = b → ∃ r, ι r = k)
    (hι_inj : Function.Injective ι)
    {A B : Matrix (Fin 9) (Fin 9) ℂ}
    (hA : ∀ i j, blk i ≠ blk j → A i j = 0) :
    (A * B).submatrix ι ι = A.submatrix ι ι * B.submatrix ι ι := by
  ext r c
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  have hsub : Finset.univ.image ι ⊆ (Finset.univ : Finset (Fin 9)) := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun x _ y _ h => hι_inj h)]
  · intro k _ hk
    have hne : blk (ι r) ≠ blk k := by
      rw [hι_mem r]
      intro heq
      obtain ⟨r', hr'⟩ := hι_surj k heq.symm
      exact hk (Finset.mem_image.mpr ⟨r', Finset.mem_univ r', hr'⟩)
    rw [hA (ι r) k hne, zero_mul]

def ι0 : Fin 1 → Fin 9 := ![0]
def ι1 : Fin 2 → Fin 9 := ![1, 3]
def ι2 : Fin 3 → Fin 9 := ![2, 4, 6]
def ι3 : Fin 2 → Fin 9 := ![5, 7]
def ι4 : Fin 1 → Fin 9 := ![8]

def B0 (t : ℂ) : Matrix (Fin 1) (Fin 1) ℂ := !![t ^ 2]
def B1 (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![t ^ 2 - 1, t; t, 0]
noncomputable def B2 (t s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(t ^ 2 - 1) * (2 * t ^ 2 - s + 1) / (2 * t ^ 2), t - 1 / t, 1;
     1 / t + (1 + s) * t / 2, (-1 + s) / 2, 0;
     1, 0, 0]
noncomputable def B3 (t s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(2 * t ^ 2 - s + 1) / (2 * t ^ 2), -(1 + s) / (2 * t);
     -(1 + s) / (2 * t), 0]
noncomputable def B4 (t s : ℂ) : Matrix (Fin 1) (Fin 1) ℂ := !![(-1 + s) / (2 * t ^ 2)]

lemma sub_B0 (t s : ℂ) : (adoMatrix t s).submatrix ι0 ι0 = B0 t := by
  ext r c; fin_cases r; fin_cases c; rfl
lemma sub_B1 (t s : ℂ) : (adoMatrix t s).submatrix ι1 ι1 = B1 t := by
  ext r c; fin_cases r <;> fin_cases c <;> rfl
lemma sub_B2 (t s : ℂ) : (adoMatrix t s).submatrix ι2 ι2 = B2 t s := by
  ext r c; fin_cases r <;> fin_cases c <;> rfl
lemma sub_B3 (t s : ℂ) : (adoMatrix t s).submatrix ι3 ι3 = B3 t s := by
  ext r c; fin_cases r <;> fin_cases c <;> rfl
lemma sub_B4 (t s : ℂ) : (adoMatrix t s).submatrix ι4 ι4 = B4 t s := by
  ext r c; fin_cases r; fin_cases c; rfl

lemma factor_expand {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℂ) (t w : ℂ) (ht : t ≠ 0) :
    (R - t ^ 2 • (1 : Matrix n n ℂ)) * (R + 1) * (R - (w / t ^ 2) • 1) =
      R ^ 3 - (w / t ^ 2 - 1 + t ^ 2) • R ^ 2 - (w / t ^ 2 - w + t ^ 2) • R + w • 1 := by
  have hwt : w / t ^ 2 * t ^ 2 = w := by field_simp [ht]
  have hR3 : R ^ 3 = R * R * R := by rw [pow_succ, pow_succ, pow_one]
  have hR2 : R ^ 2 = R * R := sq R
  rw [hR3, hR2]
  simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_add, sub_smul, add_smul, smul_smul, mul_one, one_mul, one_smul, hwt]
  abel

lemma block0_zero (t : ℂ) :
    B0 t - t ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
  ext r c; fin_cases r; fin_cases c; simp [B0]

lemma block4_zero (t s : ℂ) :
    B4 t s - (((-1 + s) / 2) / t ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
  ext r c; fin_cases r; fin_cases c; simp [B4]; ring

lemma block1_zero (t : ℂ) :
    (B1 t - t ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (B1 t + 1) = 0 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [B1, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma block3_zero (t s : ℂ) (ht : t ≠ 0) (hs2 : s ^ 2 = -3) :
    (B3 t s + (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (B3 t s - (((-1 + s) / 2) / t ^ 2) • 1) = 0 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [B3, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try field_simp [ht]; try ring_nf; try simp only [hs2]; try ring)

lemma block2_zero (t s : ℂ) (ht : t ≠ 0) (hs2 : s ^ 2 = -3) :
    (B2 t s - t ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * (B2 t s + 1) *
      (B2 t s - (((-1 + s) / 2) / t ^ 2) • 1) = 0 := by
  let P2 : Matrix (Fin 3) (Fin 3) ℂ :=
    !![(t ^ 2 - 1) * (1 + s) / (2 * t ^ 4), -(t ^ 2 - 1) * (1 - s) / (2 * t ^ 3), (t ^ 2 - 1) * (1 - s) / (2 * t ^ 2);
       (-2 * t ^ 2 - 1 + s) / (2 * t ^ 3), (-(1 + s) * t ^ 2 - 2) / (2 * t ^ 2), ((1 + s) * t ^ 2 + 2) / (2 * t);
       (t ^ 2 - 1) * (1 - s) / (2 * t ^ 2), (t ^ 2 - 1) / t, 1 - t ^ 2]
  have hP2 : (B2 t s - t ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * (B2 t s + 1) = P2 := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [B2, P2, Matrix.mul_apply, Fin.sum_univ_three] <;>
      (try field_simp [ht]; try ring_nf; try simp only [hs2]; try ring)
  rw [hP2]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [B2, P2, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (try field_simp [ht]; try ring_nf; try simp only [hs2]; try ring)

theorem main_proof : ∀ t : ℂ, t ≠ 0 →
    let R := adoMatrix t radical
    R ^ 3 = -(root ^ 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      (root ^ 2 / t ^ 2 - 1 + t ^ 2) • R ^ 2 +
      (root ^ 2 / t ^ 2 - root ^ 2 + t ^ 2) • R := by
  intro t ht
  set R := adoMatrix t radical
  set w := (-1 + radical) / 2
  have hw : root ^ 2 = w := root_sq
  rw [hw]
  have hprod : (R - t ^ 2 • (1 : Matrix (Fin 9) (Fin 9) ℂ)) * (R + 1) * (R - (w / t ^ 2) • 1) = 0 := by
    set A := R - t ^ 2 • (1 : Matrix (Fin 9) (Fin 9) ℂ)
    set B := R + (1 : Matrix (Fin 9) (Fin 9) ℂ)
    set C := R - (w / t ^ 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ)
    have hR : ∀ i j, blk i ≠ blk j → R i j = 0 := adoMatrix_blk_zero t radical
    have hA : ∀ i j, blk i ≠ blk j → A i j = 0 := sub_blk_zero hR (smul_blk_zero _ one_blk_zero)
    have hB : ∀ i j, blk i ≠ blk j → B i j = 0 := add_blk_zero hR one_blk_zero
    have hC : ∀ i j, blk i ≠ blk j → C i j = 0 := sub_blk_zero hR (smul_blk_zero _ one_blk_zero)
    have hAB : ∀ i j, blk i ≠ blk j → (A * B) i j = 0 := mul_blk_zero hA hB
    have hABC : ∀ i j, blk i ≠ blk j → (A * B * C) i j = 0 := mul_blk_zero hAB hC
    have hsub_eq : ∀ {m : ℕ} (ι : Fin m → Fin 9) (b : Fin 5),
        (∀ r, blk (ι r) = b) → (∀ k, blk k = b → ∃ r, ι r = k) → Function.Injective ι →
        (A * B * C).submatrix ι ι =
          (R.submatrix ι ι - t ^ 2 • 1) * (R.submatrix ι ι + 1) *
          (R.submatrix ι ι - (w / t ^ 2) • 1) := by
      intro m ι b hmem hsurj hinj
      rw [submatrix_mul_of_blk ι b hmem hsurj hinj hAB,
        submatrix_mul_of_blk ι b hmem hsurj hinj hA]
      have hAs : A.submatrix ι ι = R.submatrix ι ι - t ^ 2 • 1 := by
        ext r c; simp [A, Matrix.submatrix_apply, Matrix.one_apply, hinj.eq_iff]
      have hBs : B.submatrix ι ι = R.submatrix ι ι + 1 := by
        ext r c; simp [B, Matrix.submatrix_apply, Matrix.one_apply, hinj.eq_iff]
      have hCs : C.submatrix ι ι = R.submatrix ι ι - (w / t ^ 2) • 1 := by
        ext r c; simp [C, Matrix.submatrix_apply, Matrix.one_apply, hinj.eq_iff]
      rw [hAs, hBs, hCs]
    have hsurj0 : ∀ k, blk k = 0 → ∃ r, ι0 r = k := by decide
    have hsurj1 : ∀ k, blk k = 1 → ∃ r, ι1 r = k := by decide
    have hsurj2 : ∀ k, blk k = 2 → ∃ r, ι2 r = k := by decide
    have hsurj3 : ∀ k, blk k = 3 → ∃ r, ι3 r = k := by decide
    have hsurj4 : ∀ k, blk k = 4 → ∃ r, ι4 r = k := by decide
    have hblk0 : (A * B * C).submatrix ι0 ι0 = 0 := by
      rw [hsub_eq ι0 0 (by decide) hsurj0 (by decide), sub_B0, block0_zero t, zero_mul, zero_mul]
    have hblk1 : (A * B * C).submatrix ι1 ι1 = 0 := by
      rw [hsub_eq ι1 1 (by decide) hsurj1 (by decide), sub_B1, block1_zero t, zero_mul]
    have hblk2 : (A * B * C).submatrix ι2 ι2 = 0 := by
      rw [hsub_eq ι2 2 (by decide) hsurj2 (by decide), sub_B2, block2_zero t radical ht radical_sq]
    have hblk3 : (A * B * C).submatrix ι3 ι3 = 0 := by
      rw [hsub_eq ι3 3 (by decide) hsurj3 (by decide), sub_B3, mul_assoc,
        block3_zero t radical ht radical_sq, mul_zero]
    have hblk4 : (A * B * C).submatrix ι4 ι4 = 0 := by
      rw [hsub_eq ι4 4 (by decide) hsurj4 (by decide), sub_B4, block4_zero t radical, mul_zero]
    ext i j
    by_cases hbij : blk i = blk j
    · cases hb : blk i using Fin.cases with
      | zero =>
        obtain ⟨r, hr⟩ := hsurj0 i hb
        obtain ⟨c, hc⟩ := hsurj0 j (hbij.symm.trans hb)
        rw [← hr, ← hc]; exact congrFun (congrFun hblk0 r) c
      | succ b1 =>
        cases hb1 : b1 using Fin.cases with
        | zero =>
          obtain ⟨r, hr⟩ := hsurj1 i (hb.trans (congrArg Fin.succ hb1))
          obtain ⟨c, hc⟩ := hsurj1 j (hbij.symm.trans (hb.trans (congrArg Fin.succ hb1)))
          rw [← hr, ← hc]; exact congrFun (congrFun hblk1 r) c
        | succ b2 =>
          cases hb2 : b2 using Fin.cases with
          | zero =>
            have hi2 : blk i = 2 := by rw [hb, hb1, hb2]; rfl
            obtain ⟨r, hr⟩ := hsurj2 i hi2
            obtain ⟨c, hc⟩ := hsurj2 j (hbij.symm.trans hi2)
            rw [← hr, ← hc]; exact congrFun (congrFun hblk2 r) c
          | succ b3 =>
            cases hb3 : b3 using Fin.cases with
            | zero =>
              have hi3 : blk i = 3 := by rw [hb, hb1, hb2, hb3]; rfl
              obtain ⟨r, hr⟩ := hsurj3 i hi3
              obtain ⟨c, hc⟩ := hsurj3 j (hbij.symm.trans hi3)
              rw [← hr, ← hc]; exact congrFun (congrFun hblk3 r) c
            | succ b4 =>
              have hi4 : blk i = 4 := by
                have : b4 = 0 := Subsingleton.elim b4 0
                rw [hb, hb1, hb2, hb3, this]; rfl
              obtain ⟨r, hr⟩ := hsurj4 i hi4
              obtain ⟨c, hc⟩ := hsurj4 j (hbij.symm.trans hi4)
              rw [← hr, ← hc]; exact congrFun (congrFun hblk4 r) c
    · exact hABC i j hbij
  rw [factor_expand R t w ht] at hprod
  rw [neg_smul]
  calc R ^ 3
      = (R ^ 3 - (w / t ^ 2 - 1 + t ^ 2) • R ^ 2 - (w / t ^ 2 - w + t ^ 2) • R + w • 1) +
        (-(w • 1) + (w / t ^ 2 - 1 + t ^ 2) • R ^ 2 + (w / t ^ 2 - w + t ^ 2) • R) := by abel
    _ = 0 + (-(w • 1) + (w / t ^ 2 - 1 + t ^ 2) • R ^ 2 + (w / t ^ 2 - w + t ^ 2) • R) := by
        rw [hprod]
    _ = -(w • 1) + (w / t ^ 2 - 1 + t ^ 2) • R ^ 2 + (w / t ^ 2 - w + t ^ 2) • R := zero_add _

end Arxiv220612057Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_12057.main :=
  Arxiv220612057Proof.main_proof
