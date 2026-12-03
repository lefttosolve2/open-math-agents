import OMAStatements.S_arxiv_2610_25035

open Matrix

namespace OMA.X_arxiv_2610_25035

theorem lagrange {n : ℕ} (l α β : Fin n → ℝ) :
    2 * ((∑ k, α k * (l k * α k)) * (∑ k, β k * (l k * β k)) - (∑ k, α k * (l k * β k)) ^ 2) =
      ∑ k, ∑ j, l k * l j * (α k * β j - α j * β k) ^ 2 := by
  set X : Fin n → ℝ := fun k => α k * (l k * α k)
  set Y : Fin n → ℝ := fun k => β k * (l k * β k)
  set Z : Fin n → ℝ := fun k => α k * (l k * β k)
  have h : ∀ k j, l k * l j * (α k * β j - α j * β k) ^ 2 =
      (X k * Y j + X j * Y k) - 2 * (Z k * Z j) := by intro k j; simp only [X, Y, Z]; ring
  have e1 : ∑ k, ∑ j, X k * Y j = (∑ k, X k) * (∑ k, Y k) := (Finset.sum_mul_sum _ _ _ _).symm
  have e2 : ∑ k, ∑ j, X j * Y k = (∑ k, X k) * (∑ k, Y k) := by rw [Finset.sum_comm]; exact e1
  have e3 : ∑ k, ∑ j, Z k * Z j = (∑ k, Z k) ^ 2 := by rw [sq]; exact (Finset.sum_mul_sum _ _ _ _).symm
  have hr : ∑ k, ∑ j, l k * l j * (α k * β j - α j * β k) ^ 2 =
      ∑ k, ∑ j, X k * Y j + ∑ k, ∑ j, X j * Y k - 2 * ∑ k, ∑ j, Z k * Z j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => h k j))
  rw [hr, e1, e2, e3]
  ring

theorem bilin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (u v : Fin n → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = ∑ k, ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ u) k *
      (hA.eigenvalues k * ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ v) k) := by
  set U := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hs : A = U * diagonal hA.eigenvalues * Uᵀ := by
    conv_lhs => rw [hA.spectral_theorem]
    simp [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hv : A *ᵥ v = U *ᵥ (diagonal hA.eigenvalues *ᵥ (Uᵀ *ᵥ v)) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← hs]
  rw [hv, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]

theorem backward {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hp : (Finset.univ.filter fun i => 0 < hA.eigenvalues i).card ≤ 1)
    (hn : (Finset.univ.filter fun i => hA.eigenvalues i < 0).card ≤ 1) (u v : Fin n → ℝ) :
    (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) - (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ 0 := by
  rw [bilin A hA, bilin A hA, bilin A hA]
  set U := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hl := lagrange hA.eigenvalues (Uᵀ *ᵥ u) (Uᵀ *ᵥ v)
  have : ∑ k, ∑ j, hA.eigenvalues k * hA.eigenvalues j *
      ((Uᵀ *ᵥ u) k * (Uᵀ *ᵥ v) j - (Uᵀ *ᵥ u) j * (Uᵀ *ᵥ v) k) ^ 2 ≤ 0 := by
    apply Finset.sum_nonpos
    intro k _
    apply Finset.sum_nonpos
    intro j _
    by_cases hkj : k = j
    · subst hkj; simp
    · apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      by_contra hc
      push Not at hc
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hkj (Finset.card_le_one.mp hp k (by simp [h1]) j (by simp [h2]))
      · exact hkj (Finset.card_le_one.mp hn k (by simp [h1]) j (by simp [h2]))
  linarith

theorem ev_dot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (a b : Fin n) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ a ⬝ᵥ
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ b = (1 : Matrix (Fin n) (Fin n) ℝ) a b := by
  have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  rw [← h, mul_apply]
  rfl

theorem ev_coord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (a : Fin n) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ a = Pi.single a 1 := by
  funext k
  rw [mulVec, ev_dot A hA k a]
  simp [one_apply, Pi.single_apply]

theorem forward_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hs : ∀ u v : Fin n → ℝ, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 →
      (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) - (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ 0)
    (P : ℝ → Prop) [DecidablePred P] (hP : ∀ x y, P x → P y → 0 < x * y) :
    (Finset.univ.filter fun i => P (hA.eigenvalues i)).card ≤ 1 := by
  by_contra h
  push Not at h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  set U := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have := hs (Uᵀ a) (Uᵀ b) (by rw [ev_dot]; simp) (by rw [ev_dot]; simp)
    (by rw [ev_dot]; simp [one_apply, hab])
  rw [bilin A hA, bilin A hA, bilin A hA, ev_coord, ev_coord] at this
  simp [Pi.single_apply, hab, Ne.symm hab] at this
  have := hP _ _ ha hb
  linarith

end OMA.X_arxiv_2610_25035

open OMA.X_arxiv_2610_25035 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25035.main := by
  intro n A hA
  constructor
  · intro hs
    exact ⟨forward_pos A hA hs (fun x => 0 < x) (fun x y hx hy => mul_pos hx hy),
      forward_pos A hA hs (fun x => x < 0) (fun x y hx hy => mul_pos_of_neg_of_neg hx hy)⟩
  · rintro ⟨hp, hn⟩ u v _ _ _
    exact backward A hA hp hn u v
