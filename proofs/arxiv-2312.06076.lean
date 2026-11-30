import OMAStatements.S_arxiv_2312_06076

namespace OMA.P_arxiv_2312_06076

open OMA.S_arxiv_2312_06076

abbrev Q (m : ℕ) := Fin m × Fin m × Fin m × Fin m

section
variable {m : ℕ} (a : Fin m → Fin m → ℝ)

def fX (p : Q m) : ℝ := a p.1 p.2.1 * a p.2.2.1 p.2.2.2
def fY (p : Q m) : ℝ := a p.1 p.2.2.1 * a p.2.1 p.2.2.2
def fZ (p : Q m) : ℝ := a p.1 p.2.2.2 * a p.2.1 p.2.2.1
def fS (p : Q m) : ℝ := a p.1 p.2.2.1 ^ 2 * a p.2.1 p.2.2.2 ^ 2
def fT (p : Q m) : ℝ := a p.1 p.2.2.1 * a p.2.2.1 p.2.1 * (a p.1 p.2.2.2 * a p.2.2.2 p.2.1)

end

lemma sum_perm {m : ℕ} (f g : Q m → ℝ) (σ τ : Q m → Q m) (h1 : ∀ p, τ (σ p) = p)
    (h2 : ∀ p, σ (τ p) = p) (h : ∀ p, f p = g (σ p)) : ∑ p, f p = ∑ p, g p :=
  Fintype.sum_equiv ⟨σ, τ, h1, h2⟩ f g h

/-- For a real skew-symmetric matrix, `2 tr(A^4) ≤ (tr(Aᵀ A))^2`, from the sum-of-squares identity
`∑ (a_ij a_kl - a_ik a_jl + a_il a_jk)^2 = 3 s^2 - 6 tr(A^4)`. -/
lemma key {m : ℕ} (a : Fin m → Fin m → ℝ) (ha : ∀ i j, a i j = - a j i) :
    2 * (∑ i, ∑ k, (∑ j, a i j * a j k) ^ 2) ≤ (∑ i, ∑ j, a i j ^ 2) ^ 2 := by
  have hS : (∑ i, ∑ j, a i j ^ 2) ^ 2 = ∑ p : Q m, fS a p := by
    rw [sq (∑ i, ∑ j, a i j ^ 2)]
    simp only [fS, Finset.sum_mul_sum, Fintype.sum_prod_type]
  have hT : (∑ i, ∑ k, (∑ j, a i j * a j k) ^ 2) = ∑ p : Q m, fT a p := by
    simp only [fT, sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
  have hXX : ∑ p : Q m, fX a p ^ 2 = ∑ p, fS a p :=
    sum_perm _ _ (fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2)) (fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2))
      (fun _ => rfl) (fun _ => rfl) (fun p => by simp only [fX, fS]; ring)
  have hYY : ∑ p : Q m, fY a p ^ 2 = ∑ p, fS a p :=
    Finset.sum_congr rfl fun p _ => by simp only [fY, fS]; ring
  have hZZ : ∑ p : Q m, fZ a p ^ 2 = ∑ p, fS a p :=
    sum_perm _ _ (fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1)) (fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1))
      (fun _ => rfl) (fun _ => rfl) (fun p => by simp only [fZ, fS]; ring)
  have hXY : ∑ p : Q m, fX a p * fY a p = ∑ p, fT a p :=
    sum_perm _ _ (fun p => (p.1, p.2.2.2, p.2.1, p.2.2.1)) (fun p => (p.1, p.2.2.1, p.2.2.2, p.2.1))
      (fun _ => rfl) (fun _ => rfl) (fun p => by simp only [fX, fY, fT]; ring)
  have hXZ : ∑ p : Q m, fX a p * fZ a p = ∑ p, -fT a p :=
    sum_perm _ _ (fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2)) (fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2))
      (fun _ => rfl) (fun _ => rfl) (fun p => by
        simp only [fX, fZ, fT]
        rw [ha p.2.2.1 p.2.2.2]
        ring)
  have hYZ : ∑ p : Q m, fY a p * fZ a p = ∑ p, fT a p :=
    Finset.sum_congr rfl fun p _ => by
      simp only [fY, fZ, fT]
      rw [ha p.2.1 p.2.2.2, ha p.2.1 p.2.2.1]
      ring
  have e : ∀ p : Q m, (fX a p - fY a p + fZ a p) ^ 2 =
      fX a p ^ 2 + fY a p ^ 2 + fZ a p ^ 2 - 2 * (fX a p * fY a p)
        + 2 * (fX a p * fZ a p) - 2 * (fY a p * fZ a p) := fun p => by ring
  have hE : ∑ p : Q m, (fX a p - fY a p + fZ a p) ^ 2 =
      ∑ p, fX a p ^ 2 + ∑ p, fY a p ^ 2 + ∑ p, fZ a p ^ 2 - 2 * ∑ p, fX a p * fY a p
        + 2 * ∑ p, fX a p * fZ a p - 2 * ∑ p, fY a p * fZ a p := by
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have h0 : 0 ≤ ∑ p : Q m, (fX a p - fY a p + fZ a p) ^ 2 :=
    Finset.sum_nonneg fun p _ => sq_nonneg _
  rw [hE, hXX, hYY, hZZ, hXY, hXZ, hYZ, Finset.sum_neg_distrib] at h0
  rw [hS, hT]
  linarith

lemma bound_of {m : ℕ} (A : Mat m) (ha : ∀ i j, A i j = -A j i)
    (hs : ∑ p : Fin m × Fin m, A p.1 p.2 * A p.1 p.2 = 2) :
    hsSq (A * A + 1) ≤ (m : ℝ) - 2 := by
  have hs2 : ∑ i, ∑ j, A i j ^ 2 = 2 := by
    have e : ∑ i, ∑ j, A i j ^ 2 = ∑ p : Fin m × Fin m, A p.1 p.2 * A p.1 p.2 := by
      simp only [Fintype.sum_prod_type, sq]
    rw [e, hs]
  have h1 : hsSq (A * A + 1) =
      (∑ i, ∑ k, (∑ j, A i j * A j k) ^ 2) + 2 * (∑ i, ∑ j, A i j * A j i) + m := by
    unfold hsSq
    simp only [Fintype.sum_prod_type, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply]
    have e : ∀ i j : Fin m, ((∑ k, A i k * A k j) + if i = j then (1 : ℝ) else 0) ^ 2 =
        (∑ k, A i k * A k j) ^ 2 + (if i = j then 2 * (∑ k, A i k * A k j) + 1 else 0) := by
      intro i j
      split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.mul_sum]
    ring
  have htr : ∑ i, ∑ j, A i j * A j i = - ∑ i, ∑ j, A i j ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha j i]
    ring
  have hk := key A ha
  rw [hs2] at hk htr
  rw [h1, htr]
  linarith

noncomputable def gform {m k : ℕ} (J : (Fin k → ℝ) →ₗ[ℝ] Mat m) (x y : Fin k → ℝ) : ℝ :=
  (1 / 2) * ∑ p : Fin m × Fin m, J x p.1 p.2 * J y p.1 p.2

end OMA.P_arxiv_2312_06076

open OMA.S_arxiv_2312_06076 OMA.P_arxiv_2312_06076 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_06076.main := by
  intro m k hm hk J hJ hskew
  have hv : vertical (gform J) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      unfold gform
      congr 1
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    · intro x y z
      simp only [gform, map_add, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    · intro c x y
      simp only [gform, map_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    · intro x hx
      have hJx : J x ≠ 0 := by
        intro h
        apply hx
        apply hJ
        rw [h, map_zero]
      obtain ⟨i, j, hij⟩ : ∃ i j, J x i j ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hJx (Matrix.ext fun i j => by simp [hcon i j])
      have hpos : 0 < ∑ p : Fin m × Fin m, J x p.1 p.2 * J x p.1 p.2 :=
        Finset.sum_pos' (fun p _ => mul_self_nonneg _)
          ⟨(i, j), Finset.mem_univ _, mul_self_pos.mpr hij⟩
      unfold gform
      linarith
  unfold deviation
  refine csInf_le ⟨0, fun r hr => hr.1⟩ ?_
  rw [Set.mem_setOf_eq]
  refine ⟨Real.sqrt_nonneg _, gform J, hv, fun x hx => ?_⟩
  have hb := bound_of (J x) (hskew x) (by unfold gform at hx; linarith)
  gcongr
