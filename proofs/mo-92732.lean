import OMAStatements.S_mo_92732
import Mathlib

namespace X92732
open Matrix

theorem eig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (h : μ ∈ spectrum ℝ A) :
    ∃ w : Fin n → ℝ, w ≠ 0 ∧ A *ᵥ w = μ • w := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at h
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨w, hw, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hw0
  rw [← hw0, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem Bpos {n : ℕ} (a b c : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) (α M β : ℝ)
    (hca : c ≠ a) (hcb : c ≠ b) (hα : 0 < α) (hβ : 0 < β) (hM : 2 * β * M < α ^ 2)
    (hexc : ∀ i j, OMA.S_mo_92732.exceptional a b i j → A i j = -β)
    (hnon : ∀ i j, ¬ OMA.S_mo_92732.exceptional a b i j → α ≤ A i j ∧ A i j ≤ M)
    (i j : Fin n) : 0 ≤ (A * A) i j := by
  have hMp : α ≤ M := by
    obtain ⟨h1, h2⟩ := hnon c c (by simp [OMA.S_mo_92732.exceptional, hca, hcb])
    linarith
  have tneg : ∀ k, -(β * M) ≤ A i k * A k j := by
    intro k
    by_cases h1 : OMA.S_mo_92732.exceptional a b i k <;>
      by_cases h2 : OMA.S_mo_92732.exceptional a b k j
    · rw [hexc _ _ h1, hexc _ _ h2]; nlinarith
    · rw [hexc _ _ h1]; obtain ⟨u1, u2⟩ := hnon _ _ h2; nlinarith
    · rw [hexc _ _ h2]; obtain ⟨u1, u2⟩ := hnon _ _ h1; nlinarith
    · obtain ⟨u1, u2⟩ := hnon _ _ h1; obtain ⟨v1, v2⟩ := hnon _ _ h2; nlinarith
  have nx : ∀ x y, (x ≠ a ∧ x ≠ b ∨ y ≠ a ∧ y ≠ b) → ¬ OMA.S_mo_92732.exceptional a b x y := by
    intro x y h hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all
  have t0 : ∀ k, k ≠ a → k ≠ b → α ^ 2 ≤ A i k * A k j := by
    intro k hka hkb
    obtain ⟨u1, u2⟩ := hnon i k (nx i k (Or.inr ⟨hka, hkb⟩))
    obtain ⟨v1, v2⟩ := hnon k j (nx k j (Or.inl ⟨hka, hkb⟩))
    nlinarith
  rw [Matrix.mul_apply]
  by_cases hab : a = b
  · subst hab
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _
      (show c ∈ Finset.univ.erase a from Finset.mem_erase.2 ⟨hca, Finset.mem_univ _⟩)]
    have hrest : 0 ≤ ∑ k ∈ (Finset.univ.erase a).erase c, A i k * A k j :=
      Finset.sum_nonneg fun k hk => by
        have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        have := t0 k h1 h1; nlinarith
    have := tneg a; have := t0 c hca hca; nlinarith
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _
      (show b ∈ Finset.univ.erase a from Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ _⟩),
      ← Finset.add_sum_erase _ _ (show c ∈ (Finset.univ.erase a).erase b from
        Finset.mem_erase.2 ⟨hcb, Finset.mem_erase.2 ⟨hca, Finset.mem_univ _⟩⟩)]
    have hrest : 0 ≤ ∑ k ∈ ((Finset.univ.erase a).erase b).erase c, A i k * A k j :=
      Finset.sum_nonneg fun k hk => by
        have hk1 := Finset.mem_of_mem_erase hk
        have h2 := Finset.ne_of_mem_erase hk1
        have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk1)
        have := t0 k h1 h2; nlinarith
    have := tneg a; have := tneg b; have := t0 c hca hcb; nlinarith

end X92732

open X92732 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_92732.main := by
  intro n a b c A α M β r hab hca hcb _ hα hβ hr hM hexc hnon hrow
  have hones : A *ᵥ (fun _ => (1 : ℝ)) = r • (fun _ => (1 : ℝ)) := by
    ext i; simp [mulVec, dotProduct, hrow i]
  refine ⟨fun _ => 1, fun _ => one_pos, hones, ?_⟩
  intro μ hμ
  obtain ⟨w, hw, hAw⟩ := eig A μ hμ
  have hB : (A * A) *ᵥ w = (μ ^ 2) • w := by
    rw [← mulVec_mulVec, hAw, mulVec_smul, hAw, smul_smul, sq]
  have hBrow : ∀ i, ∑ j, (A * A) i j = r ^ 2 := by
    intro i
    have := congrFun (show (A * A) *ᵥ (fun _ => (1 : ℝ)) = (r ^ 2) • (fun _ => (1 : ℝ)) by
      rw [← mulVec_mulVec, hones, mulVec_smul, hones, smul_smul, sq]) i
    simpa [mulVec, dotProduct] using this
  haveI : Nonempty (Fin n) := ⟨a⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => |w i|)
  have hwi : 0 < |w i| := by
    by_contra h0
    push Not at h0
    apply hw
    funext j
    have := hi j
    have : |w j| = 0 := le_antisymm (this.trans h0) (abs_nonneg _)
    simpa using this
  have key : μ ^ 2 * |w i| ≤ r ^ 2 * |w i| := by
    have e := congrFun hB i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e
    calc μ ^ 2 * |w i| = |μ ^ 2 * w i| := by rw [abs_mul, abs_of_nonneg (sq_nonneg μ)]
      _ = |∑ j, (A * A) i j * w j| := by rw [e]
      _ ≤ ∑ j, |(A * A) i j * w j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (A * A) i j * |w i| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (Bpos a b c A α M β hca hcb hα hβ hM hexc hnon i j)]
        exact mul_le_mul_of_nonneg_left (hi j) (Bpos a b c A α M β hca hcb hα hβ hM hexc hnon i j)
      _ = r ^ 2 * |w i| := by rw [← Finset.sum_mul, hBrow i]
  have hsq : μ ^ 2 ≤ r ^ 2 := le_of_mul_le_mul_right key hwi
  nlinarith [abs_nonneg μ, sq_abs μ, abs_mul_abs_self μ]
