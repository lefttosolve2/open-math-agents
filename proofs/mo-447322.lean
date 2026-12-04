import OMAStatements.S_mo_447322
import Mathlib

open OMA.S_mo_447322
open scoped ContDiff
open Matrix

lemma hv15_split (m : ℕ) (u : Fin (m + 1) → ℝ) (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hsym : ∀ i j, H i j = H j i) (ha : H 0 0 ≠ 0) :
    u ⬝ᵥ (H *ᵥ u) = H 0 0 * (u 0 + (∑ i : Fin m, H 0 i.succ * u i.succ) / H 0 0) ^ 2 +
      (fun i : Fin m => u i.succ) ⬝ᵥ
        ((Matrix.of fun i j : Fin m => H i.succ j.succ - H 0 i.succ * H 0 j.succ / H 0 0) *ᵥ
          (fun i => u i.succ)) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Matrix.of_apply]
  have e1 : ∀ i : Fin m, u i.succ * (H i.succ 0 * u 0 + ∑ j : Fin m, H i.succ j.succ * u j.succ)
      = u 0 * (H 0 i.succ * u i.succ) + u i.succ * ∑ j : Fin m, H i.succ j.succ * u j.succ := by
    intro i; rw [hsym i.succ 0]; ring
  have e2 : ∀ i : Fin m, u i.succ * ∑ j : Fin m,
        (H i.succ j.succ - H 0 i.succ * H 0 j.succ / H 0 0) * u j.succ
      = u i.succ * ∑ j : Fin m, H i.succ j.succ * u j.succ
        - (H 0 i.succ * u i.succ) * (∑ j : Fin m, H 0 j.succ * u j.succ) / H 0 0 := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_congr rfl (fun i _ => e2 i),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    ← Finset.sum_mul]
  field_simp
  ring

lemma hv15_main (n : ℕ) : ∀ (m : ℕ) (u : (Fin n → ℝ) → Fin m → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ),
      (∀ i, ContDiff ℝ ω (fun z => u z i)) →
      (∀ i j, ContDiff ℝ ω (fun z => H z i j)) →
      (∀ z, (H z).PosDef) →
      ∃ g : Fin m → (Fin n → ℝ) → ℝ, (∀ k, ContDiff ℝ ω (g k)) ∧
        ∀ z, u z ⬝ᵥ (H z *ᵥ u z) = ∑ k, (g k z) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro u H _ _ _
    exact ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun z => by simp [dotProduct]⟩
  | succ m ih =>
    intro u H hu hH hPD
    have ha : ∀ z, 0 < H z 0 0 := fun z => (hPD z).diag_pos
    have hsym : ∀ z i j, H z i j = H z j i := fun z i j => by
      have := (hPD z).1.apply i j
      simpa using this.symm
    let S : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun z =>
      Matrix.of fun i j : Fin m => H z i.succ j.succ - H z 0 i.succ * H z 0 j.succ / H z 0 0
    have hS : ∀ i j, ContDiff ℝ ω (fun z => S z i j) := fun i j =>
      (hH _ _).sub (((hH _ _).mul (hH _ _)).div (hH 0 0) (fun z => (ha z).ne'))
    have hSPD : ∀ z, (S z).PosDef := by
      intro z
      refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
      · ext i j
        simp only [S, conjTranspose_apply, of_apply, star_trivial]
        rw [hsym z j.succ i.succ, hsym z 0 j.succ, hsym z 0 i.succ]
        ring
      · intro v hv
        let w : Fin (m + 1) → ℝ := Fin.cons (-(∑ i : Fin m, H z 0 i.succ * v i) / H z 0 0) v
        have hw : w ≠ 0 := by
          intro h
          apply hv
          funext i
          have := congrFun h i.succ
          simpa [w] using this
        have hpos := (hPD z).dotProduct_mulVec_pos hw
        rw [star_trivial, hv15_split m w (H z) (hsym z) (ha z).ne'] at hpos
        have e0 : w 0 + (∑ i : Fin m, H z 0 i.succ * w i.succ) / H z 0 0 = 0 := by
          simp only [w, Fin.cons_zero, Fin.cons_succ]
          ring
        rw [e0] at hpos
        simp only [w, Fin.cons_succ] at hpos
        rw [star_trivial]
        simpa using hpos
    obtain ⟨g', hg', hgeq⟩ := ih (fun z i => u z i.succ) S (fun i => hu i.succ) hS hSPD
    let g0 : (Fin n → ℝ) → ℝ := fun z =>
      Real.sqrt (H z 0 0) * (u z 0 + (∑ i : Fin m, H z 0 i.succ * u z i.succ) / H z 0 0)
    refine ⟨Fin.cons g0 g', fun k => ?_, fun z => ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) k
      · simp only [Fin.cons_zero]
        refine ((hH 0 0).sqrt (fun z => (ha z).ne')).mul ((hu 0).add ?_)
        refine ContDiff.div ?_ (hH 0 0) (fun z => (ha z).ne')
        exact ContDiff.sum (fun i _ => (hH 0 i.succ).mul (hu i.succ))
      · simp only [Fin.cons_succ]
        exact hg' k
    · rw [hv15_split m (u z) (H z) (hsym z) (ha z).ne', Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hgeq z]
      simp only [g0, mul_pow, Real.sq_sqrt (ha z).le]
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_447322.main := by
  intro n m u H hu hH hPD
  exact hv15_main n m u H hu hH hPD
