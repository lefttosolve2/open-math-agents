import OMAStatements.S_mo_443716
import Mathlib

open OMA.S_mo_443716 Matrix

private theorem vec_norm {n : ℕ} (p : Params n) (hp : ∀ j, p.1 j ^ 2 + p.2 j ^ 2 = 1) (i : Fin (n+1)) :
    ‖vector p i‖ = 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [vector]
  · simp only [vector, Fin.cons_succ]
    rw [Complex.norm_def, Complex.normSq_mk]
    have := hp j
    rw [show p.1 j * p.1 j + p.2 j * p.2 j = 1 by nlinarith]
    simp

private theorem cost_zero {m n : ℕ} (A : Matrix (Fin m) (Fin (n+1)) ℂ) (p : Params n)
    (h : cost A p = 0) : A *ᵥ vector p = 0 ∧ ∀ j, p.1 j ^ 2 + p.2 j ^ 2 = 1 := by
  unfold cost at h
  have h1 : 0 ≤ ∑ i, Complex.normSq ((A *ᵥ vector p) i) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have h2 : 0 ≤ ∑ j : Fin n, (p.1 j ^ 2 + p.2 j ^ 2 - 1)^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have e1 : ∑ i, Complex.normSq ((A *ᵥ vector p) i) = 0 := by linarith
  have e2 : ∑ j : Fin n, (p.1 j ^ 2 + p.2 j ^ 2 - 1)^2 = 0 := by linarith
  refine ⟨?_, fun j => ?_⟩
  · funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).1 e1 i (Finset.mem_univ _)
    simpa using this
  · have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 e2 j (Finset.mem_univ _)
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith

private theorem cost_cont {m n : ℕ} (A : Matrix (Fin m) (Fin (n+1)) ℂ) :
    Continuous (cost A) := by
  have hv : ∀ j, Continuous fun p : Params n => vector p j := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa [vector] using continuous_const
    · simp only [vector, Fin.cons_succ]
      have h1 : Continuous fun p : Params n => p.1 j := (continuous_apply j).comp continuous_fst
      have h2 : Continuous fun p : Params n => p.2 j := (continuous_apply j).comp continuous_snd
      have e : (fun p : Params n => (⟨p.1 j, p.2 j⟩ : ℂ)) = fun p => (p.1 j : ℂ) + (p.2 j : ℂ) * Complex.I := by
        funext p; apply Complex.ext <;> simp
      rw [e]
      fun_prop
  unfold cost
  refine Continuous.add (continuous_finset_sum _ fun i _ => Complex.continuous_normSq.comp ?_)
    (continuous_finset_sum _ fun j _ => ?_)
  · simp only [Matrix.mulVec, dotProduct]
    exact continuous_finset_sum _ fun k _ => continuous_const.mul (hv k)
  · have h1 : Continuous fun p : Params n => p.1 j := (continuous_apply j).comp continuous_fst
    have h2 : Continuous fun p : Params n => p.2 j := (continuous_apply j).comp continuous_snd
    fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_443716.main := by
  refine ⟨fun m A => ⟨0, by ext i; simp [Matrix.mulVec, dotProduct], fun i => i.elim0⟩, ?_⟩
  intro m n A
  have hex : ∃ t, IsLeast (cost A '' box n) t := by
    have hc : IsCompact (box n) := isCompact_Icc
    have hne : (box n).Nonempty := ⟨0, by simp [box]⟩
    obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne (cost_cont A).continuousOn
    exact ⟨cost A p, Set.mem_image_of_mem _ hp, by
      rintro _ ⟨q, hq, rfl⟩; exact hmin hq⟩
  have hz : ∀ p ∈ box n, cost A p = 0 → A *ᵥ vector p = 0 ∧ ∀ i, ‖vector p i‖ = 1 := by
    intro p _ h
    obtain ⟨h1, h2⟩ := cost_zero A p h
    exact ⟨h1, vec_norm p h2⟩
  refine ⟨hex, ⟨?_, ?_⟩, hz⟩
  · rintro ⟨z, hz1, hz2⟩
    have h0 : z 0 ≠ 0 := by intro h; have := hz2 0; simp [h] at this
    set w : Fin (n+1) → ℂ := fun i => z i / z 0 with hw
    have hwn : ∀ i, ‖w i‖ = 1 := by
      intro i; simp [hw, norm_div, hz2 i, hz2 0]
    let p : Params n := (fun j => (w j.succ).re, fun j => (w j.succ).im)
    have hvec : vector p = w := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [vector, hw, h0]
      · simp [vector, p]
    have hAw : A *ᵥ w = 0 := by
      have : w = (z 0)⁻¹ • z := by funext i; simp [hw, div_eq_inv_mul]
      rw [this, Matrix.mulVec_smul, hz1]; simp
    have hsq : ∀ j, p.1 j ^ 2 + p.2 j ^ 2 = 1 := by
      intro j
      have h := hwn j.succ
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply] at h
      show (w j.succ).re ^ 2 + (w j.succ).im ^ 2 = 1
      nlinarith
    have hpb : p ∈ box n := by
      have hb : ∀ j, |p.1 j| ≤ 1 ∧ |p.2 j| ≤ 1 := fun j => by
        have := hsq j
        constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg (p.1 j), sq_nonneg (p.2 j)]
      refine ⟨?_, ?_⟩
      · refine ⟨fun j => ?_, fun j => ?_⟩
        · exact (abs_le.1 (hb j).1).1
        · exact (abs_le.1 (hb j).2).1
      · refine ⟨fun j => ?_, fun j => ?_⟩
        · exact (abs_le.1 (hb j).1).2
        · exact (abs_le.1 (hb j).2).2
    have hc0 : cost A p = 0 := by
      unfold cost
      rw [hvec, hAw]
      simp [hsq]
    exact ⟨Set.mem_image_of_mem _ hpb |> fun h => by rw [← hc0]; exact h, by
      rintro _ ⟨q, _, rfl⟩
      unfold cost
      exact add_nonneg (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
        (Finset.sum_nonneg fun i _ => sq_nonneg _)⟩
  · intro h
    obtain ⟨⟨q, hq, hq0⟩, _⟩ := h
    obtain ⟨h1, h2⟩ := hz q hq hq0
    exact ⟨vector q, h1, h2⟩
