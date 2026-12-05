import OMAStatements.S_mo_510146
import Mathlib
open OMA.S_mo_510146 Real
private lemma addP (s t : ℝ) : phase (s+t) = phase s * phase t := by simp [phase, add_mul, Complex.exp_add]
private lemma oneP (s : ℝ) : phase s = 1 ↔ ∃ k : ℤ, s = k*(2*π) := by
  rw [phase, Complex.exp_eq_one_iff]; apply exists_congr; intro k
  constructor
  · intro h; have := congrArg Complex.im h; simpa [Complex.mul_im] using this
  · rintro rfl; push_cast; ring
private lemma nzP (s : ℝ) : phase s ≠ 0 := Complex.exp_ne_zero _
theorem OMA.solution : type_of% @OMA.S_mo_510146.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ φ ψ t
    have shift (s : ℝ) : euler θ φ (ψ+s) = ((euler θ φ ψ).1 * phase (s/2), (euler θ φ ψ).2 * phase (s/2)) := by
      unfold euler
      rw [show (ψ+s+φ)/2 = (ψ+φ)/2+s/2 by ring, show (ψ+s-φ)/2 = (ψ-φ)/2+s/2 by ring, addP, addP ((ψ-φ)/2)]; simp [mul_assoc]
    constructor
    · rw [shift]; constructor
      · intro h
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        have hp : phase (t/2) = 1 := by
          by_contra hn
          have aux {a : ℂ} (ha : a * phase (t/2) = a) : a = 0 := by
            rcases mul_eq_zero.mp (show a*(phase (t/2)-1)=0 by linear_combination ha) with H|H
            · exact H
            · exact (hn (sub_eq_zero.mp H)).elim
          have A := aux h1; have B := aux h2
          dsimp [euler] at A B
          have A' : cos (θ/2) = 0 := by exact_mod_cast (mul_eq_zero.mp A).resolve_right (nzP _)
          have B' : sin (θ/2) = 0 := by exact_mod_cast (mul_eq_zero.mp B).resolve_right (nzP _)
          nlinarith [Real.sin_sq_add_cos_sq (θ/2)]
        obtain ⟨k,hk⟩ := (oneP _).mp hp; exact ⟨k, by linarith⟩
      · rintro ⟨k,hk⟩; have hp := (oneP (t/2)).mpr ⟨k, by linarith⟩; simp [hp]
    · rw [shift]; congr 1 <;> simp [phase, Complex.exp_pi_mul_I]
  · intro u ψ t hu; rw [addP, ← mul_assoc]
    have hn : ((u/2 : ℝ) : ℂ) * phase ψ ≠ 0 := mul_ne_zero (by exact_mod_cast (ne_of_gt (half_pos hu))) (nzP _)
    constructor
    · intro h; apply (oneP _).mp; apply mul_left_cancel₀ hn; simpa using h
    · intro h; simp [(oneP _).mpr h]
  · intro u ψ du dψ; linear_combination (du^2+u^2*dψ^2)/4 * Real.sin_sq_add_cos_sq ψ
  · rintro ⟨z,w⟩ ⟨a,b⟩; simp only [invMap, Prod.mk.injEq, Prod.neg_mk]
    constructor
    · rintro ⟨hz, hm, hw⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with rfl|rfl <;> rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with rfl|rfl <;> simp_all <;> grind
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
