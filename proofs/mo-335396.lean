import OMAStatements.S_mo_335396
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335396.main := by
  intro n ε hε q R W D
  have hD : ∀ ξ h i j, D ξ h i j = q ξ * h i j := by
    intro ξ h i j
    simp only [D, R, W, q]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hS : ∀ (ξ : Fin n → ℝ) (h : Fin n → Fin n → ℝ),
      ∑ i, ∑ j, h i j * D ξ h i j = q ξ * ∑ i, ∑ j, h i j ^ 2 := by
    intro ξ h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hD]; ring
  have hpos : ∀ h : Fin n → Fin n → ℝ, h ≠ 0 → 0 < ∑ i, ∑ j, h i j ^ 2 := by
    intro h hh
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hh
    obtain ⟨b, hb⟩ := Function.ne_iff.mp ha
    have hb' : h a b ≠ 0 := hb
    have h1 : 0 < ∑ j, h a j ^ 2 :=
      Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨b, Finset.mem_univ _, by positivity⟩
    exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
      ⟨a, Finset.mem_univ _, h1⟩
  refine ⟨hD, ⟨?_, ?_⟩, ?_⟩
  · -- positivity forces all signs to be +1
    intro H i
    rcases hε i with h1 | h1
    · exact h1
    · exfalso
      have hξ : (Pi.single i 1 : Fin n → ℝ) ≠ 0 := by
        intro h0
        have := congrFun h0 i
        simp at this
      have hh : (fun a b : Fin n => if a = i ∧ b = i then (1 : ℝ) else 0) ≠ 0 := by
        intro h0
        have := congrFun (congrFun h0 i) i
        simp at this
      have key := H (Pi.single i 1) hξ (fun a b => if a = i ∧ b = i then (1 : ℝ) else 0)
        (fun a b => by simp [and_comm]) hh
      rw [hS] at key
      have hq : q (Pi.single i 1) = -1 := by
        show ∑ k, ε k * (Pi.single i 1 : Fin n → ℝ) k ^ 2 = -1
        rw [Finset.sum_eq_single i]
        · simp [h1]
        · intro b _ hb
          simp [Pi.single_apply, hb]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have hp := hpos _ hh
      rw [hq] at key
      linarith
  · -- all signs +1 gives positivity
    intro hall ξ hξ h _ hh
    rw [hS]
    refine mul_pos ?_ (hpos h hh)
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hξ
    have hk' : ξ k ≠ 0 := hk
    show 0 < ∑ k, ε k * ξ k ^ 2
    refine Finset.sum_pos' (fun k _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
    · rw [hall k]; positivity
    · rw [hall k]; positivity
  · -- a null covector in mixed signature
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hij : i ≠ j := by
      rintro rfl
      rw [hi] at hj
      norm_num at hj
    refine ⟨Pi.single i 1 + Pi.single j 1, ?_, ?_⟩
    · intro h0
      have := congrFun h0 i
      simp [Pi.single_apply, hij] at this
    · show ∑ k, ε k * ((Pi.single i 1 + Pi.single j 1 : Fin n → ℝ) k) ^ 2 = 0
      have hk : ∀ k, ε k * ((Pi.single i 1 + Pi.single j 1 : Fin n → ℝ) k) ^ 2
          = (if k = i then ε i else 0) + (if k = j then ε j else 0) := by
        intro k
        by_cases h1 : k = i
        · subst h1
          simp [Pi.single_apply, hij]
        · by_cases h2 : k = j
          · subst h2
            simp [Pi.single_apply, h1]
          · simp [Pi.single_apply, h1, h2]
      rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [hi, hj]
