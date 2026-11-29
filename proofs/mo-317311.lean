import OMAStatements.S_mo_317311
import Mathlib

open OMA.S_mo_317311

theorem OMA.nn317311 (p N : ℕ) (k l : Fin p × Fin N) : 0 ≤ Hhat p N k l := by
  unfold Hhat
  have hk : ((k.2 : ℕ) : ℝ) < N := by exact_mod_cast k.2.isLt
  apply div_nonneg _ (by positivity)
  split_ifs <;> linarith

theorem OMA.row317311 (p N : ℕ) (hN : 1 ≤ N) (w : Fin p × Fin N → ℝ) (k : Fin p × Fin N) :
    ∑ l, Hhat p N k l * w l =
      ((if h : (k.1 : ℕ) + 1 < p then (((k.2 : ℕ) : ℝ) + 1) * w (⟨k.1 + 1, h⟩, ⟨0, by omega⟩)
          else 0) +
        (if h : 1 ≤ (k.1 : ℕ) then ((N : ℝ) - ((k.2 : ℕ) : ℝ)) *
            w (⟨k.1 - 1, by omega⟩, ⟨N - 1, by omega⟩) else 0)) / ((N : ℝ) + 1) := by
  have e : ∀ l, Hhat p N k l * w l =
      ((if (l.1 : ℕ) = (k.1 : ℕ) + 1 ∧ (l.2 : ℕ) = 0 then (((k.2 : ℕ) : ℝ) + 1) * w l else 0) +
        (if (l.1 : ℕ) + 1 = (k.1 : ℕ) ∧ (l.2 : ℕ) + 1 = N then
          ((N : ℝ) - ((k.2 : ℕ) : ℝ)) * w l else 0)) / ((N : ℝ) + 1) := by
    intro l
    unfold Hhat
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun l _ => e l), ← Finset.sum_div, Finset.sum_add_distrib]
  congr 2
  · split_ifs with h
    · rw [Finset.sum_eq_single (⟨⟨k.1 + 1, h⟩, ⟨0, by omega⟩⟩ : Fin p × Fin N)]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro hc
        apply hb
        exact Prod.ext (Fin.ext hc.1) (Fin.ext hc.2)
      · intro hb
        exact absurd (Finset.mem_univ _) hb
    · apply Finset.sum_eq_zero
      intro l _
      rw [if_neg]
      intro hc
      have := l.1.isLt
      omega
  · split_ifs with h
    · rw [Finset.sum_eq_single (⟨⟨k.1 - 1, by omega⟩, ⟨N - 1, by omega⟩⟩ : Fin p × Fin N)]
      · rw [if_pos]
        simp only
        constructor <;> omega
      · intro b _ hb
        rw [if_neg]
        intro hc
        apply hb
        exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
      · intro hb
        exact absurd (Finset.mem_univ _) hb
    · apply Finset.sum_eq_zero
      intro l _
      rw [if_neg]
      intro hc
      omega

theorem OMA.solution : type_of% @OMA.S_mo_317311.main := by
  intro p N hN μ v hv heig
  by_contra hμ
  push Not at hμ
  obtain ⟨k1, hk1⟩ := Function.ne_iff.mp hv
  obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image Finset.univ (fun k => ‖v k‖)
    ⟨k1, Finset.mem_univ _⟩
  set m := ‖v k0‖ with hmdef
  have hbound : ∀ k, ‖v k‖ ≤ m := fun k => hk0 k (Finset.mem_univ _)
  have hm : 0 < m := lt_of_lt_of_le (norm_pos_iff.mpr hk1) (hbound k1)
  have hrow : ∀ k, ‖μ‖ * ‖v k‖ ≤ ∑ l, Hhat p N k l * ‖v l‖ := by
    intro k
    rw [← norm_mul, ← heig k]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (OMA.nn317311 p N k l)]
  have hN' : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have key : ∀ k : Fin p × Fin N, ‖v k‖ = m →
      ∃ h : (k.1 : ℕ) + 1 < p, ‖v (⟨k.1 + 1, h⟩, ⟨0, by omega⟩)‖ = m := by
    intro k hk
    have hr := hrow k
    rw [OMA.row317311 p N hN (fun l => ‖v l‖) k, hk, le_div_iff₀ hN'] at hr
    have hkN : ((k.2 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2.isLt
    have hr0 : (0 : ℝ) ≤ ((k.2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hB : (if h : 1 ≤ (k.1 : ℕ) then ((N : ℝ) - ((k.2 : ℕ) : ℝ)) *
        ‖v (⟨k.1 - 1, by omega⟩, ⟨N - 1, by omega⟩)‖ else 0) ≤
        ((N : ℝ) - ((k.2 : ℕ) : ℝ)) * m := by
      split_ifs
      · exact mul_le_mul_of_nonneg_left (hbound _) (by linarith)
      · nlinarith
    have hμm : m ≤ ‖μ‖ * m := by nlinarith
    by_cases h : (k.1 : ℕ) + 1 < p
    · refine ⟨h, ?_⟩
      rw [dif_pos h] at hr
      have ha := hbound (⟨k.1 + 1, h⟩, ⟨0, by omega⟩)
      by_contra hne
      have ha' := lt_of_le_of_ne ha hne
      nlinarith
    · rw [dif_neg h] at hr
      nlinarith
  have iter : ∀ n : ℕ, ∃ k : Fin p × Fin N, ‖v k‖ = m ∧ n ≤ (k.1 : ℕ) := by
    intro n
    induction n with
    | zero => exact ⟨k0, rfl, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨k, hk, hn⟩ := ih
      obtain ⟨h, hk'⟩ := key k hk
      exact ⟨_, hk', by simp; omega⟩
  obtain ⟨k, -, hk⟩ := iter p
  have := k.1.isLt
  omega
