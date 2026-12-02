import OMAStatements.S_mo_299939
import Mathlib.Tactic.Linarith

open Matrix Finset

theorem OMA.solution : type_of% @OMA.S_mo_299939.main := by
  intro n A
  classical
  constructor
  · intro h
    have rowNorm (i : Fin n) : (∑ j, A i j ^ 2) = 1 := by
      have hi := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i i) h
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using hi
    have chooseCol (i : Fin n) : ∃ j, A i j ≠ 0 := by
      by_contra! hn
      simpa [hn] using rowNorm i
    choose c hc using chooseCol
    have hs (i : Fin n) : A i (c i) = 1 ∨ A i (c i) = -1 := by
      have hb : A i (c i) ^ 2 ≤ 1 := (rowNorm i ▸
        single_le_sum (f := fun j => A i j ^ 2) (fun j _ => sq_nonneg _) (mem_univ (c i)))
      have hn := hc i
      rcases lt_or_gt_of_ne hn with hneg | hpos
      · right
        by_contra hne
        have hh : A i (c i) ≤ -2 := by omega
        nlinarith [sq_nonneg (A i (c i) + 2)]
      · left
        by_contra hne
        have hh : 2 ≤ A i (c i) := by omega
        nlinarith [sq_nonneg (A i (c i) - 2)]
    have hsq (i : Fin n) : A i (c i)^2 = 1 := by rcases hs i with h | h <;> simp [h]
    have hzero (i j : Fin n) (hj : j ≠ c i) : A i j = 0 := by
      have he := sum_erase_add (s := (univ : Finset (Fin n))) (f := fun j => A i j^2)
        (mem_univ (c i))
      rw [hsq, rowNorm] at he
      have hs₀ : (∑ j ∈ univ.erase (c i), A i j^2) = 0 := by omega
      apply eq_zero_of_pow_eq_zero (n := 2)
      exact (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (A i j))).mp hs₀ j
        (mem_erase.mpr ⟨hj, mem_univ j⟩)
    have hci : Function.Injective c := by
      intro i j hij
      by_contra hn
      have hi := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i j) h
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hn] at hi
      rw [sum_eq_single (c i) (fun k _ hne => by simp [hzero i k hne])
        (fun h => (h (mem_univ _)).elim), hij] at hi
      exact (mul_ne_zero (hij ▸ hc i) (hc j)) hi
    let σ := Equiv.ofBijective c ⟨hci, Finite.surjective_of_injective hci⟩
    exact ⟨σ, fun i => A i (c i), hs,
      fun i j => by change A i j = if j = c i then A i (c i) else 0
                    split_ifs with he
                    · rw [he]
                    · exact hzero i j he⟩
  · rintro ⟨σ,ε,hε,hA⟩
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hA]
    rw [sum_eq_single (σ i) (fun b _ hne => by simp [hne]) (fun hn => (hn (mem_univ _)).elim)]
    by_cases he : i = j
    · subst j
      rcases hε i with h | h <;> simp [h]
    · have hne : σ i ≠ σ j := fun h => he (σ.injective h)
      simp [he, hne]
