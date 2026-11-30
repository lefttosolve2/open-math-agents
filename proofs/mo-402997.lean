import OMAStatements.S_mo_402997
import Mathlib

open OMA.S_mo_402997

namespace OMA.P_mo_402997

theorem noint (n : ℤ) (s : ℝ) (h0 : 0 < s) (h1 : s < 1) : (n : ℝ) ≠ s := by
  intro h
  rcases le_or_gt n 0 with hn | hn
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

theorem ind_lc (a b : Fin 2 → ℤ)
    (h1 : ∀ t : ℝ, 0 < t → t < 1 → ∀ z : Fin 2 → ℤ, ¬ ∀ i, (z i : ℝ) = t * a i + (1 - t) * b i)
    (h2 : ∀ t : ℝ, 0 < t → t < 1 → ∀ z : Fin 2 → ℤ, ¬ ∀ i, (z i : ℝ) = t * b i + (1 - t) * a i) :
    IsLogConcave (fun x => if x = a ∨ x = b then (1 : ℝ) else 0) := by
  set F : (Fin 2 → ℤ) → ℝ := fun x => if x = a ∨ x = b then (1 : ℝ) else 0 with hFdef
  have hF0 : ∀ w, 0 ≤ F w := fun w => by simp only [hFdef]; split_ifs <;> norm_num
  refine ⟨hF0, ?_⟩
  intro x y z t ht0 ht1 hz
  rcases ht0.eq_or_lt with rfl | ht0'
  · have : z = y := funext fun i => by
      have := hz i; simp at this; exact_mod_cast this
    subst this; simp
  rcases ht1.eq_or_lt with rfl | ht1'
  · have : z = x := funext fun i => by
      have := hz i; simp at this; exact_mod_cast this
    subst this; simp
  by_cases hx : x = a ∨ x = b
  · by_cases hy : y = a ∨ y = b
    · have hsame : ∀ w, (∀ i, (z i : ℝ) = t * w i + (1 - t) * w i) → z = w := fun w hw =>
        funext fun i => by
          have : (z i : ℝ) = w i := by rw [hw i]; ring
          exact_mod_cast this
      rcases hx with hxa | hxb <;> rcases hy with hya | hyb
      · rw [hxa, hya] at hz ⊢; rw [hsame a hz]; simp [hFdef]
      · rw [hxa, hyb] at hz; exact absurd hz (h1 t ht0' ht1' z)
      · rw [hxb, hya] at hz; exact absurd hz (h2 t ht0' ht1' z)
      · rw [hxb, hyb] at hz ⊢; rw [hsame b hz]; simp [hFdef]
    · have : F y = 0 := by simp only [hFdef]; rw [if_neg hy]
      rw [this, Real.zero_rpow (by linarith), mul_zero]
      exact hF0 z
  · have : F x = 0 := by simp only [hFdef]; rw [if_neg hx]
    rw [this, Real.zero_rpow (by linarith), zero_mul]
    exact hF0 z

end OMA.P_mo_402997

open OMA.P_mo_402997 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402997.main) := by
  intro h
  let a : Fin 2 → ℤ := ![0, 0]
  let b : Fin 2 → ℤ := ![1, 1]
  let c : Fin 2 → ℤ := ![1, 0]
  let e : Fin 2 → ℤ := ![0, 1]
  let F : (Fin 2 → ℤ) → ℝ := fun x => if x = a ∨ x = b then (1 : ℝ) else 0
  let G : (Fin 2 → ℤ) → ℝ := fun x => if x = c ∨ x = e then (1 : ℝ) else 0
  have hF : IsLogConcave F := by
    apply ind_lc
    · intro t h0 h1 z hz
      have := hz 0; simp [a, b] at this
      exact noint (z 0) (1 - t) (by linarith) (by linarith) this
    · intro t h0 h1 z hz
      have := hz 0; simp [a, b] at this
      exact noint (z 0) t h0 h1 this
  have hG : IsLogConcave G := by
    apply ind_lc
    · intro t h0 h1 z hz
      have := hz 0; simp [c, e] at this
      exact noint (z 0) t h0 h1 this
    · intro t h0 h1 z hz
      have := hz 0; simp [c, e] at this
      exact noint (z 0) (1 - t) (by linarith) (by linarith) this
  have hFs : (Function.support F).Finite := by
    apply (Set.toFinite ({a, b} : Set (Fin 2 → ℤ))).subset
    intro x hx
    by_contra hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    exact hx (by simp only [F]; rw [if_neg hn])
  have hGs : (Function.support G).Finite := by
    apply (Set.toFinite ({c, e} : Set (Fin 2 → ℤ))).subset
    intro x hx
    by_contra hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    exact hx (by simp only [G]; rw [if_neg hn])
  have hab : a ≠ b := by decide
  have hconv : ∀ z, conv F G z = F a * G (z - a) + F b * G (z - b) := by
    intro z
    unfold conv
    rw [tsum_eq_sum (s := {a, b})]
    · rw [Finset.sum_pair hab]
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [F]; rw [if_neg hw, zero_mul]
  have hc := (h 2 F G hFs hGs hF hG).2 ![1, 0] ![1, 2] ![1, 1] (1 / 2) (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> simp <;> norm_num)
  rw [hconv, hconv, hconv] at hc
  simp [F, G, a, b, c, e, funext_iff, Fin.forall_fin_two] at hc
  norm_num at hc
