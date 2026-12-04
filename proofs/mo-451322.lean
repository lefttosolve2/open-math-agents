import OMAStatements.S_mo_451322
import Mathlib
open OMA.S_mo_451322 Finset
theorem OMA.solution : type_of% @OMA.S_mo_451322.main := by
  classical
  have A (s : Finset ℤ) D (v : ℤ → ℝ) : (∃ i ∈ s, ¬ D i) → ∀ t, Compatible s D v t := fun ⟨k, hk, hn⟩ t =>
    ⟨fun i => v i + if k = i then t - ∑ j ∈ s, v j else 0, fun i _ hd => by simp [show k ≠ i by rintro rfl; exact hn hd], by simp [sum_add_distrib, hk]⟩
  have C (s : Finset ℤ) D (v : ℤ → ℝ) : (∃! t, Compatible s D v t) ↔ ∀ i ∈ s, D i :=
    ⟨fun ⟨t, _, h⟩ k hk => by_contra fun hn => one_ne_zero ((h 1 (A s D v ⟨k, hk, hn⟩ 1)).trans (h 0 (A s D v ⟨k, hk, hn⟩ 0)).symm),
     fun h => ⟨_, ⟨v, by simp, rfl⟩, fun _ ⟨g, hg, e⟩ => e ▸ sum_congr rfl fun i hi => hg i hi (h i hi)⟩⟩
  have G (i : ℤ) : gammaDom i ↔ 0 < i := ⟨fun h => by_contra fun e => h (-i).toNat (by exact_mod_cast (show i = -((-i).toNat : ℤ) by omega)),
    fun h n => by have : (0 : ℝ) < i := by exact_mod_cast h
                  linarith [n.cast_nonneg (α := ℝ)]⟩
  refine ⟨C, A, fun a b f _ => ?_, fun a b q k _ hn => ?_⟩
  · have H : (∀ i ∈ Icc a b, 0 < i) ↔ b < a ∨ 0 < a := ⟨fun h => by_contra fun e => by have := h a (mem_Icc.2 ⟨le_rfl, by omega⟩); omega, fun h i hi => by simp at hi; omega⟩
    simp only [C, G, ← H]
    exact ⟨trivial, ⟨fun h i hi => (h i hi).1, fun h i hi => ⟨h i hi, Real.Gamma_pos_of_pos (by exact_mod_cast h i hi)⟩⟩, trivial, trivial⟩
  refine ⟨fun x => (1 - ∏ y ∈ q, (x - y) / (k - y)) ^ 2, by fun_prop, fun x hx => ?_, fun x => sq_nonneg _, ?_⟩
  · simp [prod_eq_zero hx]
  · beta_reduce; rw [prod_eq_one fun y hy => div_self (sub_ne_zero.2 fun e : (k : ℝ) = y => hn (e ▸ hy))]; simp
