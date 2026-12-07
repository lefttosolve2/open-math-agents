import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H2_R1
open Finset

/-!
# Proof of `LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H2.R1.H1`

Proves both the rational-time `UnitAddCircle` distance lower bound from modular residues and the
combinatorial speed bounds (`8 ≤ w 6`, `∑ i, w i ≤ 28^6`, `3 * w j < 7 * w i`).
-/

theorem OMA.solution :
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H2_R1.H1 := by
  constructor
  · intro w a q hq hmod
    refine ⟨(a : ℝ) / (q : ℝ), by positivity, fun i => ?_⟩
    obtain ⟨hlo, hhi⟩ := hmod i
    let k : ℕ := (a * w i) / q
    let r : ℕ := (a * w i) % q
    have hdiv : q * k + r = a * w i := Nat.div_add_mod (a * w i) q
    have hdivR : (q : ℝ) * (k : ℝ) + (r : ℝ) = (a : ℝ) * (w i : ℝ) := mod_cast hdiv
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
    have hx : ((a : ℝ) / (q : ℝ)) * (w i : ℝ) = ((k : ℤ) : ℝ) + (r : ℝ) / (q : ℝ) := by
      have h1 : (((a : ℝ) / (q : ℝ)) * (w i : ℝ)) * (q : ℝ) = (a : ℝ) * (w i : ℝ) := by
        rw [mul_right_comm, div_mul_cancel₀ _ hqR.ne']
      have h2 : (((k : ℤ) : ℝ) + (r : ℝ) / (q : ℝ)) * (q : ℝ) = (q : ℝ) * (k : ℝ) + (r : ℝ) := by
        rw [add_mul, div_mul_cancel₀ _ hqR.ne', Int.cast_natCast, mul_comm]
      exact mul_right_cancel₀ hqR.ne' (by rw [h1, h2, hdivR])
    have hloR : (q : ℝ) ≤ 8 * (r : ℝ) := mod_cast hlo
    have hhiR : 8 * (r : ℝ) ≤ 7 * (q : ℝ) := mod_cast hhi
    have hcast : (1 : ℝ) / ((7 + 1 : ℕ) : ℝ) = 1 / 8 := by norm_num
    rw [hcast, ge_iff_le, dist_zero_right, UnitAddCircle.norm_eq]
    set m : ℤ := round (((a : ℝ) / (q : ℝ)) * (w i : ℝ))
    rcases le_or_gt m (k : ℤ) with hmk | hkm
    · have hmkR : (m : ℝ) ≤ ((k : ℤ) : ℝ) := Int.cast_le.2 hmk
      have hr1 : (1 : ℝ) / 8 ≤ (r : ℝ) / (q : ℝ) :=
        (div_le_div_iff₀ (by norm_num) hqR).2 (by linarith)
      have hle : (1 : ℝ) / 8 ≤ ((a : ℝ) / (q : ℝ)) * (w i : ℝ) - (m : ℝ) := by
        rw [hx]
        linarith
      exact hle.trans (le_abs_self _)
    · have hkm1 : (k : ℤ) + 1 ≤ m := Int.add_one_le_iff.2 hkm
      have hkmR : ((k : ℤ) : ℝ) + 1 ≤ (m : ℝ) := mod_cast hkm1
      have hr2 : (r : ℝ) / (q : ℝ) ≤ 7 / 8 :=
        (div_le_div_iff₀ hqR (by norm_num)).2 (by linarith)
      have hle : (1 : ℝ) / 8 ≤ -(((a : ℝ) / (q : ℝ)) * (w i : ℝ) - (m : ℝ)) := by
        rw [hx]
        linarith
      exact hle.trans (neg_le_abs _)
  · intro w hpos hmono hdiv hlac hsum
    have hw6 : 8 ≤ w 6 := by
      obtain ⟨i, hi⟩ := hdiv 8 (by decide) (by decide)
      have h8wi : 8 ≤ w i := Nat.le_of_dvd (hpos i) hi
      have h6val : (6 : Fin 7).1 = 6 := rfl
      have hi7 : i.1 < 7 := i.isLt
      have hle6 : i ≤ 6 := Fin.le_def.2 (by omega)
      exact le_trans h8wi (hmono.monotone hle6)
    have hsing : (∑ i : Fin 7, w i) ≤ 28 ^ 6 := by
      let f : Fin 7 → Finset (Fin 7) := fun i => {i}
      have hf_inj : Set.InjOn f ((univ : Finset (Fin 7)) : Set (Fin 7)) :=
        fun _ _ _ _ hij => singleton_injective hij
      have hsub : univ.image f ⊆ (univ : Finset (Fin 7)).powerset.erase ∅ := by
        intro S hS
        obtain ⟨i, _, rfl⟩ := mem_image.1 hS
        exact mem_erase.2
          ⟨singleton_ne_empty i, mem_powerset.2 (subset_univ _)⟩
      have hsum_eq : (∑ i : Fin 7, w i) = ∑ S ∈ univ.image f, S.gcd w := by
        rw [sum_image hf_inj]
        refine sum_congr rfl (fun i _ => ?_)
        dsimp only [f]
        rw [gcd_singleton, normalize_eq]
      have hle := sum_le_sum_of_subset (f := fun S : Finset (Fin 7) => S.gcd w) hsub
      have h28 : Nat.choose 8 2 = 28 := by decide
      rw [h28] at hsum
      exact hsum_eq ▸ le_trans hle hsum
    have hlac' : ∃ i j : Fin 7, i.1 + 1 = j.1 ∧ j.1 + 1 < 7 ∧ 3 * w j < 7 * w i := by
      obtain ⟨i, j, h1, h2, h3⟩ := hlac
      exact ⟨i, j, h1, h2, by omega⟩
    exact ⟨hw6, hsing, hlac'⟩
