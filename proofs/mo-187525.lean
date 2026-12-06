import OMAStatements.S_mo_187525
import Mathlib

/-!
# Proof of MathOverflow 187525 (Monochromatic host obstruction at T = 1)

Proves `OMA.S_mo_187525.main`: for `T = 1` and `m = 1`, any universal host must satisfy
`k = 1 ^ d = 1`, hence be monochromatic (`HasMonochromaticPartition A 1`), yet both
`1 × 1` constant matrices `false` and `true` satisfy `HasMonochromaticPartition · 1` and
cannot both occur in `A`.
-/

namespace OMA.P_mo_187525

open OMA.S_mo_187525

private lemma one_by_one_partition (b : Bool) :
    HasMonochromaticPartition (fun _ _ : Fin 1 => b) 1 := by
  refine ⟨fun _ => {0}, fun _ => {0}, fun _ => b, ?_, ?_, ?_⟩
  · intro r
    exact ⟨Finset.singleton_nonempty 0, Finset.singleton_nonempty 0⟩
  · intro i j
    refine ⟨0, ⟨by simp [Fin.eq_zero i], by simp [Fin.eq_zero j]⟩, ?_⟩
    intro r _
    exact Fin.eq_zero r
  · intro _ _ _ _ _
    rfl

private lemma main_proof :
    ¬ ∀ T : ℕ, 0 < T → ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ m : ℕ, 0 < m → HasUniversalHost T m c d := by
  intro h
  rcases h 1 one_pos with ⟨c, d, _, _, hm⟩
  rcases hm 1 one_pos with ⟨A, k, hk_eq, ⟨rows, cols, color, _, huniq, hcol⟩, hocc⟩
  have hk1 : k = 1 := by
    have h1 : (k : ℝ) = 1 := by
      rw [hk_eq, Nat.cast_one]
      exact Real.one_rpow d
    exact_mod_cast h1
  subst hk1
  have hconst : ∀ i j, A i j = color 0 := by
    intro i j
    rcases huniq i j with ⟨r, hr, _⟩
    rw [hcol r i j hr.1 hr.2, Fin.eq_zero r]
  have hocc_f : Occurs (fun _ _ : Fin 1 => false) A :=
    hocc (fun _ _ => false) (one_by_one_partition false)
  have hocc_t : Occurs (fun _ _ : Fin 1 => true) A :=
    hocc (fun _ _ => true) (one_by_one_partition true)
  rcases hocc_f with ⟨rf, cf, _, _, hf⟩
  rcases hocc_t with ⟨rt, ct, _, _, ht⟩
  have h1 := hf 0 0
  have h2 := ht 0 0
  rw [hconst] at h1 h2
  rw [h1] at h2
  cases h2

end OMA.P_mo_187525

/-- Affirmative proof of `OMA.S_mo_187525.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_187525.main := OMA.P_mo_187525.main_proof
