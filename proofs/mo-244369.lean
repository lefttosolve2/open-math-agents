import Mathlib
import OMAStatements.S_mo_244369



/-!

Source: https://mathoverflow.net/questions/244369
Credit: @Venkat-RJ

For each pair of exponents, the question asks for a fixed finite field and
a family of linear codes of constant positive dimension-to-length ratio.
The length tends to infinity along the family. We use coordinate-permutation
automorphisms and interpret the displayed bounds as big O and big Omega.
The source writes an upper bound for distance. It gives no strict upper
bound below one for the rate. This statement therefore includes rate one.
The possible requirement of an interior rate changes the answer and is
discussed separately in the linked research note.
-/
open Filter Finset
open scoped Topology

namespace OMA.S_mo_244369

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private def unitWord {n : ℕ} (i : Fin n) : Word (ZMod 2) n :=
  fun j => if j = i then 1 else 0

private lemma unitWord_support {n : ℕ} (i : Fin n) : support (unitWord i) = {i} := by
  classical
  ext j
  by_cases h : j = i <;> simp [support, unitWord, h]

private lemma nonzero_minimum {n : ℕ} (hn : 0 < n) :
    minimum (⊤ : Code (ZMod 2) n) 1 := by
  classical
  let i : Fin n := ⟨0, hn⟩
  refine ⟨⟨unitWord i, Submodule.mem_top, ?_, ?_⟩, ?_⟩
  · intro h
    have he := congrFun h i
    simp [unitWord] at he
  · simp [weight, unitWord_support]
  · intro w _ hw
    change 0 < (support w).card
    apply Finset.card_pos.mpr
    by_contra h
    apply hw
    funext j
    by_contra hj
    exact h ⟨j, by simpa [support] using hj⟩

private lemma weight_one_bound (n : ℕ) :
    multiplicity (⊤ : Code (ZMod 2) n) 1 ≤ n := by
  classical
  unfold multiplicity
  calc
    _ ≤ (Set.range (@unitWord n)).ncard := by
      refine Set.ncard_le_ncard ?_ (Set.finite_range _)
      intro w hw
      have hweight : (support w).card = 1 := hw.2
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hweight
      refine ⟨i, ?_⟩
      funext j
      by_cases hji : j = i
      · subst j
        have hwi : w i ≠ 0 := by
          have hm : i ∈ support w := by rw [hi]; simp
          simpa [support] using hm
        have hval := ZMod.val_lt (w i)
        have hne : (w i).val ≠ 0 := fun h => hwi ((ZMod.val_eq_zero _).mp h)
        have h1 := (ZMod.val_eq_one (by decide : 1 < 2) (w i)).mp (by omega)
        simp [unitWord, h1]
      · have hm : j ∉ support w := by rw [hi]; simpa using hji
        have hwj : w j = 0 := by simpa [support] using hm
        simp [unitWord, hji, hwj]
    _ = n := by
      have hi : Function.Injective (@unitWord n) := by
        intro i j hij
        have he := congrArg support hij
        simpa only [unitWord_support, Finset.singleton_inj] using he
      rw [Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma all_symmetries (n : ℕ) :
    symmetries (⊤ : Code (ZMod 2) n) = n.factorial := by
  have h : {σ : Equiv.Perm (Fin n) | ∀ w : Word (ZMod 2) n,
      w ∈ (⊤ : Code (ZMod 2) n) ↔ w ∘ σ ∈ (⊤ : Code (ZMod 2) n)} = Set.univ := by
    ext σ
    simp
  rw [symmetries, h, Set.ncard_univ, Nat.card_perm]
  simp

theorem solution_proof : ∀ α β : ℝ, 0 < β → β < α → α < 1 →
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (length : ℕ → ℕ)
      (C : ∀ t, Code F (length t)) (d : ℕ → ℕ), admissible length C d α β := by
  intro α β hβ hβα _hα
  classical
  let F := ZMod 2
  let length : ℕ → ℕ := fun t => t + 1
  refine ⟨F, inferInstance, inferInstance, length, fun _ => ⊤, fun _ => 1, ?_⟩
  have hlength : Tendsto length atTop atTop := tendsto_add_atTop_nat 1
  refine ⟨hlength, 1, 1, 1, 1, by norm_num, le_rfl,
      by norm_num, by norm_num, by norm_num, ?_⟩
  have hl : Tendsto (fun t : ℕ => (length t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hlength
  have hlog : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ Real.log 2 * ‖x ^ β‖ :=
    (isLittleO_log_rpow_atTop hβ).def (Real.log_pos (by norm_num))
  filter_upwards [hl.eventually hlog] with t ht
  simp only [one_mul, Nat.cast_one]
  have hnNat : 0 < length t := by simp [length]
  have hn : (0 : ℝ) < length t := by exact_mod_cast hnNat
  have hn1 : (1 : ℝ) ≤ length t := Nat.one_le_cast.mpr hnNat
  refine ⟨?_, nonzero_minimum hnNat, ?_, ?_, ?_⟩
  · simp [finrank_top]
  · change (1 : ℝ) ≤ (length t : ℝ) ^ α
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hn1 (hβ.trans hβα).le
  · have hb : (length t : ℝ) ≤ (2 : ℝ) ^ ((length t : ℝ) ^ β) := by
      apply (Real.log_le_log_iff hn (Real.rpow_pos_of_pos (by norm_num) _)).mp
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
        (Real.rpow_nonneg hn.le β)] at ht
      exact (le_abs_self _).trans ht
    exact (Nat.cast_le.mpr (weight_one_bound (length t))).trans hb
  · rw [all_symmetries]
    exact_mod_cast Nat.factorial_le (Nat.sub_le _ _)

end OMA.S_mo_244369

open OMA.S_mo_244369 in
theorem OMA.solution : type_of% @OMA.S_mo_244369.main := by
  exact solution_proof
