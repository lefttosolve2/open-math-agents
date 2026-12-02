import OMAStatements.S_mo_312612
import Mathlib

namespace OMA.W217_312612

open OMA.S_mo_312612

lemma pair_choice : ∀ a b : ZMod 3, ∃ u : ZMod 3,
    (a - u = 0 ∨ a - u = 1) ∧ (b - -u = 0 ∨ b - -u = 1) := by
  decide

lemma single_choice : ∀ a : ZMod 3, ∃ u ∈ ({0, 2} : Finset (ZMod 3)), a - u = 0 ∨ a - u = 1 := by
  decide

lemma step (n : ℕ) (T : Finset (Fin n → ZMod 3)) (hT : Covers n T) :
    ∃ T' : Finset (Fin (n + 2) → ZMod 3), Covers (n + 2) T' ∧ T'.card ≤ 3 * T.card := by
  refine ⟨(Finset.univ ×ˢ T).image
    (fun p : ZMod 3 × (Fin n → ZMod 3) => Fin.cons p.1 (Fin.cons (-p.1) p.2)), ?_, ?_⟩
  · intro x
    obtain ⟨t, ht, hxt⟩ := hT (fun i => x i.succ.succ)
    obtain ⟨u, hu1, hu2⟩ := pair_choice (x 0) (x 1)
    refine ⟨Fin.cons u (Fin.cons (-u) t), ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨(u, t), Finset.mem_product.2 ⟨Finset.mem_univ _, ht⟩, rfl⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hu1
      · refine Fin.cases ?_ (fun k => ?_) j
        · simpa using hu2
        · simpa using hxt k
  · calc _ ≤ (Finset.univ ×ˢ T).card := Finset.card_image_le
      _ = 3 * T.card := by rw [Finset.card_product]; simp

lemma even_cov (k : ℕ) : ∃ T : Finset (Fin (2 * k) → ZMod 3), Covers (2 * k) T ∧ T.card ≤ 3 ^ k := by
  induction k with
  | zero =>
    refine ⟨{fun _ => 0}, ?_, by simp⟩
    intro x
    exact ⟨fun _ => 0, by simp, fun i => absurd i.2 (by simp)⟩
  | succ k ih =>
    obtain ⟨T, hT, hc⟩ := ih
    obtain ⟨T', hT', hc'⟩ := step (2 * k) T hT
    refine ⟨T', hT', ?_⟩
    rw [pow_succ]; omega

lemma odd_cov (k : ℕ) : ∃ T : Finset (Fin (2 * k + 1) → ZMod 3),
    Covers (2 * k + 1) T ∧ T.card ≤ 2 * 3 ^ k := by
  induction k with
  | zero =>
    refine ⟨({0, 2} : Finset (ZMod 3)).image (fun u => fun _ => u), ?_, ?_⟩
    · intro x
      obtain ⟨u, hu, h⟩ := single_choice (x 0)
      refine ⟨fun _ => u, Finset.mem_image.2 ⟨u, hu, rfl⟩, fun i => ?_⟩
      have : i = 0 := Fin.ext (by have := i.2; simp at this ⊢)
      subst this; exact h
    · calc _ ≤ ({0, 2} : Finset (ZMod 3)).card := Finset.card_image_le
        _ ≤ 2 := Finset.card_le_two
        _ = 2 * 3 ^ 0 := by norm_num
  | succ k ih =>
    obtain ⟨T, hT, hc⟩ := ih
    obtain ⟨T', hT', hc'⟩ := step (2 * k + 1) T hT
    refine ⟨T', hT', ?_⟩
    rw [pow_succ]; omega

end OMA.W217_312612

theorem OMA.solution : type_of% @OMA.S_mo_312612.main := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨T, hT, hc⟩ := OMA.W217_312612.even_cov k
    refine ⟨T, hT, ?_⟩
    have hc' : (T.card : ℝ) ≤ (3 : ℝ) ^ k := by exact_mod_cast hc
    refine hc'.trans ?_
    have hk1 : 1 ≤ k := by omega
    have hk2 : k ≤ 10 := by omega
    interval_cases k <;> norm_num
  · obtain ⟨T, hT, hc⟩ := OMA.W217_312612.odd_cov k
    refine ⟨T, hT, ?_⟩
    have hc' : (T.card : ℝ) ≤ 2 * (3 : ℝ) ^ k := by exact_mod_cast hc
    refine hc'.trans ?_
    have hk1 : 1 ≤ k := by omega
    have hk2 : k ≤ 9 := by omega
    interval_cases k <;> norm_num
