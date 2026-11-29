import OMAStatements.S_mo_312612
import Mathlib

open OMA.S_mo_312612

/-- Size of the product covering: `1, 2, 3, 6, 9, 18, ...`. -/
def OMA.f312612 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => 3 * OMA.f312612 n

theorem OMA.base312612 : ∀ a : ZMod 3, ∃ s ∈ ({0, 1} : Finset (ZMod 3)), a - s = 0 ∨ a - s = 1 := by
  decide

theorem OMA.pair312612 : ∀ a b : ZMod 3, ∃ s ∈ ({0, 1, 2} : Finset (ZMod 3)),
    (a - s = 0 ∨ a - s = 1) ∧ (b - s = 0 ∨ b - s = 1) := by
  decide

theorem OMA.cov312612 : ∀ n : ℕ, ∃ T : Finset (Fin n → ZMod 3), Covers n T ∧ T.card ≤ OMA.f312612 n
  | 0 => ⟨{fun i => i.elim0}, fun x => ⟨fun i => i.elim0, by simp, fun i => i.elim0⟩, by
      simp [OMA.f312612]⟩
  | 1 => by
    refine ⟨(({0, 1} : Finset (ZMod 3))).image fun s => fun _ : Fin 1 => s, ?_, ?_⟩
    · intro x
      obtain ⟨s, hs, h⟩ := OMA.base312612 (x 0)
      refine ⟨fun _ => s, Finset.mem_image_of_mem _ hs, ?_⟩
      intro i
      rw [Subsingleton.elim i 0]
      exact h
    · exact (Finset.card_image_le).trans (by decide)
  | n + 2 => by
    obtain ⟨T, hT, hc⟩ := OMA.cov312612 n
    refine ⟨((({0, 1, 2} : Finset (ZMod 3))) ×ˢ T).image
      (fun p => Fin.cons p.1 (Fin.cons p.1 p.2)), ?_, ?_⟩
    · intro x
      obtain ⟨t, ht, h⟩ := hT (fun i => x i.succ.succ)
      obtain ⟨s, hs, h0, h1⟩ := OMA.pair312612 (x 0) (x 1)
      refine ⟨Fin.cons s (Fin.cons s t),
        Finset.mem_image.mpr ⟨(s, t), Finset.mem_product.mpr ⟨hs, ht⟩, rfl⟩, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using h0
      · refine Fin.cases ?_ (fun k => ?_) j
        · simpa using h1
        · simpa using h k
    · refine (Finset.card_image_le).trans ?_
      rw [Finset.card_product]
      have : ({0, 1, 2} : Finset (ZMod 3)).card = 3 := by decide
      rw [this, OMA.f312612]
      omega

theorem OMA.num312612 : ∀ n ∈ Finset.Icc 2 20, OMA.f312612 n * 2 ^ n ≤ n * 3 ^ n := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_312612.main := by
  intro n hn
  obtain ⟨T, hT, hc⟩ := OMA.cov312612 n
  refine ⟨T, hT, ?_⟩
  have h1 := OMA.num312612 n hn
  have h2 : (T.card : ℝ) * 2 ^ n ≤ n * 3 ^ n := by
    have : T.card * 2 ^ n ≤ n * 3 ^ n := le_trans (Nat.mul_le_mul_right _ hc) h1
    exact_mod_cast this
  have h3 : (n : ℝ) * (3 / 2 : ℝ) ^ n = n * 3 ^ n / 2 ^ n := by
    rw [div_pow]
    ring
  rw [h3, le_div_iff₀ (by positivity)]
  exact h2
