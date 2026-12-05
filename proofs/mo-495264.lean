import OMAStatements.S_mo_495264
import Mathlib
open OMA.S_mo_495264
namespace OMAAux_S_mo_495264

theorem main_aux :
    ∀ (A : Type) (mem : A → A → Prop),
      ((∀ φ, Schema mem (1 - 1) φ) → ∀ a b : A, a = b) ∧
      ((∀ a, ∃ y, ¬ mem y a) → (∀ n, 1 ≤ n → ∀ φ, Schema mem n φ) →
        ∀ a b : A, (∃ p, 1 ≤ p ∧ Cyc mem a p) → (∃ q, 1 ≤ q ∧ Cyc mem b q) → a = b)  := by
  intro A mem
  refine ⟨?_, ?_⟩
  · intro h a b
    exact h (fun y c => mem y c) (fun c _ => ⟨fun _ => c, rfl, rfl, fun i hi => absurd hi (by omega)⟩) a b
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  · intro _ h a b ⟨p, hp, hcp⟩ ⟨q, hq, hcq⟩
    have ext : ∀ (c : A) (m k : ℕ), 1 ≤ m → OMA.S_mo_495264.Cyc mem c m →
        OMA.S_mo_495264.Cyc mem c (m * k) := by
      intro c m k hm ⟨x, h0, hmx, hs⟩
      refine ⟨fun i => x (i % m), by simpa using h0, by simpa [Nat.mul_mod_right] using h0.trans (by rfl), ?_⟩
      intro i _
      have hj : i % m < m := Nat.mod_lt _ (by omega)
      have h1 : (i + 1) % m = (i % m + 1) % m := (Nat.mod_add_mod i m 1).symm
      show mem (x (i % m)) (x ((i + 1) % m))
      rcases Nat.lt_or_ge (i % m + 1) m with hlt | hge
      · rw [h1, Nat.mod_eq_of_lt hlt]
        exact hs _ hj
      · have he : i % m + 1 = m := by omega
        rw [h1, he, Nat.mod_self, h0, ← hmx]
        have := hs _ hj
        rwa [he] at this
    have hn : 1 ≤ p * q := Nat.mul_pos hp hq
    have ha : OMA.S_mo_495264.Cyc mem a (p * q) := ext a p q hp hcp
    have hb : OMA.S_mo_495264.Cyc mem b (p * q) := by
      rw [Nat.mul_comm]
      exact ext b q p hq hcq
    classical
    have key := h (p * q) hn
      (fun y c => if OMA.S_mo_495264.Cyc mem c (p * q) then mem y c else ¬ mem y c)
    refine key ?_ a b (fun y => by simp only [if_pos ha]) (fun y => by simp only [if_pos hb])
    intro c hc
    by_contra hcon
    have := hc c
    simp only [if_neg hcon] at this
    exact iff_not_self this
end OMAAux_S_mo_495264

theorem OMA.solution : type_of% @OMA.S_mo_495264.main := by exact @OMAAux_S_mo_495264.main_aux
