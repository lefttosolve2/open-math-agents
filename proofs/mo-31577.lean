import OMAStatements.S_mo_31577
import Mathlib

namespace OMA.S_mo_31577.Proof
open OMA.S_mo_31577

def ar : Fin 3 → ℕ := fun _ => 1

def col {v : ℕ} (i : Fin 3) (x : Fin v) : FO ar v := .rel i (fun _ => x)

def phi : FO ar 0 :=
  .all (.conj (.disj (col 0 0) (.disj (col 1 0) (col 2 0)))
    (.all (.disj (.neg (.edge 1 0))
      (.conj (.neg (.conj (col 0 1) (col 0 0)))
        (.conj (.neg (.conj (col 1 1) (col 1 0))) (.neg (.conj (col 2 1) (col 2 0))))))))

lemma eval_phi (G : Input) (R : (i : Fin 3) → (Fin (ar i) → Fin G.1) → Prop) :
    eval G R phi Fin.elim0 ↔ ∀ a : Fin G.1,
      (R 0 (fun _ => a) ∨ R 1 (fun _ => a) ∨ R 2 (fun _ => a)) ∧
      ∀ b : Fin G.1, ¬ G.2.Adj a b ∨
        (¬ (R 0 (fun _ => a) ∧ R 0 (fun _ => b)) ∧ ¬ (R 1 (fun _ => a) ∧ R 1 (fun _ => b)) ∧
          ¬ (R 2 (fun _ => a) ∧ R 2 (fun _ => b))) :=
  Iff.rfl

lemma inNP : InNP threeColorable := by
  refine ⟨3, ar, phi, fun G => ?_⟩
  simp only [eval_phi]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i t => c (t ⟨0, Nat.one_pos⟩) = i, fun a => ⟨?_, fun b => ?_⟩⟩
    · have h3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
      exact h3 (c a)
    · by_cases hab : G.2.Adj a b
      · right
        have hne := hc a b hab
        exact ⟨fun h => hne (h.1.trans h.2.symm), fun h => hne (h.1.trans h.2.symm),
          fun h => hne (h.1.trans h.2.symm)⟩
      · left; exact hab
  · rintro ⟨R, hR⟩
    classical
    refine ⟨fun x => if R 0 (fun _ => x) then 0 else if R 1 (fun _ => x) then 1 else 2, ?_⟩
    intro x y hxy
    obtain ⟨hx, hx'⟩ := hR x
    obtain ⟨hy, -⟩ := hR y
    rcases hx' y with h | ⟨h0, h1, h2⟩
    · exact absurd hxy h
    · beta_reduce
      split_ifs <;> simp_all

end OMA.S_mo_31577.Proof

open OMA.S_mo_31577 OMA.S_mo_31577.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_31577.main := by
  intro NC h
  have he : NC ∩ threeColorable = threeColorable := Set.inter_eq_right.2 h.1
  refine ⟨he, by rw [he]; exact inNP, ⟨threeColorable, inNP, he.le, ?_⟩, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx hx'
    exact hx'.2 hx
  · constructor
    · rintro ⟨L, -, h1, h2⟩
      rw [he] at h1
      subst h1
      ext x
      simp only [Set.mem_univ, iff_true]
      by_cases hx : x ∈ threeColorable
      · exact h.1 hx
      · have : x ∈ NC \ threeColorable := h2 ▸ hx
        exact this.1
    · intro hNC
      refine ⟨threeColorable, inNP, he, ?_⟩
      rw [hNC]
      ext x
      simp
