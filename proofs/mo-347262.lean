import OMAStatements.S_mo_347262
import Mathlib

namespace MO347262Proof

open OMA.S_mo_347262

private lemma generators_card (M : ℕ) : (generators M).card = M + 1 := by
  unfold generators
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range (M + 1)
  · intro i j hij
    exact congrArg Prod.fst hij

private lemma mem_generators_imp_atom (M : ℕ) (x : Triple) (hx : x ∈ generators M) :
    Atom M x := by
  unfold generators at hx
  rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
  rw [Finset.mem_range] at hi
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_347262.Balanced
    dsimp
    omega
  · intro h0
    have h3 : (1 : ℕ) = 0 := congrArg (fun t : Triple => t.2.2) h0
    omega
  · rintro ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ hu hv huv
    unfold OMA.S_mo_347262.Balanced at hu hv
    dsimp at hu hv
    have h3 : u3 + v3 = 1 := congrArg (fun t : Triple => t.2.2) huv
    rcases (by omega : u3 = 0 ∨ v3 = 0) with hu3 | hv3
    · left
      subst hu3
      have hu1 : u1 = 0 := by omega
      have hu2 : u2 = 0 := by omega
      subst hu1; subst hu2
      rfl
    · right
      subst hv3
      have hv1 : v1 = 0 := by omega
      have hv2 : v2 = 0 := by omega
      subst hv1; subst hv2
      rfl

private lemma atom_imp_mem_generators (M : ℕ) (x : Triple) (hx : Atom M x) :
    x ∈ generators M := by
  rcases x with ⟨a, b, c⟩
  rcases hx with ⟨hbal, hne, hmin⟩
  unfold OMA.S_mo_347262.Balanced at hbal
  dsimp at hbal
  by_cases hc0 : c = 0
  · subst hc0
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    exact False.elim (hne rfl)
  · by_cases hc1 : c = 1
    · subst hc1
      unfold generators
      rw [Finset.mem_image]
      refine ⟨a, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · apply Prod.ext
        · rfl
        · apply Prod.ext
          · dsimp; omega
          · rfl
    · have hc2 : 2 ≤ c := by omega
      have hMc : M + M * (c - 1) = M * c := by
        have h1 : 1 + (c - 1) = c := by omega
        calc
          M + M * (c - 1) = M * 1 + M * (c - 1) := by ring
          _ = M * (1 + (c - 1)) := by ring
          _ = M * c := by rw [h1]
      let a1 : ℕ := min a M
      let b1 : ℕ := M - a1
      have ha1_le_a : a1 ≤ a := Nat.min_le_left a M
      have ha1_le_M : a1 ≤ M := Nat.min_le_right a M
      have hb1_le_b : b1 ≤ b := by
        change M - min a M ≤ b
        rcases le_total a M with hle | hle
        · rw [min_eq_left hle]
          omega
        · rw [min_eq_right hle]
          omega
      let u : Triple := (a1, b1, 1)
      let v : Triple := (a - a1, b - b1, c - 1)
      have hu : OMA.S_mo_347262.Balanced M u := by
        unfold OMA.S_mo_347262.Balanced
        dsimp [u, b1]
        omega
      have hv : OMA.S_mo_347262.Balanced M v := by
        unfold OMA.S_mo_347262.Balanced
        dsimp [v, b1]
        omega
      have huv : u + v = (a, b, c) := by
        apply Prod.ext
        · dsimp [u, v]; omega
        · apply Prod.ext
          · dsimp [u, v]; omega
          · dsimp [u, v]; omega
      rcases hmin u v hu hv huv with hu0 | hv0
      · have h3 : (1 : ℕ) = 0 := congrArg (fun t : Triple => t.2.2) hu0
        omega
      · have h3 : c - 1 = 0 := congrArg (fun t : Triple => t.2.2) hv0
        omega

end MO347262Proof

theorem OMA.solution : type_of% @OMA.S_mo_347262.main := by
  intro M
  refine ⟨?_, MO347262Proof.generators_card M⟩
  intro x
  exact ⟨MO347262Proof.atom_imp_mem_generators M x,
    MO347262Proof.mem_generators_imp_atom M x⟩
