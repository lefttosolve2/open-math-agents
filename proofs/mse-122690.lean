import OMAStatements.S_mse_122690
import Mathlib

namespace OMA.Mse122690proof
open OMA.S_mse_122690 Classical

theorem getW (L : Bits → Prop) (P : Polynomial ℕ) (A : Bool → Bits → Bits → Bool)
    (h1 : verifies L P (A true)) (h2 : verifies (fun x => ¬ L x) P (A false)) (x : Bits) :
    ∃ u : Bits, u.length ≤ P.eval x.length ∧ A (decide (L x)) x u = true := by
  by_cases hL : L x
  · obtain ⟨w, hw, hv⟩ := (h1 x).1 hL
    exact ⟨w, hw, by simpa [hL] using hv⟩
  · obtain ⟨w, hw, hv⟩ := (h2 x).1 hL
    exact ⟨w, hw, by simpa [hL] using hv⟩

theorem useW (L : Bits → Prop) (P : Polynomial ℕ) (A : Bool → Bits → Bits → Bool)
    (h1 : verifies L P (A true)) (h2 : verifies (fun x => ¬ L x) P (A false)) (x : Bits)
    (a : Bool) (u : Bits) (hu : u.length ≤ P.eval x.length) (hA : A a x u = true) :
    (L x ↔ a = true) := by
  cases a
  · have h : ¬ L x := (h2 x).2 ⟨u, hu, hA⟩
    simp [h]
  · have h : L x := (h1 x).2 ⟨u, hu, hA⟩
    simp [h]

theorem thm : type_of% @OMA.S_mse_122690.main := by
  intro L M P Q A B h1 h2 h3 h4 x answer
  constructor
  · intro h
    obtain ⟨u, hu, hA⟩ := getW L P A h1 h2 x
    obtain ⟨v, hv, hB⟩ := getW M Q B h3 h4 x
    refine ⟨u, v, decide (L x), decide (M x), hu, hv, ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_C]
      omega
    · simp only [combine, hA, hB, Bool.and_true]
      clear h1 h2 h3 h4 hA hB hu hv
      cases answer <;> by_cases hL : L x <;> by_cases hM : M x <;> simp_all
  · rintro ⟨u, v, a, b, hu, hv, -, hc⟩
    simp only [combine, Bool.and_eq_true] at hc
    obtain ⟨⟨hab, hA⟩, hB⟩ := hc
    have eL := useW L P A h1 h2 x a u hu hA
    have eM := useW M Q B h3 h4 x b v hv hB
    clear h1 h2 h3 h4 hA hB hu hv
    cases answer <;> cases a <;> cases b <;> simp_all

end OMA.Mse122690proof

theorem OMA.solution : type_of% @OMA.S_mse_122690.main := OMA.Mse122690proof.thm
