import OMAStatements.S_mo_414650
import Mathlib

namespace OMA.P_mo_414650

open OMA.S_mo_414650

/-- Code of a ternary rational. -/
def enc3 (q : ℚ) : Fin 3 := if q = -1 then 0 else if q = 0 then 1 else 2

lemma enc3_inj {a b : ℚ} (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (h : enc3 a = enc3 b) : a = b := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | rfl | ((revert h; unfold enc3; norm_num) <;> decide)

/-- Sign that normalizes a row by its first entry. -/
def sg {n : ℕ} (A : OrthogonalTernary (n + 1)) (i : Fin (n + 1)) : ℚ :=
  if A.val i 0 = -1 then -1 else 1

lemma sg_sq {n : ℕ} (A : OrthogonalTernary (n + 1)) (i : Fin (n + 1)) :
    sg A i * sg A i = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma tern {n : ℕ} (A : OrthogonalTernary (n + 1)) (i j : Fin (n + 1)) :
    sg A i * A.val i j = -1 ∨ sg A i * A.val i j = 0 ∨ sg A i * A.val i j = 1 := by
  unfold sg
  rcases A.2.1 i 0 with h0 | h0 | h0 <;> rcases A.2.1 i j with h | h | h <;> norm_num [h0, h]

lemma first01 {n : ℕ} (A : OrthogonalTernary (n + 1)) (i : Fin (n + 1)) :
    sg A i * A.val i 0 = 0 ∨ sg A i * A.val i 0 = 1 := by
  unfold sg
  rcases A.2.1 i 0 with h0 | h0 | h0 <;> norm_num [h0]

/-- The code of a matrix. -/
def code {n : ℕ} (A : OrthogonalTernary (n + 1)) :
    Fin (n + 1) → Fin 2 × (Fin n → Fin 3) := fun i =>
  (if sg A i * A.val i 0 = 1 then 1 else 0, fun j => enc3 (sg A i * A.val i j.succ))

lemma code_eq {n : ℕ} {A B : OrthogonalTernary (n + 1)} (h : code A = code B) :
    ∀ i j, sg A i * A.val i j = sg B i * B.val i j := by
  intro i j
  have hi := congrFun h i
  simp only [code, Prod.mk.injEq] at hi
  obtain ⟨h1, h2⟩ := hi
  refine Fin.cases ?_ (fun j' => ?_) j
  · rcases first01 A i with ha | ha <;> rcases first01 B i with hb | hb
    · rw [ha, hb]
    · rw [ha, hb] at h1; simp at h1
    · rw [ha, hb] at h1; simp at h1
    · rw [ha, hb]
  · exact enc3_inj (tern A i _) (tern B i _) (congrFun h2 j')

end OMA.P_mo_414650

open OMA.P_mo_414650 in
theorem OMA.solution : type_of% @OMA.S_mo_414650.main := by
  intro n
  let f : Quot (@OMA.S_mo_414650.SignedPermutation (n + 1)) →
      (Fin (n + 1) → Fin 2 × (Fin n → Fin 3)) := fun c => code c.out
  have hf : Function.Injective f := by
    intro c d hcd
    have h := code_eq hcd
    rw [← Quot.out_eq c, ← Quot.out_eq d]
    apply Quot.sound
    refine ⟨Equiv.refl _, Equiv.refl _, fun i => sg c.out i * sg d.out i, fun _ => 1,
      fun i => ?_, fun _ => Or.inl rfl, fun i j => ?_⟩
    · dsimp only
      unfold sg
      split_ifs <;> norm_num
    · have h1 := h i j
      have h2 := sg_sq d.out i
      simp only [Equiv.refl_apply, mul_one]
      calc d.out.val i j = sg d.out i * (sg d.out i * d.out.val i j) := by
            rw [← mul_assoc, h2, one_mul]
        _ = sg d.out i * (sg c.out i * c.out.val i j) := by rw [h1]
        _ = sg c.out i * sg d.out i * c.out.val i j := by ring
  have := Nat.card_le_card_of_injective f hf
  refine this.trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  ring
