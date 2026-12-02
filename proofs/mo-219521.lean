import OMAStatements.S_mo_219521
import Mathlib

open OMA.S_mo_219521

namespace OMA.X_mo_219521

private def prefix8 (f : Fin 8 → Bool) (i : ℕ) : Bool :=
  f ⟨i % 8, Nat.mod_lt _ (by decide)⟩

private theorem prefix8_spec (b : ℕ → Bool) (n : ℕ) (hn : 2 ^ n ≤ 8) :
    IsDeBruijn n (prefix8 (fun i => b i)) ↔ IsDeBruijn n b := by
  have h : (fun (i : Fin (2 ^ n)) (j : Fin n) =>
      prefix8 (fun k => b k) ((i.val + j.val) % 2 ^ n)) =
      (fun (i : Fin (2 ^ n)) (j : Fin n) => b ((i.val + j.val) % 2 ^ n)) := by
    funext i j
    simp [prefix8, Nat.mod_eq_of_lt (lt_of_lt_of_le
      (Nat.mod_lt _ (by positivity : 0 < 2 ^ n)) hn)]
  unfold IsDeBruijn
  rw [h]

private theorem excluded_prefix :
    ∀ f : Fin 8 → Bool,
      ¬ (IsDeBruijn 1 (prefix8 f) ∧ IsDeBruijn 2 (prefix8 f) ∧
        IsDeBruijn 3 (prefix8 f)) := by
  unfold IsDeBruijn
  decide +kernel

private def witness (i : ℕ) : Bool :=
  ![false, true, true, false, false, false, false, true,
    false, false, true, true, true, true, false, true]
      (⟨i % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16)

private theorem witness_spec :
    IsDeBruijn 1 witness ∧ IsDeBruijn 2 witness ∧ IsDeBruijn 4 witness := by
  unfold IsDeBruijn
  decide +kernel

end OMA.X_mo_219521

open OMA.X_mo_219521 in
theorem OMA.solution : type_of% @OMA.S_mo_219521.main := by
  constructor
  · rintro ⟨b, h1, h2, h3⟩
    exact excluded_prefix (fun i => b i)
      ⟨(prefix8_spec b 1 (by decide)).mpr h1,
        (prefix8_spec b 2 (by decide)).mpr h2,
        (prefix8_spec b 3 (by decide)).mpr h3⟩
  · exact ⟨witness, witness_spec⟩
