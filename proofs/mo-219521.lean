import OMAStatements.S_mo_219521
import Mathlib

open OMA.S_mo_219521

namespace OMA.P_mo_219521

/-- Extend a finite word by `false`. -/
def ext {m : ℕ} (x : Fin m → Bool) (k : ℕ) : Bool :=
  if h : k < m then x ⟨k, h⟩ else false

lemma congr_db (n : ℕ) (b b' : ℕ → Bool) (h : ∀ k < 2 ^ n, b k = b' k) :
    IsDeBruijn n b ↔ IsDeBruijn n b' := by
  unfold IsDeBruijn
  have e : (fun i : Fin (2 ^ n) => fun j : Fin n => b ((i.val + j.val) % 2 ^ n)) =
      (fun i : Fin (2 ^ n) => fun j : Fin n => b' ((i.val + j.val) % 2 ^ n)) := by
    funext i j
    exact h _ (Nat.mod_lt _ (by positivity))
  rw [e]

lemma no123 : ∀ x : Fin 8 → Bool,
    ¬ (IsDeBruijn 1 (ext x) ∧ IsDeBruijn 2 (ext x) ∧ IsDeBruijn 3 (ext x)) := by
  unfold IsDeBruijn ext
  decide +kernel

def w : Fin 16 → Bool :=
  ![false, true, true, false, false, false, false, true,
    false, false, true, true, true, true, false, true]

end OMA.P_mo_219521

open OMA.P_mo_219521 in
theorem OMA.solution : type_of% @OMA.S_mo_219521.main := by
  show (¬ ∃ b : ℕ → Bool, IsDeBruijn 1 b ∧ IsDeBruijn 2 b ∧ IsDeBruijn 3 b) ∧
    (∃ b : ℕ → Bool, IsDeBruijn 1 b ∧ IsDeBruijn 2 b ∧ IsDeBruijn 4 b)
  constructor
  · rintro ⟨b, h1, h2, h3⟩
    have hb : ∀ n ≤ 3, ∀ k < 2 ^ n, b k = ext (fun i : Fin 8 => b i) k := by
      intro n hn k hk
      have : k < 8 := lt_of_lt_of_le hk (by
        calc 2 ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hn
          _ = 8 := by norm_num)
      simp [ext, this]
    exact no123 (fun i : Fin 8 => b i)
      ⟨(congr_db 1 _ _ (hb 1 (by norm_num))).1 h1,
       (congr_db 2 _ _ (hb 2 (by norm_num))).1 h2,
       (congr_db 3 _ _ (hb 3 (by norm_num))).1 h3⟩
  · refine ⟨ext w, ?_, ?_, ?_⟩ <;> (unfold IsDeBruijn ext w; decide +kernel)
