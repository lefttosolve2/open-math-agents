import OMAStatements.S_mo_219521
import Mathlib

open OMA.S_mo_219521

lemma db_congr_aux (n : ℕ) (b c : ℕ → Bool) (h : ∀ k < 2 ^ n, b k = c k) :
    IsDeBruijn n b ↔ IsDeBruijn n c := by
  unfold IsDeBruijn
  have : (fun i : Fin (2 ^ n) => fun j : Fin n => b ((i.val + j.val) % 2 ^ n)) =
      (fun i : Fin (2 ^ n) => fun j : Fin n => c ((i.val + j.val) % 2 ^ n)) := by
    funext i j
    exact h _ (Nat.mod_lt _ (by positivity))
  rw [this]

def ext8_aux (c : Fin 8 → Bool) : ℕ → Bool := fun k => if h : k < 8 then c ⟨k, h⟩ else false

lemma fin8_aux : ∀ c : Fin 8 → Bool,
    ¬ (IsDeBruijn 1 (ext8_aux c) ∧ IsDeBruijn 2 (ext8_aux c) ∧ IsDeBruijn 3 (ext8_aux c)) := by
  unfold IsDeBruijn ext8_aux
  decide +kernel

def w16_aux : ℕ → Bool := fun k =>
  [false, true, true, false, false, false, false, true,
    false, false, true, true, true, true, false, true].getD k false

theorem OMA.solution : type_of% @OMA.S_mo_219521.main := by
  refine ⟨?_, ⟨w16_aux, ?_⟩⟩
  · rintro ⟨b, h1, h2, h3⟩
    let c : Fin 8 → Bool := fun i => b i
    have hb : ∀ n ≤ 3, ∀ k < 2 ^ n, b k = ext8_aux c k := by
      intro n hn k hk
      have : k < 8 := lt_of_lt_of_le hk (by
        calc 2 ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hn
          _ = 8 := by norm_num)
      simp [ext8_aux, this, c]
    exact fin8_aux c ⟨(db_congr_aux 1 _ _ (hb 1 (by norm_num))).1 h1,
      (db_congr_aux 2 _ _ (hb 2 (by norm_num))).1 h2,
      (db_congr_aux 3 _ _ (hb 3 (by norm_num))).1 h3⟩
  · unfold IsDeBruijn w16_aux
    decide +kernel
