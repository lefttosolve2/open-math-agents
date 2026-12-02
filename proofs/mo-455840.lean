import OMAStatements.S_mo_455840
import Mathlib

/-!
Proof. Write `i = 8a + r` with `r < 8`. The window `u (i) … u (i+7)` lies inside the
third-iterate image of the two letters `u a`, `u (a+1)`, and `u (i/2)` is a letter of the
second-iterate image of `u a`. So the claim reduces to a finite statement about all pairs of
letters `(u a, u (a+1))`, `(u c, u (c+1))` and offsets `r, r' < 8`, checked by `decide`.
-/

namespace OMA.P455840

open OMA.S_mo_455840

/-- The bit `k mod 2` as an index into `Fin 2`. -/
def b (k : ℕ) : Fin 2 := if k % 2 = 0 then 0 else 1

/-- Letter `s < 16` of the third iterate of the substitution on the word `e0 e1`. -/
def L (e0 e1 : Fin 4) (s : ℕ) : Fin 4 :=
  sub (sub (sub (if s < 8 then e0 else e1) (b (s / 4))) (b (s / 2))) (b s)

lemma finite_check : ∀ e0 e1 f0 f1 : Fin 4, ∀ r r2 : Fin 8,
    (∀ m : Fin 8, L e0 e1 (r + m) = L f0 f1 (r2 + m)) →
      (r : ℕ) % 2 = (r2 : ℕ) % 2 ∧
        sub (sub e0 (b (r / 4))) (b (r / 2)) = sub (sub f0 (b (r2 / 4))) (b (r2 / 2)) := by
  decide +kernel

lemma step (u : ℕ → Fin 4) (h0 : ∀ n, u (2 * n) = sub (u n) 0)
    (h1 : ∀ n, u (2 * n + 1) = sub (u n) 1) (n t : ℕ) (ht : t < 2) :
    u (2 * n + t) = sub (u n) (b t) := by
  interval_cases t
  · simpa [b] using h0 n
  · simpa [b] using h1 n

lemma window (u : ℕ → Fin 4) (h0 : ∀ n, u (2 * n) = sub (u n) 0)
    (h1 : ∀ n, u (2 * n + 1) = sub (u n) 1) (a s : ℕ) (hs : s < 16) :
    u (8 * a + s) = L (u a) (u (a + 1)) s := by
  have e : 8 * a + s = 2 * (2 * (2 * (a + s / 8) + s / 4 % 2) + s / 2 % 2) + s % 2 := by omega
  rw [e, step u h0 h1 _ _ (Nat.mod_lt _ two_pos), step u h0 h1 _ _ (Nat.mod_lt _ two_pos),
    step u h0 h1 _ _ (Nat.mod_lt _ two_pos)]
  have hb : ∀ k, b (k % 2) = b k := fun k => by simp [b]
  rw [hb, hb, hb, L]
  congr 3
  by_cases h8 : s < 8
  · rw [if_pos h8, show s / 8 = 0 by omega, Nat.add_zero]
  · rw [if_neg h8, show s / 8 = 1 by omega]

end OMA.P455840

open OMA.P455840 in
theorem OMA.solution : type_of% @OMA.S_mo_455840.main := by
  intro u h0 h1 i j hw
  have hi : i = 8 * (i / 8) + i % 8 := by omega
  have hj : j = 8 * (j / 8) + j % 8 := by omega
  have key := finite_check (u (i / 8)) (u (i / 8 + 1)) (u (j / 8)) (u (j / 8 + 1))
    ⟨i % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨j % 8, Nat.mod_lt _ (by norm_num)⟩ (by
      intro m
      have := hw m m.2
      rw [hi, hj, add_assoc, add_assoc, window u h0 h1 _ _ (by omega),
        window u h0 h1 _ _ (by omega)] at this
      exact this)
  simp only at key
  obtain ⟨k1, k2⟩ := key
  refine ⟨by omega, ?_⟩
  have ei : i / 2 = 2 * (2 * (i / 8) + i % 8 / 4) + i % 8 / 2 % 2 := by omega
  have ej : j / 2 = 2 * (2 * (j / 8) + j % 8 / 4) + j % 8 / 2 % 2 := by omega
  rw [ei, ej, step u h0 h1 _ _ (Nat.mod_lt _ two_pos), step u h0 h1 _ _ (by omega),
    step u h0 h1 _ _ (Nat.mod_lt _ two_pos), step u h0 h1 _ _ (by omega)]
  have hb : ∀ k, b (k % 2) = b k := fun k => by simp [b]
  rw [hb, hb]
  exact k2
