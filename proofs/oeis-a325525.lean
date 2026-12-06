import OMAStatements.S_oeis_a325525

open OMA.S_oeis_a325525

private lemma si (n : ℕ) : selected n ↔ 0 < n ∧ ¬ (3 ∣ n ∧ selected (n / 3)) ∧ ¬ (4 ∣ n ∧ selected (n / 4)) := by
  rw [selected]; by_cases h : 0 < n <;> simp [h]

private lemma so {n : ℕ} (h3 : n % 3 ≠ 0) (h4 : n % 4 ≠ 0) (h0 : 0 < n) : selected n :=
  (si n).2 ⟨h0, fun ⟨h, _⟩ => by omega, fun ⟨h, _⟩ => by omega⟩

private def C (z : ℕ) : Prop :=
  (z % 3 = 0 ∧ (z / 3) % 3 ≠ 0 ∧ (z / 3) % 4 ≠ 0) ∨ (z % 4 = 0 ∧ (z / 4) % 3 ≠ 0 ∧ (z / 4) % 4 ≠ 0)

private instance (z : ℕ) : Decidable (C z) := by unfold C; infer_instance

private lemma nso {z : ℕ} (h : C z) (h0 : 0 < z) : ¬ selected z := by
  rw [si]; rintro ⟨-, h3, h4⟩
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> [exact h3 ⟨by omega, so b c (by omega)⟩; exact h4 ⟨by omega, so b c (by omega)⟩]

set_option maxRecDepth 100000 in
private lemma w9 (x : ℕ) : ∃ d, 1 ≤ d ∧ d ≤ 9 ∧ C (x + d) := by
  have h : ∀ r : ℕ, r < 144 → ∃ d, d < 10 ∧ 1 ≤ d ∧ C (r + d) := by decide
  obtain ⟨d, hd2, hd1, hC⟩ := h (x % 144) (Nat.mod_lt _ (by omega))
  exact ⟨d, hd1, by omega, by unfold C at hC ⊢; omega⟩

set_option maxRecDepth 100000 in
private lemma w8 (x : ℕ) : (∃ d, 1 ≤ d ∧ d ≤ 7 ∧ C (x + d)) ∨ (x % 3 ≠ 0 ∧ x % 4 ≠ 0) ∨ ((x + 8) % 3 ≠ 0 ∧ (x + 8) % 4 ≠ 0) := by
  have h : ∀ r : ℕ, r < 144 → (∃ d, d < 8 ∧ 1 ≤ d ∧ C (r + d)) ∨ ((r % 3 ≠ 0 ∧ r % 4 ≠ 0) ∨ ((r + 8) % 3 ≠ 0 ∧ (r + 8) % 4 ≠ 0)) := by decide
  rcases h (x % 144) (Nat.mod_lt _ (by omega)) with ⟨d, hd2, hd1, hC⟩ | h2
  · exact Or.inl ⟨d, hd1, by omega, by unfold C at hC ⊢; omega⟩
  · right; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a325525.main := fun x y ⟨hxy, hx, hy, hz⟩ =>
  ⟨by omega, by_contra fun _ => by obtain ⟨d, h1, h4, hC⟩ := w9 x; exact hz (x + d) (by omega) (by omega) ⟨by omega, nso hC (by omega)⟩,
    fun h8 => by rcases w8 x with ⟨d, h1, h7, hC⟩ | h | h
                 · exact hz (x + d) (by omega) (by omega) ⟨by omega, nso hC (by omega)⟩
                 · exact hx.2 (so h.1 h.2 hx.1)
                 · have hyx : y = x + 8 := by omega
                   subst hyx
                   exact hy.2 (so h.1 h.2 hy.1)⟩
