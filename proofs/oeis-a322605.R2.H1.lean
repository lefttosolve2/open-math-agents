import OMAReductions.R_oeis_a322605_R2

-- Ulam lists stay strictly decreasing, and head + second has a unique representation, so
-- next always exists; next (ulamL 12) is at least 44, so the Ulam numbers below 44 are the
-- fourteen listed ones and the property for k up to 44 becomes a finite check.

namespace OMAHelp_a322605
open OMA.S_oeis_a322605 OMA.R_oeis_a322605_R2

theorem reps_top (a b : ℕ) (rest : List ℕ) (h : (a :: b :: rest).Pairwise (· > ·)) :
    reps (a :: b :: rest) (a + b) = 1 := by
  rw [List.pairwise_cons, List.pairwise_cons] at h
  obtain ⟨ha, ⟨hb, -⟩⟩ := h
  have hab : b < a := ha b (by simp)
  have hle : ∀ y ∈ a :: b :: rest, y ≤ a := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact le_rfl
    · exact (ha y hy).le
  have hle2 : ∀ y ∈ a :: b :: rest, y ≠ a → y ≤ b := by
    intro y hy hne
    rcases List.mem_cons.1 hy with rfl | hy
    · exact absurd rfl hne
    rcases List.mem_cons.1 hy with rfl | hy
    · exact le_rfl
    · exact (hb y hy).le
  unfold reps
  rw [Finset.card_eq_one]
  refine ⟨(b, a), ?_⟩
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hy⟩, hxy, hs⟩
    by_cases hya : y = a
    · subst hya; omega
    · have := hle2 y hy hya
      omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨by simp, by simp⟩, hab, by omega⟩

theorem inv (k : ℕ) : (ulamL k).Pairwise (· > ·) ∧ ∃ a b rest, ulamL k = a :: b :: rest ∧ 0 < b := by
  induction k with
  | zero => exact ⟨by decide, 2, 1, [], rfl, by norm_num⟩
  | succ k ih =>
    obtain ⟨hp, a, b, rest, he, hb⟩ := ih
    have hmem : a + b ∈ {p : ℕ | (ulamL k).headD 0 < p ∧ reps (ulamL k) p = 1} := by
      rw [he]
      exact ⟨by simp; omega, reps_top a b rest (he ▸ hp)⟩
    have hc := Nat.sInf_mem ⟨_, hmem⟩
    have hnext0 : (ulamL k).headD 0 < next (ulamL k) := hc.1
    have hh : (ulamL k).headD 0 = a := by rw [he]; rfl
    have hnext : a < next (ulamL k) := hh ▸ hnext0
    have hab : b < a := (List.pairwise_cons.1 (he ▸ hp)).1 b (by simp)
    refine ⟨?_, next (ulamL k), a, b :: rest,
      (show next (ulamL k) :: ulamL k = next (ulamL k) :: a :: b :: rest by rw [← he]), by omega⟩
    show (next (ulamL k) :: ulamL k).Pairwise (· > ·)
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, hp⟩
    rw [he] at hp hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hnext
    · exact lt_trans ((List.pairwise_cons.1 hp).1 y hy) hnext

theorem next12 : 44 ≤ next (ulamL 12) := by
  obtain ⟨hp, a, b, rest, he, hb⟩ := inv 12
  have hmem : a + b ∈ {p : ℕ | (ulamL 12).headD 0 < p ∧ reps (ulamL 12) p = 1} := by
    rw [he]
    exact ⟨by simp; omega, reps_top a b rest (he ▸ hp)⟩
  have hc := Nat.sInf_mem ⟨_, hmem⟩
  obtain ⟨h1, h2⟩ := hc
  have h1' : (ulamL 12).headD 0 < next (ulamL 12) := h1
  have h2' : reps (ulamL 12) (next (ulamL 12)) = 1 := h2
  clear h1 h2 hmem
  generalize next (ulamL 12) = c at *
  rw [ulamL_12] at h1' h2'
  simp only [List.headD_cons] at h1'
  have hno : ∀ p, p < 44 → 38 < p →
      reps [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] p ≠ 1 := by
    unfold reps; decide
  by_contra hlt
  exact hno _ (by omega) h1' h2'

theorem big (j : ℕ) : 44 ≤ (ulamL (13 + j)).headD 0 ∧
    ∀ x ∈ ulamL (13 + j), x ∈ ulamL 12 ∨ 44 ≤ x := by
  induction j with
  | zero =>
    refine ⟨next12, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inr next12
    · exact Or.inl hx
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨hp, a, b, rest, he, hb⟩ := inv (13 + j)
    have hmem : a + b ∈ {p : ℕ | (ulamL (13 + j)).headD 0 < p ∧
        reps (ulamL (13 + j)) p = 1} := by
      rw [he]
      exact ⟨by simp; omega, reps_top a b rest (he ▸ hp)⟩
    have hc := (Nat.sInf_mem ⟨_, hmem⟩).1
    change (ulamL (13 + j)).headD 0 < next (ulamL (13 + j)) at hc
    rw [show 13 + (j + 1) = (13 + j) + 1 by omega]
    refine ⟨show 44 ≤ next (ulamL (13 + j)) by omega, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inr (by omega)
    · exact h2 x hx

theorem sub (k d : ℕ) : ulamL k ⊆ ulamL (k + d) := by
  induction d with
  | zero => exact fun x hx => hx
  | succ d ih => exact fun x hx => List.mem_cons_of_mem _ (ih hx)

theorem isU (x : ℕ) (hx : x < 44) :
    IsUlam x ↔ x ∈ ([1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38] : List ℕ) := by
  constructor
  · rintro ⟨k, hk⟩
    have h1 : x ∈ ulamL (13 + k) := by
      have := sub k 13 hk
      rwa [Nat.add_comm] at this
    rcases (big k).2 x h1 with h | h
    · rw [ulamL_12] at h
      have hd : ∀ y, y ∈ ([38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] : List ℕ) →
          y ∈ ([1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38] : List ℕ) := by decide
      exact hd x h
    · omega
  · exact mem_ulamBelow44_isUlam x

def Q (k : ℕ) : Prop :=
  (∃ u ∈ ([1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38] : List ℕ), k ≤ 2 * u ∧ u < k) ∧
    ∀ u ∈ ([1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38] : List ℕ), k ≤ 2 * u → u < k →
      k - u ∈ ([1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38] : List ℕ)

instance (k : ℕ) : Decidable (Q k) := by unfold Q; infer_instance

theorem PQ (k : ℕ) (hk : k ≤ 44) : P k ↔ Q k := by
  unfold P Q
  constructor
  · rintro ⟨⟨u, hu, h1, h2⟩, hall⟩
    refine ⟨⟨u, (isU u (by omega)).1 hu, h1, h2⟩, fun v hv h3 h4 => ?_⟩
    exact (isU (k - v) (by omega)).1 (hall v ((isU v (by omega)).2 hv) h3 h4)
  · rintro ⟨⟨u, hu, h1, h2⟩, hall⟩
    refine ⟨⟨u, (isU u (by omega)).2 hu, h1, h2⟩, fun v hv h3 h4 => ?_⟩
    exact (isU (k - v) (by omega)).2 (hall v ((isU v (by omega)).1 hv) h3 h4)

theorem Qtab : ∀ k, k ≤ 44 →
    (Q k ↔ k ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 24, 29, 34, 39, 44} : Finset ℕ)) := by
  decide
end OMAHelp_a322605

open OMAHelp_a322605 in
theorem OMA.solution : OMA.R_oeis_a322605_R2.H1 := fun k hk => (PQ k hk).trans (Qtab k hk)
