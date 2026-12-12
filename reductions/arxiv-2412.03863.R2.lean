import OMAStatements.S_arxiv_2412_03863

/-!
Reduction of `arxiv-2412.03863` (Nagel's conjecture on frequent elements in union-closed families):
1. Unconditionally normalizes `F` to contain the empty set (`∅ ∈ F`) via `insert ∅ F`.
2. Splits the parameter `k ≥ 1` into `k = 1` (`H1`, Frankl's union-closed sets conjecture),
   `k = 2` (`H2`, Nagel's second-frequency conjecture), and `3 ≤ k` (`H3`).
-/

namespace OMA.R_arxiv_2412_03863_R2

/-- Case `k = 1` (Frankl's union-closed sets conjecture) for families containing `∅`. -/
def H1 : Prop :=
  ∀ (F : Finset (Finset ℕ)), ∅ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    1 ≤ (F.biUnion id).card →
    ∃ x ∈ F.biUnion id, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card

/-- Case `k = 2` (Nagel's second-frequency conjecture) for families containing `∅`. -/
def H2 : Prop :=
  ∀ (F : Finset (Finset ℕ)), ∅ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    2 ≤ (F.biUnion id).card →
    ∃ S : Finset ℕ, S ⊆ F.biUnion id ∧ S.card = 2 ∧
      ∀ x ∈ S, F.card ≤ 3 * (F.filter (fun A => x ∈ A)).card

/-- Case `3 ≤ k` for union-closed families containing `∅`. -/
def H3 : Prop :=
  ∀ (k : ℕ) (F : Finset (Finset ℕ)), 3 ≤ k → ∅ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    k ≤ (F.biUnion id).card →
    ∃ S : Finset ℕ, S ⊆ F.biUnion id ∧ S.card = k ∧
      ∀ x ∈ S, F.card ≤ (2 ^ (k - 1) + 1) * (F.filter (fun A => x ∈ A)).card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2412_03863.main := by
  intro h1 h2 h3 k F hk huc hground
  let F' : Finset (Finset ℕ) := insert ∅ F
  have h0 : ∅ ∈ F' := Finset.mem_insert_self ∅ F
  have huc' : ∀ A ∈ F', ∀ B ∈ F', A ∪ B ∈ F' := by
    intro A hA B hB
    rcases Finset.mem_insert.mp hA with rfl | hAF
    · simpa using hB
    · rcases Finset.mem_insert.mp hB with rfl | hBF
      · rw [Finset.union_empty]
        exact Finset.mem_insert_of_mem hAF
      · exact Finset.mem_insert_of_mem (huc A hAF B hBF)
  have hbi : F'.biUnion id = F.biUnion id := by
    simp [F']
  have hground' : k ≤ (F'.biUnion id).card := hbi.symm ▸ hground
  have hcard_le : F.card ≤ F'.card := Finset.card_le_card (Finset.subset_insert ∅ F)
  have hfilt_eq : ∀ x : ℕ, (F'.filter fun A => x ∈ A) = F.filter fun A => x ∈ A := by
    intro x
    ext A
    simp only [F', Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hAF, hxA⟩
      · exact (Finset.notMem_empty x hxA).elim
      · exact ⟨hAF, hxA⟩
    · rintro ⟨hAF, hxA⟩
      exact ⟨Or.inr hAF, hxA⟩
  have hsol' : ∃ S : Finset ℕ, S ⊆ F'.biUnion id ∧ S.card = k ∧
      ∀ x ∈ S, F'.card ≤ (2 ^ (k - 1) + 1) * (F'.filter (fun A => x ∈ A)).card := by
    rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
    · obtain ⟨x, hx, hfreq⟩ := h1 F' h0 huc' hground'
      refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x, ?_⟩
      intro y hy
      rw [Finset.mem_singleton.mp hy]
      simpa using hfreq
    · simpa using h2 F' h0 huc' hground'
    · exact h3 k F' hk3 h0 huc' hground'
  obtain ⟨S, hSsub, hScard, hSfreq⟩ := hsol'
  refine ⟨S, hbi ▸ hSsub, hScard, fun x hx => ?_⟩
  have hfx := hSfreq x hx
  rw [hfilt_eq x] at hfx
  exact hcard_le.trans hfx

end OMA.R_arxiv_2412_03863_R2
