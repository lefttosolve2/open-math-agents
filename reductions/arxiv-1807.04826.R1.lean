import OMAStatements.S_arxiv_1807_04826

/-!
# Reduction R1 for arxiv-1807.04826 (τ ≤ (r-1)ν for r-segment hypergraphs)

Credit: @bigdegenenergy

Split on the matching number ν(H):
* ν = 0: the family is empty (a single edge is already a matching), so τ = 0.
* H1 (ν = 1, intersecting families): τ ≤ r - 1. This case is proved in the paper
  (arXiv:1807.04826) by a geometric argument on pairwise-intersecting lattice segments.
* H2 (ν ≥ 2): the open remainder of the conjecture.
-/

namespace OMA.R_arxiv_1807_04826_R1

/-- The intersecting case ν(H) = 1, proved in the source paper. -/
def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ E : Finset (Finset (ℤ × ℤ)),
    (∀ e ∈ E, OMA.S_arxiv_1807_04826.IsSeg r e) →
    OMA.S_arxiv_1807_04826.nu E = 1 → OMA.S_arxiv_1807_04826.tau E ≤ r - 1

/-- The open remainder: families with matching number at least 2. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ E : Finset (Finset (ℤ × ℤ)),
    (∀ e ∈ E, OMA.S_arxiv_1807_04826.IsSeg r e) →
    2 ≤ OMA.S_arxiv_1807_04826.nu E →
    OMA.S_arxiv_1807_04826.tau E ≤ (r - 1) * OMA.S_arxiv_1807_04826.nu E

lemma nu_pos_of_mem (E : Finset (Finset (ℤ × ℤ))) (e : Finset (ℤ × ℤ)) (he : e ∈ E) :
    1 ≤ OMA.S_arxiv_1807_04826.nu E := by
  unfold OMA.S_arxiv_1807_04826.nu
  apply le_csSup
  · refine ⟨E.card, ?_⟩
    rintro k ⟨M, hM, rfl, -⟩
    exact Finset.card_le_card hM
  · refine ⟨{e}, ?_, ?_, ?_⟩
    · simpa using he
    · simp
    · simp

lemma tau_empty : OMA.S_arxiv_1807_04826.tau (∅ : Finset (Finset (ℤ × ℤ))) = 0 := by
  unfold OMA.S_arxiv_1807_04826.tau
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  exact ⟨∅, rfl, by simp⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1807_04826.main := by
  intro h1 h2 r hr E hE
  rcases Nat.lt_or_ge (OMA.S_arxiv_1807_04826.nu E) 2 with h | h
  · rcases (by omega : OMA.S_arxiv_1807_04826.nu E = 0 ∨ OMA.S_arxiv_1807_04826.nu E = 1)
      with h0 | h0
    · have hE0 : E = ∅ := by
        by_contra hne
        obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have := nu_pos_of_mem E e he
        omega
      subst hE0
      rw [tau_empty]
      exact Nat.zero_le _
    · rw [h0, Nat.mul_one]
      exact h1 r hr E hE h0
  · exact h2 r hr E hE h

end OMA.R_arxiv_1807_04826_R1
