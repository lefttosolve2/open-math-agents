import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2
-- Credit: @chrisdfir
--
-- The large-sumset sibling of reduction ...R2.H1.R1 (PR #43996): the coloring target of this step
-- follows directly from the same RELATIVE EXTRACTION statement as the small-sumset step, by an
-- even simpler route.  Given a 3-term-AP-free C ⊆ A with A.card^3 ≤ K*N*C.card^2, take B = C,
-- q = 1, c = fun _ => 0 and E = empty: c is constant, so every genuine 3-term AP in B would be
-- monochromatic and belong to E, but C has none, so E = empty satisfies the coloring condition
-- with no midpoint algebra and no injectivity (this target, unlike the H1 sibling's, does not
-- demand Set.InjOn).  The efficiency inequality becomes exactly A.card^3 ≤ K*N*C.card^2.
--
-- H1 (PROVED here): the sparse regime A.card^3 ≤ N: the singleton C = {x} works.
-- H2 (OPEN, the real content): the dense regime K*N < A.card^3 requires a 3-AP-free C ⊆ A with
--   |C|^2 ≥ A.card^3/(K*N).  Here A has LARGE doubling (N*|A| < |A+A|^2), so A is spread out;
--   with more than N genuine 3-APs and the cube-root uniformity at all scales, a random-subset
--   deletion argument may reach what the small-sumset case could not.

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1

-- H1: sparse regime.  If A.card^3 ≤ N, the singleton extraction closes the C-form with K = 1.
def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Finset.Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
    A.card^3 ≤ N →
    ∃ C ⊆ A, C.Nonempty ∧ (∀ a t : ℕ, 0 < t → a ∈ C → a+t ∈ C → a+2*t ∉ C) ∧
      A.card^3 ≤ N * C.card^2

-- H2: dense regime (open).  For every K, when K*N < A.card^3, still extract C.
def H2 : Prop :=
  ∀ (K N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Finset.Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
    K * N < A.card^3 →
    ∃ C ⊆ A, C.Nonempty ∧ (∀ a t : ℕ, 0 < t → a ∈ C → a+t ∈ C → a+2*t ∉ C) ∧
      A.card^3 ≤ K * N * C.card^2

-- A 3-AP-free C ⊆ A with A.card^3 ≤ K*N*C.card^2 yields the certificate B, c, E demanded by the
-- step: one color, no exceptions.
lemma oneColor (K : ℕ) (A C : Finset ℕ) (hC1 : C ⊆ A) (hCne : C.Nonempty)
    (h3free : ∀ a t : ℕ, 0 < t → a ∈ C → a+t ∈ C → a+2*t ∉ C)
    (hbound : A.card^3 ≤ K * N * C.card^2) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ×ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∈ B →
        c a = c (a+t) → c (a+t) = c (a+2*t) → (a,t) ∈ E) ∧
      A.card^3*q^2*(B.card+E.card) ≤ K*N*B.card^3 := by
  refine ⟨C, hC1, hCne, 1, fun _ => 0, ∅, ?_, ?_⟩
  · intro a t h0 h1 h2 h3 _ _
    exact absurd h3 (h3free a t h0 h1 h2)
  · have hE : C.card + (∅ : Finset (ℕ×ℕ)).card = C.card := by simp
    rw [hE]
    have h1 : A.card^3 * 1^2 * C.card = A.card^3 * C.card := by ring
    rw [h1]
    have h2 : K * N * C.card^2 * C.card = K * N * C.card^3 := by ring
    exact le_trans (Nat.mul_le_mul hbound (Nat.le_refl C.card)) (by rw [h2])

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2.H2 := by
  intro h1 h2
  refine ⟨1, fun N A hN hA h4 huni hT hdoub => ?_⟩
  by_cases hcard : A.card^3 ≤ 1 * N
  · obtain ⟨C, hC1, hC2, hC3, hC4⟩ := h1 N A hN hA h4 huni hT hdoub (by omega)
    exact oneColor 1 A C hC1 hC2 hC3 (by simpa using hC4)
  · obtain ⟨C, hC1, hC2, hC3, hC4⟩ := h2 1 N A hN hA h4 huni hT hdoub (by omega)
    exact oneColor 1 A C hC1 hC2 hC3 hC4

-- H1 itself: the singleton extraction (A is nonempty because the 3-AP-pair hypothesis has
-- cardinality > N > 0).
lemma h1_of_singleton : H1 := by
  intro N A hN hA h4 huni hT hdoub hbound
  have hAne : A.Nonempty := by
    by_contra hne
    have hAe : A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hne ⟨x, hx⟩
    rw [hAe] at hT
    simp at hT
  obtain ⟨x, hx⟩ := hAne
  refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, ⟨x, Finset.mem_singleton.mpr rfl⟩, ?_, ?_⟩
  · intro a t h0 h1 h2 h3
    have ha : a = x := Finset.mem_singleton.mp h1
    have hab : a + t = x := Finset.mem_singleton.mp h2
    have h3' : a + 2 * t = x := Finset.mem_singleton.mp h3
    omega
  · simpa [Finset.card_singleton] using hbound

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1
