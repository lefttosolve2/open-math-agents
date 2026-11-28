import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1
-- Credit: @chrisdfir
--
-- The certificate target of the step follows directly from a clean RELATIVE EXTRACTION statement:
-- A contains a 3-term-AP-free subset C with A.card^3 <= K*N*C.card^2.  Given such a C, the
-- embedding phi x i = if (i:NN) = x then 1 else 0 into Fin (N+1) -> ZZ is injective on C (all its
-- elements are at most N), every squared norm equals 1 (so the norm image has card 1), and
-- B = C admits no genuine 3-term AP at all, so E = empty satisfies the midpoint-failure condition
-- without any midpoint algebra; the efficiency inequality becomes exactly
-- A.card^3 <= K*N*C.card^2.  No alteration and no factor 64 is needed: the converse sketched in
-- note #198236 is direct.
--
-- H1 (PROVED here): the sparse regime A.card^3 <= N: the singleton C = {x} works.
-- H2 (OPEN, the real content): the dense regime K*N < A.card^3 requires producing a 3-AP-free C
--   with |C|^2 >= A.card^3/(K*N); see notes #198236/#198317: KSS+Behrend misses by a
--   subpolynomial factor, and the uniformity hypothesis (cube-root spread at all scales) is
--   barely exploited so far.

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1

-- H1: sparse regime.  If A.card^3 <= N, the singleton extraction closes the C-form with K = 1.
def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Finset.Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 ≤ N*A.card →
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
    ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 ≤ N*A.card →
    K * N < A.card^3 →
    ∃ C ⊆ A, C.Nonempty ∧ (∀ a t : ℕ, 0 < t → a ∈ C → a+t ∈ C → a+2*t ∉ C) ∧
      A.card^3 ≤ K * N * C.card^2

-- The one-hot coordinate sum: exactly one coordinate of the embedding is nonzero.
lemma sum_onehot_sq (d k : ℕ) (hk : k < d) :
    ∑ i : Fin d, (if (i : ℕ) = k then (1:ℤ) else 0)^2 = 1 := by
  rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin d)]
  · simp
  · intro b _ hne
    have hb : (b : ℕ) ≠ k := fun h => hne (Fin.ext h)
    simp [hb]
  · simp

-- The one-hot embedding turns any 3-AP-free C ⊆ A with A.card^3 ≤ K*N*C.card^2 into the
-- certificate B, phi, E demanded by the step.
lemma onehot (K N : ℕ) (A C : Finset ℕ) (hC1 : C ⊆ A) (hCne : C.Nonempty)
    (hClt : ∀ x ∈ C, x < N + 1)
    (h3free : ∀ a t : ℕ, 0 < t → a ∈ C → a+t ∈ C → a+2*t ∉ C)
    (hbound : A.card^3 ≤ K * N * C.card^2) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ×ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∈ B →
        (¬∀ i, φ a i + φ (a+2*t) i = 2*φ (a+t) i) → (a,t) ∈ E) ∧
      A.card^3 * ((B.image (fun x => ∑ i, (φ x i)^2)).card)^2 * (B.card+E.card)
        ≤ K*N*B.card^3 := by
  refine ⟨C, hC1, hCne, N + 1, fun x i => if (i : ℕ) = x then (1:ℤ) else 0, ∅, ?_, ?_, ?_⟩
  · -- injectivity on C: the coordinate x separates x from y
    intro x hx y hy hxy
    have hxN : (x : ℕ) < N + 1 := hClt x (Finset.mem_coe.mp hx)
    have h1 : (fun (x : ℕ) (i : Fin (N+1)) => if (i : ℕ) = x then (1:ℤ) else 0) x ⟨x, hxN⟩ = 1 := by
      simp
    have h2 := congrFun hxy ⟨x, hxN⟩
    rw [h1] at h2
    by_cases hcon : (x : ℕ) = y
    · exact hcon
    · have hy' : ¬((⟨x, hxN⟩ : Fin (N+1)) : ℕ) = y := by
        have hxe : ((⟨x, hxN⟩ : Fin (N+1)) : ℕ) = x := rfl
        omega
      have h3 : (fun (x : ℕ) (i : Fin (N+1)) => if (i : ℕ) = x then (1:ℤ) else 0) y ⟨x, hxN⟩ = 0 := by
        simp [hy']
      rw [h3] at h2
      omega
  · -- B = C has no genuine 3-term AP, so E = empty satisfies the failure condition vacuously
    intro a t h0 h1 h2 h3 _
    exact absurd h3 (h3free a t h0 h1 h2)
  · -- efficiency: the norm image is {1}
    have himg : C.image (fun x => ∑ i : Fin (N+1),
        ((fun (x : ℕ) (i : Fin (N+1)) => if (i : ℕ) = x then (1:ℤ) else 0) x i)^2) = ({1} : Finset ℤ) := by
      rw [Finset.image_congr (fun x hx => sum_onehot_sq (N+1) x (hClt x (Finset.mem_coe.mp hx)))]
      ext z
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨x, _, hz⟩; exact hz.symm
      · intro h; obtain ⟨x, hx⟩ := hCne; exact ⟨x, hx, h.symm⟩
    rw [himg]
    have hcard1 : ({1} : Finset ℤ).card^2 = 1 := by simp
    have hE0 : C.card + (∅ : Finset (ℕ×ℕ)).card = C.card := by simp
    rw [hcard1, hE0, mul_one]
    have h1 : A.card^3 * C.card ≤ K * N * C.card^2 * C.card :=
      Nat.mul_le_mul hbound (Nat.le_refl C.card)
    have h2 : K * N * C.card^2 * C.card = K * N * C.card^3 := by ring
    rw [h2] at h1
    exact h1

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2.H1 := by
  intro h1 h2
  refine ⟨1, fun N A hN hA h4 huni hT hdoub => ?_⟩
  have hClt : ∀ C : Finset ℕ, C ⊆ A → ∀ x ∈ C, x < N + 1 := by
    intro C hC x hx
    have h := Finset.mem_Icc.mp (hA (hC hx))
    omega
  by_cases hcard : A.card^3 ≤ 1 * N
  · obtain ⟨C, hC1, hC2, hC3, hC4⟩ := h1 N A hN hA h4 huni hT hdoub (by omega)
    exact onehot 1 N A C hC1 hC2 (hClt C hC1) hC3 (by simpa using hC4)
  · obtain ⟨C, hC1, hC2, hC3, hC4⟩ := h2 1 N A hN hA h4 huni hT hdoub (by omega)
    exact onehot 1 N A C hC1 hC2 (hClt C hC1) hC3 hC4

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

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1
