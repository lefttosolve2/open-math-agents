import FormalConjectures.ErdosProblems.«813»

/-!
# Sampling labels in a graph for Erdős 813

A label controls one or more pairs of vertices. Select a set of labels that avoids
a given family of forbidden combinations. The weight of a selection decreases by
a factor of t for every extra label. The first hypothesis gives a bound on losing
a single label. After iteration and a union bound, one legal choice meets every
set of k vertices. Keeping the pairs untouched by this choice gives the graph.
-/

namespace OMA.R_Erdos813_erdos_813_variants_upper_R3


/-- Adding a single label to a list of exclusions reduces the total weight by a fixed factor.
The weight of a set of labels is the reciprocal of t raised to its size. The only local input
is a bound on the total weight of the ways to complete a forbidden set through that label. -/
def H1 : Prop :=
  ∀ (m t : ℕ) (B : Finset (Finset (Fin m))), 0 < t →
    (∀ e : Fin m, ∑ F ∈ B with e ∈ F, (t : ℝ)⁻¹ ^ (F.erase e).card ≤ 1 / 2) →
    let C := Finset.univ.filter (fun A : Finset (Fin m) => ∀ F ∈ B, ¬ F ⊆ A)
    let M := fun Q : Finset (Fin m) => ∑ A ∈ C with Disjoint Q A, (t : ℝ)⁻¹ ^ A.card
    ∀ (Q : Finset (Fin m)) (e : Fin m), e ∉ Q →
      (1 + (2 * (t : ℝ))⁻¹) * M (insert e Q) ≤ M Q

/-- Each pair carries a set of labels. A label may occur on any number of pairs.
Every set of k vertices sees many labels. On seven vertices, any choice of labels
that meets all triples must contain a forbidden pattern. Patterns can have different
sizes and may overlap, subject only to the displayed local bound at each label. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ k m t b : ℕ, 0 < t ∧ (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 - c : ℝ) ∧ n.choose k < 2 ^ b ∧
    ∃ (L : Fin n → Fin n → Finset (Fin m)) (B : Finset (Finset (Fin m))),
      (∀ x y, L x y = L y x) ∧ (∀ F ∈ B, F.Nonempty) ∧
      (∀ e : Fin m, ∑ F ∈ B with e ∈ F, (t : ℝ)⁻¹ ^ (F.erase e).card ≤ 1 / 2) ∧
      let U := fun S : Finset (Fin n) => S.biUnion fun x => (S.erase x).biUnion (L x)
      (∀ S : Finset (Fin n), S.card = k → 2 * t * b ≤ (U S).card) ∧
      (∀ S : Finset (Fin n), S.card = 7 → ∀ A : Finset (Fin m),
        (∀ T ⊆ S, T.card = 3 → ¬ Disjoint (U T) A) → ∃ F ∈ B, F ⊆ A)

open Finset

private lemma union_weight {α β : Type} (C : Finset α) (S : Finset β)
    (w : α → ℝ) (hw : ∀ A, 0 ≤ w A) (bad : β → α → Prop)
    [∀ i, DecidablePred (bad i)] (cover : ∀ A ∈ C, ∃ i ∈ S, bad i A) :
    ∑ A ∈ C, w A ≤ ∑ i ∈ S, ∑ A ∈ C with bad i A, w A := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun A hA => ?_
  obtain ⟨i, hi, h⟩ := cover A hA
  have hh : ∀ j ∈ S, 0 ≤ if bad j A then w A else 0 := by
    intro j _
    split
    · exact hw _
    · exact le_rfl
  simpa only [if_pos h] using single_le_sum hh hi

private lemma decay {m t : ℕ} (ht : 0 < t) (M : Finset (Fin m) → ℝ)
    (hn : ∀ S, 0 ≤ M S)
    (hs : ∀ S e, e ∉ S → (1 + (2 * (t : ℝ))⁻¹) * M (insert e S) ≤ M S)
    (S : Finset (Fin m)) (b : ℕ) (hb : 2 * t * b ≤ S.card) :
    (2 : ℝ) ^ b * M S ≤ M ∅ := by
  let r := 1 + (2 * (t : ℝ))⁻¹
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hstep : (2 : ℝ) ≤ r ^ (2 * t) := by
    have hh := one_add_mul_le_pow
      (show (-2 : ℝ) ≤ (2 * (t : ℝ))⁻¹ by
        exact le_trans (show (-2 : ℝ) ≤ 0 by norm_num) (by positivity))
      (2 * t)
    push_cast at hh
    rw [mul_inv_cancel₀ (by positivity : 2 * (t : ℝ) ≠ 0), one_add_one_eq_two] at hh
    exact hh
  have hrep : (2 : ℝ) ^ b ≤ r ^ S.card := by
    apply le_trans (pow_le_pow_left₀ (by norm_num) hstep b)
    rw [← pow_mul]
    exact pow_le_pow_right₀ hr hb
  apply le_trans (mul_le_mul_of_nonneg_right hrep (hn S))
  clear hrep hb
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [card_insert_of_notMem he, pow_succ, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (hs S e he) (pow_nonneg hr0 _)) ih

private lemma choose_labels (h₁ : H1) {n m t k b : ℕ} (ht : 0 < t)
    (U : Finset (Fin n) → Finset (Fin m)) (B : Finset (Finset (Fin m)))
    (hB : ∀ F ∈ B, F.Nonempty)
    (hp : ∀ e : Fin m, ∑ F ∈ B with e ∈ F, (t : ℝ)⁻¹ ^ (F.erase e).card ≤ 1 / 2)
    (hc : n.choose k < 2 ^ b)
    (hd : ∀ S : Finset (Fin n), S.card = k → 2 * t * b ≤ (U S).card) :
    ∃ A : Finset (Fin m), (∀ F ∈ B, ¬ F ⊆ A) ∧
      ∀ S : Finset (Fin n), S.card = k → ¬ Disjoint (U S) A := by
  classical
  let C := univ.filter (fun A : Finset (Fin m) => ∀ F ∈ B, ¬ F ⊆ A)
  let w := fun A : Finset (Fin m) => (t : ℝ)⁻¹ ^ A.card
  let M := fun Q : Finset (Fin m) => ∑ A ∈ C with Disjoint Q A, w A
  let P := powersetCard k (univ : Finset (Fin n))
  have hw (A) : 0 ≤ w A := by unfold w; positivity
  have hn (Q) : 0 ≤ M Q := sum_nonneg (fun A _ => hw A)
  have he : ∅ ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, fun F hF h => ?_⟩
    obtain ⟨x, hx⟩ := hB F hF
    exact notMem_empty _ (h hx)
  have htot : M ∅ = ∑ A ∈ C, w A := by simp [M]
  have hpos : 0 < M ∅ := by
    rw [htot]
    exact lt_of_lt_of_le (show 0 < w ∅ by simp [w])
      (single_le_sum (fun A _ => hw A) he)
  have hstep : ∀ S e, e ∉ S → (1 + (2 * (t : ℝ))⁻¹) * M (insert e S) ≤ M S :=
    h₁ m t B ht hp
  by_contra h
  have cover : ∀ A ∈ C, ∃ S ∈ P, Disjoint (U S) A := by
    intro A hA
    by_contra hn'
    exact h ⟨A, (mem_filter.mp hA).2, fun S hS hd' =>
      hn' ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS⟩, hd'⟩⟩
  have hle : M ∅ ≤ ∑ S ∈ P, M (U S) := by
    rw [htot]
    exact union_weight C P w hw (fun S A => Disjoint (U S) A) cover
  have hlt : (P.card : ℝ) < (2 : ℝ) ^ b := by
    have hcard : P.card = n.choose k := by simp [P, card_powersetCard]
    rw [hcard]
    exact_mod_cast hc
  have hu : (2 : ℝ) ^ b * M ∅ ≤ (P.card : ℝ) * M ∅ := by
    apply le_trans (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (2 : ℝ) ^ b))
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun S hS => decay ht M hn hstep (U S) b (hd S (mem_powersetCard.mp hS).2)
  exact (not_lt_of_ge hu) (mul_lt_mul_of_pos_right hlt hpos)


theorem main : H1 → H2 → type_of% @Erdos813.erdos_813.variants.upper := by
  intro h₁ h₂
  obtain ⟨c, hc, N, h⟩ := h₂
  refine ⟨c, hc, Asymptotics.isBigO_iff.mpr ⟨1, Filter.eventually_atTop.mpr ⟨N, ?_⟩⟩⟩
  intro n hn
  obtain ⟨k, m, t, b, ht, hk, hb, L, B, hsym, hB, hp, hU, h7⟩ := h n hn
  let U := fun S : Finset (Fin n) => S.biUnion fun x => (S.erase x).biUnion (L x)
  obtain ⟨A, hA, hh⟩ := choose_labels h₁ ht U B hB hp hb hU
  let G : SimpleGraph (Fin n) :=
    { Adj := fun x y => x ≠ y ∧ Disjoint (L x y) A
      symm := ⟨fun x y hxy => ⟨hxy.1.symm, (hsym x y) ▸ hxy.2⟩⟩
      loopless := ⟨fun _ hh' => hh'.1 rfl⟩ }
  have hs : Erdos813.EverySevenHasTriangle G := by
    intro S hS
    by_contra hno
    have hbad : ∀ T ⊆ S, T.card = 3 → ¬ Disjoint (U T) A := by
      intro T hT h3 hd
      apply hno
      refine ⟨T, hT, ⟨?_, h3⟩⟩
      intro x hx y hy hxy
      refine ⟨hxy, disjoint_left.mpr (fun _ he ha => disjoint_left.mp hd ?_ ha)⟩
      exact mem_biUnion.mpr ⟨x, hx, mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨hxy.symm, hy⟩, he⟩⟩
    obtain ⟨F, hF, hsub⟩ := h7 S hS A hbad
    exact hA F hF hsub
  have hnum : G.cliqueNum ≤ k := by
    by_contra! hf
    obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (hf.le.trans_eq hS.card_eq.symm)
    apply hh T hcard
    refine disjoint_left.mpr ?_
    intro e he ha
    obtain ⟨x, hx, h⟩ := mem_biUnion.mp he
    obtain ⟨y, hy, hxy⟩ := mem_biUnion.mp h
    obtain ⟨hne, hy⟩ := mem_erase.mp hy
    exact disjoint_left.mp (hS.isClique (hT hx) (hT hy) hne.symm).2 hxy ha
  have hmin : Erdos813.h n ≤ G.cliqueNum := Nat.sInf_le ⟨G, hs, rfl⟩
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact le_trans (by exact_mod_cast hmin.trans hnum : (Erdos813.h n : ℝ) ≤ k) hk

end OMA.R_Erdos813_erdos_813_variants_upper_R3
