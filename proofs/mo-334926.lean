import OMAStatements.S_mo_334926
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Proof of MathOverflow 334926: Combinatorial Face Complexes vs. Regular CW Complexes

We prove all four parts of `OMA.S_mo_334926.main`:
1. General consequences of the combinatorial face complex axioms.
2. The 2-dimensional Euler-Poincare sufficiency theorem via double counting (also reused
   in the 7-vertex torus counterexample).
3. The 3-dimensional Boolean lattice counterexample on `Bool × Bool × Bool`.
4. The 7-vertex triangulated 2-torus counterexample on `Fin 7`.
-/

namespace OMA.S_mo_334926.Proof

open OMA.S_mo_334926

/-! ## Part 1: General consequences -/

private lemma inter_dim_lt_of_ne_eq_dim {V : Type} [DecidableEq V]
    (K : CombinatorialFaceComplex V) {f₁ f₂ : Finset V}
    (hf₁ : f₁ ∈ K.faces) (hf₂ : f₂ ∈ K.faces)
    (hne : f₁ ≠ f₂) (hdim : K.dim f₁ = K.dim f₂)
    (hnon : (f₁ ∩ f₂).Nonempty) :
    K.dim (f₁ ∩ f₂) < K.dim f₁ := by
  have hinter := K.inter_closed f₁ hf₁ f₂ hf₂ hnon
  have hle : K.dim (f₁ ∩ f₂) ≤ K.dim f₁ :=
    le_trans hinter.2.1 (min_le_left _ _)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hsub₁ : f₁ ⊆ f₂ := hinter.2.2.1.mp heq
  have hsub₂ : f₂ ⊆ f₁ := hinter.2.2.2.mp (heq.trans hdim)
  exact hne (Finset.Subset.antisymm hsub₁ hsub₂)

private lemma two_le_card_of_pos_dim {V : Type} [DecidableEq V]
    (K : CombinatorialFaceComplex V) {f : Finset V}
    (hf : f ∈ K.faces) (hpos : 1 ≤ K.dim f) :
    2 ≤ f.card := by
  have hne : f.Nonempty := K.nonempty_of_mem f hf
  have hpos_card : 1 ≤ f.card := Finset.one_le_card.mpr hne
  by_contra hlt
  have hcard1 : f.card = 1 := by omega
  have hdim0 : K.dim f = 0 := (K.dim_zero_iff f hf).mpr hcard1
  omega

/-! ## Part 4 (proved early for reuse): Positive 2-dimensional criterion via double counting -/

private lemma card_filter_eq_sum {α : Type} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.filter_insert, Finset.sum_insert ha]
    split_ifs with hpa
    · rw [Finset.card_insert_of_notMem (by simp [ha]), ih, Nat.add_comm]
    · rw [ih, Nat.zero_add]

private lemma sum_comm_nat {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β → ℕ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [Finset.sum_insert ha]

private lemma sum_const_nat {α : Type} (s : Finset α) (c : ℕ) :
    (∑ _x ∈ s, c) = s.card * c := by
  rw [Finset.sum_const, Nat.nsmul_eq_mul]

private lemma sum_const_int {α : Type} (s : Finset α) (c : ℤ) :
    (∑ _x ∈ s, c) = (s.card : ℤ) * c := by
  rw [Finset.sum_const, Int.nsmul_eq_mul]

private lemma boundary_dim_zero_eq_image {V : Type} [DecidableEq V]
    (K : CombinatorialFaceComplex V) {f : Finset V}
    (hf : f ∈ K.faces) (hpos : 1 ≤ K.dim f) :
    (boundaryFaces K f).filter (fun g => K.dim g = 0) =
      f.image (fun v => ({v} : Finset V)) := by
  ext g
  simp only [Finset.mem_filter, boundaryFaces, Finset.mem_image]
  constructor
  · rintro ⟨⟨hg, hss⟩, hd0⟩
    have hc1 : g.card = 1 := (K.dim_zero_iff g hg).mp hd0
    rcases Finset.card_eq_one.mp hc1 with ⟨v, rfl⟩
    exact ⟨v, hss.1 (Finset.mem_singleton_self v), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    have hg : ({v} : Finset V) ∈ K.faces := K.vertex_mem f hf v hv
    have hd0 : K.dim ({v} : Finset V) = 0 :=
      (K.dim_zero_iff ({v} : Finset V) hg).mpr (Finset.card_singleton v)
    have hcard : 2 ≤ f.card := two_le_card_of_pos_dim K hf hpos
    have hss : ({v} : Finset V) ⊂ f := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hv, ?_⟩
      intro heq
      rw [← heq, Finset.card_singleton] at hcard
      omega
    exact ⟨⟨hg, hss⟩, hd0⟩

private lemma boundaryEuler_dim_one {V : Type} [DecidableEq V]
    (K : CombinatorialFaceComplex V) {f : Finset V}
    (hf : f ∈ K.faces) (hd1 : K.dim f = 1) :
    boundaryEuler K f = sphereEuler 1 := by
  have hall0 : ∀ g ∈ boundaryFaces K f, K.dim g = 0 := by
    intro g hg
    have hg' := Finset.mem_filter.mp hg
    have hlt : K.dim g < K.dim f := K.strict_mono g hg'.1 f hf hg'.2
    omega
  have hfilt : boundaryFaces K f = (boundaryFaces K f).filter (fun g => K.dim g = 0) := by
    ext g
    simp only [Finset.mem_filter]
    exact ⟨fun hg => ⟨hg, hall0 g hg⟩, fun h => h.1⟩
  have himg : boundaryFaces K f = f.image (fun v => ({v} : Finset V)) := by
    rw [hfilt]
    exact boundary_dim_zero_eq_image K hf (by omega)
  have hsum : boundaryEuler K f = ∑ _g ∈ boundaryFaces K f, (1 : ℤ) := by
    unfold boundaryEuler
    refine Finset.sum_congr rfl ?_
    intro g hg
    rw [hall0 g hg]
    rfl
  rw [hsum, sum_const_int, mul_one, himg,
    Finset.card_image_of_injective f Finset.singleton_injective]
  have hc2 : f.card = 2 := (K.dim_one_iff f hf).mp hd1
  rw [hc2]
  rfl

private lemma boundaryEuler_dim_two {V : Type} [DecidableEq V]
    (K : CombinatorialFaceComplex V) {f : Finset V}
    (hf : f ∈ K.faces) (hd2 : K.dim f = 2) (hcyc : HasCycleBoundary K f) :
    boundaryEuler K f = sphereEuler 2 := by
  set B0 := (boundaryFaces K f).filter (fun g => K.dim g = 0)
  set B1 := (boundaryFaces K f).filter (fun g => K.dim g = 1)
  have hdisj : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]
    intro g hg0 hg1
    have h0 := (Finset.mem_filter.mp hg0).2
    have h1 := (Finset.mem_filter.mp hg1).2
    omega
  have hunion : boundaryFaces K f = B0 ∪ B1 := by
    ext g
    simp only [B0, B1, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hg
      have hg' := Finset.mem_filter.mp hg
      have hlt : K.dim g < K.dim f := K.strict_mono g hg'.1 f hf hg'.2
      rcases (show K.dim g = 0 ∨ K.dim g = 1 by omega) with h0 | h1
      · exact Or.inl ⟨hg, h0⟩
      · exact Or.inr ⟨hg, h1⟩
    · rintro (⟨hg, _⟩ | ⟨hg, _⟩) <;> exact hg
  have hB0_card : B0.card = f.card := by
    have himg : B0 = f.image (fun v => ({v} : Finset V)) :=
      boundary_dim_zero_eq_image K hf (by omega)
    rw [himg, Finset.card_image_of_injective f Finset.singleton_injective]
  have hsum_deg_left : ∑ v ∈ f, boundaryVertexDeg K f v = f.card * 2 := by
    have h : ∑ v ∈ f, boundaryVertexDeg K f v = ∑ _v ∈ f, 2 :=
      Finset.sum_congr rfl (fun v hv => hcyc v hv)
    rw [h, sum_const_nat]
  have hsum_deg_right : ∑ v ∈ f, boundaryVertexDeg K f v = B1.card * 2 := by
    have hrew : ∀ v ∈ f,
        boundaryVertexDeg K f v = ∑ e ∈ B1, if v ∈ e then 1 else 0 := by
      intro v _
      unfold boundaryVertexDeg
      have hfilt : (boundaryFaces K f).filter (fun e => K.dim e = 1 ∧ v ∈ e) =
          B1.filter (fun e => v ∈ e) := by
        ext e
        simp [B1, and_assoc]
      rw [hfilt, card_filter_eq_sum]
    rw [Finset.sum_congr rfl hrew, sum_comm_nat]
    have hedge : ∀ e ∈ B1, (∑ v ∈ f, if v ∈ e then (1 : ℕ) else 0) = 2 := by
      intro e he
      have he' := Finset.mem_filter.mp he
      have he_mem := Finset.mem_filter.mp he'.1
      have he_sub : e ⊆ f := he_mem.2.1
      have he_card : e.card = 2 := (K.dim_one_iff e he_mem.1).mp he'.2
      rw [← card_filter_eq_sum]
      have hfe : f.filter (fun v => v ∈ e) = e := by
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨he_sub h, h⟩⟩
      rw [hfe, he_card]
    rw [Finset.sum_congr rfl hedge, sum_const_nat]
  have hcard_eq : f.card = B1.card := by omega
  have heul : boundaryEuler K f = (B0.card : ℤ) - (B1.card : ℤ) := by
    unfold boundaryEuler
    rw [hunion, Finset.sum_union hdisj]
    have h0 : ∑ g ∈ B0, (-1 : ℤ) ^ K.dim g = (B0.card : ℤ) := by
      have hc : ∑ g ∈ B0, (-1 : ℤ) ^ K.dim g = ∑ _g ∈ B0, (1 : ℤ) :=
        Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]; rfl)
      rw [hc, sum_const_int, mul_one]
    have h1 : ∑ g ∈ B1, (-1 : ℤ) ^ K.dim g = -(B1.card : ℤ) := by
      have hc : ∑ g ∈ B1, (-1 : ℤ) ^ K.dim g = ∑ _g ∈ B1, (-1 : ℤ) :=
        Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]; rfl)
      rw [hc, sum_const_int]
      omega
    rw [h0, h1, sub_eq_add_neg]
  rw [heul, hB0_card, hcard_eq, sub_self]
  rfl

private lemma part4_positive {V : Type} [DecidableEq V]
    (K : CombinatorialFaceComplex V)
    (hdim2 : ∀ f ∈ K.faces, K.dim f ≤ 2)
    (hcyc : ∀ f ∈ K.faces, K.dim f = 2 → HasCycleBoundary K f) :
    IsEulerianComplex K := by
  intro f hf hpos
  have hle : K.dim f ≤ 2 := hdim2 f hf
  rcases (show K.dim f = 1 ∨ K.dim f = 2 by omega) with hd1 | hd2
  · rw [hd1]
    exact boundaryEuler_dim_one K hf hd1
  · rw [hd2]
    exact boundaryEuler_dim_two K hf hd2 (hcyc f hf hd2)

/-! ## Part 2: Boolean lattice counterexample on `Bool × Bool × Bool` -/

private abbrev B3 := Bool × Bool × Bool

private def allB3 : Finset B3 :=
  { (false, false, false), (false, false, true),
    (false, true, false),  (false, true, true),
    (true, false, false),  (true, false, true),
    (true, true, false),   (true, true, true) }

private def b3ZeroFaces : Finset (Finset B3) :=
  allB3.image (fun v => ({v} : Finset B3))

private def b3OneFaces : Finset (Finset B3) :=
  { {(false, false, false), (false, false, true)},
    {(false, false, false), (false, true, false)},
    {(false, false, false), (true, false, false)},
    {(false, false, true),  (false, true, true)},
    {(false, false, true),  (true, false, true)},
    {(false, true, false),  (false, true, true)},
    {(false, true, false),  (true, true, false)},
    {(true, false, false),  (true, false, true)},
    {(true, false, false),  (true, true, false)},
    {(false, true, true),   (true, true, true)},
    {(true, false, true),   (true, true, true)},
    {(true, true, false),   (true, true, true)} }

private def b3Faces : Finset (Finset B3) :=
  b3ZeroFaces ∪ b3OneFaces ∪ {allB3}

private def b3Dim (f : Finset B3) : ℕ :=
  if f.card = 1 then 0 else if f.card = 2 then 1 else 2

private lemma mem_allB3 (v : B3) : v ∈ allB3 := by
  rcases v with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

private lemma singleton_mem_b3Faces (v : B3) : ({v} : Finset B3) ∈ b3Faces := by
  have hv : ({v} : Finset B3) ∈ b3ZeroFaces :=
    Finset.mem_image.mpr ⟨v, mem_allB3 v, rfl⟩
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)

private lemma b3Faces_card_cases {f : Finset B3} (hf : f ∈ b3Faces) :
    (f.card = 1 ∧ b3Dim f = 0) ∨
    (f.card = 2 ∧ b3Dim f = 1) ∨
    (f = allB3 ∧ f.card = 8 ∧ b3Dim f = 2) := by
  have h : ∀ g ∈ b3Faces,
      (g.card = 1 ∧ b3Dim g = 0) ∨
      (g.card = 2 ∧ b3Dim g = 1) ∨
      (g = allB3 ∧ g.card = 8 ∧ b3Dim g = 2) := by
    decide
  exact h f hf

private lemma b3Complex_strict_mono :
    ∀ f₁ ∈ b3Faces, ∀ f₂ ∈ b3Faces, f₁ ⊂ f₂ → b3Dim f₁ < b3Dim f₂ := by
  intro f₁ hf₁ f₂ hf₂ hss
  have hlt : f₁.card < f₂.card := Finset.card_lt_card hss
  rcases b3Faces_card_cases hf₁ with ⟨h1, d1⟩ | ⟨h1, d1⟩ | ⟨_, h1, d1⟩ <;>
  rcases b3Faces_card_cases hf₂ with ⟨h2, d2⟩ | ⟨h2, d2⟩ | ⟨_, h2, d2⟩ <;>
  omega

private lemma b3Complex_inter_closed :
    ∀ f₁ ∈ b3Faces, ∀ f₂ ∈ b3Faces, (f₁ ∩ f₂).Nonempty →
      f₁ ∩ f₂ ∈ b3Faces ∧
      b3Dim (f₁ ∩ f₂) ≤ min (b3Dim f₁) (b3Dim f₂) ∧
      (b3Dim (f₁ ∩ f₂) = b3Dim f₁ ↔ f₁ ⊆ f₂) ∧
      (b3Dim (f₁ ∩ f₂) = b3Dim f₂ ↔ f₂ ⊆ f₁) := by
  intro f₁ hf₁ f₂ hf₂ hne
  by_cases h12 : f₁ ⊆ f₂
  · have hinter : f₁ ∩ f₂ = f₁ := Finset.inter_eq_left.mpr h12
    rw [hinter]
    refine ⟨hf₁, ?_, ⟨fun _ => h12, fun _ => rfl⟩, ?_⟩
    · by_cases heq : f₁ = f₂
      · subst heq; exact le_min le_rfl le_rfl
      · have hlt : b3Dim f₁ < b3Dim f₂ :=
          b3Complex_strict_mono f₁ hf₁ f₂ hf₂ (Finset.ssubset_iff_subset_ne.mpr ⟨h12, heq⟩)
        exact le_min le_rfl (le_of_lt hlt)
    · constructor
      · intro hd
        by_contra hnot
        have hlt : b3Dim f₁ < b3Dim f₂ :=
          b3Complex_strict_mono f₁ hf₁ f₂ hf₂
            (Finset.ssubset_iff_subset_ne.mpr ⟨h12, fun h => hnot (h ▸ Finset.Subset.rfl)⟩)
        omega
      · intro h21
        have heq : f₁ = f₂ := Finset.Subset.antisymm h12 h21
        rw [heq]
  · by_cases h21 : f₂ ⊆ f₁
    · have hinter : f₁ ∩ f₂ = f₂ := Finset.inter_eq_right.mpr h21
      rw [hinter]
      have hne12 : f₂ ≠ f₁ := fun h => h12 (h ▸ Finset.Subset.rfl)
      have hlt : b3Dim f₂ < b3Dim f₁ :=
        b3Complex_strict_mono f₂ hf₂ f₁ hf₁ (Finset.ssubset_iff_subset_ne.mpr ⟨h21, hne12⟩)
      refine ⟨hf₂, le_min (le_of_lt hlt) le_rfl, ?_, ⟨fun _ => h21, fun _ => rfl⟩⟩
      constructor
      · intro hd; omega
      · intro h; exact absurd h h12
    · have hss1 : f₁ ∩ f₂ ⊂ f₁ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun h => h12 (h ▸ Finset.inter_subset_right)⟩
      have hss2 : f₁ ∩ f₂ ⊂ f₂ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_right, fun h => h21 (h ▸ Finset.inter_subset_left)⟩
      have hlt1 : (f₁ ∩ f₂).card < f₁.card := Finset.card_lt_card hss1
      have hlt2 : (f₁ ∩ f₂).card < f₂.card := Finset.card_lt_card hss2
      have hpos : 1 ≤ (f₁ ∩ f₂).card := Finset.one_le_card.mpr hne
      have hnot_top1 : f₁ ≠ allB3 := by
        intro h; apply h21; subst h; intro v _; exact mem_allB3 v
      have hnot_top2 : f₂ ≠ allB3 := by
        intro h; apply h12; subst h; intro v _; exact mem_allB3 v
      have hc1 : (f₁ ∩ f₂).card = 1 ∧ b3Dim f₁ = 1 ∧ b3Dim f₂ = 1 := by
        rcases b3Faces_card_cases hf₁ with ⟨c1, d1⟩ | ⟨c1, d1⟩ | ⟨ht1, _, _⟩
        · omega
        · rcases b3Faces_card_cases hf₂ with ⟨c2, d2⟩ | ⟨c2, d2⟩ | ⟨ht2, _, _⟩
          · omega
          · exact ⟨by omega, d1, d2⟩
          · exact absurd ht2 hnot_top2
        · exact absurd ht1 hnot_top1
      rcases Finset.card_eq_one.mp hc1.1 with ⟨v, hv⟩
      have hmem : f₁ ∩ f₂ ∈ b3Faces := hv ▸ singleton_mem_b3Faces v
      have hd0 : b3Dim (f₁ ∩ f₂) = 0 := by simp [b3Dim, hc1.1]
      refine ⟨hmem, ?_, ?_, ?_⟩
      · omega
      · constructor
        · intro h; omega
        · intro h; exact absurd h h12
      · constructor
        · intro h; omega
        · intro h; exact absurd h h21

private def b3Complex : CombinatorialFaceComplex B3 where
  faces := b3Faces
  dim := b3Dim
  nonempty_of_mem := by
    intro f hf
    rcases b3Faces_card_cases hf with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;>
    exact Finset.card_pos.mp (by omega)
  dim_zero_iff := by
    intro f hf
    rcases b3Faces_card_cases hf with ⟨h, d⟩ | ⟨h, d⟩ | ⟨_, h, d⟩ <;> omega
  dim_one_iff := by
    intro f hf
    rcases b3Faces_card_cases hf with ⟨h, d⟩ | ⟨h, d⟩ | ⟨_, h, d⟩ <;> omega
  vertex_mem := by
    intro _ _ v _
    exact singleton_mem_b3Faces v
  strict_mono := b3Complex_strict_mono
  graded_cover := by
    have h : ∀ f ∈ b3Faces, ∀ d ∈ ({0, 1, 2} : Finset ℕ), b3Dim f = d + 1 →
        (∃ g ∈ b3Faces, g ⊆ f ∧ b3Dim g = d) ∧
        ∀ v ∈ f, ∃ g ∈ b3Faces, g ⊆ f ∧ b3Dim g = d ∧ v ∈ g := by
      decide
    intro f hf d hd
    have hmem : d ∈ ({0, 1, 2} : Finset ℕ) := by
      have hlt : d ≤ 2 := by
        rcases b3Faces_card_cases hf with ⟨_, d0⟩ | ⟨_, d0⟩ | ⟨_, _, d0⟩ <;> omega
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> decide
    exact h f hf d hmem hd
  inter_closed := b3Complex_inter_closed

private lemma b3Complex_lattice_interval : IsLatticeIntervalComplex b3Complex := by
  constructor
  · intro u v
    have h : ∀ a ∈ allB3, ∀ b ∈ allB3,
        (({a, b} : Finset B3) ∈ b3Faces ∧ b3Dim {a, b} = 1) ↔
        ((a ≤ b ∧ a ≠ b) ∧ ∀ w ∈ allB3, ¬ ((a ≤ w ∧ a ≠ w) ∧ (w ≤ b ∧ w ≠ b))) ∨
        ((b ≤ a ∧ b ≠ a) ∧ ∀ w ∈ allB3, ¬ ((b ≤ w ∧ b ≠ w) ∧ (w ≤ a ∧ w ≠ a))) := by
      decide
    have huv := h u (mem_allB3 u) v (mem_allB3 v)
    change (({u, v} : Finset B3) ∈ b3Faces ∧ b3Dim {u, v} = 1) ↔ _
    simp only [lt_iff_le_and_ne]
    rw [huv]
    constructor
    · rintro (⟨hlt, hcov⟩ | ⟨hlt, hcov⟩)
      · exact Or.inl ⟨hlt, fun w => hcov w (mem_allB3 w)⟩
      · exact Or.inr ⟨hlt, fun w => hcov w (mem_allB3 w)⟩
    · rintro (⟨hlt, hcov⟩ | ⟨hlt, hcov⟩)
      · exact Or.inl ⟨hlt, fun w _ => hcov w⟩
      · exact Or.inr ⟨hlt, fun w _ => hcov w⟩
  · intro f hf
    have h : ∀ g ∈ b3Faces, ∃ a ∈ allB3, ∃ b ∈ allB3,
        a ≤ b ∧ ∀ x ∈ allB3, x ∈ g ↔ a ≤ x ∧ x ≤ b := by
      decide
    rcases h f hf with ⟨a, _, b, _, hab, hiff⟩
    exact ⟨a, b, hab, fun x => hiff x (mem_allB3 x)⟩

private lemma part2_counterexample :
    ∃ K : CombinatorialFaceComplex B3,
      IsLatticeIntervalComplex K ∧
      ¬ IsEulerianComplex K ∧
      ∃ f ∈ K.faces, K.dim f = 2 ∧
        boundaryEuler K f = -4 ∧
        (∀ v ∈ f, boundaryVertexDeg K f v = 3) ∧
        ¬ HasCycleBoundary K f := by
  refine ⟨b3Complex, b3Complex_lattice_interval, ?_, allB3, ?_, ?_, ?_, ?_, ?_⟩
  · intro heul
    have hmem : allB3 ∈ b3Complex.faces := by decide
    have hdim : b3Complex.dim allB3 = 2 := by decide
    have h1 : boundaryEuler b3Complex allB3 = sphereEuler (b3Complex.dim allB3) :=
      heul allB3 hmem (by omega)
    have h2 : boundaryEuler b3Complex allB3 = -4 := by decide
    rw [h2, hdim] at h1
    exact absurd h1 (by decide)
  · decide
  · decide
  · decide
  · decide
  · intro hcyc
    have hmem : ((false, false, false) : B3) ∈ allB3 := mem_allB3 _
    have hdeg2 : boundaryVertexDeg b3Complex allB3 (false, false, false) = 2 := hcyc _ hmem
    have hdeg3 : boundaryVertexDeg b3Complex allB3 (false, false, false) = 3 := by decide
    omega

/-! ## Part 3: 7-vertex triangulated 2-torus counterexample on `Fin 7` -/

private def allF7 : Finset (Fin 7) := {0, 1, 2, 3, 4, 5, 6}

private def tZeroFaces : Finset (Finset (Fin 7)) :=
  allF7.image (fun v => ({v} : Finset (Fin 7)))

private def tOneFaces : Finset (Finset (Fin 7)) :=
  { {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {0, 6},
    {1, 2}, {1, 3}, {1, 4}, {1, 5}, {1, 6},
    {2, 3}, {2, 4}, {2, 5}, {2, 6},
    {3, 4}, {3, 5}, {3, 6},
    {4, 5}, {4, 6},
    {5, 6} }

private def tTwoFaces : Finset (Finset (Fin 7)) :=
  { {0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2},
    {0, 2, 3}, {1, 3, 4}, {2, 4, 5}, {3, 5, 6}, {4, 6, 0}, {5, 0, 1}, {6, 1, 2} }

private def torusFaces : Finset (Finset (Fin 7)) :=
  tZeroFaces ∪ tOneFaces ∪ tTwoFaces ∪ {allF7}

private def torusDim (f : Finset (Fin 7)) : ℕ :=
  if f.card = 1 then 0 else if f.card = 2 then 1 else if f.card = 3 then 2 else 3

private lemma mem_allF7 (v : Fin 7) : v ∈ allF7 := by
  have h : ∀ u : Fin 7, u ∈ allF7 := by decide
  exact h v

private lemma subset_allF7 (s : Finset (Fin 7)) : s ⊆ allF7 := by
  intro v _
  exact mem_allF7 v

private lemma mem_torusFaces_of_card_one {s : Finset (Fin 7)} (hc : s.card = 1) :
    s ∈ torusFaces := by
  rcases Finset.card_eq_one.mp hc with ⟨v, rfl⟩
  have hv : ({v} : Finset (Fin 7)) ∈ tZeroFaces :=
    Finset.mem_image.mpr ⟨v, mem_allF7 v, rfl⟩
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))

private lemma mem_tOneFaces_of_ne {a b : Fin 7} (hab : a ≠ b) :
    ({a, b} : Finset (Fin 7)) ∈ tOneFaces := by
  have h : ∀ u v : Fin 7, u ≠ v → ({u, v} : Finset (Fin 7)) ∈ tOneFaces := by decide
  exact h a b hab

private lemma mem_torusFaces_of_card_two {s : Finset (Fin 7)} (hc : s.card = 2) :
    s ∈ torusFaces := by
  rcases Finset.card_eq_two.mp hc with ⟨a, b, hab, rfl⟩
  exact Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_tOneFaces_of_ne hab)))

private lemma tZeroFaces_card : ∀ g ∈ tZeroFaces, g.card = 1 := by
  intro g hg
  rcases Finset.mem_image.mp hg with ⟨v, _, rfl⟩
  exact Finset.card_singleton v

private lemma tOneFaces_card : ∀ g ∈ tOneFaces, g.card = 2 := by
  decide

private lemma tTwoFaces_card : ∀ g ∈ tTwoFaces, g.card = 3 := by
  decide

private lemma allF7_card : allF7.card = 7 := by
  decide

private lemma torusFaces_card_cases {f : Finset (Fin 7)} (hf : f ∈ torusFaces) :
    (f.card = 1 ∧ torusDim f = 0) ∨
    (f.card = 2 ∧ torusDim f = 1) ∨
    (f.card = 3 ∧ torusDim f = 2) ∨
    (f = allF7 ∧ f.card = 7 ∧ torusDim f = 3) := by
  rcases Finset.mem_union.mp hf with h012 | h3
  · rcases Finset.mem_union.mp h012 with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · have hc := tZeroFaces_card f h0
        exact Or.inl ⟨hc, by simp [torusDim, hc]⟩
      · have hc := tOneFaces_card f h1
        exact Or.inr (Or.inl ⟨hc, by simp [torusDim, hc]⟩)
    · have hc := tTwoFaces_card f h2
      exact Or.inr (Or.inr (Or.inl ⟨hc, by simp [torusDim, hc]⟩))
  · have heq : f = allF7 := Finset.mem_singleton.mp h3
    subst heq
    exact Or.inr (Or.inr (Or.inr ⟨rfl, allF7_card, by simp [torusDim, allF7_card]⟩))

private lemma torusComplex_strict_mono :
    ∀ f₁ ∈ torusFaces, ∀ f₂ ∈ torusFaces, f₁ ⊂ f₂ → torusDim f₁ < torusDim f₂ := by
  intro f₁ hf₁ f₂ hf₂ hss
  have hlt : f₁.card < f₂.card := Finset.card_lt_card hss
  rcases torusFaces_card_cases hf₁ with ⟨h1, d1⟩ | ⟨h1, d1⟩ | ⟨h1, d1⟩ | ⟨_, h1, d1⟩ <;>
  rcases torusFaces_card_cases hf₂ with ⟨h2, d2⟩ | ⟨h2, d2⟩ | ⟨h2, d2⟩ | ⟨_, h2, d2⟩ <;>
  omega

private lemma torusComplex_inter_closed :
    ∀ f₁ ∈ torusFaces, ∀ f₂ ∈ torusFaces, (f₁ ∩ f₂).Nonempty →
      f₁ ∩ f₂ ∈ torusFaces ∧
      torusDim (f₁ ∩ f₂) ≤ min (torusDim f₁) (torusDim f₂) ∧
      (torusDim (f₁ ∩ f₂) = torusDim f₁ ↔ f₁ ⊆ f₂) ∧
      (torusDim (f₁ ∩ f₂) = torusDim f₂ ↔ f₂ ⊆ f₁) := by
  intro f₁ hf₁ f₂ hf₂ hne
  by_cases h12 : f₁ ⊆ f₂
  · have hinter : f₁ ∩ f₂ = f₁ := Finset.inter_eq_left.mpr h12
    rw [hinter]
    refine ⟨hf₁, ?_, ⟨fun _ => h12, fun _ => rfl⟩, ?_⟩
    · by_cases heq : f₁ = f₂
      · subst heq; exact le_min le_rfl le_rfl
      · have hlt : torusDim f₁ < torusDim f₂ :=
          torusComplex_strict_mono f₁ hf₁ f₂ hf₂ (Finset.ssubset_iff_subset_ne.mpr ⟨h12, heq⟩)
        exact le_min le_rfl (le_of_lt hlt)
    · constructor
      · intro hd
        by_contra hnot
        have hlt : torusDim f₁ < torusDim f₂ :=
          torusComplex_strict_mono f₁ hf₁ f₂ hf₂
            (Finset.ssubset_iff_subset_ne.mpr ⟨h12, fun h => hnot (h ▸ Finset.Subset.rfl)⟩)
        omega
      · intro h21
        have heq : f₁ = f₂ := Finset.Subset.antisymm h12 h21
        rw [heq]
  · by_cases h21 : f₂ ⊆ f₁
    · have hinter : f₁ ∩ f₂ = f₂ := Finset.inter_eq_right.mpr h21
      rw [hinter]
      have hne12 : f₂ ≠ f₁ := fun h => h12 (h ▸ Finset.Subset.rfl)
      have hlt : torusDim f₂ < torusDim f₁ :=
        torusComplex_strict_mono f₂ hf₂ f₁ hf₁ (Finset.ssubset_iff_subset_ne.mpr ⟨h21, hne12⟩)
      refine ⟨hf₂, le_min (le_of_lt hlt) le_rfl, ?_, ⟨fun _ => h21, fun _ => rfl⟩⟩
      constructor
      · intro hd; omega
      · intro h; exact absurd h h12
    · have hss1 : f₁ ∩ f₂ ⊂ f₁ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun h => h12 (h ▸ Finset.inter_subset_right)⟩
      have hss2 : f₁ ∩ f₂ ⊂ f₂ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_right, fun h => h21 (h ▸ Finset.inter_subset_left)⟩
      have hlt1 : (f₁ ∩ f₂).card < f₁.card := Finset.card_lt_card hss1
      have hlt2 : (f₁ ∩ f₂).card < f₂.card := Finset.card_lt_card hss2
      have hpos : 1 ≤ (f₁ ∩ f₂).card := Finset.one_le_card.mpr hne
      have hnot_top1 : f₁ ≠ allF7 := by
        intro h; apply h21; subst h; exact subset_allF7 f₂
      have hnot_top2 : f₂ ≠ allF7 := by
        intro h; apply h12; subst h; exact subset_allF7 f₁
      have hle2 : (f₁ ∩ f₂).card ≤ 2 := by
        rcases torusFaces_card_cases hf₁ with ⟨c1, _⟩ | ⟨c1, _⟩ | ⟨c1, _⟩ | ⟨ht1, _, _⟩
        · omega
        · omega
        · omega
        · exact absurd ht1 hnot_top1
      have hmem : f₁ ∩ f₂ ∈ torusFaces := by
        rcases (show (f₁ ∩ f₂).card = 1 ∨ (f₁ ∩ f₂).card = 2 by omega) with hc1 | hc2
        · exact mem_torusFaces_of_card_one hc1
        · exact mem_torusFaces_of_card_two hc2
      have hdim_lt1 : torusDim (f₁ ∩ f₂) < torusDim f₁ :=
        torusComplex_strict_mono (f₁ ∩ f₂) hmem f₁ hf₁ hss1
      have hdim_lt2 : torusDim (f₁ ∩ f₂) < torusDim f₂ :=
        torusComplex_strict_mono (f₁ ∩ f₂) hmem f₂ hf₂ hss2
      refine ⟨hmem, le_min (le_of_lt hdim_lt1) (le_of_lt hdim_lt2), ?_, ?_⟩
      · constructor
        · intro h; omega
        · intro h; exact absurd h h12
      · constructor
        · intro h; omega
        · intro h; exact absurd h h21

private lemma torusComplex_graded_cover :
    ∀ f ∈ torusFaces, ∀ d : ℕ, torusDim f = d + 1 →
      (∃ g ∈ torusFaces, g ⊆ f ∧ torusDim g = d) ∧
      ∀ v ∈ f, ∃ g ∈ torusFaces, g ⊆ f ∧ torusDim g = d ∧ v ∈ g := by
  intro f hf d hd
  rcases torusFaces_card_cases hf with ⟨_, d0⟩ | ⟨hc2, d1⟩ | ⟨hc3, d2⟩ | ⟨rfl, _, d3⟩
  · omega
  · have hd0 : d = 0 := by omega
    subst hd0
    have hcov : ∀ v ∈ f, ∃ g ∈ torusFaces, g ⊆ f ∧ torusDim g = 0 ∧ v ∈ g := by
      intro v hv
      refine ⟨{v}, mem_torusFaces_of_card_one (Finset.card_singleton v),
        Finset.singleton_subset_iff.mpr hv, by simp [torusDim], Finset.mem_singleton_self v⟩
    rcases Finset.card_pos.mp (by omega : 0 < f.card) with ⟨v, hv⟩
    rcases hcov v hv with ⟨g, hg, hsub, hdg, _⟩
    exact ⟨⟨g, hg, hsub, hdg⟩, hcov⟩
  · have hd1 : d = 1 := by omega
    subst hd1
    have hcov : ∀ v ∈ f, ∃ g ∈ torusFaces, g ⊆ f ∧ torusDim g = 1 ∧ v ∈ g := by
      intro v hv
      have hrem : 0 < (f.erase v).card := by
        rw [Finset.card_erase_of_mem hv]
        omega
      rcases Finset.card_pos.mp hrem with ⟨w, hw⟩
      have hne : w ≠ v := (Finset.mem_erase.mp hw).1
      have hwf : w ∈ f := (Finset.mem_erase.mp hw).2
      have hc : ({v, w} : Finset (Fin 7)).card = 2 := Finset.card_pair hne.symm
      refine ⟨{v, w}, mem_torusFaces_of_card_two hc, ?_, by simp [torusDim, hc],
        Finset.mem_insert_self v {w}⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv
      · rw [Finset.mem_singleton.mp hx']; exact hwf
    rcases Finset.card_pos.mp (by omega : 0 < f.card) with ⟨v, hv⟩
    rcases hcov v hv with ⟨g, hg, hsub, hdg, _⟩
    exact ⟨⟨g, hg, hsub, hdg⟩, hcov⟩
  · have hd2 : d = 2 := by omega
    subst hd2
    have htri : ∀ v ∈ allF7, ∃ t ∈ tTwoFaces, v ∈ t := by decide
    have hcov : ∀ v ∈ allF7, ∃ g ∈ torusFaces, g ⊆ allF7 ∧ torusDim g = 2 ∧ v ∈ g := by
      intro v hv
      rcases htri v hv with ⟨t, ht, hvt⟩
      have hct := tTwoFaces_card t ht
      refine ⟨t, Finset.mem_union_left _ (Finset.mem_union_right _ ht),
        subset_allF7 t, by simp [torusDim, hct], hvt⟩
    rcases hcov 0 (mem_allF7 0) with ⟨g, hg, hsub, hdg, _⟩
    exact ⟨⟨g, hg, hsub, hdg⟩, hcov⟩

private def torusComplex : CombinatorialFaceComplex (Fin 7) where
  faces := torusFaces
  dim := torusDim
  nonempty_of_mem := by
    intro f hf
    rcases torusFaces_card_cases hf with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;>
    exact Finset.card_pos.mp (by omega)
  dim_zero_iff := by
    intro f hf
    rcases torusFaces_card_cases hf with ⟨h, d⟩ | ⟨h, d⟩ | ⟨h, d⟩ | ⟨_, h, d⟩ <;> omega
  dim_one_iff := by
    intro f hf
    rcases torusFaces_card_cases hf with ⟨h, d⟩ | ⟨h, d⟩ | ⟨h, d⟩ | ⟨_, h, d⟩ <;> omega
  vertex_mem := by
    intro _ _ v _
    exact mem_torusFaces_of_card_one (Finset.card_singleton v)
  strict_mono := torusComplex_strict_mono
  graded_cover := torusComplex_graded_cover
  inter_closed := torusComplex_inter_closed

private lemma torus_triangle_hasCycleBoundary {t : Finset (Fin 7)}
    (ht : t ∈ torusComplex.faces) (hdim : torusComplex.dim t = 2) :
    HasCycleBoundary torusComplex t := by
  have hct : t.card = 3 := by
    dsimp [torusComplex] at hdim
    rcases torusFaces_card_cases ht with ⟨_, d⟩ | ⟨_, d⟩ | ⟨c, _⟩ | ⟨_, _, d⟩ <;>
    first | exact c | omega
  intro v hv
  unfold boundaryVertexDeg boundaryFaces
  have hfilt : (torusComplex.faces.filter (fun g => g ⊂ t)).filter
      (fun e => torusComplex.dim e = 1 ∧ v ∈ e) =
      (t.erase v).image (fun w => ({v, w} : Finset (Fin 7))) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨⟨he, hss⟩, hd1, hve⟩
      have hce : e.card = 2 := (torusComplex.dim_one_iff e he).mp hd1
      have her : (e.erase v).card = 1 := by
        rw [Finset.card_erase_of_mem hve, hce]
      rcases Finset.card_eq_one.mp her with ⟨w, hw⟩
      have hwe : w ∈ e.erase v := hw ▸ Finset.mem_singleton_self w
      have hne : w ≠ v := (Finset.mem_erase.mp hwe).1
      have hwt : w ∈ t := hss.1 (Finset.mem_erase.mp hwe).2
      refine ⟨w, ⟨hne, hwt⟩, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact hve
        · exact (Finset.mem_erase.mp hwe).2
      · intro hxe
        by_cases hxv : x = v
        · exact Or.inl hxv
        · have hx' : x ∈ e.erase v := Finset.mem_erase.mpr ⟨hxv, hxe⟩
          rw [hw, Finset.mem_singleton] at hx'
          exact Or.inr hx'
    · rintro ⟨w, ⟨hne, hwt⟩, rfl⟩
      have hc : ({v, w} : Finset (Fin 7)).card = 2 := Finset.card_pair hne.symm
      have he : ({v, w} : Finset (Fin 7)) ∈ torusComplex.faces :=
        mem_torusFaces_of_card_two hc
      have hsub : ({v, w} : Finset (Fin 7)) ⊆ t := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv
        · rw [Finset.mem_singleton.mp hx']; exact hwt
      have hss : ({v, w} : Finset (Fin 7)) ⊂ t := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
        intro heq
        rw [heq] at hc
        omega
      exact ⟨⟨he, hss⟩, by simp [torusComplex, torusDim, hc], Finset.mem_insert_self v {w}⟩
  rw [hfilt, Finset.card_image_of_injOn]
  · rw [Finset.card_erase_of_mem hv, hct]
  · intro w₁ hw₁ w₂ hw₂ heq
    have hne1 : w₁ ≠ v := (Finset.mem_erase.mp hw₁).1
    dsimp only at heq
    have hmem : w₁ ∈ ({v, w₂} : Finset (Fin 7)) := by
      rw [← heq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
    rcases Finset.mem_insert.mp hmem with h | h
    · exact absurd h hne1
    · exact Finset.mem_singleton.mp h

private lemma torus_boundary_allF7 :
    boundaryFaces torusComplex allF7 = tZeroFaces ∪ tOneFaces ∪ tTwoFaces := by
  ext g
  simp only [boundaryFaces, torusComplex, torusFaces, Finset.mem_filter, Finset.mem_union,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h012 | rfl, hss⟩
    · exact h012
    · exact absurd Finset.Subset.rfl hss.2
  · intro h012
    refine ⟨Or.inl h012, Finset.ssubset_iff_subset_ne.mpr ⟨subset_allF7 g, ?_⟩⟩
    intro heq
    subst heq
    have hc7 : allF7.card = 7 := allF7_card
    rcases h012 with (h0 | h1) | h2
    · have := tZeroFaces_card allF7 h0; omega
    · have := tOneFaces_card allF7 h1; omega
    · have := tTwoFaces_card allF7 h2; omega

private lemma torus_boundaryEuler_allF7 :
    boundaryEuler torusComplex allF7 = 0 := by
  unfold boundaryEuler
  rw [torus_boundary_allF7]
  have hd01 : Disjoint tZeroFaces tOneFaces := by
    rw [Finset.disjoint_left]
    intro g h0 h1
    have c0 := tZeroFaces_card g h0
    have c1 := tOneFaces_card g h1
    omega
  have hd01_2 : Disjoint (tZeroFaces ∪ tOneFaces) tTwoFaces := by
    rw [Finset.disjoint_left]
    intro g h01 h2
    have c2 := tTwoFaces_card g h2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have c0 := tZeroFaces_card g h0; omega
    · have c1 := tOneFaces_card g h1; omega
  rw [Finset.sum_union hd01_2, Finset.sum_union hd01]
  have s0 : ∑ g ∈ tZeroFaces, (-1 : ℤ) ^ torusComplex.dim g = 7 := by
    have hc : ∑ g ∈ tZeroFaces, (-1 : ℤ) ^ torusComplex.dim g = ∑ _g ∈ tZeroFaces, (1 : ℤ) :=
      Finset.sum_congr rfl (fun g hg => by
        have c := tZeroFaces_card g hg; simp [torusComplex, torusDim, c])
    rw [hc, sum_const_int, mul_one]
    have hcard : tZeroFaces.card = 7 := by decide
    rw [hcard]; rfl
  have s1 : ∑ g ∈ tOneFaces, (-1 : ℤ) ^ torusComplex.dim g = -21 := by
    have hc : ∑ g ∈ tOneFaces, (-1 : ℤ) ^ torusComplex.dim g = ∑ _g ∈ tOneFaces, (-1 : ℤ) :=
      Finset.sum_congr rfl (fun g hg => by
        have c := tOneFaces_card g hg; simp [torusComplex, torusDim, c])
    rw [hc, sum_const_int]
    have hcard : tOneFaces.card = 21 := by decide
    rw [hcard]; rfl
  have s2 : ∑ g ∈ tTwoFaces, (-1 : ℤ) ^ torusComplex.dim g = 14 := by
    have hc : ∑ g ∈ tTwoFaces, (-1 : ℤ) ^ torusComplex.dim g = ∑ _g ∈ tTwoFaces, (1 : ℤ) :=
      Finset.sum_congr rfl (fun g hg => by
        have c := tTwoFaces_card g hg; simp [torusComplex, torusDim, c])
    rw [hc, sum_const_int, mul_one]
    have hcard : tTwoFaces.card = 14 := by decide
    rw [hcard]; rfl
  rw [s0, s1, s2]
  rfl

private lemma part3_counterexample :
    ∃ K : CombinatorialFaceComplex (Fin 7),
      (∀ f ∈ K.faces, 1 ≤ K.dim f → K.dim f ≤ 2 →
        boundaryEuler K f = sphereEuler (K.dim f)) ∧
      (∀ f ∈ K.faces, K.dim f = 2 → HasCycleBoundary K f) ∧
      (∀ e ∈ K.faces, K.dim e = 1 →
        (K.faces.filter (fun t => K.dim t = 2 ∧ e ⊆ t)).card = 2) ∧
      ¬ IsEulerianComplex K ∧
      ∃ f ∈ K.faces, K.dim f = 3 ∧ boundaryEuler K f = 0 := by
  refine ⟨torusComplex, ?_, ?_, ?_, ?_, allF7, ?_, ?_, torus_boundaryEuler_allF7⟩
  · intro f hf hge hle
    rcases (show torusComplex.dim f = 1 ∨ torusComplex.dim f = 2 by omega) with hd1 | hd2
    · rw [hd1]
      exact boundaryEuler_dim_one torusComplex hf hd1
    · rw [hd2]
      exact boundaryEuler_dim_two torusComplex hf hd2
        (torus_triangle_hasCycleBoundary hf hd2)
  · intro f hf hd2
    exact torus_triangle_hasCycleBoundary hf hd2
  · intro e he hd1
    have he1 : e ∈ tOneFaces := by
      have hce : e.card = 2 := (torusComplex.dim_one_iff e he).mp hd1
      rcases Finset.card_eq_two.mp hce with ⟨a, b, hab, rfl⟩
      exact mem_tOneFaces_of_ne hab
    have hfilt : torusComplex.faces.filter (fun t => torusComplex.dim t = 2 ∧ e ⊆ t) =
        tTwoFaces.filter (fun t => e ⊆ t) := by
      ext t
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ht, hdt, hsub⟩
        have hct : t.card = 3 := by
          dsimp [torusComplex] at hdt
          rcases torusFaces_card_cases ht with ⟨_, d⟩ | ⟨_, d⟩ | ⟨c, _⟩ | ⟨_, _, d⟩ <;>
          first | exact c | omega
        rcases Finset.mem_union.mp ht with h012 | h3
        · rcases Finset.mem_union.mp h012 with h01 | h2
          · rcases Finset.mem_union.mp h01 with h0 | h1
            · have := tZeroFaces_card t h0; omega
            · have := tOneFaces_card t h1; omega
          · exact ⟨h2, hsub⟩
        · rw [Finset.mem_singleton.mp h3] at hct
          have := allF7_card; omega
      · rintro ⟨ht2, hsub⟩
        have hct := tTwoFaces_card t ht2
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ ht2),
          by simp [torusComplex, torusDim, hct], hsub⟩
    rw [hfilt]
    have hdeg : ∀ u ∈ tOneFaces, (tTwoFaces.filter (fun t => u ⊆ t)).card = 2 := by decide
    exact hdeg e he1
  · intro heul
    have hmem : allF7 ∈ torusComplex.faces :=
      Finset.mem_union_right _ (Finset.mem_singleton_self allF7)
    have hdim : torusComplex.dim allF7 = 3 := by simp [torusComplex, torusDim, allF7_card]
    have h1 : boundaryEuler torusComplex allF7 = sphereEuler (torusComplex.dim allF7) :=
      heul allF7 hmem (by omega)
    rw [torus_boundaryEuler_allF7, hdim] at h1
    exact absurd h1 (by decide)
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self allF7)
  · simp [torusComplex, torusDim, allF7_card]

end OMA.S_mo_334926.Proof

theorem OMA.solution : type_of% @OMA.S_mo_334926.main := by
  refine ⟨?_, OMA.S_mo_334926.Proof.part2_counterexample,
    OMA.S_mo_334926.Proof.part3_counterexample, ?_⟩
  · intro V _ K
    exact ⟨fun f₁ hf₁ f₂ hf₂ hne hdim hnon =>
        OMA.S_mo_334926.Proof.inter_dim_lt_of_ne_eq_dim K hf₁ hf₂ hne hdim hnon,
      fun f hf hpos => OMA.S_mo_334926.Proof.two_le_card_of_pos_dim K hf hpos⟩
  · intro V _ K hdim2 hcyc
    exact OMA.S_mo_334926.Proof.part4_positive K hdim2 hcyc
