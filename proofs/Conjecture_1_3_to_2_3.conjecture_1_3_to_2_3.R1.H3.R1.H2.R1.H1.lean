import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1_H2_R1

-- Step Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction
-- Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R1.H3.R1.H2.R1
-- Credit: @Euophrys
--
-- Stable-sorting bound e(P) ≤ C(|L|+|R|, |L|) · e(x < y), with L = ↓x \ ↓y and R = ↑y \ ↑x.
-- The idea is from a Left to Solve note on this problem (2026-12-02); the extension
-- existence and injectivity arguments follow the R2.H1 proof by @dogaozden.
-- Construction: the positions S = f(L ∪ R) are reassigned, L first then R, each keeping
-- its old relative order (kth S k is the k-th smallest element of S). The resulting map is
-- an extension with x before y, and (sorted extension, ranks in S of f(L)) determines f.

namespace OMA.ShuffleSort
open Finset

/-- The `k`-th smallest element (0-indexed) of a finite set of naturals. -/
noncomputable def kth (S : Finset ℕ) (k : ℕ) : ℕ :=
  if h : k < S.card then S.orderEmbOfFin rfl ⟨k, h⟩ else 0

lemma kth_mem {S : Finset ℕ} {k : ℕ} (h : k < S.card) : kth S k ∈ S := by
  unfold kth; rw [dif_pos h]; exact Finset.orderEmbOfFin_mem _ _ _

lemma kth_lt_kth {S : Finset ℕ} {j k : ℕ} (hk : k < S.card) (hjk : j < k) :
    kth S j < kth S k := by
  unfold kth; rw [dif_pos hk, dif_pos (hjk.trans hk)]
  exact (S.orderEmbOfFin rfl).strictMono (by simpa [Fin.lt_def] using hjk)

lemma kth_le_kth {S : Finset ℕ} {j k : ℕ} (hk : k < S.card) (hjk : j ≤ k) :
    kth S j ≤ kth S k := by
  rcases hjk.lt_or_eq with h | h
  · exact (kth_lt_kth hk h).le
  · rw [h]

lemma kth_inj {S : Finset ℕ} {j k : ℕ} (hj : j < S.card) (hk : k < S.card)
    (h : kth S j = kth S k) : j = k := by
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · exact absurd h (kth_lt_kth hk hjk).ne
  · exact hjk
  · exact absurd h (kth_lt_kth hj hjk).ne'

/-- Counting the elements below a threshold through the order embedding. -/
lemma card_filter_lt_eq (S : Finset ℕ) (v : ℕ) :
    #{s ∈ S | s < v} = #(Finset.univ.filter (fun j : Fin S.card => S.orderEmbOfFin rfl j < v)) := by
  symm
  apply Finset.card_nbij (fun j => S.orderEmbOfFin rfl j)
  · intro j hj
    have hj' : S.orderEmbOfFin rfl j < v := by simpa using hj
    simpa using And.intro (Finset.orderEmbOfFin_mem S rfl j) hj'
  · intro a _ b _ hab
    exact (S.orderEmbOfFin rfl).injective hab
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_filter] at hs
    have : s ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hs.1
    obtain ⟨j, rfl⟩ := this
    exact ⟨j, by simpa using hs.2, rfl⟩

lemma kth_lt_iff {S : Finset ℕ} {k v : ℕ} (hk : k < S.card) :
    kth S k < v ↔ k < #{s ∈ S | s < v} := by
  rw [card_filter_lt_eq]
  have hkth : kth S k = S.orderEmbOfFin rfl ⟨k, hk⟩ := by unfold kth; rw [dif_pos hk]
  rw [hkth]
  constructor
  · intro h
    have hsub : (Finset.Iic (⟨k, hk⟩ : Fin S.card)) ⊆
        (Finset.univ.filter (fun j : Fin S.card => S.orderEmbOfFin rfl j < v)) := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_lt ((S.orderEmbOfFin rfl).monotone hj) h
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    simpa using this
  · intro h
    by_contra hv
    rw [not_lt] at hv
    have hsub : (Finset.univ.filter (fun j : Fin S.card => S.orderEmbOfFin rfl j < v)) ⊆
        Finset.Iio (⟨k, hk⟩ : Fin S.card) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hjk
      rw [not_lt] at hjk
      have := (S.orderEmbOfFin rfl).monotone hjk
      omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    simp at this
    omega

lemma kth_le_iff {S : Finset ℕ} {k v : ℕ} (hk : k < S.card) :
    kth S k ≤ v ↔ k < #{s ∈ S | s ≤ v} := by
  rw [← Nat.lt_succ_iff, kth_lt_iff hk]
  simp only [Nat.lt_succ_iff]

/-- Two elements of a finite set with the same rank are equal. -/
lemma eq_of_rank_eq {B : Finset ℕ} {u v : ℕ} (hu : u ∈ B) (hv : v ∈ B)
    (h : #{b ∈ B | b < u} = #{b ∈ B | b < v}) : u = v := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with huv | huv
  · have hss : {b ∈ B | b < u} ⊂ {b ∈ B | b < v} := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
      · intro b hb
        rw [Finset.mem_filter] at hb ⊢
        exact ⟨hb.1, hb.2.trans huv⟩
      · intro heq
        have : u ∈ ({b ∈ B | b < v} : Finset ℕ) := Finset.mem_filter.2 ⟨hu, huv⟩
        rw [← heq, Finset.mem_filter] at this
        exact lt_irrefl _ this.2
    exact absurd h (Finset.card_lt_card hss).ne
  · have hss : {b ∈ B | b < v} ⊂ {b ∈ B | b < u} := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
      · intro b hb
        rw [Finset.mem_filter] at hb ⊢
        exact ⟨hb.1, hb.2.trans huv⟩
      · intro heq
        have : v ∈ ({b ∈ B | b < u} : Finset ℕ) := Finset.mem_filter.2 ⟨hv, huv⟩
        rw [← heq, Finset.mem_filter] at this
        exact lt_irrefl _ this.2
    exact absurd h (Finset.card_lt_card hss).ne'


section Construction
open Classical

variable {P : Type} [Fintype P] [PartialOrder P]

/-- Elements below `x` but not below `y` (inclusive principal sets). -/
noncomputable def Ls (x y : P) : Finset P := Finset.univ.filter (fun z => z ≤ x ∧ ¬ z ≤ y)
/-- Elements above `y` but not above `x`. -/
noncomputable def Rs (x y : P) : Finset P := Finset.univ.filter (fun z => y ≤ z ∧ ¬ x ≤ z)

variable (x y : P) (f : P → ℕ)

/-- The positions occupied by `L ∪ R`. -/
noncomputable def Sv : Finset ℕ := (Ls x y ∪ Rs x y).image f

/-- New rank inside `Sv`: `L` first, then `R`, each in its old relative order. -/
noncomputable def nr (q : P) : ℕ :=
  if q ∈ Ls x y then #{l ∈ Ls x y | f l < f q}
  else #(Ls x y) + #{r ∈ Rs x y | f r < f q}

/-- The stably sorted ranking. -/
noncomputable def Tf (q : P) : ℕ :=
  if q ∈ Ls x y ∪ Rs x y then kth (Sv x y f) (nr x y f q) else f q

/-- Which positions of `Sv` the elements of `L` occupied. -/
noncomputable def pat : Finset ℕ := (Ls x y).image (fun l => #{s ∈ Sv x y f | s < f l})

variable {x y f}

lemma mem_Ls {z : P} : z ∈ Ls x y ↔ z ≤ x ∧ ¬ z ≤ y := by simp [Ls]
lemma mem_Rs {z : P} : z ∈ Rs x y ↔ y ≤ z ∧ ¬ x ≤ z := by simp [Rs]

lemma disj_LR (hyx : ¬ y ≤ x) : Disjoint (Ls x y) (Rs x y) := by
  rw [Finset.disjoint_left]
  intro z hL hR
  rw [mem_Ls] at hL; rw [mem_Rs] at hR
  exact hyx (hR.1.trans hL.1)

lemma not_L_of_R (hyx : ¬ y ≤ x) {z : P} (hz : z ∈ Rs x y) : z ∉ Ls x y :=
  fun h => Finset.disjoint_left.1 (disj_LR hyx) h hz

lemma card_Sv (hyx : ¬ y ≤ x) (hf : Function.Injective f) :
    #(Sv x y f) = #(Ls x y) + #(Rs x y) := by
  unfold Sv
  rw [Finset.card_image_of_injective _ hf, Finset.card_union_of_disjoint (disj_LR hyx)]

lemma card_filter_image_lt (hf : Function.Injective f) (A : Finset P) (v : ℕ) :
    #{s ∈ A.image f | s < v} = #{a ∈ A | f a < v} := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf]

lemma rank_lt_of_lt (A : Finset P) {a b : P} (ha : a ∈ A) (hab : f a < f b) :
    #{l ∈ A | f l < f a} < #{l ∈ A | f l < f b} := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
  · intro l hl
    rw [Finset.mem_filter] at hl ⊢
    exact ⟨hl.1, hl.2.trans hab⟩
  · intro heq
    have : a ∈ ({l ∈ A | f l < f b} : Finset P) := Finset.mem_filter.2 ⟨ha, hab⟩
    rw [← heq, Finset.mem_filter] at this
    exact lt_irrefl _ this.2

lemma rank_le_of_le (A : Finset P) {a b : P} (hab : f a ≤ f b) :
    #{l ∈ A | f l < f a} ≤ #{l ∈ A | f l < f b} := by
  apply Finset.card_le_card
  intro l hl
  rw [Finset.mem_filter] at hl ⊢
  exact ⟨hl.1, lt_of_lt_of_le hl.2 hab⟩

lemma rank_lt_card (A : Finset P) {a : P} (ha : a ∈ A) : #{l ∈ A | f l < f a} < #A := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have : a ∈ ({l ∈ A | f l < f a} : Finset P) := by rw [heq]; exact ha
  rw [Finset.mem_filter] at this
  exact lt_irrefl _ this.2

lemma rank_lt_le (A : Finset P) {a : P} (ha : a ∈ A) :
    #{l ∈ A | f l < f a} < #{l ∈ A | f l ≤ f a} := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
  · intro l hl
    rw [Finset.mem_filter] at hl ⊢
    exact ⟨hl.1, hl.2.le⟩
  · intro heq
    have : a ∈ ({l ∈ A | f l ≤ f a} : Finset P) := Finset.mem_filter.2 ⟨ha, le_rfl⟩
    rw [← heq, Finset.mem_filter] at this
    exact lt_irrefl _ this.2

lemma nr_L {q : P} (hq : q ∈ Ls x y) : nr x y f q = #{l ∈ Ls x y | f l < f q} := by
  unfold nr; rw [if_pos hq]

lemma nr_R (hyx : ¬ y ≤ x) {q : P} (hq : q ∈ Rs x y) :
    nr x y f q = #(Ls x y) + #{r ∈ Rs x y | f r < f q} := by
  unfold nr; rw [if_neg (not_L_of_R hyx hq)]

lemma nr_L_lt {q : P} (hq : q ∈ Ls x y) : nr x y f q < #(Ls x y) := by
  rw [nr_L hq]; exact rank_lt_card _ hq

lemma nr_lt (hyx : ¬ y ≤ x) (hf : Function.Injective f) {q : P}
    (hq : q ∈ Ls x y ∪ Rs x y) : nr x y f q < #(Sv x y f) := by
  rw [card_Sv hyx hf]
  rcases Finset.mem_union.1 hq with h | h
  · exact (nr_L_lt h).trans_le (Nat.le_add_right _ _)
  · rw [nr_R hyx h]
    have := rank_lt_card (f := f) _ h
    omega

lemma Tf_Q {q : P} (hq : q ∈ Ls x y ∪ Rs x y) : Tf x y f q = kth (Sv x y f) (nr x y f q) := by
  unfold Tf; rw [if_pos hq]

lemma Tf_out {q : P} (hq : q ∉ Ls x y ∪ Rs x y) : Tf x y f q = f q := by
  unfold Tf; rw [if_neg hq]

lemma Tf_mem (hyx : ¬ y ≤ x) (hf : Function.Injective f) {q : P}
    (hq : q ∈ Ls x y ∪ Rs x y) : Tf x y f q ∈ Sv x y f := by
  rw [Tf_Q hq]; exact kth_mem (nr_lt hyx hf hq)

lemma Tf_le_self (hyx : ¬ y ≤ x) (hf : Function.Injective f) {q : P} (hq : q ∈ Ls x y) :
    Tf x y f q ≤ f q := by
  have hQ : q ∈ Ls x y ∪ Rs x y := Finset.mem_union_left _ hq
  rw [Tf_Q hQ, kth_le_iff (nr_lt hyx hf hQ), nr_L hq]
  refine lt_of_lt_of_le (rank_lt_le _ hq) ?_
  apply Finset.card_le_card_of_injOn f
  · intro l hl
    rw [Finset.mem_coe, Finset.mem_filter] at hl
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_image_of_mem f (Finset.mem_union_left _ hl.1), hl.2⟩
  · exact hf.injOn

lemma self_le_Tf (hyx : ¬ y ≤ x) (hf : Function.Injective f) {q : P} (hq : q ∈ Rs x y) :
    f q ≤ Tf x y f q := by
  have hQ : q ∈ Ls x y ∪ Rs x y := Finset.mem_union_right _ hq
  rw [Tf_Q hQ, ← not_lt, kth_lt_iff (nr_lt hyx hf hQ), nr_R hyx hq, not_lt]
  have hsub : ({s ∈ Sv x y f | s < f q} : Finset ℕ) ⊆
      (Ls x y).image f ∪ ({r ∈ Rs x y | f r < f q} : Finset P).image f := by
    intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs.1
    rcases Finset.mem_union.1 hz with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem f h)
    · exact Finset.mem_union_right _
        (Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨h, hs.2⟩))
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add Finset.card_image_le Finset.card_image_le

lemma Tf_monotone (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) (hf : Function.Injective f)
    (hm : Monotone f) : Monotone (Tf x y f) := by
  intro a b hab
  have hfab : f a ≤ f b := hm hab
  by_cases haL : a ∈ Ls x y
  · by_cases hbL : b ∈ Ls x y
    · -- both in L
      rw [Tf_Q (Finset.mem_union_left _ haL), Tf_Q (Finset.mem_union_left _ hbL)]
      apply kth_le_kth (nr_lt hyx hf (Finset.mem_union_left _ hbL))
      rw [nr_L haL, nr_L hbL]
      exact rank_le_of_le _ hfab
    · by_cases hbR : b ∈ Rs x y
      · -- a in L, b in R
        rw [Tf_Q (Finset.mem_union_left _ haL), Tf_Q (Finset.mem_union_right _ hbR)]
        apply kth_le_kth (nr_lt hyx hf (Finset.mem_union_right _ hbR))
        have h1 := nr_L_lt (f := f) haL
        rw [nr_R hyx hbR]
        omega
      · -- a in L, b outside
        have hbQ : b ∉ Ls x y ∪ Rs x y := by simp [hbL, hbR]
        rw [Tf_out hbQ]
        exact (Tf_le_self hyx hf haL).trans hfab
  · by_cases haR : a ∈ Rs x y
    · by_cases hbL : b ∈ Ls x y
      · exact absurd ((mem_Rs.1 haR).1.trans (hab.trans (mem_Ls.1 hbL).1)) hyx
      by_cases hbR : b ∈ Rs x y
      · -- both in R
        rw [Tf_Q (Finset.mem_union_right _ haR), Tf_Q (Finset.mem_union_right _ hbR)]
        apply kth_le_kth (nr_lt hyx hf (Finset.mem_union_right _ hbR))
        rw [nr_R hyx haR, nr_R hyx hbR]
        exact Nat.add_le_add_left (rank_le_of_le _ hfab) _
      · -- a in R, b outside: then x ≤ b
        have hbQ : b ∉ Ls x y ∪ Rs x y := by simp [hbL, hbR]
        have hyb : y ≤ b := (mem_Rs.1 haR).1.trans hab
        have hxb : x ≤ b := by
          by_contra h
          exact hbR (mem_Rs.2 ⟨hyb, h⟩)
        have haQ : a ∈ Ls x y ∪ Rs x y := Finset.mem_union_right _ haR
        rw [Tf_out hbQ, Tf_Q haQ, kth_le_iff (nr_lt hyx hf haQ), nr_R hyx haR]
        have hsub : (Ls x y ∪ ({r ∈ Rs x y | f r ≤ f a} : Finset P)).image f ⊆
            ({s ∈ Sv x y f | s ≤ f b} : Finset ℕ) := by
          intro s hs
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
          rw [Finset.mem_filter]
          rcases Finset.mem_union.1 hz with h | h
          · exact ⟨Finset.mem_image_of_mem f (Finset.mem_union_left _ h),
              hm ((mem_Ls.1 h).1.trans hxb)⟩
          · rw [Finset.mem_filter] at h
            exact ⟨Finset.mem_image_of_mem f (Finset.mem_union_right _ h.1), h.2.trans hfab⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hf, Finset.card_union_of_disjoint] at hc
        · have := rank_lt_le (f := f) (Rs x y) haR
          omega
        · exact Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (disj_LR hyx)
    · -- a outside
      have haQ : a ∉ Ls x y ∪ Rs x y := by simp [haL, haR]
      rw [Tf_out haQ]
      by_cases hbR : b ∈ Rs x y
      · exact hfab.trans (self_le_Tf hyx hf hbR)
      by_cases hbL : b ∈ Ls x y
      · -- a outside, b in L: then a ≤ y
        have hay : a ≤ y := by
          by_contra h
          exact haL (mem_Ls.2 ⟨hab.trans (mem_Ls.1 hbL).1, h⟩)
        have hbQ : b ∈ Ls x y ∪ Rs x y := Finset.mem_union_left _ hbL
        rw [Tf_Q hbQ, ← not_lt, kth_lt_iff (nr_lt hyx hf hbQ), nr_L hbL, not_lt]
        have hsub : ({s ∈ Sv x y f | s < f a} : Finset ℕ) ⊆
            ({l ∈ Ls x y | f l < f b} : Finset P).image f := by
          intro s hs
          rw [Finset.mem_filter] at hs
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs.1
          rcases Finset.mem_union.1 hz with h | h
          · exact Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨h, lt_of_lt_of_le hs.2 hfab⟩)
          · exact absurd (hm (hay.trans (mem_Rs.1 h).1)) (not_le.2 hs.2)
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      · have hbQ : b ∉ Ls x y ∪ Rs x y := by simp [hbL, hbR]
        rw [Tf_out hbQ]
        exact hfab

lemma nr_injOn (hyx : ¬ y ≤ x) (hf : Function.Injective f) {a b : P}
    (ha : a ∈ Ls x y ∪ Rs x y) (hb : b ∈ Ls x y ∪ Rs x y)
    (h : nr x y f a = nr x y f b) : a = b := by
  by_contra hne
  have hfne : f a ≠ f b := fun h' => hne (hf h')
  -- symmetric core: if f a < f b, then nr a < nr b
  have key : ∀ a b : P, a ∈ Ls x y ∪ Rs x y → b ∈ Ls x y ∪ Rs x y → f a < f b →
      nr x y f a ≠ nr x y f b := by
    intro a b ha hb hlt heq
    rcases Finset.mem_union.1 ha with haL | haR <;>
      rcases Finset.mem_union.1 hb with hbL | hbR
    · rw [nr_L haL, nr_L hbL] at heq
      exact (rank_lt_of_lt _ haL hlt).ne heq
    · have h1 := nr_L_lt (f := f) haL
      rw [nr_R hyx hbR] at heq
      omega
    · have h1 := nr_L_lt (f := f) hbL
      rw [nr_R hyx haR] at heq
      omega
    · rw [nr_R hyx haR, nr_R hyx hbR] at heq
      have := rank_lt_of_lt _ haR hlt
      omega
  rcases lt_or_gt_of_ne hfne with hlt | hlt
  · exact key a b ha hb hlt h
  · exact key b a hb ha hlt h.symm

lemma Tf_injective (hyx : ¬ y ≤ x) (hf : Function.Injective f) :
    Function.Injective (Tf x y f) := by
  intro a b h
  by_cases ha : a ∈ Ls x y ∪ Rs x y <;> by_cases hb : b ∈ Ls x y ∪ Rs x y
  · rw [Tf_Q ha, Tf_Q hb] at h
    exact nr_injOn hyx hf ha hb (kth_inj (nr_lt hyx hf ha) (nr_lt hyx hf hb) h)
  · have hm := Tf_mem hyx hf ha
    rw [h, Tf_out hb] at hm
    obtain ⟨z, hz, hzb⟩ := Finset.mem_image.1 hm
    exact absurd (hf hzb ▸ hz) hb
  · have hm := Tf_mem hyx hf hb
    rw [← h, Tf_out ha] at hm
    obtain ⟨z, hz, hza⟩ := Finset.mem_image.1 hm
    exact absurd (hf hza ▸ hz) ha
  · rw [Tf_out ha, Tf_out hb] at h
    exact hf h

lemma image_Tf (hyx : ¬ y ≤ x) (hf : Function.Injective f) :
    Finset.univ.image (Tf x y f) = Finset.univ.image f := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hv
    by_cases hq : q ∈ Ls x y ∪ Rs x y
    · obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (Tf_mem hyx hf hq)
      exact Finset.mem_image.2 ⟨z, Finset.mem_univ _, hz⟩
    · rw [Tf_out hq]; exact Finset.mem_image_of_mem f (Finset.mem_univ _)
  · rw [Finset.card_image_of_injective _ hf,
      Finset.card_image_of_injective _ (Tf_injective hyx hf)]

lemma range_Tf (hyx : ¬ y ≤ x) (hf : Function.Injective f) :
    Set.range (Tf x y f) = Set.range f := by
  have := congrArg (fun s : Finset ℕ => (s : Set ℕ)) (image_Tf hyx hf)
  simpa [Finset.coe_image] using this

lemma image_Tf_Q (hyx : ¬ y ≤ x) (hf : Function.Injective f) :
    (Ls x y ∪ Rs x y).image (Tf x y f) = Sv x y f := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
    exact Tf_mem hyx hf hq
  · rw [Finset.card_image_of_injective _ (Tf_injective hyx hf), card_Sv hyx hf,
      Finset.card_union_of_disjoint (disj_LR hyx)]

lemma Tf_x_lt_y (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) (hf : Function.Injective f) :
    Tf x y f x < Tf x y f y := by
  have hx : x ∈ Ls x y := mem_Ls.2 ⟨le_rfl, hxy⟩
  have hy : y ∈ Rs x y := mem_Rs.2 ⟨le_rfl, hxy⟩
  have hyQ : y ∈ Ls x y ∪ Rs x y := Finset.mem_union_right _ hy
  rw [Tf_Q (Finset.mem_union_left _ hx), Tf_Q hyQ]
  apply kth_lt_kth (nr_lt hyx hf hyQ)
  have := nr_L_lt (f := f) hx
  rw [nr_R hyx hy]
  omega

end Construction

section Counting
open Classical

variable {P : Type} [Fintype P] [PartialOrder P] {x y : P}

lemma rank_lt_card_nat {B : Finset ℕ} {u : ℕ} (hu : u ∈ B) : #{b ∈ B | b < u} < #B := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have : u ∈ ({b ∈ B | b < u} : Finset ℕ) := by rw [heq]; exact hu
  rw [Finset.mem_filter] at this
  exact lt_irrefl _ this.2

lemma image_L_char (g : P → ℕ) :
    (Ls x y).image g =
      (Sv x y g).filter (fun s => #{t ∈ Sv x y g | t < s} ∈ pat x y g) := by
  ext s
  constructor
  · intro hs
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hs
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_image_of_mem g (Finset.mem_union_left _ hl),
      Finset.mem_image_of_mem _ hl⟩
  · intro hs
    rw [Finset.mem_filter] at hs
    obtain ⟨l, hl, hrank⟩ := Finset.mem_image.1 hs.2
    have hgl : g l ∈ Sv x y g := Finset.mem_image_of_mem g (Finset.mem_union_left _ hl)
    rw [← eq_of_rank_eq hgl hs.1 hrank]
    exact Finset.mem_image_of_mem g hl

lemma image_R_eq (hyx : ¬ y ≤ x) {g : P → ℕ} (hg : Function.Injective g) :
    (Rs x y).image g = Sv x y g \ (Ls x y).image g := by
  have hd : Disjoint ((Ls x y).image g) ((Rs x y).image g) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 h2
    exact Finset.disjoint_left.1 (disj_LR hyx) ha (hg hab ▸ hb)
  unfold Sv
  rw [Finset.image_union, Finset.union_sdiff_cancel_left hd]

lemma reconstruct (hyx : ¬ y ≤ x) {f1 f2 : P → ℕ} (h1 : Function.Injective f1)
    (h2 : Function.Injective f2) (hT : Tf x y f1 = Tf x y f2)
    (hp : pat x y f1 = pat x y f2) : f1 = f2 := by
  have hS : Sv x y f1 = Sv x y f2 := by
    rw [← image_Tf_Q hyx h1, ← image_Tf_Q hyx h2, hT]
  have hB : (Ls x y).image f1 = (Ls x y).image f2 := by
    rw [image_L_char, image_L_char, hS, hp]
  have hR : (Rs x y).image f1 = (Rs x y).image f2 := by
    rw [image_R_eq hyx h1, image_R_eq hyx h2, hS, hB]
  have hn : ∀ q, q ∈ Ls x y ∪ Rs x y → nr x y f1 q = nr x y f2 q := by
    intro q hq
    have := congrFun hT q
    rw [Tf_Q hq, Tf_Q hq, hS] at this
    exact kth_inj (hS ▸ nr_lt hyx h1 hq) (nr_lt hyx h2 hq) this
  funext q
  by_cases hq : q ∈ Ls x y ∪ Rs x y
  · have hnq := hn q hq
    rcases Finset.mem_union.1 hq with hL | hRq
    · rw [nr_L hL, nr_L hL, ← card_filter_image_lt h1, ← card_filter_image_lt h2, hB] at hnq
      have m1 : f1 q ∈ (Ls x y).image f2 := hB ▸ Finset.mem_image_of_mem f1 hL
      exact eq_of_rank_eq m1 (Finset.mem_image_of_mem f2 hL) hnq
    · rw [nr_R hyx hRq, nr_R hyx hRq, ← card_filter_image_lt h1,
        ← card_filter_image_lt h2, hR] at hnq
      have m1 : f1 q ∈ (Rs x y).image f2 := hR ▸ Finset.mem_image_of_mem f1 hRq
      exact eq_of_rank_eq m1 (Finset.mem_image_of_mem f2 hRq) (by omega)
  · have := congrFun hT q
    rwa [Tf_out hq, Tf_out hq] at this

/-- The sorted ranking as an order homomorphism (junk value when not monotone). -/
noncomputable def TO (x y : P) (f : P →o ℕ) : P →o ℕ :=
  if h : Monotone (Tf x y f) then ⟨Tf x y f, h⟩ else f

lemma TO_coe (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) {f : P →o ℕ} (hf : Function.Injective f) :
    (TO x y f : P → ℕ) = Tf x y f := by
  unfold TO
  rw [dif_pos (Tf_monotone hxy hyx hf f.monotone)]
  rfl

lemma ext_injective (E : Set (P →o ℕ))
    (hE : ∀ f, f ∈ E ↔ Set.range f = Set.Icc 1 (Nat.card P)) {f : P →o ℕ} (hf : f ∈ E) :
    Function.Injective f := by
  have hr := (hE f).mp hf
  have h : ((f : P → ℕ) '' Set.univ).ncard = (Set.univ : Set P).ncard := by
    rw [Set.image_univ, hr, Set.ncard_univ, Set.ncard_Icc_nat]
    omega
  exact Set.injOn_univ.mp (Set.injOn_of_ncard_image_eq h)

lemma ext_finite (E : Set (P →o ℕ))
    (hE : ∀ f, f ∈ E ↔ Set.range f = Set.Icc 1 (Nat.card P)) : E.Finite := by
  have hsub : (fun σ : P →o ℕ => (σ : P → ℕ)) '' E ⊆
      Set.pi Set.univ (fun _ => Set.Icc 1 (Nat.card P)) := by
    rintro f ⟨σ, hσ, rfl⟩ p _
    rw [← (hE σ).mp hσ]
    exact ⟨p, rfl⟩
  exact ((Set.Finite.pi (fun _ => Set.finite_Icc 1 (Nat.card P))).subset hsub).of_finite_image
    (fun a _ b _ h => DFunLike.coe_injective h)

/-- The stable-sorting bound: `e(P) ≤ C(|L|+|R|, |L|) · e(x < y)`. -/
theorem shuffle_bound (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) (E : Set (P →o ℕ))
    (hE : ∀ f, f ∈ E ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    E.ncard ≤ {f ∈ E | f x < f y}.ncard *
      Nat.choose (#(Ls x y) + #(Rs x y)) #(Ls x y) := by
  set A := {f ∈ E | f x < f y}
  set T : Set (Finset ℕ) :=
    ↑(Finset.powersetCard #(Ls x y) (Finset.range (#(Ls x y) + #(Rs x y))))
  let Φ : (P →o ℕ) → (P →o ℕ) × Finset ℕ := fun f => (TO x y f, pat x y f)
  have hfinE := ext_finite E hE
  have hmaps : Set.MapsTo Φ E (A ×ˢ T) := by
    intro f hf
    have hinj := ext_injective E hE hf
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hE, TO_coe hxy hyx hinj, range_Tf hyx hinj]
      exact (hE f).1 hf
    · change (TO x y f : P → ℕ) x < (TO x y f : P → ℕ) y
      rw [TO_coe hxy hyx hinj]
      exact Tf_x_lt_y hxy hyx hinj
    · show pat x y f ∈ ((Finset.powersetCard #(Ls x y)
          (Finset.range (#(Ls x y) + #(Rs x y))) : Finset (Finset ℕ)) : Set (Finset ℕ))
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro k hk
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hk
        rw [Finset.mem_range, ← card_Sv hyx hinj]
        exact rank_lt_card_nat (Finset.mem_image_of_mem f (Finset.mem_union_left _ hl))
      · unfold pat
        rw [Finset.card_image_of_injOn]
        intro a ha b hb hab
        have ma : f a ∈ Sv x y f := Finset.mem_image_of_mem f (Finset.mem_union_left _ ha)
        have mb : f b ∈ Sv x y f := Finset.mem_image_of_mem f (Finset.mem_union_left _ hb)
        exact hinj (eq_of_rank_eq ma mb hab)
  have hinjOn : Set.InjOn Φ E := by
    intro f1 hf1 f2 hf2 h
    have i1 := ext_injective E hE hf1
    have i2 := ext_injective E hE hf2
    have hT : Tf x y f1 = Tf x y f2 := by
      rw [← TO_coe hxy hyx i1, ← TO_coe hxy hyx i2]
      exact congrArg (fun g : P →o ℕ => (g : P → ℕ)) (congrArg Prod.fst h)
    have hp : pat x y f1 = pat x y f2 := congrArg Prod.snd h
    exact DFunLike.coe_injective (reconstruct hyx i1 i2 hT hp)
  have hfinA : A.Finite := hfinE.subset (fun f hf => hf.1)
  have hfin : (A ×ˢ T).Finite := hfinA.prod (Finset.finite_toSet _)
  have := Set.ncard_le_ncard_of_injOn Φ hmaps hinjOn hfin
  rw [Set.ncard_prod] at this
  simpa [T, Set.ncard_coe_finset, Finset.card_powersetCard] using this

end Counting

end OMA.ShuffleSort

namespace OMA.ShuffleSort

/-- A finite poset has a linear extension numbered `1, …, n`. -/
lemma exists_ext (P : Type) [Finite P] [PartialOrder P] :
    ∃ σ : P →o ℕ, Set.range σ = Set.Icc 1 (Nat.card P) := by
  letI : Fintype P := Fintype.ofFinite P
  letI : Fintype (LinearExtension P) := (inferInstance : Fintype P)
  let e : LinearExtension P ≃o Fin (Nat.card P) :=
    (Fintype.orderIsoFinOfCardEq _ (by rw [Fintype.card_eq_nat_card]; rfl)).symm
  refine ⟨⟨fun p => (e (toLinearExtension p) : ℕ) + 1,
    fun _ _ h => Nat.succ_le_succ (e.monotone (toLinearExtension.monotone h))⟩, ?_⟩
  ext m
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨Nat.succ_pos _, (e (toLinearExtension p)).isLt⟩
  · rintro ⟨h1, h2⟩
    let j : Fin (Nat.card P) := ⟨m - 1, by omega⟩
    refine ⟨(e.symm j : P), ?_⟩
    change (e (e.symm j) : ℕ) + 1 = m
    rw [OrderIso.apply_symm_apply]
    exact Nat.sub_add_cancel h1

end OMA.ShuffleSort

open OMA.ShuffleSort in
theorem OMA.solution :
    OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1_H2_R1.H1 := by
  classical
  intro P _ _ E hE x y hxy hyx h1 h2
  letI : Fintype P := Fintype.ofFinite P
  have cL : ∀ a b : P, Set.ncard {z : P | z ≤ a ∧ ¬ z ≤ b} = (Ls a b).card := by
    intro a b
    rw [← Set.ncard_coe_finset]
    congr 1
    ext z
    simp [Ls]
  have cR : ∀ a b : P, Set.ncard {z : P | b ≤ z ∧ ¬ a ≤ z} = (Rs a b).card := by
    intro a b
    rw [← Set.ncard_coe_finset]
    congr 1
    ext z
    simp [Rs]
  rw [cL, cR] at h1 h2
  have b1 := (shuffle_bound hxy hyx E hE).trans (Nat.mul_le_mul_left _ h1)
  have b2 := (shuffle_bound hyx hxy E hE).trans (Nat.mul_le_mul_left _ h2)
  set A := {f ∈ E | f x < f y} with hA
  set B := {f ∈ E | f y < f x} with hB
  have fin := ext_finite E hE
  have hAf : A.Finite := fin.subset (fun σ h => h.1)
  have hBf : B.Finite := fin.subset (fun σ h => h.1)
  have hunion : E = A ∪ B := by
    ext σ
    constructor
    · intro hσ
      rcases lt_or_gt_of_ne (fun h => hxy (le_of_eq (ext_injective E hE hσ h))) with h | h
      · exact Or.inl ⟨hσ, h⟩
      · exact Or.inr ⟨hσ, h⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro σ ha hb
    exact lt_asymm ha.2 hb.2
  have hsum : E.ncard = A.ncard + B.ncard := by
    rw [hunion]
    exact Set.ncard_union_eq hdisj hAf hBf
  have hne : E.Nonempty := by
    obtain ⟨σ, hσ⟩ := exists_ext P
    exact ⟨σ, (hE σ).mpr hσ⟩
  have hpos : 0 < E.ncard := (Set.ncard_pos fin).mpr hne
  have hEq : (0 : ℚ) < E.ncard := by exact_mod_cast hpos
  have q1 : (E.ncard : ℚ) ≤ A.ncard * 3 := by exact_mod_cast b1
  have q2 : (E.ncard : ℚ) ≤ B.ncard * 3 := by exact_mod_cast b2
  have q3 : (E.ncard : ℚ) = A.ncard + B.ncard := by exact_mod_cast hsum
  constructor
  · rw [le_div_iff₀ hEq]; linarith
  · rw [div_le_iff₀ hEq]; linarith
