import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1_H2_R2

/-!
证明超图 Turán 问题归约步骤 `opg-turans-problem-for-hypergraphs.R1.H2.R2.H1`：
在平衡二分 `(A, B)` 上，每个单侧内部三元组与对侧二元组构成五元集，由无 `K₅³` 条件必含一条缺失跨边；
结合内部对余度至多为 `n/3` 的假设进行有限双计数，导出单侧内部边与缺失跨边的线性不等式，
两侧相加即得 `|F| ≤ n² (n - 1)`。
-/

-- Step opg-turans-problem-for-hypergraphs.R1.H2.R2.H1: hypothesis H1 of reduction opg-turans-problem-for-hypergraphs.R1.H2.R2
-- Credit: @zlutao663939-hub

namespace OMA.P_opg_turans_problem_for_hypergraphs_R1_H2_R2_H1

open Finset

/-- `2 * C(n, 2) = n * (n - 1)` -/
private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have hev : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  obtain ⟨k, hk⟩ := hev
  omega

/-- 单侧内部边集合 -/
private def E3 {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (A : Finset α) :
    Finset (Finset α) :=
  A.powersetCard 3 ∩ F

/-- 全部跨边集合（2 顶点在 `A`、1 顶点在 `B`） -/
private def C21 {α : Type*} [DecidableEq α] (A B : Finset α) : Finset (Finset α) :=
  (A.powersetCard 2 ×ˢ B).image fun pb => insert pb.2 pb.1

/-- 已存在的跨边集合（2 顶点在 `A`、1 顶点在 `B`） -/
private def F21 {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (A B : Finset α) :
    Finset (Finset α) :=
  C21 A B ∩ F

/-- 缺失的跨边集合（2 顶点在 `A`、1 顶点在 `B`） -/
private def M21 {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (A B : Finset α) :
    Finset (Finset α) :=
  C21 A B \ F

/-- 跨边总数等于 `C(|A|, 2) * |B|` -/
private lemma card_C21 {α : Type*} [DecidableEq α] {A B : Finset α} (hdis : Disjoint A B) :
    (C21 A B).card = A.card.choose 2 * B.card := by
  unfold C21
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_powersetCard]
  · intro x hx y hy hxy
    dsimp only at hxy
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at hx hy
    have hA : x.1 = y.1 := by
      have h1 : (insert x.2 x.1) ∩ A = x.1 := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hz, hzA⟩
          · exact False.elim (Finset.disjoint_left.mp hdis hzA hx.2)
          · exact hz
        · intro hz
          exact ⟨Or.inr hz, hx.1.1 hz⟩
      have h2 : (insert y.2 y.1) ∩ A = y.1 := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hz, hzA⟩
          · exact False.elim (Finset.disjoint_left.mp hdis hzA hy.2)
          · exact hz
        · intro hz
          exact ⟨Or.inr hz, hy.1.1 hz⟩
      rw [← h1, hxy, h2]
    have hB : x.2 = y.2 := by
      have hmem : x.2 ∈ insert y.2 y.1 := by
        rw [← hxy]
        exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with hEq | hIn
      · exact hEq
      · exact False.elim (Finset.disjoint_left.mp hdis (hy.1.1 hIn) hx.2)
    exact Prod.ext hA hB

/-- 存在跨边与缺失跨边之和等于全部跨边数 -/
private lemma card_F21_add_M21 {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    {A B : Finset α} (hdis : Disjoint A B) :
    (F21 F A B).card + (M21 F A B).card = A.card.choose 2 * B.card := by
  have hunion : F21 F A B ∪ M21 F A B = C21 A B := by
    ext e
    simp only [F21, M21, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases he : e ∈ F <;> simp [he]
  have hdisj : Disjoint (F21 F A B) (M21 F A B) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_sdiff.mp he2).2 (Finset.mem_inter.mp he1).2
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_C21 hdis]

/-- 任何与 `A` 交为 2 元集、与 `B` 交为 1 元集的三元子集必在 `C21 A B` 中 -/
private lemma mem_C21_of_inter {α : Type*} [DecidableEq α] {A B e : Finset α}
    (hsub : e ⊆ A ∪ B) (hA2 : (e ∩ A).card = 2) (hB1 : (e ∩ B).card = 1) :
    e ∈ C21 A B := by
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hB1
  have hbB : b ∈ B := by
    have : b ∈ e ∩ B := hb ▸ Finset.mem_singleton_self b
    exact (Finset.mem_inter.mp this).2
  have hbe : b ∈ e := by
    have : b ∈ e ∩ B := hb ▸ Finset.mem_singleton_self b
    exact (Finset.mem_inter.mp this).1
  refine Finset.mem_image.mpr ⟨(e ∩ A, b), ?_, ?_⟩
  · exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hA2⟩, hbB⟩
  · ext z
    simp only [Finset.mem_insert, Finset.mem_inter]
    constructor
    · rintro (rfl | ⟨hz, _⟩)
      · exact hbe
      · exact hz
    · intro hz
      rcases Finset.mem_union.mp (hsub hz) with hzA | hzB
      · exact Or.inr ⟨hz, hzA⟩
      · have : z ∈ ({b} : Finset α) := hb ▸ Finset.mem_inter.mpr ⟨hz, hzB⟩
        exact Or.inl (Finset.mem_singleton.mp this)

/-- `F` 中所有三元边均落入四类子集之并 -/
private lemma subset_four_parts {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {A B : Finset α} (h3 : ∀ e ∈ F, e.card = 3) (hcov : ∀ e ∈ F, e ⊆ A ∪ B)
    (hdis : Disjoint A B) :
    F ⊆ E3 F A ∪ E3 F B ∪ F21 F A B ∪ F21 F B A := by
  intro e he
  have he3 : e.card = 3 := h3 e he
  have hsub : e ⊆ A ∪ B := hcov e he
  have hsplit : (e ∩ A) ∪ (e ∩ B) = e := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      rcases Finset.mem_union.mp (hsub hz) with hzA | hzB
      · exact Or.inl ⟨hz, hzA⟩
      · exact Or.inr ⟨hz, hzB⟩
  have hdis_e : Disjoint (e ∩ A) (e ∩ B) :=
    hdis.mono Finset.inter_subset_right Finset.inter_subset_right
  have hsum : (e ∩ A).card + (e ∩ B).card = 3 := by
    rw [← Finset.card_union_of_disjoint hdis_e, hsplit, he3]
  have hcases : (e ∩ A).card = 3 ∨ (e ∩ A).card = 2 ∨ (e ∩ A).card = 1 ∨ (e ∩ A).card = 0 := by
    omega
  rcases hcases with h3A | h2A | h1A | h0A
  · have heA : e ⊆ A := by
      have heq : e ∩ A = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← heq]
      exact Finset.inter_subset_right
    have : e ∈ E3 F A := Finset.mem_inter.mpr ⟨Finset.mem_powersetCard.mpr ⟨heA, he3⟩, he⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ this))
  · have h1B : (e ∩ B).card = 1 := by omega
    have : e ∈ F21 F A B := Finset.mem_inter.mpr ⟨mem_C21_of_inter hsub h2A h1B, he⟩
    exact Finset.mem_union_left _ (Finset.mem_union_right _ this)
  · have h2B : (e ∩ B).card = 2 := by omega
    have hsub' : e ⊆ B ∪ A := by simpa [Finset.union_comm] using hsub
    have : e ∈ F21 F B A := Finset.mem_inter.mpr ⟨mem_C21_of_inter hsub' h2B h1A, he⟩
    exact Finset.mem_union_right _ this
  · have h3B : (e ∩ B).card = 3 := by omega
    have heB : e ⊆ B := by
      have heq : e ∩ B = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← heq]
      exact Finset.inter_subset_right
    have : e ∈ E3 F B := Finset.mem_inter.mpr ⟨Finset.mem_powersetCard.mpr ⟨heB, he3⟩, he⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ this))

/-- 经过固定顶点 `b ∈ B` 的 `B` 中二元子集至多有 `|B| - 1` 个 -/
private lemma card_pairs_containing {α : Type*} [DecidableEq α] {B : Finset α} {b : α}
    (hb : b ∈ B) :
    ((B.powersetCard 2).filter (b ∈ ·)).card ≤ B.card - 1 := by
  have hsub : (B.powersetCard 2).filter (b ∈ ·) ⊆ (B.erase b).image (fun y => ({b, y} : Finset α)) := by
    intro q hq
    have hq1 := Finset.mem_filter.mp hq
    have hq2 := Finset.mem_powersetCard.mp hq1.1
    have hcard : (q.erase b).card = 1 := by
      rw [Finset.card_erase_of_mem hq1.2, hq2.2]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
    have hy_mem : y ∈ q.erase b := hy ▸ Finset.mem_singleton_self y
    have hyB : y ∈ B.erase b :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy_mem).1, hq2.1 (Finset.mem_erase.mp hy_mem).2⟩
    refine Finset.mem_image.mpr ⟨y, hyB, ?_⟩
    rw [← Finset.insert_erase hq1.2, hy]
  calc
    ((B.powersetCard 2).filter (b ∈ ·)).card
        ≤ ((B.erase b).image (fun y => ({b, y} : Finset α))).card := Finset.card_le_card hsub
    _ ≤ (B.erase b).card := Finset.card_image_le
    _ = B.card - 1 := Finset.card_erase_of_mem hb

/-- 固定 `a ∈ A` 在低余度内部边中的度数满足 `6 * deg(a) ≤ n * (n - 1)` -/
private lemma six_mul_deg_le {α : Type*} [DecidableEq α] {n : ℕ}
    {F : Finset (Finset α)} {A : Finset α} (hA : A.card = n)
    (hlow : ∀ p ∈ A.powersetCard 2, ((E3 F A).filter (p ⊆ ·)).card ≤ n / 3)
    {a : α} (ha : a ∈ A) :
    6 * ((E3 F A).filter (a ∈ ·)).card ≤ n * (n - 1) := by
  have hdouble : 2 * ((E3 F A).filter (a ∈ ·)).card =
      ∑ x ∈ A.erase a, ((E3 F A).filter (fun e => ({a, x} : Finset α) ⊆ e)).card := by
    calc
      2 * ((E3 F A).filter (a ∈ ·)).card
          = ∑ e ∈ (E3 F A).filter (a ∈ ·), (e.erase a).card := by
              rw [Finset.sum_congr rfl (fun e he => by
                have he1 := Finset.mem_filter.mp he
                have he2 := Finset.mem_powersetCard.mp (Finset.mem_inter.mp he1.1).1
                rw [Finset.card_erase_of_mem he1.2, he2.2])]
              simp [mul_comm]
      _ = ∑ e ∈ (E3 F A).filter (a ∈ ·), ∑ x ∈ A.erase a, if x ∈ e then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro e he
              have he1 := Finset.mem_filter.mp he
              have heA : e ⊆ A := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp he1.1).1).1
              have hfilt : (A.erase a).filter (· ∈ e) = e.erase a := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨⟨hne, _⟩, hxe⟩
                  exact ⟨hne, hxe⟩
                · rintro ⟨hne, hxe⟩
                  exact ⟨⟨hne, heA hxe⟩, hxe⟩
              rw [← Finset.card_filter, hfilt]
      _ = ∑ x ∈ A.erase a, ∑ e ∈ (E3 F A).filter (a ∈ ·), if x ∈ e then 1 else 0 :=
              Finset.sum_comm
      _ = ∑ x ∈ A.erase a, ((E3 F A).filter (fun e => ({a, x} : Finset α) ⊆ e)).card := by
              apply Finset.sum_congr rfl
              intro x _
              rw [← Finset.card_filter]
              congr 1
              ext e
              simp only [Finset.mem_filter, Finset.insert_subset_iff, Finset.singleton_subset_iff]
              tauto
  have hsum_le : ∑ x ∈ A.erase a, ((E3 F A).filter (fun e => ({a, x} : Finset α) ⊆ e)).card ≤
      (n - 1) * (n / 3) := by
    calc
      ∑ x ∈ A.erase a, ((E3 F A).filter (fun e => ({a, x} : Finset α) ⊆ e)).card
          ≤ ∑ _x ∈ A.erase a, (n / 3) := by
              apply Finset.sum_le_sum
              intro x hx
              have hne : x ≠ a := (Finset.mem_erase.mp hx).1
              have hxA : x ∈ A := (Finset.mem_erase.mp hx).2
              have hp : ({a, x} : Finset α) ∈ A.powersetCard 2 := by
                refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne.symm⟩
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact ha
                · rw [Finset.mem_singleton.mp hz']; exact hxA
              exact hlow ({a, x}) hp
      _ = (n - 1) * (n / 3) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem ha, hA, smul_eq_mul]
  have h3 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
  have hmul : 6 * ((E3 F A).filter (a ∈ ·)).card ≤ (n - 1) * (3 * (n / 3)) := by
    calc
      6 * ((E3 F A).filter (a ∈ ·)).card = 3 * (2 * ((E3 F A).filter (a ∈ ·)).card) := by ring
      _ ≤ 3 * ((n - 1) * (n / 3)) := Nat.mul_le_mul_left 3 (hdouble ▸ hsum_le)
      _ = (n - 1) * (3 * (n / 3)) := by ring
  have hstep : (n - 1) * (3 * (n / 3)) ≤ (n - 1) * n := Nat.mul_le_mul_left (n - 1) h3
  calc
    6 * ((E3 F A).filter (a ∈ ·)).card ≤ (n - 1) * n := le_trans hmul hstep
    _ = n * (n - 1) := mul_comm _ _

/-- 单侧双计数核心引理：`3 * |E3 F A| ≤ 2 * |M21 F A B| + |M21 F B A|` -/
private lemma side_bound {α : Type*} [DecidableEq α] {n : ℕ} (hn : 2 ≤ n)
    {F : Finset (Finset α)} {A B : Finset α}
    (hA : A.card = n) (hB : B.card = n) (hdis : Disjoint A B)
    (hfree : ∀ K : Finset α, K.card = 5 → ¬ K.powersetCard 3 ⊆ F)
    (hlow : ∀ p ∈ A.powersetCard 2, ((E3 F A).filter (p ⊆ ·)).card ≤ n / 3) :
    3 * (E3 F A).card ≤ 2 * (M21 F A B).card + (M21 F B A).card := by
  let Pairs : Finset (Finset α × Finset α) := E3 F A ×ˢ B.powersetCard 2
  let fib (m : Finset α) : Finset (Finset α × Finset α) :=
    Pairs.filter fun eq => m ⊆ eq.1 ∪ eq.2
  -- 每个 (e, q) ∈ Pairs 构成五元集，故必覆盖至少一条缺失跨边
  have hcover : Pairs ⊆ (M21 F A B).biUnion fib ∪ (M21 F B A).biUnion fib := by
    intro eq heq
    rcases eq with ⟨e, q⟩
    have hmem := Finset.mem_product.mp heq
    have he1 := Finset.mem_inter.mp hmem.1
    have he2 := Finset.mem_powersetCard.mp he1.1
    have hq2 := Finset.mem_powersetCard.mp hmem.2
    have hdis_eq : Disjoint e q := hdis.mono he2.1 hq2.1
    have hK5 : (e ∪ q).card = 5 := by
      rw [Finset.card_union_of_disjoint hdis_eq, he2.2, hq2.2]
    have hnot : ¬ (e ∪ q).powersetCard 3 ⊆ F := hfree (e ∪ q) hK5
    rw [Finset.not_subset] at hnot
    obtain ⟨m, hmK, hmF⟩ := hnot
    have hm2 := Finset.mem_powersetCard.mp hmK
    have hmAB : m ⊆ A ∪ B := Finset.Subset.trans hm2.1 (Finset.union_subset_union he2.1 hq2.1)
    have hsplit : (m ∩ A) ∪ (m ∩ B) = m := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      · intro hz
        rcases Finset.mem_union.mp (hmAB hz) with hzA | hzB
        · exact Or.inl ⟨hz, hzA⟩
        · exact Or.inr ⟨hz, hzB⟩
    have hdis_m : Disjoint (m ∩ A) (m ∩ B) :=
      hdis.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum : (m ∩ A).card + (m ∩ B).card = 3 := by
      rw [← Finset.card_union_of_disjoint hdis_m, hsplit, hm2.2]
    have hmB_sub : m ∩ B ⊆ q := by
      intro z hz
      have hz' := Finset.mem_inter.mp hz
      rcases Finset.mem_union.mp (hm2.1 hz'.1) with hze | hzq
      · exact False.elim (Finset.disjoint_left.mp hdis (he2.1 hze) hz'.2)
      · exact hzq
    have hmA_sub : m ∩ A ⊆ e := by
      intro z hz
      have hz' := Finset.mem_inter.mp hz
      rcases Finset.mem_union.mp (hm2.1 hz'.1) with hze | hzq
      · exact hze
      · exact False.elim (Finset.disjoint_left.mp hdis hz'.2 (hq2.1 hzq))
    have hmB_le : (m ∩ B).card ≤ 2 := by
      calc
        (m ∩ B).card ≤ q.card := Finset.card_le_card hmB_sub
        _ = 2 := hq2.2
    have hmB_pos : 0 < (m ∩ B).card := by
      by_contra h0
      have hmA3 : (m ∩ A).card = 3 := by omega
      have hme : m ∩ A = e := Finset.eq_of_subset_of_card_le hmA_sub (by rw [he2.2, hmA3])
      have hmm : m ∩ A = m := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hm2.2, hmA3])
      have : m = e := hmm.symm.trans hme
      exact hmF (this ▸ he1.2)
    have hB12 : (m ∩ B).card = 1 ∨ (m ∩ B).card = 2 := by omega
    rcases hB12 with h1B | h2B
    · have h2A : (m ∩ A).card = 2 := by omega
      have hmM : m ∈ M21 F A B := Finset.mem_sdiff.mpr ⟨mem_C21_of_inter hmAB h2A h1B, hmF⟩
      exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨m, hmM, Finset.mem_filter.mpr ⟨heq, hm2.1⟩⟩)
    · have h1A : (m ∩ A).card = 1 := by omega
      have hmBA : m ⊆ B ∪ A := by simpa [Finset.union_comm] using hmAB
      have hmM : m ∈ M21 F B A := Finset.mem_sdiff.mpr ⟨mem_C21_of_inter hmBA h2B h1A, hmF⟩
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨m, hmM, Finset.mem_filter.mpr ⟨heq, hm2.1⟩⟩)
  -- 第一类纤维上界：对 m ∈ M21 F A B，6 * |fib m| ≤ 2 * n * (n - 1)
  have hfib1 : ∀ m ∈ M21 F A B, 6 * (fib m).card ≤ 2 * n * (n - 1) := by
    intro m hm
    have hmC : m ∈ C21 A B := (Finset.mem_sdiff.mp hm).1
    obtain ⟨⟨p, b⟩, hpb, rfl⟩ := Finset.mem_image.mp hmC
    have hp : p ∈ A.powersetCard 2 := (Finset.mem_product.mp hpb).1
    have hb : b ∈ B := (Finset.mem_product.mp hpb).2
    have hpA : p ⊆ A := (Finset.mem_powersetCard.mp hp).1
    have hsub : fib (insert b p) ⊆ ((E3 F A).filter (p ⊆ ·)) ×ˢ ((B.powersetCard 2).filter (b ∈ ·)) := by
      intro eq heq
      rcases eq with ⟨e, q⟩
      have hf := Finset.mem_filter.mp heq
      have hpr := Finset.mem_product.mp hf.1
      have heA : e ⊆ A := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp hpr.1).1).1
      have hqB : q ⊆ B := (Finset.mem_powersetCard.mp hpr.2).1
      have hpe : p ⊆ e := by
        intro z hz
        rcases Finset.mem_union.mp (hf.2 (Finset.mem_insert_of_mem hz)) with hze | hzq
        · exact hze
        · exact False.elim (Finset.disjoint_left.mp hdis (hpA hz) (hqB hzq))
      have hbq : b ∈ q := by
        rcases Finset.mem_union.mp (hf.2 (Finset.mem_insert_self b p)) with hbe | hbq
        · exact False.elim (Finset.disjoint_left.mp hdis (heA hbe) hb)
        · exact hbq
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hpr.1, hpe⟩, Finset.mem_filter.mpr ⟨hpr.2, hbq⟩⟩
    have hcard_le : (fib (insert b p)).card ≤ (n / 3) * (n - 1) := by
      calc
        (fib (insert b p)).card
            ≤ (((E3 F A).filter (p ⊆ ·)) ×ˢ ((B.powersetCard 2).filter (b ∈ ·))).card :=
              Finset.card_le_card hsub
        _ = ((E3 F A).filter (p ⊆ ·)).card * ((B.powersetCard 2).filter (b ∈ ·)).card :=
              Finset.card_product _ _
        _ ≤ (n / 3) * (n - 1) :=
              Nat.mul_le_mul (hlow p hp) (by simpa [hB] using card_pairs_containing hb)
    have h3 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
    calc
      6 * (fib (insert b p)).card ≤ 6 * ((n / 3) * (n - 1)) := Nat.mul_le_mul_left 6 hcard_le
      _ = 2 * (3 * (n / 3)) * (n - 1) := by ring
      _ ≤ 2 * n * (n - 1) := Nat.mul_le_mul_right (n - 1) (Nat.mul_le_mul_left 2 h3)
  -- 第二类纤维上界：对 m ∈ M21 F B A，6 * |fib m| ≤ n * (n - 1)
  have hfib2 : ∀ m ∈ M21 F B A, 6 * (fib m).card ≤ n * (n - 1) := by
    intro m hm
    have hmC : m ∈ C21 B A := (Finset.mem_sdiff.mp hm).1
    obtain ⟨⟨q₀, a⟩, hqa, rfl⟩ := Finset.mem_image.mp hmC
    have hq₀ : q₀ ∈ B.powersetCard 2 := (Finset.mem_product.mp hqa).1
    have ha : a ∈ A := (Finset.mem_product.mp hqa).2
    have hq₀B : q₀ ⊆ B := (Finset.mem_powersetCard.mp hq₀).1
    have hq₀2 : q₀.card = 2 := (Finset.mem_powersetCard.mp hq₀).2
    have hsub : fib (insert a q₀) ⊆ ((E3 F A).filter (a ∈ ·)) ×ˢ ({q₀} : Finset (Finset α)) := by
      intro eq heq
      rcases eq with ⟨e, q⟩
      have hf := Finset.mem_filter.mp heq
      have hpr := Finset.mem_product.mp hf.1
      have heA : e ⊆ A := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp hpr.1).1).1
      have hqB : q ⊆ B := (Finset.mem_powersetCard.mp hpr.2).1
      have hq2 : q.card = 2 := (Finset.mem_powersetCard.mp hpr.2).2
      have hae : a ∈ e := by
        rcases Finset.mem_union.mp (hf.2 (Finset.mem_insert_self a q₀)) with hae | haq
        · exact hae
        · exact False.elim (Finset.disjoint_left.mp hdis ha (hqB haq))
      have hq₀_sub : q₀ ⊆ q := by
        intro z hz
        rcases Finset.mem_union.mp (hf.2 (Finset.mem_insert_of_mem hz)) with hze | hzq
        · exact False.elim (Finset.disjoint_left.mp hdis (heA hze) (hq₀B hz))
        · exact hzq
      have hqq₀ : q = q₀ := (Finset.eq_of_subset_of_card_le hq₀_sub (by omega)).symm
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hpr.1, hae⟩, Finset.mem_singleton.mpr hqq₀⟩
    have hcard_le : (fib (insert a q₀)).card ≤ ((E3 F A).filter (a ∈ ·)).card := by
      calc
        (fib (insert a q₀)).card
            ≤ (((E3 F A).filter (a ∈ ·)) ×ˢ ({q₀} : Finset (Finset α))).card :=
              Finset.card_le_card hsub
        _ = ((E3 F A).filter (a ∈ ·)).card := by simp
    exact le_trans (Nat.mul_le_mul_left 6 hcard_le) (six_mul_deg_le hA hlow ha)
  -- 合并总计数并消去正因子 n * (n - 1)
  have hPairs_le : Pairs.card ≤
      (∑ m ∈ M21 F A B, (fib m).card) + (∑ m ∈ M21 F B A, (fib m).card) := by
    calc
      Pairs.card ≤ ((M21 F A B).biUnion fib ∪ (M21 F B A).biUnion fib).card :=
        Finset.card_le_card hcover
      _ ≤ ((M21 F A B).biUnion fib).card + ((M21 F B A).biUnion fib).card :=
        Finset.card_union_le _ _
      _ ≤ (∑ m ∈ M21 F A B, (fib m).card) + (∑ m ∈ M21 F B A, (fib m).card) :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
  have h6 : 6 * Pairs.card ≤
      (2 * (M21 F A B).card + (M21 F B A).card) * (n * (n - 1)) := by
    calc
      6 * Pairs.card
          ≤ 6 * ((∑ m ∈ M21 F A B, (fib m).card) + (∑ m ∈ M21 F B A, (fib m).card)) :=
            Nat.mul_le_mul_left 6 hPairs_le
      _ = (∑ m ∈ M21 F A B, 6 * (fib m).card) + (∑ m ∈ M21 F B A, 6 * (fib m).card) := by
            rw [Nat.mul_add, Finset.mul_sum, Finset.mul_sum]
      _ ≤ (∑ _m ∈ M21 F A B, (2 * n * (n - 1))) + (∑ _m ∈ M21 F B A, (n * (n - 1))) :=
            Nat.add_le_add (Finset.sum_le_sum hfib1) (Finset.sum_le_sum hfib2)
      _ = (2 * (M21 F A B).card + (M21 F B A).card) * (n * (n - 1)) := by
            simp only [Finset.sum_const, smul_eq_mul]
            ring
  have hPairs_card : 6 * Pairs.card = 3 * (E3 F A).card * (n * (n - 1)) := by
    have hP : Pairs.card = (E3 F A).card * n.choose 2 := by
      simp [Pairs, Finset.card_product, Finset.card_powersetCard, hB]
    rw [hP]
    calc
      6 * ((E3 F A).card * n.choose 2) = 3 * (E3 F A).card * (2 * n.choose 2) := by ring
      _ = 3 * (E3 F A).card * (n * (n - 1)) := by rw [two_mul_choose_two]
  rw [hPairs_card] at h6
  have hpos : 0 < n * (n - 1) := by
    have h1 : 0 < n := by omega
    have h2 : 0 < n - 1 := by omega
    exact Nat.mul_pos h1 h2
  exact Nat.le_of_mul_le_mul_right h6 hpos

end OMA.P_opg_turans_problem_for_hypergraphs_R1_H2_R2_H1

open OMA.P_opg_turans_problem_for_hypergraphs_R1_H2_R2_H1 Finset in
theorem OMA.solution : OMA.R_opg_turans_problem_for_hypergraphs_R1_H2_R2.H1 := by
  intro n F h3 hfree ⟨A, B, hA, hB, hcover, hdis, hlowA, hlowB⟩
  by_cases hn : n ≤ 1
  · have hF0 : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have he3 : e.card = 3 := h3 e he
      have hle : e.card ≤ (Finset.univ : Finset (Fin (2 * n))).card :=
        Finset.card_le_card (Finset.subset_univ e)
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    rw [hF0, Finset.card_empty]
    exact Nat.zero_le _
  · have hn2 : 2 ≤ n := by omega
    have hsideA : 3 * (E3 F A).card ≤ 2 * (M21 F A B).card + (M21 F B A).card :=
      side_bound hn2 hA hB hdis hfree hlowA
    have hsideB : 3 * (E3 F B).card ≤ 2 * (M21 F B A).card + (M21 F A B).card :=
      side_bound hn2 hB hA hdis.symm hfree hlowB
    have hE_le : (E3 F A).card + (E3 F B).card ≤ (M21 F A B).card + (M21 F B A).card := by
      omega
    have hcov_e : ∀ e ∈ F, e ⊆ A ∪ B := fun e _ => by
      rw [hcover]; exact Finset.subset_univ e
    have hF_le : F.card ≤ (E3 F A).card + (E3 F B).card + (F21 F A B).card + (F21 F B A).card := by
      calc
        F.card ≤ (E3 F A ∪ E3 F B ∪ F21 F A B ∪ F21 F B A).card :=
          Finset.card_le_card (subset_four_parts h3 hcov_e hdis)
        _ ≤ (E3 F A ∪ E3 F B ∪ F21 F A B).card + (F21 F B A).card := Finset.card_union_le _ _
        _ ≤ (E3 F A ∪ E3 F B).card + (F21 F A B).card + (F21 F B A).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (E3 F A).card + (E3 F B).card + (F21 F A B).card + (F21 F B A).card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    have htot1 : (F21 F A B).card + (M21 F A B).card = n.choose 2 * n := by
      simpa [hA, hB] using card_F21_add_M21 F hdis
    have htot2 : (F21 F B A).card + (M21 F B A).card = n.choose 2 * n := by
      simpa [hA, hB] using card_F21_add_M21 F hdis.symm
    have h2c : 2 * (n.choose 2 * n) = n ^ 2 * (n - 1) := by
      calc
        2 * (n.choose 2 * n) = (2 * n.choose 2) * n := by ring
        _ = n * (n - 1) * n := by rw [two_mul_choose_two]
        _ = n ^ 2 * (n - 1) := by ring
    omega
