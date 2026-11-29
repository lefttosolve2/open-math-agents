import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R3.H2.R2
-- Credit: @joffewilliam
-- Two Cauchy–Schwarz steps give at least |E|⁴ / n⁴ four-cycles, degenerate ones included, and at
-- most 2 n³ of them repeat a vertex.

open scoped Classical

namespace OMA.ScoutFourCycles

lemma cycles {X : Type} [Fintype X] (E : Finset (X × X)) :
    (E.card : ℝ) ^ 4 ≤ (Fintype.card X : ℝ) ^ 4 *
      (((E ×ˢ E).filter (fun q => (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)).card : ℝ) := by
  obtain ⟨f, hf⟩ : ∃ f : X → X → ℝ, ∀ x y, f x y = if (x, y) ∈ E then 1 else 0 :=
    ⟨fun x y => if (x, y) ∈ E then 1 else 0, fun _ _ => rfl⟩
  have hE : (E.card : ℝ) = ∑ y, ∑ x, f x y := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type' (f := fun x y => f x y)]
    have : ∀ p : X × X, f p.1 p.2 = if p ∈ E then 1 else 0 := fun p => hf p.1 p.2
    rw [Finset.sum_congr rfl fun p _ => this p, Finset.sum_boole, Finset.filter_univ_mem]
  have hQ : (((E ×ˢ E).filter (fun q => (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)).card : ℝ)
      = ∑ a : X, ∑ b : X, (∑ y, f a y * f b y) ^ 2 := by
    have hset : (E ×ˢ E).filter (fun q => (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)
        = Finset.univ.filter (fun q : (X × X) × (X × X) =>
          (q.1 ∈ E ∧ q.2 ∈ E) ∧ (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    have hind : ∀ q : (X × X) × (X × X),
        (if (q.1 ∈ E ∧ q.2 ∈ E) ∧ (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E then (1 : ℝ) else 0)
          = (f q.1.1 q.1.2 * f q.2.1 q.1.2) * (f q.1.1 q.2.2 * f q.2.1 q.2.2) := by
      intro q
      simp only [hf, Prod.mk.eta]
      by_cases h1 : q.1 ∈ E <;> by_cases h2 : q.2 ∈ E <;>
        by_cases h3 : (q.1.1, q.2.2) ∈ E <;> by_cases h4 : (q.2.1, q.1.2) ∈ E <;>
        simp [h1, h2, h3, h4]
    rw [hset, ← Finset.sum_boole, Finset.sum_congr rfl fun q _ => hind q,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have step : ∀ y1 : X, (∑ x : X × X, (f a y1 * f x.1 y1) * (f a x.2 * f x.1 x.2))
        = ∑ b : X, ∑ y2 : X, (f a y1 * f b y1) * (f a y2 * f b y2) :=
      fun y1 => Fintype.sum_prod_type (fun x : X × X => (f a y1 * f x.1 y1) * (f a x.2 * f x.1 x.2))
    rw [Finset.sum_congr rfl fun y1 _ => step y1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sq, Finset.sum_mul_sum]
  have h1 : (E.card : ℝ) ^ 2 ≤ (Fintype.card X : ℝ) * ∑ a : X, ∑ b : X, ∑ y, f a y * f b y := by
    have e : ∑ y, (∑ x, f x y) ^ 2 = ∑ a : X, ∑ b : X, ∑ y, f a y * f b y := by
      have : ∀ y : X, (∑ x, f x y) ^ 2 = ∑ a : X, ∑ b : X, f a y * f b y := fun y => by
        rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset X)) (f := fun y => ∑ x, f x y)
    rw [Finset.card_univ, ← hE, e] at h
    exact h
  have h2 : (∑ a : X, ∑ b : X, ∑ y, f a y * f b y) ^ 2
      ≤ (Fintype.card X : ℝ) ^ 2 * ∑ a : X, ∑ b : X, (∑ y, f a y * f b y) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (X × X)))
      (f := fun p => ∑ y, f p.1 y * f p.2 y)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
    push_cast at h
    rw [sq (Fintype.card X : ℝ)]
    exact h
  rw [hQ]
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Fintype.card X : ℝ))
  calc (E.card : ℝ) ^ 4 = ((E.card : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ ((Fintype.card X : ℝ) * ∑ a : X, ∑ b : X, ∑ y, f a y * f b y) ^ 2 := h3
    _ = (Fintype.card X : ℝ) ^ 2 * (∑ a : X, ∑ b : X, ∑ y, f a y * f b y) ^ 2 := by ring
    _ ≤ (Fintype.card X : ℝ) ^ 2 * ((Fintype.card X : ℝ) ^ 2 *
          ∑ a : X, ∑ b : X, (∑ y, f a y * f b y) ^ 2) := h4
    _ = (Fintype.card X : ℝ) ^ 4 * ∑ a : X, ∑ b : X, (∑ y, f a y * f b y) ^ 2 := by ring

end OMA.ScoutFourCycles

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2.H1 := by
  intro μ hμ
  obtain ⟨N, hN⟩ := exists_nat_ge (4 / μ ^ 4)
  refine ⟨μ ^ 4 / 2, by positivity, N + 1, ?_⟩
  intro X _ hX E hE _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card X := ⟨_, rfl⟩
  set all := (E ×ˢ E).filter (fun q => (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E) with hall
  set good := (E ×ˢ E).filter (fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
    (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E) with hgood
  have hrow : (all.filter (fun q => q.1.1 = q.2.1)).card ≤ n ^ 3 := by
    have h : (all.filter (fun q => q.1.1 = q.2.1)).card
        ≤ (Finset.univ : Finset (X × X × X)).card := by
      refine Finset.card_le_card_of_injOn (fun q => (q.1.1, q.1.2, q.2.2))
        (fun _ _ => Finset.mem_univ _) ?_
      rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hq' he
      have h1 : a = c := (Finset.mem_filter.1 hq).2
      have h2 : a' = c' := (Finset.mem_filter.1 hq').2
      simp only [Prod.mk.injEq] at he ⊢
      obtain ⟨e1, e2, e3⟩ := he
      exact ⟨⟨e1, e2⟩, h1.symm.trans (e1.trans h2), e3⟩
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ← hn] at h
    rw [pow_succ, pow_two, Nat.mul_assoc]
    exact h
  have hcol : (all.filter (fun q => q.1.2 = q.2.2)).card ≤ n ^ 3 := by
    have h : (all.filter (fun q => q.1.2 = q.2.2)).card
        ≤ (Finset.univ : Finset (X × X × X)).card := by
      refine Finset.card_le_card_of_injOn (fun q => (q.1.1, q.1.2, q.2.1))
        (fun _ _ => Finset.mem_univ _) ?_
      rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hq' he
      have h1 : b = d := (Finset.mem_filter.1 hq).2
      have h2 : b' = d' := (Finset.mem_filter.1 hq').2
      simp only [Prod.mk.injEq] at he ⊢
      obtain ⟨e1, e2, e3⟩ := he
      exact ⟨⟨e1, e2⟩, e3, h1.symm.trans (e2.trans h2)⟩
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ← hn] at h
    rw [pow_succ, pow_two, Nat.mul_assoc]
    exact h
  have hcover : all ⊆ good ∪ (all.filter (fun q => q.1.1 = q.2.1)
      ∪ all.filter (fun q => q.1.2 = q.2.2)) := by
    intro q hq
    by_cases h1 : q.1.1 = q.2.1
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hq, h1⟩))
    by_cases h2 : q.1.2 = q.2.2
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hq, h2⟩))
    obtain ⟨hp, hc⟩ := Finset.mem_filter.1 hq
    exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, h1, h2, hc⟩)
  have hcard : all.card ≤ good.card + (n ^ 3 + n ^ 3) :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (Nat.add_le_add hrow hcol)) _))
  have hcardR : (all.card : ℝ) ≤ (good.card : ℝ) + ((n : ℝ) ^ 3 + (n : ℝ) ^ 3) := by
    exact_mod_cast hcard
  have hnN : (N : ℝ) + 1 ≤ (n : ℝ) := by
    rw [hn]
    exact_mod_cast hX
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnN
  have hbig : 4 ≤ μ ^ 4 * (n : ℝ) := by
    have h : 4 / μ ^ 4 ≤ (n : ℝ) := hN.trans (le_trans (by linarith) hnN)
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hcyc := OMA.ScoutFourCycles.cycles E
  rw [← hn, ← hall] at hcyc
  rw [← hn] at hE ⊢
  have hlow : μ ^ 4 * (n : ℝ) ^ 4 ≤ (all.card : ℝ) := by
    have h := pow_le_pow_left₀ (by positivity) hE 4
    have h' : (n : ℝ) ^ 4 * (μ ^ 4 * (n : ℝ) ^ 4) ≤ (n : ℝ) ^ 4 * (all.card : ℝ) := by
      refine le_trans (le_of_eq ?_) (h.trans hcyc)
      ring
    exact le_of_mul_le_mul_left h' (by positivity)
  have h4 := mul_le_mul_of_nonneg_right hbig (pow_nonneg hn0.le 3)
  have e : μ ^ 4 * (n : ℝ) * (n : ℝ) ^ 3 = μ ^ 4 * (n : ℝ) ^ 4 := by ring
  rw [e] at h4
  have e2 : μ ^ 4 / 2 * (n : ℝ) ^ 4 = (μ ^ 4 * (n : ℝ) ^ 4) / 2 := by ring
  rw [e2]
  linarith
