import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1


open Finset

namespace OMA.BSG
open scoped Classical

noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def zp (A : Finset G) (x : G) : ℕ := ((A ×ˢ A).filter (fun q => q.1 - q.2 = x)).card

def zh (A : Finset G) : Finset G := (A ×ˢ A).image (fun q => q.1 - q.2)

theorem zf (A : Finset G) : ∑ x ∈ zh A, zp A x = A.card ^ 2 := by
  unfold zp zh
  rw [← card_eq_sum_card_image, card_product, sq]

theorem zi (A : Finset G) (x : G) : zp A x ≤ A.card := by
  unfold zp
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro q hq
    exact (mem_product.1 (mem_filter.1 (mem_coe.1 hq)).1).1
  · intro q hq q' hq' h
    have h1 := (mem_filter.1 (mem_coe.1 hq)).2
    have h2 := (mem_filter.1 (mem_coe.1 hq')).2
    refine Prod.ext h ?_
    have h3 : q.1 - q.2 = q'.1 - q'.2 := h1.trans h2.symm
    rw [h] at h3
    exact sub_right_injective h3

theorem zj (A : Finset G) :
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ≤
      ∑ u ∈ A ×ˢ A, zp A (u.1 - u.2) := by
  rw [card_eq_sum_card_fiberwise (f := fun q : (G × G) × (G × G) => (q.1.1, q.2.1))
    (t := A ×ˢ A)]
  · refine sum_le_sum fun u hu => ?_
    unfold zp
    refine card_le_card_of_injOn (fun q : (G × G) × (G × G) => (q.2.2, q.1.2)) ?_ ?_
    · intro q hq
      have h1 := mem_filter.1 (mem_coe.1 hq)
      have h2 := mem_filter.1 h1.1
      have h3 := mem_product.1 h2.1
      have h4 := mem_product.1 h3.1
      have h5 := mem_product.1 h3.2
      refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨h5.2, h4.2⟩, ?_⟩)
      have h6 := h1.2
      have h7 := h2.2
      rw [← h6]
      show q.2.2 - q.1.2 = q.1.1 - q.2.1
      rw [sub_eq_sub_iff_add_eq_add]
      rw [add_comm q.2.2]
      exact h7.symm
    · intro q hq q' hq' h
      have h1 := (mem_filter.1 (mem_coe.1 hq)).2
      have h2 := (mem_filter.1 (mem_coe.1 hq')).2
      have h3 : (q.1.1, q.2.1) = (q'.1.1, q'.2.1) := h1.trans h2.symm
      simp only [Prod.mk.injEq] at h h3
      exact Prod.ext (Prod.ext h3.1 h.2) (Prod.ext h3.2 h.1)
  · intro q hq
    have h2 := mem_filter.1 hq
    have h3 := mem_product.1 h2.1
    exact mem_product.2 ⟨(mem_product.1 h3.1).1, (mem_product.1 h3.2).1⟩


/-- popularity of a difference -/
def zl (A : Finset G) (c : ℝ) (x : G) : Prop := (c / 2) * (A.card : ℝ) ≤ (zp A x : ℝ)

theorem zg (A : Finset G) (hA : A.Nonempty) (c : ℝ) (hc : 0 < c)
    (hE : c * (A.card : ℝ) ^ 3 ≤
      ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)) :
    (c / 2) * (A.card : ℝ) ^ 2 ≤ ∑ v ∈ A, ∑ a ∈ A, (if zl A c (a - v) then (1 : ℝ) else 0) := by
  classical
  have h1 : ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) ≤
      ∑ u ∈ A ×ˢ A, (zp A (u.1 - u.2) : ℝ) := by exact_mod_cast zj A
  have h2 : ∀ u : G × G, (zp A (u.1 - u.2) : ℝ) ≤
      (if zl A c (u.1 - u.2) then (1 : ℝ) else 0) * (A.card : ℝ) + (c / 2) * (A.card : ℝ) := by
    intro u
    by_cases hp : zl A c (u.1 - u.2)
    · rw [if_pos hp, one_mul]
      have : (zp A (u.1 - u.2) : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast zi A _
      have : (0 : ℝ) ≤ (c / 2) * (A.card : ℝ) := by positivity
      linarith
    · rw [if_neg hp, zero_mul, zero_add]
      exact (not_le.1 hp).le
  have h3 : ∑ u ∈ A ×ˢ A, (zp A (u.1 - u.2) : ℝ) ≤
      (∑ u ∈ A ×ˢ A, (if zl A c (u.1 - u.2) then (1 : ℝ) else 0)) * (A.card : ℝ) +
        (A.card : ℝ) ^ 2 * ((c / 2) * (A.card : ℝ)) := by
    calc ∑ u ∈ A ×ˢ A, (zp A (u.1 - u.2) : ℝ)
        ≤ ∑ u ∈ A ×ˢ A, ((if zl A c (u.1 - u.2) then (1 : ℝ) else 0) * (A.card : ℝ) +
            (c / 2) * (A.card : ℝ)) := sum_le_sum fun u _ => h2 u
      _ = _ := by
          rw [sum_add_distrib, sum_mul, sum_const, card_product,
            nsmul_eq_mul]
          push_cast
          ring
  have h4 : ∑ u ∈ A ×ˢ A, (if zl A c (u.1 - u.2) then (1 : ℝ) else 0) =
      ∑ v ∈ A, ∑ a ∈ A, (if zl A c (a - v) then (1 : ℝ) else 0) := by
    rw [sum_product_right]
  rw [h4] at h3
  have hn' : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 hA
  have h5 : (A.card : ℝ) * ((c / 2) * (A.card : ℝ) ^ 2) ≤
      (A.card : ℝ) * ∑ v ∈ A, ∑ a ∈ A, (if zl A c (a - v) then (1 : ℝ) else 0) := by
    nlinarith
  exact le_of_mul_le_mul_left h5 hn'


/-- number of common neighbours -/
def zm {α : Type} (A : Finset α) (P : α → α → Prop) (a b : α) : ℕ :=
  (A.filter (fun x => P a x ∧ P b x)).card

theorem zb {α : Type} (A : Finset α) (P : α → α → Prop) (a b : α) :
    zm A P a b = zm A P b a := by
  unfold zm
  congr 1
  ext x
  simp only [mem_filter]
  tauto

theorem zn {α : Type} (A : Finset α) (hA : A.Nonempty) (P : α → α → Prop) (c : ℝ) (hc : 0 < c)
    (hE : (c / 2) * (A.card : ℝ) ^ 2 ≤ ∑ v ∈ A, ∑ a ∈ A, (if P a v then (1 : ℝ) else 0)) :
    ∃ (A' : Finset α) (m : ℝ), A' ⊆ A ∧ 0 < m ∧ c ^ 2 * (A.card : ℝ) ^ 2 / 8 ≤ m ^ 2 ∧
      3 * m / 4 ≤ (A'.card : ℝ) ∧
      ∀ a ∈ A', ∀ b ∈ A', (m / 2) * ((c ^ 2 / 128) * (A.card : ℝ)) ^ 2 ≤
        ∑ a' ∈ A, (zm A P a a' : ℝ) * (zm A P a' b : ℝ) := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 hA
  set n : ℝ := (A.card : ℝ) with hndef
  set δ : ℝ := c ^ 2 / 128 with hδ
  have hδ0 : 0 < δ := by positivity
  -- degrees
  have hdeg : ∀ v, ∑ a ∈ A, (if P a v then (1 : ℝ) else 0) = ((A.filter (fun a => P a v)).card : ℝ) :=
    fun v => by rw [sum_boole]
  simp only [hdeg] at hE
  have hCS : (∑ v ∈ A, ((A.filter (fun a => P a v)).card : ℝ)) ^ 2 ≤
      n * ∑ v ∈ A, ((A.filter (fun a => P a v)).card : ℝ) ^ 2 := sq_sum_le_card_mul_sum_sq
  have hsq : c ^ 2 * n ^ 3 / 4 ≤ ∑ v ∈ A, ((A.filter (fun a => P a v)).card : ℝ) ^ 2 := by
    have h1 : ((c / 2) * n ^ 2) ^ 2 ≤ (∑ v ∈ A, ((A.filter (fun a => P a v)).card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hE 2
    have h2 : n * (c ^ 2 * n ^ 3 / 4) ≤
        n * ∑ v ∈ A, ((A.filter (fun a => P a v)).card : ℝ) ^ 2 := by
      calc n * (c ^ 2 * n ^ 3 / 4) = ((c / 2) * n ^ 2) ^ 2 := by ring
        _ ≤ _ := h1.trans hCS
    exact le_of_mul_le_mul_left h2 hn
  -- bad pairs
  have hbadsum : ∑ v ∈ A, ∑ a ∈ A, ∑ b ∈ A,
      (if P a v ∧ P b v ∧ (zm A P a b : ℝ) < δ * n then (1 : ℝ) else 0) ≤ n ^ 2 * (δ * n) := by
    calc ∑ v ∈ A, ∑ a ∈ A, ∑ b ∈ A,
          (if P a v ∧ P b v ∧ (zm A P a b : ℝ) < δ * n then (1 : ℝ) else 0)
        = ∑ a ∈ A, ∑ b ∈ A, ∑ v ∈ A,
          (if P a v ∧ P b v ∧ (zm A P a b : ℝ) < δ * n then (1 : ℝ) else 0) := by
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_comm
      _ ≤ ∑ a ∈ A, ∑ b ∈ A, δ * n := by
          refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
          by_cases hb : (zm A P a b : ℝ) < δ * n
          · have : ∑ v ∈ A, (if P a v ∧ P b v ∧ (zm A P a b : ℝ) < δ * n then (1 : ℝ) else 0) =
                (zm A P a b : ℝ) := by
              rw [sum_boole]
              unfold zm
              congr 2
              ext x
              simp only [mem_filter]
              tauto
            rw [this]
            exact hb.le
          · have : ∑ v ∈ A, (if P a v ∧ P b v ∧ (zm A P a b : ℝ) < δ * n then (1 : ℝ) else 0) =
                0 := by
              refine sum_eq_zero fun v _ => if_neg ?_
              tauto
            rw [this]
            positivity
      _ = n ^ 2 * (δ * n) := by
          simp only [sum_const, nsmul_eq_mul]
          ring
  -- choose v
  have hsel : ∑ v ∈ A, c ^ 2 * n ^ 2 / 8 ≤ ∑ v ∈ A,
      (((A.filter (fun a => P a v)).card : ℝ) ^ 2 - 16 * ∑ a ∈ A, ∑ b ∈ A,
        (if P a v ∧ P b v ∧ (zm A P a b : ℝ) < δ * n then (1 : ℝ) else 0)) := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have : n * (c ^ 2 * n ^ 2 / 8) = c ^ 2 * n ^ 3 / 4 - 16 * (n ^ 2 * (δ * n)) := by
      rw [hδ]
      ring
    rw [← hndef, this]
    linarith
  obtain ⟨v, hv, hvsel⟩ := exists_le_of_sum_le hA hsel
  set N := A.filter (fun a => P a v) with hN
  set m : ℝ := (N.card : ℝ) with hm
  have hB0 : 0 ≤ ∑ a ∈ A, ∑ b ∈ A,
      (if P a v ∧ P b v ∧ (zm A P a b : ℝ) < δ * n then (1 : ℝ) else 0) :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => by split_ifs <;> norm_num
  have hm2 : c ^ 2 * n ^ 2 / 8 ≤ m ^ 2 := by linarith
  have hmpos : 0 < m := by
    have : 0 < m ^ 2 := lt_of_lt_of_le (by positivity) hm2
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    rcases hm0.eq_or_lt with h | h
    · rw [← h] at this
      norm_num at this
    · exact h
  have hBm : ∑ a ∈ A, ∑ b ∈ A,
      (if P a v ∧ P b v ∧ (zm A P a b : ℝ) < δ * n then (1 : ℝ) else 0) ≤ m ^ 2 / 16 := by
    have : (0 : ℝ) ≤ c ^ 2 * n ^ 2 / 8 := by positivity
    linarith
  -- bad partner counts
  have hcnt : ∀ a, ((N.filter (fun b => (zm A P a b : ℝ) < δ * n)).card : ℝ) =
      ∑ b ∈ A, (if P b v ∧ (zm A P a b : ℝ) < δ * n then (1 : ℝ) else 0) := by
    intro a
    rw [sum_boole, hN, filter_filter]
  have hBsum : ∑ a ∈ N, ((N.filter (fun b => (zm A P a b : ℝ) < δ * n)).card : ℝ) =
      ∑ a ∈ A, ∑ b ∈ A,
        (if P a v ∧ P b v ∧ (zm A P a b : ℝ) < δ * n then (1 : ℝ) else 0) := by
    rw [hN, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : P a v
    · rw [if_pos ha, ← hN, hcnt]
      refine sum_congr rfl fun b _ => ?_
      simp only [ha, true_and]
    · rw [if_neg ha]
      symm
      refine sum_eq_zero fun b _ => if_neg ?_
      tauto
  set A' := N.filter (fun a => 4 * ((N.filter (fun b => (zm A P a b : ℝ) < δ * n)).card : ℝ) ≤ m)
    with hA'
  have hcompl : ((N.filter (fun a =>
      ¬ 4 * ((N.filter (fun b => (zm A P a b : ℝ) < δ * n)).card : ℝ) ≤ m)).card : ℝ) ≤ m / 4 := by
    have h1 : ((N.filter (fun a =>
        ¬ 4 * ((N.filter (fun b => (zm A P a b : ℝ) < δ * n)).card : ℝ) ≤ m)).card : ℝ) * (m / 4) ≤
        m ^ 2 / 16 := by
      calc ((N.filter (fun a =>
            ¬ 4 * ((N.filter (fun b => (zm A P a b : ℝ) < δ * n)).card : ℝ) ≤ m)).card : ℝ) * (m / 4)
          = (N.filter (fun a =>
            ¬ 4 * ((N.filter (fun b => (zm A P a b : ℝ) < δ * n)).card : ℝ) ≤ m)).card • (m / 4) := by
            rw [nsmul_eq_mul]
        _ ≤ ∑ a ∈ N.filter (fun a =>
            ¬ 4 * ((N.filter (fun b => (zm A P a b : ℝ) < δ * n)).card : ℝ) ≤ m),
              ((N.filter (fun b => (zm A P a b : ℝ) < δ * n)).card : ℝ) :=
            card_nsmul_le_sum _ _ _ fun a ha => by
              have := not_le.1 (mem_filter.1 ha).2
              linarith
        _ ≤ ∑ a ∈ N, ((N.filter (fun b => (zm A P a b : ℝ) < δ * n)).card : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun a _ _ => Nat.cast_nonneg _)
        _ ≤ m ^ 2 / 16 := by rw [hBsum]; exact hBm
    have h2 : (m / 4) * ((N.filter (fun a =>
        ¬ 4 * ((N.filter (fun b => (zm A P a b : ℝ) < δ * n)).card : ℝ) ≤ m)).card : ℝ) ≤
        (m / 4) * (m / 4) := by nlinarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hA'card : 3 * m / 4 ≤ (A'.card : ℝ) := by
    have h := card_filter_add_card_filter_not (s := N)
      (fun a => 4 * ((N.filter (fun b => (zm A P a b : ℝ) < δ * n)).card : ℝ) ≤ m)
    have h' : (A'.card : ℝ) + ((N.filter (fun a =>
        ¬ 4 * ((N.filter (fun b => (zm A P a b : ℝ) < δ * n)).card : ℝ) ≤ m)).card : ℝ) = m := by
      exact (Nat.cast_add _ _).symm.trans (congrArg Nat.cast h)
    linarith
  refine ⟨A', m, (filter_subset _ _).trans (filter_subset _ _), hmpos, hm2,
    hA'card, ?_⟩
  intro a ha b hb
  have ha' := (mem_filter.1 ha).2
  have hb' := (mem_filter.1 hb).2
  -- middle vertices
  have hcover : N ⊆ (N.filter (fun a' => ¬ (zm A P a a' : ℝ) < δ * n ∧
      ¬ (zm A P a' b : ℝ) < δ * n)) ∪ (N.filter (fun b' => (zm A P a b' : ℝ) < δ * n) ∪
        N.filter (fun b' => (zm A P b b' : ℝ) < δ * n)) := by
    intro x hx
    simp only [mem_union, mem_filter, hx, true_and]
    rw [zb A P b x]
    tauto
  have hmid : m / 2 ≤ ((N.filter (fun a' => ¬ (zm A P a a' : ℝ) < δ * n ∧
      ¬ (zm A P a' b : ℝ) < δ * n)).card : ℝ) := by
    have h1 := (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    have h2 : m ≤ ((N.filter (fun a' => ¬ (zm A P a a' : ℝ) < δ * n ∧
        ¬ (zm A P a' b : ℝ) < δ * n)).card : ℝ) +
        (((N.filter (fun b' => (zm A P a b' : ℝ) < δ * n)).card : ℝ) +
          ((N.filter (fun b' => (zm A P b b' : ℝ) < δ * n)).card : ℝ)) := by
      rw [hm]
      exact_mod_cast h1
    linarith
  calc (m / 2) * (δ * n) ^ 2
      ≤ ((N.filter (fun a' => ¬ (zm A P a a' : ℝ) < δ * n ∧
          ¬ (zm A P a' b : ℝ) < δ * n)).card : ℝ) * (δ * n) ^ 2 :=
        mul_le_mul_of_nonneg_right hmid (by positivity)
    _ = (N.filter (fun a' => ¬ (zm A P a a' : ℝ) < δ * n ∧
          ¬ (zm A P a' b : ℝ) < δ * n)).card • (δ * n) ^ 2 := by rw [nsmul_eq_mul]
    _ ≤ ∑ a' ∈ N.filter (fun a' => ¬ (zm A P a a' : ℝ) < δ * n ∧
          ¬ (zm A P a' b : ℝ) < δ * n), (zm A P a a' : ℝ) * (zm A P a' b : ℝ) :=
        card_nsmul_le_sum _ _ _ fun x hx => by
          have h := (mem_filter.1 hx).2
          have h1 := not_lt.1 h.1
          have h2 := not_lt.1 h.2
          have h0 : 0 ≤ δ * n := by positivity
          calc (δ * n) ^ 2 = (δ * n) * (δ * n) := by ring
            _ ≤ (zm A P a x : ℝ) * (zm A P x b : ℝ) := mul_le_mul h1 h2 h0 (h0.trans h1)
    _ ≤ ∑ a' ∈ A, (zm A P a a' : ℝ) * (zm A P a' b : ℝ) :=
        sum_le_sum_of_subset_of_nonneg
          ((filter_subset _ _).trans (filter_subset _ _))
          (fun x _ _ => by positivity)


/-- weight of a quadruple of differences -/
def zq (A : Finset G) (q : G × G × G × G) : ℝ :=
  (zp A q.1 : ℝ) * ((zp A q.2.1 : ℝ) * ((zp A q.2.2.1 : ℝ) * (zp A q.2.2.2 : ℝ)))

theorem zc (A : Finset G) (q : G × G × G × G) : 0 ≤ zq A q := by
  unfold zq
  positivity

theorem ze (A : Finset G) :
    ∑ q ∈ zh A ×ˢ (zh A ×ˢ (zh A ×ˢ zh A)), zq A q = ((A.card : ℝ) ^ 2) ^ 4 := by
  have h : ∑ x ∈ zh A, (zp A x : ℝ) = (A.card : ℝ) ^ 2 := by exact_mod_cast zf A
  simp only [zq, sum_product, ← mul_sum, ← sum_mul, h]
  ring

theorem zd (A : Finset G) (S : Finset G) :
    ∑ d ∈ S, ∑ q ∈ (zh A ×ˢ (zh A ×ˢ (zh A ×ˢ zh A))).filter
      (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = d), zq A q ≤ ((A.card : ℝ) ^ 2) ^ 4 := by
  rw [← ze A]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun q _ => ?_
  rw [sum_ite_eq]
  split_ifs
  · exact le_rfl
  · exact zc A q

theorem za (A : Finset G) (c : ℝ) (hc : 0 < c) (a b : G) :
    (zm A (fun a x => zl A c (a - x)) a b : ℝ) * ((c / 2) * (A.card : ℝ)) ^ 2 ≤
      ∑ x ∈ A, (zp A (a - x) : ℝ) * (zp A (b - x) : ℝ) := by
  have hK : (0 : ℝ) ≤ (c / 2) * (A.card : ℝ) := by positivity
  unfold zm
  calc ((A.filter (fun x => zl A c (a - x) ∧ zl A c (b - x))).card : ℝ) *
        ((c / 2) * (A.card : ℝ)) ^ 2
      = (A.filter (fun x => zl A c (a - x) ∧ zl A c (b - x))).card •
          ((c / 2) * (A.card : ℝ)) ^ 2 := by rw [nsmul_eq_mul]
    _ ≤ ∑ x ∈ A.filter (fun x => zl A c (a - x) ∧ zl A c (b - x)),
          (zp A (a - x) : ℝ) * (zp A (b - x) : ℝ) :=
        card_nsmul_le_sum _ _ _ fun x hx => by
          have h := (mem_filter.1 hx).2
          have h1 : (c / 2) * (A.card : ℝ) ≤ (zp A (a - x) : ℝ) := h.1
          have h2 : (c / 2) * (A.card : ℝ) ≤ (zp A (b - x) : ℝ) := h.2
          calc ((c / 2) * (A.card : ℝ)) ^ 2 = ((c / 2) * (A.card : ℝ)) * ((c / 2) * (A.card : ℝ)) := by
                ring
            _ ≤ _ := mul_le_mul h1 h2 hK (hK.trans h1)
    _ ≤ ∑ x ∈ A, (zp A (a - x) : ℝ) * (zp A (b - x) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun x _ _ => by positivity)

theorem zk (A : Finset G) (c : ℝ) (hc : 0 < c) (a b : G) (ha : a ∈ A) (hb : b ∈ A) :
    (∑ a' ∈ A, (zm A (fun a x => zl A c (a - x)) a a' : ℝ) *
        (zm A (fun a x => zl A c (a - x)) a' b : ℝ)) * ((c / 2) * (A.card : ℝ)) ^ 4 ≤
      ∑ q ∈ (zh A ×ˢ (zh A ×ˢ (zh A ×ˢ zh A))).filter
        (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = a - b), zq A q := by
  have hmemD : ∀ u ∈ A, ∀ v ∈ A, u - v ∈ zh A := fun u hu v hv =>
    mem_image.2 ⟨(u, v), mem_product.2 ⟨hu, hv⟩, rfl⟩
  calc (∑ a' ∈ A, (zm A (fun a x => zl A c (a - x)) a a' : ℝ) *
        (zm A (fun a x => zl A c (a - x)) a' b : ℝ)) * ((c / 2) * (A.card : ℝ)) ^ 4
      = ∑ a' ∈ A, ((zm A (fun a x => zl A c (a - x)) a a' : ℝ) * ((c / 2) * (A.card : ℝ)) ^ 2) *
          ((zm A (fun a x => zl A c (a - x)) a' b : ℝ) * ((c / 2) * (A.card : ℝ)) ^ 2) := by
        rw [sum_mul]
        exact sum_congr rfl fun a' _ => by ring
    _ ≤ ∑ a' ∈ A, (∑ x ∈ A, (zp A (a - x) : ℝ) * (zp A (a' - x) : ℝ)) *
          (∑ y ∈ A, (zp A (a' - y) : ℝ) * (zp A (b - y) : ℝ)) :=
        sum_le_sum fun a' _ => mul_le_mul (za A c hc a a') (za A c hc a' b)
          (by positivity) (sum_nonneg fun x _ => by positivity)
    _ = ∑ t ∈ A ×ˢ (A ×ˢ A), zq A (a - t.2.1, t.1 - t.2.1, t.1 - t.2.2, b - t.2.2) := by
        simp only [sum_product, zq, sum_mul_sum]
        exact sum_congr rfl fun a' _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ = ∑ q ∈ (A ×ˢ (A ×ˢ A)).image
          (fun t : G × G × G => (a - t.2.1, t.1 - t.2.1, t.1 - t.2.2, b - t.2.2)), zq A q := by
        rw [sum_image]
        intro t _ t' _ h
        simp only [Prod.mk.injEq] at h
        have h1 : t.2.1 = t'.2.1 := sub_right_injective h.1
        have h2 : t.1 = t'.1 := by
          have := h.2.1
          rw [h1] at this
          exact sub_left_injective this
        have h3 : t.2.2 = t'.2.2 := sub_right_injective h.2.2.2
        exact Prod.ext h2 (Prod.ext h1 h3)
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => zc A q)
        intro q hq
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hq
        have h1 := mem_product.1 ht
        have h2 := mem_product.1 h1.2
        refine mem_filter.2 ⟨?_, ?_⟩
        · exact mem_product.2 ⟨hmemD a ha _ h2.1, mem_product.2 ⟨hmemD _ h1.1 _ h2.1,
            mem_product.2 ⟨hmemD _ h1.1 _ h2.2, hmemD b hb _ h2.2⟩⟩⟩
        · simp only
          abel

theorem zo (A : Finset G) (c : ℝ) (hA : A.Nonempty) (hc : 0 < c) (hc1 : c ≤ 1)
    (hE : c * (A.card : ℝ) ^ 3 ≤
      ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)) :
    ∃ A' : Finset G, A' ⊆ A ∧ (c / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      (((A' ×ˢ A').image (fun q => q.1 - q.2)).card : ℝ) ≤
        ((2 : ℝ) ^ 24 / c ^ 10) * (A'.card : ℝ) := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 hA
  obtain ⟨A', m, ac, hm, hm2, aa, hpath⟩ :=
    zn A hA (fun a x => zl A c (a - x)) c hc (zg A hA c hc hE)
  have hmn : c * (A.card : ℝ) / 3 ≤ m := by
    by_contra h
    have h' := not_le.1 h
    have : m ^ 2 < (c * (A.card : ℝ) / 3) ^ 2 := pow_lt_pow_left₀ h' hm.le (by norm_num)
    nlinarith [sq_nonneg (c * (A.card : ℝ))]
  refine ⟨A', ac, by nlinarith, ?_⟩
  have hL : ∀ d ∈ (A' ×ˢ A').image (fun q => q.1 - q.2),
      (m / 2) * ((c ^ 2 / 128) * (A.card : ℝ)) ^ 2 * ((c / 2) * (A.card : ℝ)) ^ 4 ≤
      ∑ q ∈ (zh A ×ˢ (zh A ×ˢ (zh A ×ˢ zh A))).filter
        (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = d), zq A q := by
    intro d hd
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hd
    have hu' := mem_product.1 hu
    refine le_trans ?_ (zk A c hc u.1 u.2 (ac hu'.1) (ac hu'.2))
    exact mul_le_mul_of_nonneg_right (hpath u.1 hu'.1 u.2 hu'.2) (by positivity)
  have hS : (((A' ×ˢ A').image (fun q => q.1 - q.2)).card : ℝ) *
      ((m / 2) * ((c ^ 2 / 128) * (A.card : ℝ)) ^ 2 * ((c / 2) * (A.card : ℝ)) ^ 4) ≤
      ((A.card : ℝ) ^ 2) ^ 4 := by
    refine le_trans ?_ (zd A ((A' ×ˢ A').image (fun q => q.1 - q.2)))
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hL
  set n : ℝ := (A.card : ℝ)
  set s : ℝ := (((A' ×ˢ A').image (fun q => q.1 - q.2)).card : ℝ)
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have h1 : s * m * c ^ 8 ≤ 2 ^ 19 * n ^ 2 := by
    have e : s * ((m / 2) * ((c ^ 2 / 128) * n) ^ 2 * ((c / 2) * n) ^ 4) =
        (s * m * c ^ 8) * (n ^ 6 / 2 ^ 19) := by ring
    rw [e] at hS
    have e2 : (n ^ 2) ^ 4 = (2 ^ 19 * n ^ 2) * (n ^ 6 / 2 ^ 19) := by ring
    rw [e2] at hS
    exact le_of_mul_le_mul_right hS (by positivity)
  have h2 : m * (s * c ^ 10) ≤ m * (2 ^ 22 * m) := by
    have : s * m * c ^ 8 * c ^ 2 ≤ 2 ^ 19 * n ^ 2 * c ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith
  have h3 : s * c ^ 10 ≤ 2 ^ 22 * m := le_of_mul_le_mul_left h2 hm
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

end

end OMA.BSG

open scoped Pointwise in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro G _ _ A c hA hc hc1 hE
  obtain ⟨A', ac, aa, ab⟩ := OMA.BSG.zo A c hA hc hc1 hE
  have hn : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 hA
  have ad : (0 : ℝ) < A'.card := lt_of_lt_of_le (by positivity) aa
  have hA'ne : A'.Nonempty := card_pos.1 (by exact_mod_cast ad)
  refine ⟨A', ac, aa, ?_⟩
  rw [image_add_product, image_sub_product, ← two_nsmul]
  rw [image_sub_product] at ab
  have hpl := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA'ne A' 2 2
  have hR : (((2 • A' - 2 • A').card : ℕ) : ℝ) ≤
      (((A' - A').card : ℝ) / (A'.card : ℝ)) ^ (2 + 2) * (A'.card : ℝ) := by
    have h := (NNRat.cast_le (K := ℝ)).2 hpl
    push_cast at h
    exact h
  have hK : ((A' - A').card : ℝ) / (A'.card : ℝ) ≤ 2 ^ 24 / c ^ 10 := by
    rw [div_le_iff₀ ad]
    exact ab
  have hK0 : (0 : ℝ) ≤ ((A' - A').card : ℝ) / (A'.card : ℝ) := by positivity
  calc (((2 • A' - 2 • A').card : ℕ) : ℝ)
      ≤ (((A' - A').card : ℝ) / (A'.card : ℝ)) ^ (2 + 2) * (A'.card : ℝ) := hR
    _ ≤ (2 ^ 24 / c ^ 10) ^ (2 + 2) * (A'.card : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0 hK _) ad.le
    _ = (2 ^ 96 / c ^ 40) * (A'.card : ℝ) := by
        rw [div_pow]
        norm_num
        left
        ring
