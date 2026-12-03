import OMAStatements.S_mo_70357
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace D8TwoCertificates
open Finset

theorem weighted_union_bound {α : Type*} [DecidableEq α]
    (A B : Finset α) (w : α → ℕ) (r : ℕ)
    (hAB : A.card ≤ B.card)
    (hcommon : ∀ x ∈ A ∩ B, r ≤ w x)
    (hpair : ∀ a ∈ A, ∀ b ∈ B, r ≤ w a + w b) :
    A.card * r ≤ ∑ x ∈ A ∪ B, w x := by
  have hca := card_sdiff_add_card_inter A B
  have hcb := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hcb
  have hexle : (A \ B).card ≤ (B \ A).card := by omega
  have hsum : (∑ x ∈ A ∪ B, w x) =
      (∑ x ∈ A \ B, w x) + (∑ x ∈ B \ A, w x) + ∑ x ∈ A ∩ B, w x := by
    have ha := sum_inter_add_sum_sdiff A B w
    have hb := sum_inter_add_sum_sdiff B A w
    rw [inter_comm B A] at hb
    have hu := sum_union_inter (s₁ := A) (s₂ := B) (f := w)
    omega
  have hc : (A ∩ B).card * r ≤ ∑ x ∈ A ∩ B, w x := by
    calc
      _ = ∑ x ∈ A ∩ B, r := by simp
      _ ≤ _ := sum_le_sum fun x hx => hcommon x hx
  have he : (A \ B).card * r ≤
      (∑ x ∈ A \ B, w x) + ∑ x ∈ B \ A, w x := by
    by_cases ha : (A \ B).Nonempty
    · have hb : (B \ A).Nonempty := card_pos.mp (lt_of_lt_of_le (card_pos.mpr ha) hexle)
      obtain ⟨a, ha, hamin⟩ := (A \ B).exists_min_image w ha
      obtain ⟨b, hb, hbmin⟩ := (B \ A).exists_min_image w hb
      have hwa : (A \ B).card * w a ≤ ∑ x ∈ A \ B, w x := by
        simpa using (sum_le_sum fun x hx => hamin x hx)
      have hwb : (B \ A).card * w b ≤ ∑ x ∈ B \ A, w x := by
        simpa using (sum_le_sum fun x hx => hbmin x hx)
      calc
        _ ≤ (A \ B).card * (w a + w b) :=
          Nat.mul_le_mul_left _ (hpair a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
        _ = (A \ B).card * w a + (A \ B).card * w b := Nat.mul_add _ _ _
        _ ≤ _ := add_le_add hwa ((Nat.mul_le_mul_right (w b) hexle).trans hwb)
    · have hz : A \ B = ∅ := not_nonempty_iff_eq_empty.mp ha
      simp [hz]
  rw [← hca, Nat.add_mul, hsum]
  exact add_le_add he hc

def Promise {α : Type*} [DecidableEq α] {m : ℕ}
    (t : ℕ) (A B : Finset α) (S : Fin m → Finset α) : Prop :=
  ∀ I : Finset (Fin m), t ≤ I.card → A ⊆ I.biUnion S ∨ B ⊆ I.biUnion S

def frequency {α : Type*} [DecidableEq α] {m : ℕ}
    (S : Fin m → Finset α) (x : α) : ℕ := (univ.filter fun i => x ∈ S i).card

theorem pair_rows {α : Type*} [DecidableEq α] {m t : ℕ}
    {A B : Finset α} {S : Fin m → Finset α} (ht : t ≤ m) (h : Promise t A B S)
    {a b : α} (ha : a ∈ A) (hb : b ∈ B) :
    m - t + 1 ≤ (univ.filter fun i => a ∈ S i ∨ b ∈ S i).card := by
  let bad := univ.filter fun i => a ∉ S i ∧ b ∉ S i
  have hbad : bad.card < t := by
    by_contra hlt
    have hp := h bad (Nat.le_of_not_gt hlt)
    rcases hp with hp | hp
    · obtain ⟨i, hi, hai⟩ := mem_biUnion.mp (hp ha)
      exact (mem_filter.mp hi).2.1 hai
    · obtain ⟨i, hi, hbi⟩ := mem_biUnion.mp (hp hb)
      exact (mem_filter.mp hi).2.2 hbi
  have hc : (univ.filter fun i => a ∈ S i ∨ b ∈ S i).card + bad.card = m := by
    simpa [bad, not_or] using
      (card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
        (fun i => a ∈ S i ∨ b ∈ S i))
  omega

theorem frequencies_total {α : Type*} [DecidableEq α] {m : ℕ}
    (C : Finset α) (S : Fin m → Finset α) :
    (∑ x ∈ C, frequency S x) = ∑ i : Fin m, (C.filter fun x => x ∈ S i).card := by
  simp only [frequency, card_eq_sum_ones, sum_filter]
  exact sum_comm

theorem necessary_capacity {α : Type*} [DecidableEq α] {m t s : ℕ}
    {A B : Finset α} {S : Fin m → Finset α} (ht : t ≤ m) (hAB : A.card ≤ B.card)
    (hcap : ∀ i, (S i).card ≤ s) (h : Promise t A B S) :
    A.card * (m - t + 1) ≤ m * s := by
  have hc : ∀ x ∈ A ∩ B, m - t + 1 ≤ frequency S x := by
    intro x hx
    have hp := pair_rows ht h (mem_inter.mp hx).1 (mem_inter.mp hx).2
    simpa [frequency] using hp
  have hp : ∀ a ∈ A, ∀ b ∈ B, m - t + 1 ≤ frequency S a + frequency S b := by
    intro a ha b hb
    apply (pair_rows ht h ha hb).trans
    rw [filter_or]
    exact card_union_le _ _
  calc
    _ ≤ ∑ x ∈ A ∪ B, frequency S x := weighted_union_bound A B _ _ hAB hc hp
    _ = ∑ i : Fin m, ((A ∪ B).filter fun x => x ∈ S i).card := frequencies_total _ _
    _ ≤ ∑ i : Fin m, s := by
      apply sum_le_sum
      intro i _
      exact (card_le_card (show ((A ∪ B).filter fun x => x ∈ S i) ⊆ S i from
        fun x hx => (mem_filter.mp hx).2)).trans (hcap i)
    _ = m * s := by simp

def row (m : ℕ) (hm : 0 < m) (q : ℕ) : Fin m := ⟨q % m, Nat.mod_lt q hm⟩

def label {a r : ℕ} (hr : 0 < r) (q : Fin (a * r)) : Fin a :=
  ⟨q.val / r, (Nat.div_lt_iff_lt_mul hr).mpr q.isLt⟩

def packing (a m r : ℕ) (hm : 0 < m) (hr : 0 < r) (i : Fin m) : Finset (Fin a) :=
  ((univ : Finset (Fin (a * r))).filter (fun q => row m hm q.val = i)).image (label hr)

theorem fiber_card {a m r s : ℕ} (hm : 0 < m) (hcap : a * r ≤ m * s) (i : Fin m) :
    ((univ : Finset (Fin (a * r))).filter (fun q => row m hm q.val = i)).card ≤ s := by
  let K := (univ : Finset (Fin (a * r))).filter (fun q => row m hm q.val = i)
  let f : K → Fin s := fun q =>
    ⟨q.val.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (lt_of_lt_of_le q.val.isLt (by simpa [Nat.mul_comm] using hcap))⟩
  have hf : Function.Injective f := by
    intro q q' h
    apply Subtype.ext
    apply Fin.ext
    apply Nat.ext_div_mod
    · exact congrArg Fin.val h
    · have hq := (mem_filter.mp q.property).2
      have hq' := (mem_filter.mp q'.property).2
      exact congrArg Fin.val (hq.trans hq'.symm)
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_fin] using hc

theorem packing_card {a m r s : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hcap : a * r ≤ m * s) (i : Fin m) : (packing a m r hm hr i).card ≤ s := by
  exact card_image_le.trans (fiber_card hm hcap i)

theorem chunk_injective {m r : ℕ} (hm : 0 < m) (hrm : r ≤ m) (base : ℕ) :
    Function.Injective (fun k : Fin r => row m hm (base + k.val)) := by
  intro k l h
  apply Fin.ext
  have he : Nat.ModEq m (base + k.val) (base + l.val) := congrArg Fin.val h
  exact (Nat.ModEq.add_left_cancel' base he).eq_of_lt_of_lt
    (lt_of_lt_of_le k.isLt hrm) (lt_of_lt_of_le l.isLt hrm)

theorem packing_member {a m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (j : Fin a) (k : Fin r) : j ∈ packing a m r hm hr (row m hm (j.val * r + k.val)) := by
  have hbound : j.val * r + k.val < a * r := by
    have hmul := Nat.mul_le_mul_right r (Nat.succ_le_of_lt j.isLt)
    nlinarith [k.isLt]
  apply mem_image.mpr
  refine ⟨⟨j.val * r + k.val, hbound⟩, ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  · apply Fin.ext
    change (j.val * r + k.val) / r = j.val
    rw [Nat.mul_comm j.val r, Nat.mul_add_div hr]
    simp [Nat.div_eq_of_lt k.isLt]

theorem packing_covers {a m r : ℕ} (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ m)
    (I : Finset (Fin m)) (hlarge : m < I.card + r) :
    (univ : Finset (Fin a)) ⊆ I.biUnion (packing a m r hm hr) := by
  intro j _
  let R := (univ : Finset (Fin r)).image (fun k => row m hm (j.val * r + k.val))
  have hc : R.card = r := by
    simpa [R] using card_image_of_injective (univ : Finset (Fin r))
      (chunk_injective hm hrm (j.val * r))
  by_contra h
  have hd : Disjoint I R := by
    rw [disjoint_left]
    intro i hi hir
    obtain ⟨k, _, rfl⟩ := mem_image.mp hir
    exact h (mem_biUnion.mpr ⟨_, hi, packing_member hm hr j k⟩)
  have hle : I.card + R.card ≤ m := by
    calc
      _ = (I ∪ R).card := (card_union_of_disjoint hd).symm
      _ ≤ (univ : Finset (Fin m)).card := card_le_card (subset_univ _)
      _ = m := by simp
  omega

theorem pack_certificate {α : Type*} [DecidableEq α] (C : Finset α)
    {m r s : ℕ} (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ m)
    (hcap : C.card * r ≤ m * s) :
    ∃ S : Fin m → Finset α, (∀ i, (S i).card ≤ s) ∧
      ∀ I : Finset (Fin m), m < I.card + r → C ⊆ I.biUnion S := by
  classical
  let e : Fin C.card → α := fun j => (C.equivFin.symm j).val
  let S : Fin m → Finset α := fun i => (packing C.card m r hm hr i).image e
  refine ⟨S, ?_, ?_⟩
  · intro i
    exact card_image_le.trans (packing_card hm hr hcap i)
  · intro I hI x hx
    let j := C.equivFin ⟨x, hx⟩
    have hj := packing_covers hm hr hrm I hI (mem_univ j)
    obtain ⟨i, hi, hji⟩ := mem_biUnion.mp hj
    apply mem_biUnion.mpr
    refine ⟨i, hi, mem_image.mpr ⟨j, hji, ?_⟩⟩
    simp [e, j]

theorem integer_iff {α : Type*} [DecidableEq α] (A B : Finset α)
    {m t s : ℕ} (hm : 0 < m) (ht : t ≤ m) :
    (∃ S : Fin m → Finset α, (∀ i, (S i).card ≤ s) ∧ Promise t A B S) ↔
      (t = 0 → A = ∅ ∨ B = ∅) ∧ min A.card B.card * (m - t + 1) ≤ m * s := by
  constructor
  · rintro ⟨S, hcap, hp⟩
    constructor
    · intro ht0
      have he := hp ∅ (by simp [ht0])
      simpa using he
    · by_cases hAB : A.card ≤ B.card
      · simpa [Nat.min_eq_left hAB] using necessary_capacity ht hAB hcap hp
      · have hBA : B.card ≤ A.card := Nat.le_of_lt (Nat.lt_of_not_ge hAB)
        have hp' : Promise t B A S := fun I hI => (hp I hI).symm
        simpa [Nat.min_eq_right hBA] using necessary_capacity ht hBA hcap hp'
  · rintro ⟨hzero, hnum⟩
    by_cases ht0 : t = 0
    · rcases hzero ht0 with hA | hB
      · refine ⟨fun _ => ∅, ?_, ?_⟩
        · intro i; simp
        · intro I hI; left; simp [hA]
      · refine ⟨fun _ => ∅, ?_, ?_⟩
        · intro i; simp
        · intro I hI; right; simp [hB]
    · have hr : 0 < m - t + 1 := by omega
      have hrm : m - t + 1 ≤ m := by omega
      by_cases hAB : A.card ≤ B.card
      · have hnumA : A.card * (m - t + 1) ≤ m * s := by
          simpa [Nat.min_eq_left hAB] using hnum
        obtain ⟨S, hcap, hcover⟩ := pack_certificate A hm hr hrm hnumA
        refine ⟨S, hcap, ?_⟩
        intro I hI
        exact Or.inl (hcover I (by omega))
      · have hBA : B.card ≤ A.card := Nat.le_of_lt (Nat.lt_of_not_ge hAB)
        have hnumB : B.card * (m - t + 1) ≤ m * s := by
          simpa [Nat.min_eq_right hBA] using hnum
        obtain ⟨S, hcap, hcover⟩ := pack_certificate B hm hr hrm hnumB
        refine ⟨S, hcap, ?_⟩
        intro I hI
        exact Or.inr (hcover I (by omega))

theorem real_iff {α : Type*} [DecidableEq α] (A B : Finset α)
    (m s : ℕ) (hm : 0 < m) (ε : ℝ) (hε : ε ≤ 1) :
    (∃ S : Fin m → Finset α, (∀ i, (S i).card ≤ s) ∧
      ∀ I : Finset (Fin m), ε * (m : ℝ) ≤ (I.card : ℝ) →
        A ⊆ I.biUnion S ∨ B ⊆ I.biUnion S) ↔
      let t := ⌈ε * (m : ℝ)⌉₊
      (t = 0 → A = ∅ ∨ B = ∅) ∧ min A.card B.card * (m - t + 1) ≤ m * s := by
  let t := ⌈ε * (m : ℝ)⌉₊
  have ht : t ≤ m := Nat.ceil_le.mpr (by
    calc
      ε * (m : ℝ) ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg m)
      _ = (m : ℝ) := one_mul _)
  have hthreshold (I : Finset (Fin m)) :
      t ≤ I.card ↔ ε * (m : ℝ) ≤ (I.card : ℝ) := Nat.ceil_le
  constructor
  · rintro ⟨S, hcap, hp⟩
    apply (integer_iff A B hm ht).mp
    exact ⟨S, hcap, fun I hI => hp I ((hthreshold I).mp hI)⟩
  · intro h
    obtain ⟨S, hcap, hp⟩ := (integer_iff A B hm ht).mpr h
    exact ⟨S, hcap, fun I hI => hp I ((hthreshold I).mpr hI)⟩

end D8TwoCertificates

/-- Exact optimal capacity in the entire two-certificate case, with overlap allowed. -/
theorem OMA.solution : type_of% @OMA.S_mo_70357.main := by
  intro n m hn hm ε hε hhalf A B s
  exact D8TwoCertificates.real_iff A B m s hm ε (by linarith)
