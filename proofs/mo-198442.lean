import OMAStatements.S_mo_198442

open OMA.S_mo_198442
open Finset
open scoped Pointwise

namespace OMA.P_mo_198442

variable {p : ℕ} [Fact p.Prime]

def total (A B : Finset (ZMod p)) (t : ℕ) :=
  ∑ x : ZMod p, min t (repCount p A B x)

lemma layers (A B : Finset (ZMod p)) (t : ℕ) :
    (∑ i ∈ Icc 1 t, numAtLeast p A B i) = total A B t := by
  unfold total
  calc
    _ = ∑ i ∈ Icc 1 t, ∑ x : ZMod p, if i ≤ repCount p A B x then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      exact (sum_boole (R := ℕ) _ _).symm
    _ = _ := ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_boole]
  have he : (Icc 1 t).filter (fun i => i ≤ repCount p A B x) =
      Icc 1 (min t (repCount p A B x)) := by
    ext i
    simp [mem_Icc, le_min_iff, and_assoc]
  rw [he, Nat.card_Icc]
  simp

lemma rep_le (A B : Finset (ZMod p)) (x : ZMod p) : repCount p A B x ≤ B.card := by
  unfold repCount
  apply card_le_card_of_injOn Prod.snd
  · intro q hq
    exact (mem_product.mp (mem_filter.mp hq).1).2
  · intro a ha b hb eq
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    exact Prod.ext (by rw [eq] at h1; exact add_right_cancel (h1.trans h2.symm)) eq

lemma rep_full (B : Finset (ZMod p)) (x : ZMod p) :
    repCount p univ B x = B.card := by
  unfold repCount
  refine card_bij' (fun q _ => q.2) (fun b _ => (x-b,b)) ?_ ?_ ?_ ?_
  · intro q hq
    exact (mem_product.mp (mem_filter.mp hq).1).2
  · simp
  · intro q hq
    have h := (mem_filter.mp hq).2
    exact Prod.ext (by rw [← h]; simp) rfl
  · simp

lemma sum_rep (A B : Finset (ZMod p)) :
    (∑ x : ZMod p, repCount p A B x) = A.card * B.card := by
  unfold repCount
  rw [sum_card_fiberwise_eq_card_filter]
  simp

def shift (B : Finset (ZMod p)) (e : ZMod p) := B.image (fun b => b+e)

lemma mem_shift (B : Finset (ZMod p)) (e x : ZMod p) :
    x ∈ shift B e ↔ x-e ∈ B := by
  simp only [shift, mem_image]
  constructor
  · rintro ⟨b,hb,rfl⟩
    simpa using hb
  · intro h
    exact ⟨x-e,h,sub_add_cancel _ _⟩

lemma shift_card (B : Finset (ZMod p)) (e : ZMod p) : (shift B e).card = B.card := by
  apply card_image_of_injective
  exact fun a b h => add_right_cancel h

lemma shift_rep (A B : Finset (ZMod p)) (e x : ZMod p) :
    repCount p A (shift B e) (x+e) = repCount p A B x := by
  unfold repCount
  refine card_bij' (fun q _ => (q.1,q.2-e)) (fun q _ => (q.1,q.2+e)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    simp only [mem_filter, mem_product, mem_shift] at h ⊢
    exact ⟨h.1, by calc
      a + (b-e) = (a+b)-e := by abel
      _ = x := by rw [h.2, add_sub_cancel_right]⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_filter, mem_product, mem_shift, add_sub_cancel_right] at h ⊢
    exact ⟨h.1, by rw [← add_assoc, h.2]⟩
  · simp
  · simp

lemma shift_total (A B : Finset (ZMod p)) (e : ZMod p) (t : ℕ) :
    total A (shift B e) t = total A B t := by
  unfold total
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  simp [shift_rep]

lemma overlap (A B : Finset (ZMod p)) (ha : A.Nonempty) (hap : A.card < p)
    (hb : 1 < B.card) :
    ∃ e : ZMod p, 0 < (A ∩ shift B e).card ∧ (A ∩ shift B e).card < B.card := by
  by_contra! h
  obtain ⟨b,hb',c,hc,hne⟩ := one_lt_card.mp hb
  let D : Finset (ZMod p) := {0,c-b}
  have hd : D.card = 2 := by
    have hd' : (0 : ZMod p) ∉ ({c-b} : Finset (ZMod p)) := by
      simpa only [mem_singleton, eq_comm] using sub_ne_zero.mpr hne.symm
    dsimp [D]
    rw [card_insert_of_notMem hd', card_singleton]
  have hs : A + D ⊆ A := by
    intro y hy
    obtain ⟨a,ha',d,hd',rfl⟩ := mem_add.mp hy
    simp only [D, mem_insert, mem_singleton] at hd'
    rcases hd' with rfl | rfl
    · simpa
    · have hm : a ∈ A ∩ shift B (a-b) := by
        simp [ha', mem_shift, show a - (a-b) = b by abel, hb']
      have hc' : B.card ≤ (A ∩ shift B (a-b)).card :=
        h _ (card_pos.mpr ⟨a,hm⟩)
      have he : A ∩ shift B (a-b) = shift B (a-b) :=
        eq_of_subset_of_card_le inter_subset_right (by rw [shift_card]; exact hc')
      have mm : a+(c-b) ∈ shift B (a-b) := by
        rw [mem_shift, show a+(c-b)-(a-b) = c by abel]
        exact hc
      rw [← he] at mm
      exact (mem_inter.mp mm).1
  have hh := ZMod.cauchy_davenport (Fact.out : p.Prime) ha (show D.Nonempty from ⟨0, by simp [D]⟩)
  rw [hd] at hh
  have hh' := card_mono hs
  omega

lemma split_rep (A B : Finset (ZMod p)) (x : ZMod p) :
    repCount p A B x = repCount p (A ∪ B) (A ∩ B) x +
      repCount p (A \ B) (B \ A) x := by
  let S := (A ×ˢ B).filter (fun q => q.1+q.2=x)
  let P := S.filter (fun q => q.1 ∈ B ∨ q.2 ∈ A)
  have hP : (( (A ∪ B) ×ˢ (A ∩ B)).filter (fun q => q.1+q.2=x)).card = P.card := by
    refine card_bij' (fun q _ => if q.1 ∈ A then q else q.swap)
      (fun q _ => if q.2 ∈ A then q else q.swap) ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ h
      simp only [mem_filter, mem_product, mem_union, mem_inter] at h
      by_cases ha : a ∈ A
      · simp only [if_pos ha, P, S, mem_filter, mem_product]
        exact ⟨⟨⟨ha,h.1.2.2⟩,h.2⟩,Or.inr h.1.2.1⟩
      · simp only [if_neg ha, Prod.swap, P, S, mem_filter, mem_product]
        exact ⟨⟨⟨h.1.2.1,h.1.1.resolve_left ha⟩,by rw [add_comm]; exact h.2⟩,Or.inl h.1.2.2⟩
    · rintro ⟨a,b⟩ h
      simp only [P, S, mem_filter, mem_product] at h
      by_cases hb : b ∈ A
      · simp only [if_pos hb, mem_filter, mem_product, mem_union, mem_inter]
        exact ⟨⟨Or.inl h.1.1.1, hb, h.1.1.2⟩,h.1.2⟩
      · simp only [if_neg hb, Prod.swap, mem_filter, mem_product, mem_union, mem_inter]
        exact ⟨⟨Or.inr h.1.1.2,h.1.1.1,h.2.resolve_right hb⟩,by rw [add_comm]; exact h.1.2⟩
    · rintro ⟨a,b⟩ h
      simp only [mem_filter, mem_product, mem_union, mem_inter] at h
      by_cases ha : a ∈ A <;> simp [ha, h.1.2.1]
    · rintro ⟨a,b⟩ h
      simp only [P, S, mem_filter, mem_product] at h
      by_cases hb : b ∈ A
      · simp [hb, h.1.1.1, h.1.1.2, h.1.2]
      · have hab := h.2.resolve_right hb
        have hsum : b+a=x := by rw [add_comm]; exact h.1.2
        simp [hb, h.1.1.1, h.1.1.2, hab, hsum]
  have hQ : S.filter (fun q => ¬ (q.1 ∈ B ∨ q.2 ∈ A)) =
      ((A \ B) ×ˢ (B \ A)).filter (fun q => q.1+q.2=x) := by
    ext q
    simp [S, and_assoc, and_left_comm, and_comm]
  have hh := card_filter_add_card_filter_not (s := S) (fun q => q.1 ∈ B ∨ q.2 ∈ A)
  change P.card + _ = S.card at hh
  rw [hQ, ← hP] at hh
  exact hh.symm

set_option maxHeartbeats 1000000 in
lemma bound (n : ℕ) (A B : Finset (ZMod p)) (hn : B.card = n)
    (hBA : B.card ≤ A.card) (t : ℕ) (ht1 : 1 ≤ t) (htB : t ≤ B.card) :
    min (t * (A.card + B.card - t)) (t * p) ≤ total A B t := by
  induction n using Nat.strong_induction_on generalizing A B t with
  | h n ih =>
    have ha : A.Nonempty := card_pos.mp (by omega)
    have hb : B.Nonempty := card_pos.mp (by omega)
    by_cases ht : t = 1
    · subst t
      rw [← layers]
      simp only [Icc_self, sum_singleton, one_mul]
      have he : (univ.filter fun x : ZMod p => 1 ≤ repCount p A B x) = A+B := by
        ext x
        constructor
        · intro hx
          have hr := (mem_filter.mp hx).2
          have hr' : 0 < ((A ×ˢ B).filter (fun q => q.1+q.2=x)).card := hr
          obtain ⟨⟨a,b⟩,h⟩ := card_pos.mp hr'
          have hh := mem_filter.mp h
          have hm := mem_product.mp hh.1
          exact mem_add.mpr ⟨a,hm.1,b,hm.2,hh.2⟩
        · intro hx
          obtain ⟨a,ha,b,hb,h⟩ := mem_add.mp hx
          apply mem_filter.mpr
          exact ⟨mem_univ _, card_pos.mpr ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,h⟩⟩⟩
      rw [numAtLeast, he, min_comm]
      exact ZMod.cauchy_davenport (Fact.out : p.Prime) ha hb
    by_cases hA : A = univ
    · subst A
      rw [total]
      simp [rep_full, min_eq_left htB, ZMod.card, mul_comm]
    have hap : A.card < p := by simpa [ZMod.card] using ((card_lt_iff_ne_univ A).mpr hA)
    obtain ⟨e,hr0,hrB⟩ := overlap A B ha hap (by omega)
    let C := shift B e
    have hC : C.card = B.card := shift_card B e
    rw [← shift_total A B e t]
    change _ ≤ total A C t
    let U := A ∪ C
    let I := A ∩ C
    change 0 < I.card at hr0
    change I.card < B.card at hrB
    let X := A \ C
    let Y := C \ A
    have hU : U.card + I.card = A.card + B.card := by
      dsimp [U,I]
      rw [card_union_add_card_inter, hC]
    have hUp : U.card ≤ p := by simpa [ZMod.card] using U.card_le_univ
    have hX : X.card + I.card = A.card := card_sdiff_add_card_inter _ _
    have hY : Y.card + I.card = B.card := by
      dsimp [Y,I]
      rw [inter_comm, card_sdiff_add_card_inter, hC]
    have hr : I.card < n := by omega
    have hsplit (x : ZMod p) := split_rep A C x
    by_cases htI : t ≤ I.card
    · have hh := ih I.card hr U I rfl (by omega) t ht1 htI
      rw [hU] at hh
      refine hh.trans (sum_le_sum fun x _ => ?_)
      change min t (repCount p U I x) ≤ min t (repCount p A C x)
      rw [hsplit]
      exact min_le_min_left _ (Nat.le_add_right _ _)
    · have htY : t-I.card ≤ Y.card := by omega
      have hh := ih Y.card (by omega) X Y rfl (by omega) (t-I.card) (by omega) htY
      have hsmall : X.card + Y.card - (t-I.card) ≤ p := by omega
      rw [min_eq_left (Nat.mul_le_mul_left _ hsmall)] at hh
      have hsum : U.card * I.card + total X Y (t-I.card) ≤ total A C t := by
        rw [← sum_rep U I, total, total, ← sum_add_distrib]
        apply sum_le_sum
        intro x hx
        have hl := rep_le U I x
        change repCount p U I x + min (t-I.card) (repCount p X Y x) ≤ min t (repCount p A C x)
        rw [hsplit]
        exact le_min (by omega) (Nat.add_le_add_left (min_le_right _ _) _)
      have he : U.card * I.card + (t-I.card)*(X.card+Y.card-(t-I.card)) =
          t*(A.card+B.card-t) := by
        have e1 : t-I.card+I.card=t := by omega
        have e2 : X.card+Y.card-(t-I.card)+t=U.card := by omega
        have e3 : A.card+B.card-t+t=A.card+B.card := by omega
        nlinarith
      exact (min_le_left _ _).trans (he ▸ Nat.add_le_add_left hh _ |>.trans hsum)

end OMA.P_mo_198442

theorem OMA.solution : type_of% @OMA.S_mo_198442.main := by
  intro p hp A B hBA t ht1 htB
  rw [OMA.P_mo_198442.layers]
  exact OMA.P_mo_198442.bound B.card A B rfl hBA t ht1 htB
