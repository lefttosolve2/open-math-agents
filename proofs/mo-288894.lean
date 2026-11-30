import OMAStatements.S_mo_288894

/-! Output-bit counting argument for Turbo's MO288894. -/
namespace OMA.S_mo_288894
open Finset
private theorem pay (l : List ℕ) : ∑ a ∈ l.toFinset, digits a ≤ bits l := by
  induction l with
  | nil => simp [bits]
  | cons a l ih =>
    by_cases h : a ∈ l.toFinset
    · simp only [List.toFinset_cons, insert_eq_of_mem h]
      simp only [bits, List.map_cons, List.sum_cons] at ih ⊢
      omega
    · simp only [List.toFinset_cons, Finset.sum_insert h, bits, List.map_cons, List.sum_cons] at ih ⊢
      omega

private theorem bound (C B : ℕ) (l : List ℕ) (hc : bits l ≤ C*l.length)
    (hb : l.length ≤ B*(primes l).card) : l.length ≤ 2*B*2^(2*B*C) := by
  classical
  let T := 2*B*C
  let s := primes l
  let small := s.filter (fun a => digits a ≤ T)
  let large := s.filter (fun a => ¬digits a ≤ T)
  have hs : small.card ≤ 2^T := by
    calc
      small.card ≤ (range (2^T)).card := by
        apply Finset.card_le_card
        intro a ha
        have h := (Finset.mem_filter.mp ha).2
        exact mem_range.mpr ((Nat.lt_pow_succ_log_self (b:=2) (by decide) a).trans_le (Nat.pow_le_pow_right (by decide : 0<2) h))
      _ = _ := card_range _
  have hcover : s.card = small.card + large.card := by
    exact (Finset.card_filter_add_card_filter_not (s:=s) (p:=fun a => digits a ≤ T)).symm
  have hl : large.card * (T+1) ≤ bits l := by
    calc
      large.card * (T+1) = ∑ a ∈ large, (T+1) := by simp
      _ ≤ ∑ a ∈ large, digits a := by
        apply sum_le_sum
        intro a ha
        exact Nat.lt_of_not_ge (Finset.mem_filter.mp ha).2
      _ ≤ ∑ a ∈ l.toFinset, digits a := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact (filter_subset _ _).trans (filter_subset _ _)
        · intros; omega
      _ ≤ bits l := pay _
  have hbc : l.length ≤ B*(small.card+large.card) := by simpa only [← hcover] using hb
  by_contra! h
  have hm : 2*(B*small.card) < l.length := by nlinarith [Nat.mul_le_mul_left (2*B) hs]
  have hn : l.length < 2*B*large.card := by nlinarith [hbc, hm]
  have hz := Nat.mul_le_mul_left C hn.le
  have hpos : 0 < large.card := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at hn
  dsimp [T] at hl
  nlinarith
end OMA.S_mo_288894

open OMA.S_mo_288894 in
theorem OMA.solution : type_of% @OMA.S_mo_288894.main := by
  rintro rate hr ⟨C,D,B,N,h⟩
  obtain ⟨n, hn, hlt⟩ := hr (D * (2*B*2^(2*B*(C*D)))) N
  obtain ⟨out,ht,hl,hp⟩ := h n hn
  have hcost : bits out ≤ (C*D)*out.length := by
    simpa only [Nat.mul_assoc] using ht.trans (Nat.mul_le_mul_left C hl)
  have hlen := bound (C*D) B out hcost hp
  exact (not_lt_of_ge (hl.trans (Nat.mul_le_mul_left D hlen))) hlt
