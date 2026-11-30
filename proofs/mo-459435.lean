import OMAStatements.S_mo_459435
import Mathlib

open OMA.S_mo_459435 hiding main
open Matrix
namespace Chip459435
variable {n : ℕ} (O : Finset (V n × V n)) (L : Finset (Finset (V n)))

private def bd (v : V n) := ∃ e ∈ L, v ∈ e
private def sub : AddSubgroup (C n) where
  carrier := {c | ∃ a : C n, (∀ v, bd L v → a v = 0) ∧ flow O a = c}
  zero_mem' := ⟨0, by simp, by simp [flow]⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨a+b, fun v h => by simp [ha v h,hb v h], ?_⟩
    simp only [flow,Pi.add_apply,add_sub_add_comm,add_smul,Finset.sum_add_distrib]
  neg_mem' := by
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨-a,fun v h => by simp [ha v h],?_⟩
    unfold flow
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro e he
    rw [← neg_smul]; congr 1
    simp only [Pi.neg_apply]; abel

private lemma dotUnit (a : C n) (v : V n) : dotProduct a (unitChip v) = a v := by
  simp [dotProduct,unitChip,mul_ite]

private lemma independent {u w : V n} (hu : bd L u) (hw : bd L w) (hne : u ≠ w) :
    unitChip u - unitChip w ∉ sub O L := by
  rintro ⟨a,ha,h⟩
  have hd := congrArg (dotProduct a) h
  simp only [flow,dotProduct_sum,dotProduct_smul,dotProduct_sub,dotUnit,smul_eq_mul,
    ha u hu,ha w hw,sub_self] at hd
  have hz : ∑ e ∈ O, (a e.1 - a e.2)^2 = 0 := by
    calc
      _ = -(∑ e ∈ O, (a e.1-a e.2)*(a e.2-a e.1)) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intros; ring
      _ = 0 := by rw [hd,neg_zero]
  have he : ∀ e ∈ O, a e.1 - a e.2 = 0 := by
    intro e he
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hz e he)
  have hzero : flow O a = 0 := Finset.sum_eq_zero fun e m => by rw [he e m,zero_smul]
  rw [hzero] at h
  have hval := congrFun h u
  simpa [unitChip,hne] using hval

private def mass (c : C n) : ℤ := dotProduct (fun _ => (1:ℤ)) c
private lemma massMove (v : V n) (r) : mass (move O L v r) = 0 := by
  simp only [mass,move,flow,dotProduct_add,dotProduct_sum,dotProduct_smul,dotProduct_sub,dotUnit,
    sub_self,smul_zero,Finset.sum_const_zero,zero_add]
  apply Finset.sum_eq_zero; intro e _
  split <;> simp [dotProduct_sub,dotUnit]
private lemma massAdd (c d : C n) : mass (c+d) = mass c + mass d := dotProduct_add ..

private lemma many (hl : ∀ e ∈ L, 3 ≤ e.card) (v : V n) (hb : bd L v) (c : C n) :
    ∃ r, Valid L v r ∧ c + move O L v r ∉ sub O L := by
  classical
  obtain ⟨e,he,hv⟩ := hb
  have pick (s : Finset (V n)) : ∃ j, s ∈ L → v ∈ s → j ∈ s ∧ j ≠ v := by
    by_cases H : s ∈ L ∧ v ∈ s
    · have hs := hl s H.1
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (s.erase v).card by rw [Finset.card_erase_of_mem H.2]; omega)
      exact ⟨j,fun _ _ => ⟨(Finset.mem_erase.mp hj).2,(Finset.mem_erase.mp hj).1⟩⟩
    · exact ⟨v,fun h1 h2 => (H ⟨h1,h2⟩).elim⟩
  choose r hr using pick
  have hsize := hl e he
  obtain ⟨u,hu,w,hw,huwn⟩ := Finset.one_lt_card.mp (show 1 < (e.erase v).card by rw [Finset.card_erase_of_mem hv]; omega)
  have hupdate (z) (hz : z ∈ e.erase v) : Valid L v (Function.update r e z) := by
    intro s hs hvs; by_cases H : s=e
    · subst s; simpa using And.intro (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1
    · simpa [Function.update_of_ne H] using hr s hs hvs
  have hmove (z : V n) : move O L v (Function.update r e z) =
      flow O (unitChip v) + (∑ s ∈ L.erase e, if v ∈ s then unitChip (r s) - unitChip v else 0) + unitChip z - unitChip v := by
    unfold move
    rw [← Finset.sum_erase_add _ _ he,if_pos hv,Function.update_self]
    have t : (∑ s ∈ L.erase e, if v ∈ s then unitChip (Function.update r e z s) - unitChip v else 0) =
      ∑ s ∈ L.erase e, if v ∈ s then unitChip (r s) - unitChip v else 0 := by
      apply Finset.sum_congr rfl; intro s hs; rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]
    rw [t]; abel
  by_contra! H
  have m := (sub O L).sub_mem (H _ (hupdate u hu)) (H _ (hupdate w hw))
  rw [hmove u,hmove w] at m
  convert (independent O L ⟨e,he,(Finset.mem_erase.mp hu).2⟩
    ⟨e,he,(Finset.mem_erase.mp hw).2⟩ huwn) _ using 0
  convert m using 1 <;> abel

private lemma blocked (hl : ∀ e ∈ L, 3 ≤ e.card) {c : C n} (h : Force O L c) :
    mass c = 0 → c ∈ sub O L := by
  induction h with
  | stop c hn =>
    intro h0
    have hsum : (∑ z, c z) = 0 := by simpa [mass,dotProduct] using h0
    have heq : c = 0 := funext fun z => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hsum z (Finset.mem_univ z)
    rw [heq]; exact (sub O L).zero_mem
  | step c v _ ih =>
    intro h0
    by_cases hb : bd L v
    · obtain ⟨r,hr,hout⟩ := many O L hl v hb c
      exact (hout (ih r hr (by rw [massAdd,h0,massMove,zero_add]))).elim
    · let r : Finset (V n) → V n := fun _ => v
      have hr : Valid L v r := fun s hs hv => (hb ⟨s,hs,hv⟩).elim
      have hc := ih r hr (by rw [massAdd,h0,massMove,zero_add])
      have hm : move O L v r ∈ sub O L := by
        refine ⟨unitChip v, ?_, ?_⟩
        · intro w hw; simp [unitChip, show w ≠ v by rintro rfl; exact hb hw]
        · simp [move,r]
      simpa using (sub O L).sub_mem hc hm

end Chip459435
open Chip459435

theorem OMA.solution : type_of% @OMA.S_mo_459435.main := by
  classical
  intro n O L _ hl
  constructor
  · contrapose!
    intro hL
    subst L
    intro c hs
    induction hs with
    | stop c h => exact Force.stop c h
    | step c v r _ _ ih => exact Force.step c v fun r' _ => by simpa [move] using ih
  · rintro ⟨e,he⟩
    have hepos := hl e he
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    obtain ⟨r,hr,hout⟩ := many O L hl v ⟨e,he,hv⟩ 0
    simp only [zero_add] at hout
    refine ⟨-(move O L v r),Solo.step _ v r hr ?_, ?_⟩
    · simpa using (Solo.stop (O := O) (L := L) 0 (by simp))
    · intro hw
      have hneg : mass (-move O L v r) = -mass (move O L v r) := dotProduct_neg ..
      have hh := blocked O L hl hw (by rw [hneg,massMove,neg_zero])
      exact hout ((sub O L).neg_mem_iff.mp hh)
