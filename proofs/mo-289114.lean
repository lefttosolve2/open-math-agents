import OMAStatements.S_mo_289114
import Mathlib
open Finset
private theorem countInc {n : ℕ} (S : Finset (Finset (Fin n))) :
 (∑ i : Fin n, (S.filter (fun t => i ∈ t)).card) = ∑ t ∈ S, t.card := by
 simp only [card_filter]
 rw [sum_comm]
 simp

theorem OMA.solution : type_of% @OMA.S_mo_289114.main := by
 intro q T hT
 dsimp only
 constructor
 · rintro ⟨C, hC, hc⟩
   have h := countInc C
   have hcard : (∑ t ∈ C, t.card) = 3 * C.card := by
     calc
       (∑ t ∈ C, t.card) = ∑ t ∈ C, 3 := by
         apply sum_congr rfl
         intro t ht
         rw [hT t (hC ht)]
       _ = 3 * C.card := by simp [Nat.mul_comm]
   rw [hcard] at h
   simp [hc] at h
   refine ⟨C, fun t ht => mem_union_left _ (hC ht), ?_, fun _ => (1 : ℤ), ?_⟩
   · omega
   · intro i
     have hh := hc i
     rw [card_filter] at hh
     simpa using hh
 · rintro ⟨S,hS,hs,a,ha⟩
   have pos (i : Fin (3*q)) : 1 ≤ (S.filter (fun t : Finset (Fin (3*q)) => i ∈ t)).card := by
     by_contra! h
     have hz : S.filter (fun t : Finset (Fin (3*q)) => i ∈ t) = ∅ := card_eq_zero.mp (by omega)
     have hn (t : Finset (Fin (3*q))) (ht : t ∈ S) : i ∉ t := by
       intro hi
       have hm : t ∈ S.filter (fun u : Finset (Fin (3*q)) => i ∈ u) := mem_filter.mpr ⟨ht,hi⟩
       rw [hz] at hm
       exact notMem_empty _ hm
     have hzsum : (∑ t ∈ S, if i ∈ t then a t else 0) = 0 :=
       sum_eq_zero (fun t ht => if_neg (hn t ht))
     have hh := ha i
     rw [hzsum] at hh
     omega
   have bound (t : Finset (Fin (3*q))) (ht : t ∈ S) : t.card ≤ 3 := by
     rcases mem_union.mp (hS ht) with h|h
     · simp [hT t h]
     · obtain ⟨i,_,rfl⟩ := mem_image.mp h
       simp
   have lo := sum_le_sum (s := (univ : Finset (Fin (3*q)))) (fun i _ => pos i)
   have hi := sum_le_sum (fun t ht => bound t ht)
   rw [countInc] at lo
   simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at lo hi
   have eqt (t : Finset (Fin (3*q))) (ht : t ∈ S) : t.card = 3 := by
     by_contra h
     have lt := sum_lt_sum (fun u hu => bound u hu) ⟨t,ht,lt_of_le_of_ne (bound t ht) h⟩
     simp only [sum_const, smul_eq_mul] at lt
     omega
   refine ⟨S, ?_, ?_⟩
   · intro t ht
     rcases mem_union.mp (hS ht) with h|h
     · exact h
     · obtain ⟨i,_,rfl⟩ := mem_image.mp h
       have hh := eqt _ ht
       simp at hh
   · intro i
     by_contra h
     have lt := sum_lt_sum (s := (univ : Finset (Fin (3*q)))) (fun j _ => pos j) ⟨i,mem_univ _,lt_of_le_of_ne (pos i) (Ne.symm h)⟩
     rw [countInc] at lt
     simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at lt
     omega
