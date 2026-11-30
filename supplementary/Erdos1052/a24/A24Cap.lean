import A24Squares

namespace Erdos1052.Fifth73
open Finset

def afterSquares (n b : ℕ) := ((remaining n).erase 29).erase b

theorem squares_residual {n b : ℕ} (c : Case n) (hb : b=41 ∨ b=61)
    (eb : n.factorization b=2) :
    ∃ u v : ℕ, residualPair u v ∧ (afterSquares n b).card=15 ∧
      u * (afterSquares n b).prod (powerAt n) =
        v * (afterSquares n b).prod (fun p => powerAt n p+1) := by
  have e29 := (compulsory_squares c).1
  have mem (p) (e : n.factorization p=2) (out : p ∉ anchors) : p ∈ remaining n := by
    apply Finset.mem_sdiff.mpr
    refine ⟨?_,out⟩
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,e]; decide
  have m29 := mem 29 e29 (by decide)
  have mb : b ∈ (remaining n).erase 29 := Finset.mem_erase.mpr
    ⟨by omega, mem b eb (by rcases hb with rfl | rfl <;> decide)⟩
  have card : (afterSquares n b).card=15 := by
    rw [afterSquares,Finset.card_erase_of_mem mb,Finset.card_erase_of_mem m29,remaining_card c]
  have eq := remaining_identity c
  rw [← Finset.prod_erase_mul _ _ m29, ← Finset.prod_erase_mul _ (fun p => 1+powerAt n p) m29,
      ← Finset.prod_erase_mul _ _ mb, ← Finset.prod_erase_mul _ (fun p => 1+powerAt n p) mb] at eq
  change 2*denCore*((afterSquares n b).prod (powerAt n)*powerAt n b*powerAt n 29) =
    numCore*((afterSquares n b).prod (fun p => 1+powerAt n p)*(1+powerAt n b)*(1+powerAt n 29)) at eq
  have y29 : powerAt n 29 = 841 := by rw [powerAt,e29]; decide
  have yb : powerAt n b = b^2 := by rw [powerAt,eb]
  rw [y29,yb] at eq
  simp only [Nat.add_comm 1] at eq
  rcases hb with rfl | rfl
  · refine ⟨261368872960,261338709209,Or.inl ⟨rfl,rfl⟩,card,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<18084864)
    calc
      _ = 2*denCore*((afterSquares n 41).prod (powerAt n)*41^2*841) := by unfold denCore; ring
      _ = _ := eq
      _ = _ := by unfold numCore; ring
  · refine ⟨486566066421760,486351337837949,Or.inr ⟨rfl,rfl⟩,card,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<21504)
    calc
      _ = 2*denCore*((afterSquares n 61).prod (powerAt n)*61^2*841) := by unfold denCore; ring
      _ = _ := eq
      _ = _ := by unfold numCore; ring

theorem case_exponent_cap {n b p : ℕ} (c : Case n) (hb : b=41 ∨ b=61)
    (eb : n.factorization b=2) (hp : p ∈ afterSquares n b) (h37 : 37 ≤ p) :
    n.factorization p < 131072 := by
  obtain ⟨u,v,hpair,hcard,heq⟩ := squares_residual c hb eb
  let L := ((afterSquares n b).toList.map (powerAt n)).mergeSort
  have perm := List.mergeSort_perm ((afterSquares n b).toList.map (powerAt n)) (le := (· ≤ ·))
  have sorted : L.Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have len : L.length=15 := by simpa [L] using hcard
  have member : powerAt n p ∈ L := perm.mem_iff.mpr (List.mem_map.mpr ⟨p,by simpa using hp,rfl⟩)
  have den : L.prod = (afterSquares n b).prod (powerAt n) := by rw [perm.prod_eq]; simp
  have num : (L.map (·+1)).prod = (afterSquares n b).prod (fun p => powerAt n p+1) := by
    rw [(perm.map (·+1)).prod_eq]; simp [Function.comp_def]
  rw [← den,← num] at heq
  cases hL : L with
  | nil => simp [hL] at len
  | cons y xs =>
    rw [hL] at heq len sorted member
    exact exponent_cap hpair (by simp_all) sorted heq h37 member

end Erdos1052.Fifth73
