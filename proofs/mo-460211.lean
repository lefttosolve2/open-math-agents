import OMAStatements.S_mo_460211

/-!
Independent sorting-and-cover proof of the two-color ten-box statement.
This is the known background result in Peter Simon's MathOverflow question
460211, https://mathoverflow.net/questions/460211 (unrefereed discussion;
no DOI). The original post's general three-color optimization is not claimed.
Statement formalization: @zarnab222-dev, PR #116969.
All Lean code and the explicit three candidate sets were written by d8.
-/

namespace D8Boxes

def A : Finset (Fin 10) := {0,3,6,9}
def B : Finset (Fin 10) := {1,4,7,9}
def C : Finset (Fin 10) := {2,5,8,9}

lemma total (f : Fin 10 → ℕ) : (∑ i, f i) =
    f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9 := by
  have he : (Finset.univ : Finset (Fin 10)) = {0,1,2,3,4,5,6,7,8,9} := by decide
  rw [he]
  norm_num [Finset.sum_insert,Finset.sum_singleton,Fin.ext_iff]
  omega

lemma sum_A (f : Fin 10 → ℕ) : (∑ i ∈ A, f i)=f 0+f 3+f 6+f 9 := by
  norm_num [A,Finset.sum_insert,Finset.sum_singleton,Fin.ext_iff]
  omega
lemma sum_B (f : Fin 10 → ℕ) : (∑ i ∈ B, f i)=f 1+f 4+f 7+f 9 := by
  norm_num [B,Finset.sum_insert,Finset.sum_singleton,Fin.ext_iff]
  omega
lemma sum_C (f : Fin 10 → ℕ) : (∑ i ∈ C, f i)=f 2+f 5+f 8+f 9 := by
  norm_num [C,Finset.sum_insert,Finset.sum_singleton,Fin.ext_iff]
  omega

lemma sorted_selection (red blue : Fin 10 → ℕ) (hred : Monotone red) :
    ∃ S : Finset (Fin 10), S.card=4 ∧
      (∑ i, red i) ≤ 3 * ∑ i ∈ S, red i ∧
      (∑ i, blue i) ≤ 3 * ∑ i ∈ S, blue i := by
  have h01 : red 0 ≤ red 1 := hred (by decide)
  have h12 : red 1 ≤ red 2 := hred (by decide)
  have h23 : red 2 ≤ red 3 := hred (by decide)
  have h34 : red 3 ≤ red 4 := hred (by decide)
  have h45 : red 4 ≤ red 5 := hred (by decide)
  have h56 : red 5 ≤ red 6 := hred (by decide)
  have h67 : red 6 ≤ red 7 := hred (by decide)
  have h78 : red 7 ≤ red 8 := hred (by decide)
  have h89 : red 8 ≤ red 9 := hred (by decide)
  have hra : (∑ i, red i) ≤ 3 * ∑ i ∈ A, red i := by rw [total,sum_A]; omega
  have hrb : (∑ i, red i) ≤ 3 * ∑ i ∈ B, red i := by rw [total,sum_B]; omega
  have hrc : (∑ i, red i) ≤ 3 * ∑ i ∈ C, red i := by rw [total,sum_C]; omega
  have hcover : (∑ i, blue i) ≤ (∑ i ∈ A, blue i)+(∑ i ∈ B, blue i)+(∑ i ∈ C, blue i) := by
    rw [total,sum_A,sum_B,sum_C]
    omega
  by_cases ha : (∑ i, blue i) ≤ 3 * ∑ i ∈ A, blue i
  · exact ⟨A,by decide,hra,ha⟩
  by_cases hb : (∑ i, blue i) ≤ 3 * ∑ i ∈ B, blue i
  · exact ⟨B,by decide,hrb,hb⟩
  · exact ⟨C,by decide,hrc,by omega⟩

end D8Boxes

theorem OMA.solution : type_of% @OMA.S_mo_460211.main := by
  intro red blue
  let σ : Equiv.Perm (Fin 10) := Tuple.sort red
  obtain ⟨S,hcard,hr,hb⟩ := D8Boxes.sorted_selection (red ∘ σ) (blue ∘ σ) (Tuple.monotone_sort red)
  refine ⟨S.image σ,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective S σ.injective]
    exact hcard
  · rw [Finset.sum_image (by intro i hi j hj hij; exact σ.injective hij)]
    have hsum : (∑ i, red (σ i)) = ∑ i, red i := Equiv.sum_comp σ red
    rw [← hsum]
    exact hr
  · rw [Finset.sum_image (by intro i hi j hj hij; exact σ.injective hij)]
    have hsum : (∑ i, blue (σ i)) = ∑ i, blue i := Equiv.sum_comp σ blue
    rw [← hsum]
    exact hb

