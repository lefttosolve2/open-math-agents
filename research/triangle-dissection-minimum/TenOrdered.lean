import GlobalSealedDown
import StrictThreeDown
import TenStrict
import SixUprightsRequired
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem ordered_filled_side {t : Fin 3 → ℝ} (inj : Function.Injective t)
    (pair : ∀ i j,i≠j → t i+t j≤1) (h : ¬∀ i j,i≠j → t i+t j<1) :
    ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ t i+t j=1 ∧ t j<t i ∧ t i+t k<1 ∧ t j+t k<1 := by
  push Not at h
  obtain ⟨x,y,ne,ge⟩ := h
  have sat := le_antisymm (pair x y ne) ge
  obtain ⟨i,j,ij,eq,lt⟩ : ∃ i j : Fin 3, i≠j ∧ t i+t j=1 ∧ t j<t i := by
    rcases lt_or_gt_of_ne (inj.ne ne) with h|h
    · exact ⟨y,x,ne.symm,by linarith,h⟩
    · exact ⟨x,y,ne,sat,h⟩
  obtain ⟨k,ki,kj⟩ : ∃ k : Fin 3,k≠i ∧ k≠j := by fin_cases i <;> fin_cases j <;> decide
  refine ⟨i,j,k,ij,ki.symm,kj.symm,eq,lt,?_,?_⟩
  · apply lt_of_le_of_ne (pair i k ki.symm)
    intro h; exact inj.ne kj (by linarith)
  · apply lt_of_le_of_ne (pair j k kj.symm)
    intro h; exact inj.ne ki (by linarith)

theorem four_inverted_required {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l) = convexHull ℝ (range b))
    (dis : ∀ e d, e≠d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e≠d → ∀ w : Plane, T d ≠ (fun x => x+w) '' T e)
    (corn : ∀ l, 0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (unique : ∀ i j,b i∈T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L) :
    4≤Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))} := by
  classical
  have three := (upright_counts b t f T side shape cov dis per corn unique hL sides).2
  obtain ⟨inj,small,pair⟩ := corner_scales b T f t dis per corn
  have cs (l) := And.intro (corn l).1 (And.intro (small l) (corn l).2.2)
  apply Nat.le_of_not_gt
  intro lt
  have exactCard : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=3 := by
    rw [Fintype.card_subtype] at lt ⊢
    omega
  by_cases h : ∀ i j,i≠j → t i+t j<1
  · exact three_down_strict_impossible b t f T side shape cov dis per cs exactCard inj h
  · obtain ⟨i,j,k,ij,ik,jk,sat,larger,gik,gjk⟩ := ordered_filled_side inj pair h
    exact sealed_three_inverted_impossible b t f T side shape cov dis per cs pair exactCard i j k ij ik jk sat larger gik gjk

theorem ten_configuration (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin 10) (T : Fin 10 → Set Plane) (side : Fin 10 → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l) = convexHull ℝ (range b))
    (dis : ∀ e d, e≠d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e≠d → ∀ w : Plane, T d ≠ (fun x => x+w) '' T e)
    (corn : ∀ l, 0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (unique : ∀ i j,b i∈T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L) :
    (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card=6 ∧
    Fintype.card {d : Fin 10 // ¬Nonempty (UpTriangle b (T d))}=4 ∧
    ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ t i+t j=1 ∧ t j<t i ∧ t i+t k<1 ∧ t j+t k<1 := by
  classical
  have six := six_uprights_required b t f T side shape cov dis per corn unique hL sides
  have four := four_inverted_required b t f T side shape cov dis per corn unique hL sides
  have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 10)))
    (p := fun i => Nonempty (UpTriangle b (T i)))
  simp only [Finset.card_univ,Fintype.card_fin] at total
  rw [Fintype.card_subtype] at four
  have sixEq : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card=6 := by omega
  have fourEq : Fintype.card {d : Fin 10 // ¬Nonempty (UpTriangle b (T d))}=4 := by
    rw [Fintype.card_subtype]; omega
  refine ⟨sixEq,fourEq,?_⟩
  obtain ⟨inj,_,pair⟩ := corner_scales b T f t dis per corn
  apply ordered_filled_side inj pair
  intro h
  exact strict_six_up_four_down_impossible b t f T side shape cov dis per corn unique hL sides h sixEq.le fourEq

end TriLower
