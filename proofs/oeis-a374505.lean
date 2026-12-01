import OMAStatements.S_oeis_a374505
import Mathlib

namespace W184A374505

open OMA.S_oeis_a374505

def UL : List ℕ := [5, 5, 8, 8, 12, 12, 14, 16, 16, 16, 20, 20, 20, 20, 22, 24, 24, 24, 28, 28, 28, 28, 32, 32, 32, 32, 32, 36, 36, 36, 36, 40, 40, 40, 40, 40, 44, 44, 44, 44, 48, 48, 48, 48, 48, 52, 52, 52, 52, 56, 56, 58, 58, 60, 60, 60, 60, 64, 64, 66, 66, 68, 68, 72, 72, 75, 75]
def VL : List ℕ := [36, 44, 28, 52, 20, 60, 36, 28, 44, 52, 12, 20, 60, 68, 36, 28, 44, 52, 8, 16, 64, 72, 24, 32, 40, 48, 56, 5, 16, 67, 75, 25, 34, 42, 50, 58, 5, 15, 67, 75, 24, 32, 40, 48, 56, 8, 16, 64, 72, 28, 52, 36, 44, 12, 20, 60, 68, 28, 52, 36, 44, 20, 60, 28, 52, 36, 44]

def d40 (x : ℕ) : ℕ := if 40 ≤ x then x - 40 else 40 - x

lemma check_corner : ∀ i : Fin 67, (d40 (UL.getD i.val 0) + 4)^2 + (d40 (VL.getD i.val 0) + 4)^2 ≤ 1600 := by
  decide

lemma check_sep : ∀ i j : Fin 67, i ≠ j →
    (UL.getD i.val 0 + 8 ≤ UL.getD j.val 0 ∨ UL.getD j.val 0 + 8 ≤ UL.getD i.val 0) ∨
    (VL.getD i.val 0 + 8 ≤ VL.getD j.val 0 ∨ VL.getD j.val 0 + 8 ≤ VL.getD i.val 0) := by
  decide

noncomputable def pt (i : Fin 67) : ℝ × ℝ :=
  ((((UL.getD i.val 0 : ℕ) : ℝ) - 40) / 4, (((VL.getD i.val 0 : ℕ) : ℝ) - 40) / 4)

lemma abs_d40 (x : ℕ) : |((x:ℝ) - 40) / 4| = (d40 x : ℝ) / 4 := by
  unfold d40
  split_ifs with h
  · have : (40:ℝ) ≤ x := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    push_cast [h]; ring
  · have : (x:ℝ) < 40 := by exact_mod_cast (not_le.mp h)
    rw [abs_of_neg (by linarith)]
    push_cast [(not_le.mp h).le]; ring

lemma sep_real (x y : ℕ) (h : x + 8 ≤ y ∨ y + 8 ≤ x) : 2 ≤ |((x:ℝ) - 40) / 4 - ((y:ℝ) - 40) / 4| := by
  rcases h with h | h
  · have : (x:ℝ) + 8 ≤ y := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]; linarith
  · have : (y:ℝ) + 8 ≤ x := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith

lemma packing : Packing 10 67 pt := by
  constructor
  · intro i
    simp only [pt]
    rw [abs_d40, abs_d40]
    have h := check_corner i
    have h' : ((d40 (UL.getD i.val 0) : ℝ) + 4)^2 + ((d40 (VL.getD i.val 0) : ℝ) + 4)^2 ≤ 1600 := by
      exact_mod_cast h
    push_cast
    nlinarith
  · intro i j hij
    simp only [pt]
    rcases check_sep i j hij with h | h
    · exact Or.inl (sep_real _ _ h)
    · exact Or.inr (sep_real _ _ h)

lemma rb (t a b : ℝ) (m : ℕ) (C K : ℕ) (ha : a ≤ t) (hb : t ≤ b)
    (hK : (10 ≤ m → 0 ≤ a + 2 * ((m:ℝ) - 10) + 2 ∧
            100 < ((K:ℝ) + 1)^2 + (a + 2 * ((m:ℝ) - 10) + 2)^2) ∧
          (m < 10 → b + 2 * ((m:ℝ) - 10) ≤ 0 ∧
            100 < ((K:ℝ) + 1)^2 + (b + 2 * ((m:ℝ) - 10))^2))
    (hc : C ≠ 0 → (C:ℝ)^2 + (t + 2 * ((m:ℝ) - ((10:ℕ):ℝ)))^2 ≤ ((10:ℕ):ℝ)^2 ∧
      (C:ℝ)^2 + (t + 2 * ((m:ℝ) - ((10:ℕ):ℝ)) + 2)^2 ≤ ((10:ℕ):ℝ)^2) : C ≤ K := by
  by_contra hlt0
  have hlt := not_le.mp hlt0
  have hC : (K:ℝ) + 1 ≤ C := by exact_mod_cast hlt
  have hK0 : (0:ℝ) ≤ K := by positivity
  obtain ⟨h1, h2⟩ := hc (by omega)
  push_cast at h1 h2
  have hsq : ((K:ℝ) + 1)^2 ≤ (C:ℝ)^2 := by nlinarith
  rcases le_or_gt 10 m with hm | hm
  · obtain ⟨hy, hk⟩ := hK.1 hm
    have : (a + 2 * ((m:ℝ) - 10) + 2)^2 ≤ (t + 2 * ((m:ℝ) - 10) + 2)^2 := by nlinarith
    linarith
  · obtain ⟨hy, hk⟩ := hK.2 hm
    have : (b + 2 * ((m:ℝ) - 10))^2 ≤ (t + 2 * ((m:ℝ) - 10))^2 := by nlinarith
    linarith

lemma bound_all (t a b : ℝ) (c : Fin (2 * 10 + 1) → ℕ) (h : RowsFit 10 t c) (ha : a ≤ t)
    (hb : t ≤ b) (K : Fin (2 * 10 + 1) → ℕ)
    (hK : ∀ i : Fin (2 * 10 + 1), (10 ≤ i.val → 0 ≤ a + 2 * ((i.val:ℝ) - 10) + 2 ∧
            100 < ((K i:ℝ) + 1)^2 + (a + 2 * ((i.val:ℝ) - 10) + 2)^2) ∧
          (i.val < 10 → b + 2 * ((i.val:ℝ) - 10) ≤ 0 ∧
            100 < ((K i:ℝ) + 1)^2 + (b + 2 * ((i.val:ℝ) - 10))^2)) :
    ∑ i, c i ≤ ∑ i, K i := by
  apply Finset.sum_le_sum
  intro i _
  exact rb t a b i.val (c i) (K i) ha hb (hK i) (h i)

lemma part0 (t : ℝ) (c : Fin (2 * 10 + 1) → ℕ) (h : RowsFit 10 t c) (ha : 0/4 ≤ t) (hb : t ≤ 1/4) :
    ∑ i, c i ≤ 66 := by
  have := bound_all t (0/4) (1/4) c h ha hb ![0, 0, 0, 0, 0, 2, 6, 8, 9, 9, 9, 9, 8, 6, 0, 0, 0, 0, 0, 0, 0] (by
    intro i; fin_cases i <;> norm_num)
  refine this.trans ?_
  decide

lemma part1 (t : ℝ) (c : Fin (2 * 10 + 1) → ℕ) (h : RowsFit 10 t c) (ha : 1/4 ≤ t) (hb : t ≤ 2/4) :
    ∑ i, c i ≤ 66 := by
  have := bound_all t (1/4) (2/4) c h ha hb ![0, 0, 0, 0, 0, 3, 6, 8, 9, 9, 9, 9, 7, 5, 0, 0, 0, 0, 0, 0, 0] (by
    intro i; fin_cases i <;> norm_num)
  refine this.trans ?_
  decide

lemma part2 (t : ℝ) (c : Fin (2 * 10 + 1) → ℕ) (h : RowsFit 10 t c) (ha : 2/4 ≤ t) (hb : t ≤ 3/4) :
    ∑ i, c i ≤ 66 := by
  have := bound_all t (2/4) (3/4) c h ha hb ![0, 0, 0, 0, 0, 3, 6, 8, 9, 9, 9, 8, 7, 5, 0, 0, 0, 0, 0, 0, 0] (by
    intro i; fin_cases i <;> norm_num)
  refine this.trans ?_
  decide

lemma part3 (t : ℝ) (c : Fin (2 * 10 + 1) → ℕ) (h : RowsFit 10 t c) (ha : 3/4 ≤ t) (hb : t ≤ 4/4) :
    ∑ i, c i ≤ 66 := by
  have := bound_all t (3/4) (4/4) c h ha hb ![0, 0, 0, 0, 0, 4, 7, 8, 9, 9, 9, 8, 7, 4, 0, 0, 0, 0, 0, 0, 0] (by
    intro i; fin_cases i <;> norm_num)
  refine this.trans ?_
  decide

end W184A374505

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a374505.main) := by
  intro hmain
  obtain ⟨t, c, ⟨ht0, ht1⟩, hfit, hk⟩ := hmain 10 67 W184A374505.pt W184A374505.packing
  have : ∑ i, c i ≤ 66 := by
    rcases le_total t (1/4) with h1 | h1
    · exact W184A374505.part0 t c hfit (by linarith) h1
    rcases le_total t (2/4) with h2 | h2
    · exact W184A374505.part1 t c hfit h1 h2
    rcases le_total t (3/4) with h3 | h3
    · exact W184A374505.part2 t c hfit h2 h3
    · exact W184A374505.part3 t c hfit h3 (by linarith)
  omega
