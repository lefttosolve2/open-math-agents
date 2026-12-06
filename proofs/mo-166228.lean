import OMAStatements.S_mo_166228
import Mathlib.Tactic

/-!
# Proof of MathOverflow 166228

We verify the two four-point unit squares `G₁` and `G₂` in `ℝ × ℝ`:
1. Every point of `G₁` and `G₂` is separated from the remaining three points of its group by an
   explicit affine halfspace, proving `IsCorner`.
2. Each of `(1, 0)`, `(1, 1)`, `(2, 0)`, and `(2, 1)` is a convex combination of `(0, 0)` and
   `(3, 0)` (or `(0, 1)` and `(3, 1)`), so none is a corner of `G₁ ∪ G₂`.
-/

namespace OMA.S_mo_166228_proof

open OMA.S_mo_166228

private lemma convex_halfspace (a b c : ℝ) :
    Convex ℝ {p : ℝ × ℝ | c ≤ a * p.1 + b * p.2} := by
  intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ hsum
  change c ≤ a * (t₁ * p₁.1 + t₂ * p₂.1) + b * (t₁ * p₁.2 + t₂ * p₂.2)
  have h1 : t₁ * c ≤ t₁ * (a * p₁.1 + b * p₁.2) := mul_le_mul_of_nonneg_left hp₁ ht₁
  have h2 : t₂ * c ≤ t₂ * (a * p₂.1 + b * p₂.2) := mul_le_mul_of_nonneg_left hp₂ ht₂
  have hmul : c = t₁ * c + t₂ * c := by rw [← add_mul, hsum, one_mul]
  calc
    c = t₁ * c + t₂ * c := hmul
    _ ≤ t₁ * (a * p₁.1 + b * p₁.2) + t₂ * (a * p₂.1 + b * p₂.2) := add_le_add h1 h2
    _ = a * (t₁ * p₁.1 + t₂ * p₂.1) + b * (t₁ * p₁.2 + t₂ * p₂.2) := by ring

private lemma not_mem_convexHull_of_halfspace {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (a b c : ℝ) (hsep : ∀ q ∈ S, c ≤ a * q.1 + b * q.2)
    (hp : a * p.1 + b * p.2 < c) : p ∉ convexHull ℝ S := by
  intro hmem
  have hle : c ≤ a * p.1 + b * p.2 := convexHull_min hsep (convex_halfspace a b c) hmem
  linarith

private lemma mem_convexHull_of_comb {S : Set (ℝ × ℝ)} {A B p : ℝ × ℝ} {t₁ t₂ : ℝ}
    (hA : A ∈ S) (hB : B ∈ S) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hsum : t₁ + t₂ = 1)
    (hp : t₁ • A + t₂ • B = p) : p ∈ convexHull ℝ S := by
  rw [← hp]
  exact (convex_convexHull ℝ S) (subset_convexHull ℝ S hA) (subset_convexHull ℝ S hB) ht₁ ht₂ hsum

private lemma g1_corners : ∀ p ∈ G₁, IsCorner G₁ p := by
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl
  · refine ⟨by simp [G₁], not_mem_convexHull_of_halfspace 1 1 1 (fun q ⟨hq, hne⟩ => ?_) (by norm_num)⟩
    rcases hq with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    all_goals norm_num
  · refine ⟨by simp [G₁], not_mem_convexHull_of_halfspace (-1) 1 0 (fun q ⟨hq, hne⟩ => ?_) (by norm_num)⟩
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · exact absurd rfl hne
    all_goals norm_num
  · refine ⟨by simp [G₁], not_mem_convexHull_of_halfspace (-1) (-1) (-1) (fun q ⟨hq, hne⟩ => ?_) (by norm_num)⟩
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact absurd rfl hne
    · norm_num
  · refine ⟨by simp [G₁], not_mem_convexHull_of_halfspace 1 (-1) 0 (fun q ⟨hq, hne⟩ => ?_) (by norm_num)⟩
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact absurd rfl hne

private lemma g2_corners : ∀ p ∈ G₂, IsCorner G₂ p := by
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl
  · refine ⟨by simp [G₂], not_mem_convexHull_of_halfspace 1 1 3 (fun q ⟨hq, hne⟩ => ?_) (by norm_num)⟩
    rcases hq with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    all_goals norm_num
  · refine ⟨by simp [G₂], not_mem_convexHull_of_halfspace (-1) 1 (-2) (fun q ⟨hq, hne⟩ => ?_) (by norm_num)⟩
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · exact absurd rfl hne
    all_goals norm_num
  · refine ⟨by simp [G₂], not_mem_convexHull_of_halfspace (-1) (-1) (-3) (fun q ⟨hq, hne⟩ => ?_) (by norm_num)⟩
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact absurd rfl hne
    · norm_num
  · refine ⟨by simp [G₂], not_mem_convexHull_of_halfspace 1 (-1) 2 (fun q ⟨hq, hne⟩ => ?_) (by norm_num)⟩
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact absurd rfl hne

private lemma union_non_corners :
    ∀ p ∈ ({(1, 0), (1, 1), (2, 0), (2, 1)} : Set (ℝ × ℝ)), ¬ IsCorner (G₁ ∪ G₂) p := by
  intro p hp ⟨_, hnot⟩
  rcases hp with rfl | rfl | rfl | rfl
  · refine hnot (mem_convexHull_of_comb (A := (0, 0)) (B := (3, 0)) (t₁ := 2 / 3) (t₂ := 1 / 3)
      ⟨Or.inl (by simp [G₁]), by simp⟩ ⟨Or.inr (by simp [G₂]), by simp⟩
      (by norm_num) (by norm_num) (by norm_num) (by ext <;> norm_num))
  · refine hnot (mem_convexHull_of_comb (A := (0, 1)) (B := (3, 1)) (t₁ := 2 / 3) (t₂ := 1 / 3)
      ⟨Or.inl (by simp [G₁]), by simp⟩ ⟨Or.inr (by simp [G₂]), by simp⟩
      (by norm_num) (by norm_num) (by norm_num) (by ext <;> norm_num))
  · refine hnot (mem_convexHull_of_comb (A := (0, 0)) (B := (3, 0)) (t₁ := 1 / 3) (t₂ := 2 / 3)
      ⟨Or.inl (by simp [G₁]), by simp⟩ ⟨Or.inr (by simp [G₂]), by simp⟩
      (by norm_num) (by norm_num) (by norm_num) (by ext <;> norm_num))
  · refine hnot (mem_convexHull_of_comb (A := (0, 1)) (B := (3, 1)) (t₁ := 1 / 3) (t₂ := 2 / 3)
      ⟨Or.inl (by simp [G₁]), by simp⟩ ⟨Or.inr (by simp [G₂]), by simp⟩
      (by norm_num) (by norm_num) (by norm_num) (by ext <;> norm_num))

private lemma main_proof : type_of% @OMA.S_mo_166228.main :=
  ⟨g1_corners, g2_corners, union_non_corners⟩

end OMA.S_mo_166228_proof

open OMA.S_mo_166228_proof in
theorem OMA.solution : type_of% @OMA.S_mo_166228.main := main_proof
