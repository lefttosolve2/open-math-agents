import OMAStatements.S_mo_166228
import Mathlib

open OMA.S_mo_166228

theorem OMA.half166228 (α β γ : ℝ) : Convex ℝ {q : ℝ × ℝ | α * q.1 + β * q.2 ≤ γ} := by
  intro x hx y hy a b ha hb hab
  have hx' : α * x.1 + β * x.2 ≤ γ := hx
  have hy' : α * y.1 + β * y.2 ≤ γ := hy
  show α * (a • x + b • y).1 + β * (a • x + b • y).2 ≤ γ
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hx' ha
  have h2 := mul_le_mul_of_nonneg_left hy' hb
  have h3 : a * γ + b * γ = γ := by rw [← add_mul, hab, one_mul]
  nlinarith [h1, h2, h3]

theorem OMA.corner166228 (T : Set (ℝ × ℝ)) (p : ℝ × ℝ) (α β γ : ℝ) (hp : p ∈ T)
    (hT : ∀ q ∈ T, q ≠ p → α * q.1 + β * q.2 ≤ γ) (hpn : γ < α * p.1 + β * p.2) :
    IsCorner T p := by
  refine ⟨hp, fun hmem => ?_⟩
  have hsub : T \ {p} ⊆ {q : ℝ × ℝ | α * q.1 + β * q.2 ≤ γ} := fun q hq => hT q hq.1 hq.2
  have h := convexHull_min hsub (OMA.half166228 α β γ) hmem
  have h' : α * p.1 + β * p.2 ≤ γ := h
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_166228.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine OMA.corner166228 G₁ _ (-1) (-1) (-1) (by simp [G₁]) ?_ (by norm_num)
      intro q hq hne
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine OMA.corner166228 G₁ _ 1 (-1) 0 (by simp [G₁]) ?_ (by norm_num)
      intro q hq hne
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine OMA.corner166228 G₁ _ 1 1 1 (by simp [G₁]) ?_ (by norm_num)
      intro q hq hne
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine OMA.corner166228 G₁ _ (-1) 1 0 (by simp [G₁]) ?_ (by norm_num)
      intro q hq hne
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
  · intro p hp
    simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine OMA.corner166228 G₂ _ (-1) (-1) (-3) (by simp [G₂]) ?_ (by norm_num)
      intro q hq hne
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine OMA.corner166228 G₂ _ 1 (-1) 2 (by simp [G₂]) ?_ (by norm_num)
      intro q hq hne
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine OMA.corner166228 G₂ _ 1 1 3 (by simp [G₂]) ?_ (by norm_num)
      intro q hq hne
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine OMA.corner166228 G₂ _ (-1) 1 (-2) (by simp [G₂]) ?_ (by norm_num)
      intro q hq hne
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
  · intro p hp
    have hmid : ∀ u v : ℝ × ℝ, u ∈ G₁ ∪ G₂ → v ∈ G₁ ∪ G₂ → u ≠ p → v ≠ p →
        (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = p → ¬ IsCorner (G₁ ∪ G₂) p := by
      intro u v hu hv hup hvp hmid hcor
      apply hcor.2
      apply segment_subset_convexHull (show u ∈ (G₁ ∪ G₂) \ {p} from ⟨hu, hup⟩)
        (show v ∈ (G₁ ∪ G₂) \ {p} from ⟨hv, hvp⟩)
      exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hmid (0, 0) (2, 0) (by simp [G₁, G₂]) (by simp [G₁, G₂]) (by norm_num) (by norm_num)
        (by ext <;> norm_num)
    · exact hmid (0, 1) (2, 1) (by simp [G₁, G₂]) (by simp [G₁, G₂]) (by norm_num) (by norm_num)
        (by ext <;> norm_num)
    · exact hmid (1, 0) (3, 0) (by simp [G₁, G₂]) (by simp [G₁, G₂]) (by norm_num) (by norm_num)
        (by ext <;> norm_num)
    · exact hmid (1, 1) (3, 1) (by simp [G₁, G₂]) (by simp [G₁, G₂]) (by norm_num) (by norm_num)
        (by ext <;> norm_num)
