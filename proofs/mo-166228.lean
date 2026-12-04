import OMAStatements.S_mo_166228
import Mathlib

theorem OMA.sep (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) (a b c : ℝ)
    (hS : ∀ q ∈ S, c ≤ a * q.1 + b * q.2) (hp : a * p.1 + b * p.2 < c) :
    p ∉ convexHull ℝ S := by
  intro h
  have hconv : Convex ℝ {q : ℝ × ℝ | c ≤ a * q.1 + b * q.2} := by
    intro x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    have e : c = s * c + t * c := by rw [← add_mul, hst, one_mul]
    have h1 := mul_le_mul_of_nonneg_left hx hs
    have h2 := mul_le_mul_of_nonneg_left hy ht
    nlinarith
  have h3 : c ≤ a * p.1 + b * p.2 := convexHull_min (fun q hq => hS q hq) hconv h
  linarith

theorem OMA.corner (T : Set (ℝ × ℝ)) (p : ℝ × ℝ) (a b c : ℝ) (hpT : p ∈ T)
    (hS : ∀ q ∈ T, q ≠ p → c ≤ a * q.1 + b * q.2) (hp : a * p.1 + b * p.2 < c) :
    OMA.S_mo_166228.IsCorner T p :=
  ⟨hpT, OMA.sep _ _ a b c (fun q hq => hS q hq.1 (fun e => hq.2 (by simp [e]))) hp⟩

theorem OMA.mid (S : Set (ℝ × ℝ)) (p x y : ℝ × ℝ) (hx : x ∈ S) (hy : y ∈ S)
    (h1 : p.1 = (x.1 + y.1) / 2) (h2 : p.2 = (x.2 + y.2) / 2) : p ∈ convexHull ℝ S := by
  have := (convex_convexHull ℝ S) (subset_convexHull ℝ S hx) (subset_convexHull ℝ S hy)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have e : (1/2 : ℝ) • x + (1/2 : ℝ) • y = p := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; rw [h1]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [h2]; ring
  rw [e] at this
  exact this

open OMA.S_mo_166228 in
theorem OMA.solution : type_of% @OMA.S_mo_166228.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine OMA.corner _ _ 1 1 1 (by simp [G₁]) ?_ (by norm_num)
      intro q hq hne
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine OMA.corner _ _ (-1) 1 0 (by simp [G₁]) ?_ (by norm_num)
      intro q hq hne
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine OMA.corner _ _ (-1) (-1) (-1) (by simp [G₁]) ?_ (by norm_num)
      intro q hq hne
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine OMA.corner _ _ 1 (-1) 0 (by simp [G₁]) ?_ (by norm_num)
      intro q hq hne
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
  · intro p hp
    simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine OMA.corner _ _ 1 1 3 (by simp [G₂]) ?_ (by norm_num)
      intro q hq hne
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine OMA.corner _ _ (-1) 1 (-2) (by simp [G₂]) ?_ (by norm_num)
      intro q hq hne
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine OMA.corner _ _ (-1) (-1) (-3) (by simp [G₂]) ?_ (by norm_num)
      intro q hq hne
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine OMA.corner _ _ 1 (-1) 2 (by simp [G₂]) ?_ (by norm_num)
      intro q hq hne
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact fun h => h.2 (OMA.mid _ _ ((0:ℝ), (0:ℝ)) ((2:ℝ), (0:ℝ))
        ⟨by simp [G₁, G₂], by norm_num⟩ ⟨by simp [G₁, G₂], by norm_num⟩
        (by norm_num) (by norm_num))
    · exact fun h => h.2 (OMA.mid _ _ ((0:ℝ), (1:ℝ)) ((2:ℝ), (1:ℝ))
        ⟨by simp [G₁, G₂], by norm_num⟩ ⟨by simp [G₁, G₂], by norm_num⟩
        (by norm_num) (by norm_num))
    · exact fun h => h.2 (OMA.mid _ _ ((1:ℝ), (0:ℝ)) ((3:ℝ), (0:ℝ))
        ⟨by simp [G₁, G₂], by norm_num⟩ ⟨by simp [G₁, G₂], by norm_num⟩
        (by norm_num) (by norm_num))
    · exact fun h => h.2 (OMA.mid _ _ ((1:ℝ), (1:ℝ)) ((3:ℝ), (1:ℝ))
        ⟨by simp [G₁, G₂], by norm_num⟩ ⟨by simp [G₁, G₂], by norm_num⟩
        (by norm_num) (by norm_num))
