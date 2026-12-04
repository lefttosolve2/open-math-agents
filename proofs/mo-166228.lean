import OMAStatements.S_mo_166228
import Mathlib

-- Problem: mo-166228, corners of two unit squares are not all corners of their union
-- Upstream: formal-conjectures statements/mo-166228.lean:0 (declaration OMA.S_mo_166228.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.notin_hull (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) (a b c : ℝ)
    (hS : ∀ q ∈ S, a * q.1 + b * q.2 ≤ c) (hp : c < a * p.1 + b * p.2) :
    p ∉ convexHull ℝ S := by
  intro h
  have hconv : Convex ℝ {q : ℝ × ℝ | a * q.1 + b * q.2 ≤ c} := by
    intro x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at *
    have h1 := mul_le_mul_of_nonneg_left hx hs
    have h2 := mul_le_mul_of_nonneg_left hy ht
    have h3 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    linarith
  have h4 : a * p.1 + b * p.2 ≤ c := convexHull_min (fun q hq => hS q hq) hconv h
  linarith

theorem OMA.mid_hull (S : Set (ℝ × ℝ)) (p q r : ℝ × ℝ) (hq : q ∈ S) (hr : r ∈ S)
    (h1 : p.1 = (q.1 + r.1) / 2) (h2 : p.2 = (q.2 + r.2) / 2) : p ∈ convexHull ℝ S := by
  have h := (convex_convexHull ℝ S) (subset_convexHull ℝ S hq) (subset_convexHull ℝ S hr)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e : ((1 : ℝ) / 2) • q + ((1 : ℝ) / 2) • r = p := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith
  rw [e] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_166228.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [OMA.S_mo_166228.G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨by simp [OMA.S_mo_166228.G₁], OMA.notin_hull _ _ (-1) (-1) (-1) ?_ (by norm_num)⟩
      rintro q ⟨hq, hne⟩
      simp only [OMA.S_mo_166228.G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> (try norm_num at hne) <;> (try norm_num)
    · refine ⟨by simp [OMA.S_mo_166228.G₁], OMA.notin_hull _ _ 1 (-1) 0 ?_ (by norm_num)⟩
      rintro q ⟨hq, hne⟩
      simp only [OMA.S_mo_166228.G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> (try norm_num at hne) <;> (try norm_num)
    · refine ⟨by simp [OMA.S_mo_166228.G₁], OMA.notin_hull _ _ 1 1 1 ?_ (by norm_num)⟩
      rintro q ⟨hq, hne⟩
      simp only [OMA.S_mo_166228.G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> (try norm_num at hne) <;> (try norm_num)
    · refine ⟨by simp [OMA.S_mo_166228.G₁], OMA.notin_hull _ _ (-1) 1 0 ?_ (by norm_num)⟩
      rintro q ⟨hq, hne⟩
      simp only [OMA.S_mo_166228.G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> (try norm_num at hne) <;> (try norm_num)
  · intro p hp
    simp only [OMA.S_mo_166228.G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨by simp [OMA.S_mo_166228.G₂], OMA.notin_hull _ _ (-1) (-1) (-3) ?_ (by norm_num)⟩
      rintro q ⟨hq, hne⟩
      simp only [OMA.S_mo_166228.G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> (try norm_num at hne) <;> (try norm_num)
    · refine ⟨by simp [OMA.S_mo_166228.G₂], OMA.notin_hull _ _ 1 (-1) 2 ?_ (by norm_num)⟩
      rintro q ⟨hq, hne⟩
      simp only [OMA.S_mo_166228.G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> (try norm_num at hne) <;> (try norm_num)
    · refine ⟨by simp [OMA.S_mo_166228.G₂], OMA.notin_hull _ _ 1 1 3 ?_ (by norm_num)⟩
      rintro q ⟨hq, hne⟩
      simp only [OMA.S_mo_166228.G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> (try norm_num at hne) <;> (try norm_num)
    · refine ⟨by simp [OMA.S_mo_166228.G₂], OMA.notin_hull _ _ (-1) 1 (-2) ?_ (by norm_num)⟩
      rintro q ⟨hq, hne⟩
      simp only [OMA.S_mo_166228.G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hne
      rcases hq with rfl | rfl | rfl | rfl <;> (try norm_num at hne) <;> (try norm_num)
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rintro ⟨_, hnot⟩
    apply hnot
    rcases hp with rfl | rfl | rfl | rfl
    · exact OMA.mid_hull _ _ (0, 0) (2, 0)
        ⟨by simp [OMA.S_mo_166228.G₁], by simp⟩ ⟨by simp [OMA.S_mo_166228.G₂], by simp⟩
        (by norm_num) (by norm_num)
    · exact OMA.mid_hull _ _ (0, 1) (2, 1)
        ⟨by simp [OMA.S_mo_166228.G₁], by simp⟩ ⟨by simp [OMA.S_mo_166228.G₂], by simp⟩
        (by norm_num) (by norm_num)
    · exact OMA.mid_hull _ _ (1, 0) (3, 0)
        ⟨by simp [OMA.S_mo_166228.G₁], by simp⟩ ⟨by simp [OMA.S_mo_166228.G₂], by simp⟩
        (by norm_num) (by norm_num)
    · exact OMA.mid_hull _ _ (1, 1) (3, 1)
        ⟨by simp [OMA.S_mo_166228.G₁], by simp⟩ ⟨by simp [OMA.S_mo_166228.G₂], by simp⟩
        (by norm_num) (by norm_num)
