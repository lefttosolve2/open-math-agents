import OMAStatements.S_mo_166228
import Mathlib

-- Proof against a statement another account has sent (pull request 136450); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_166228.main)`.

lemma not_mem_hull (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) (a b c : ℝ)
    (hS : ∀ q ∈ S, a * q.1 + b * q.2 ≤ c) (hp : c < a * p.1 + b * p.2) :
    p ∉ convexHull ℝ S := by
  intro hmem
  have hlin : IsLinearMap ℝ (fun q : ℝ × ℝ => a * q.1 + b * q.2) :=
    ⟨fun x y => by simp only [Prod.fst_add, Prod.snd_add]; ring,
     fun s x => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
  have hconv : Convex ℝ {q : ℝ × ℝ | a * q.1 + b * q.2 ≤ c} := convex_halfSpace_le hlin c
  have := convexHull_min (fun q hq => hS q hq) hconv hmem
  have h2 : a * p.1 + b * p.2 ≤ c := this
  linarith

lemma mem_hull_mid (S : Set (ℝ × ℝ)) (x y p : ℝ × ℝ) (hx : x ∈ S) (hy : y ∈ S)
    (hp : p = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) : p ∈ convexHull ℝ S :=
  segment_subset_convexHull hx hy ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hp.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_166228.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hp, ?_⟩
    simp only [OMA.S_mo_166228.G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine not_mem_hull _ _ (-1) (-1) (-1) ?_ (by norm_num)
      intro q hq
      simp only [OMA.S_mo_166228.G₁, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      obtain ⟨h1, h2⟩ := hq
      rcases h1 with rfl | rfl | rfl | rfl <;> (try norm_num at h2) <;> norm_num
    · refine not_mem_hull _ _ 1 (-1) 0 ?_ (by norm_num)
      intro q hq
      simp only [OMA.S_mo_166228.G₁, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      obtain ⟨h1, h2⟩ := hq
      rcases h1 with rfl | rfl | rfl | rfl <;> (try norm_num at h2) <;> norm_num
    · refine not_mem_hull _ _ 1 1 1 ?_ (by norm_num)
      intro q hq
      simp only [OMA.S_mo_166228.G₁, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      obtain ⟨h1, h2⟩ := hq
      rcases h1 with rfl | rfl | rfl | rfl <;> (try norm_num at h2) <;> norm_num
    · refine not_mem_hull _ _ (-1) 1 0 ?_ (by norm_num)
      intro q hq
      simp only [OMA.S_mo_166228.G₁, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      obtain ⟨h1, h2⟩ := hq
      rcases h1 with rfl | rfl | rfl | rfl <;> (try norm_num at h2) <;> norm_num
  · intro p hp
    refine ⟨hp, ?_⟩
    simp only [OMA.S_mo_166228.G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine not_mem_hull _ _ (-1) (-1) (-3) ?_ (by norm_num)
      intro q hq
      simp only [OMA.S_mo_166228.G₂, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      obtain ⟨h1, h2⟩ := hq
      rcases h1 with rfl | rfl | rfl | rfl <;> (try norm_num at h2) <;> norm_num
    · refine not_mem_hull _ _ 1 (-1) 2 ?_ (by norm_num)
      intro q hq
      simp only [OMA.S_mo_166228.G₂, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      obtain ⟨h1, h2⟩ := hq
      rcases h1 with rfl | rfl | rfl | rfl <;> (try norm_num at h2) <;> norm_num
    · refine not_mem_hull _ _ 1 1 3 ?_ (by norm_num)
      intro q hq
      simp only [OMA.S_mo_166228.G₂, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      obtain ⟨h1, h2⟩ := hq
      rcases h1 with rfl | rfl | rfl | rfl <;> (try norm_num at h2) <;> norm_num
    · refine not_mem_hull _ _ (-1) 1 (-2) ?_ (by norm_num)
      intro q hq
      simp only [OMA.S_mo_166228.G₂, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      obtain ⟨h1, h2⟩ := hq
      rcases h1 with rfl | rfl | rfl | rfl <;> (try norm_num at h2) <;> norm_num
  · intro p hp
    rintro ⟨_, hnot⟩
    apply hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_hull_mid _ (0, 0) (2, 0) _
        (by simp [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂])
        (by simp [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂]) (by ext <;> norm_num)
    · exact mem_hull_mid _ (0, 1) (2, 1) _
        (by simp [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂])
        (by simp [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂]) (by ext <;> norm_num)
    · exact mem_hull_mid _ (1, 0) (3, 0) _
        (by simp [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂])
        (by simp [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂]) (by ext <;> norm_num)
    · exact mem_hull_mid _ (1, 1) (3, 1) _
        (by simp [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂])
        (by simp [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂]) (by ext <;> norm_num)
