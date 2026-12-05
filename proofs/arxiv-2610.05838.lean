import OMAStatements.S_arxiv_2610_05838
import Mathlib

open OMA.S_arxiv_2610_05838

namespace OMA.P_arxiv_2610_05838


theorem box {a b p : ℝ × ℝ} (hp : p ∈ segment ℝ a b) :
    (min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1) ∧ (min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2) := by
  have h := Prod.segment_subset (𝕜 := ℝ) a b hp
  rw [segment_eq_uIcc, segment_eq_uIcc] at h
  exact ⟨h.1, h.2⟩

theorem memH {a b p : ℝ × ℝ} (h : a.2 = b.2) :
    p ∈ segment ℝ a b ↔ p.2 = a.2 ∧ min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨p1, p2⟩ := p
  simp only at h
  subst h
  rw [← Prod.image_mk_segment_left, segment_eq_uIcc]
  constructor
  · rintro ⟨x, hx, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, hx.1, hx.2⟩
  · rintro ⟨h, h1, h2⟩
    simp only at h h1 h2
    subst h
    exact ⟨p1, ⟨h1, h2⟩, rfl⟩

theorem memV {a b p : ℝ × ℝ} (h : a.1 = b.1) :
    p ∈ segment ℝ a b ↔ p.1 = a.1 ∧ min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨p1, p2⟩ := p
  simp only at h
  subst h
  rw [← Prod.image_mk_segment_right, segment_eq_uIcc]
  constructor
  · rintro ⟨x, hx, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, hx.1, hx.2⟩
  · rintro ⟨h, h1, h2⟩
    simp only at h h1 h2
    subst h
    exact ⟨p2, ⟨h1, h2⟩, rfl⟩

theorem openH {a b p : ℝ × ℝ} (h : a.2 = b.2) (hne : a.1 ≠ b.1) :
    p ∈ openSegment ℝ a b ↔ p.2 = a.2 ∧ min a.1 b.1 < p.1 ∧ p.1 < max a.1 b.1 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨p1, p2⟩ := p
  simp only at h hne
  subst h
  rw [← Prod.image_mk_openSegment_left, openSegment_eq_Ioo' hne]
  constructor
  · rintro ⟨x, hx, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, hx.1, hx.2⟩
  · rintro ⟨h, h1, h2⟩
    simp only at h h1 h2
    subst h
    exact ⟨p1, ⟨h1, h2⟩, rfl⟩

theorem openV {a b p : ℝ × ℝ} (h : a.1 = b.1) (hne : a.2 ≠ b.2) :
    p ∈ openSegment ℝ a b ↔ p.1 = a.1 ∧ min a.2 b.2 < p.2 ∧ p.2 < max a.2 b.2 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨p1, p2⟩ := p
  simp only at h hne
  subst h
  rw [← Prod.image_mk_openSegment_right, openSegment_eq_Ioo' hne]
  constructor
  · rintro ⟨x, hx, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, hx.1, hx.2⟩
  · rintro ⟨h, h1, h2⟩
    simp only at h h1 h2
    subst h
    exact ⟨p2, ⟨h1, h2⟩, rfl⟩

theorem box_mem {a b p : ℝ × ℝ} (hax : a.1 = b.1 ∨ a.2 = b.2)
    (h1 : min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1) (h2 : min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2) :
    p ∈ segment ℝ a b := by
  rcases hax with h | h
  · rw [memV h]
    rw [h, min_self, max_self] at h1
    exact ⟨by rw [h]; exact le_antisymm h1.2 h1.1, h2⟩
  · rw [memH h]
    rw [h, min_self, max_self] at h2
    exact ⟨by rw [h]; exact le_antisymm h2.2 h2.1, h1⟩

/-- Helly in each coordinate: pairwise intersecting axis-parallel segments share a point. -/
theorem common {n : ℕ} (a b : Fin (n + 1) → ℝ × ℝ)
    (hax : ∀ i, (a i).1 = (b i).1 ∨ (a i).2 = (b i).2)
    (hint : ∀ i j, i ≠ j → (segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j)).Nonempty) :
    ∃ p, ∀ i, p ∈ segment ℝ (a i) (b i) := by
  have h1 : ∀ i j, min (a i).1 (b i).1 ≤ max (a j).1 (b j).1 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact min_le_max
    · obtain ⟨q, hq1, hq2⟩ := hint i j hij
      exact le_trans (box hq1).1.1 (box hq2).1.2
  have h2 : ∀ i j, min (a i).2 (b i).2 ≤ max (a j).2 (b j).2 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact min_le_max
    · obtain ⟨q, hq1, hq2⟩ := hint i j hij
      exact le_trans (box hq1).2.1 (box hq2).2.2
  have hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := Finset.univ_nonempty
  refine ⟨(Finset.univ.sup' hne fun i => min (a i).1 (b i).1,
    Finset.univ.sup' hne fun i => min (a i).2 (b i).2), fun i => ?_⟩
  refine box_mem (hax i) ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · exact Finset.le_sup' (fun i => min (a i).1 (b i).1) (Finset.mem_univ i)
  · exact Finset.sup'_le hne _ fun j _ => h1 j i
  · exact Finset.le_sup' (fun i => min (a i).2 (b i).2) (Finset.mem_univ i)
  · exact Finset.sup'_le hne _ fun j _ => h2 j i

theorem mid {a b p q : ℝ × ℝ} (hne : a ≠ b) (hax : a.1 = b.1 ∨ a.2 = b.2)
    (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ a b) (hpq : p ≠ q) :
    ((p.1 + q.1) / 2, (p.2 + q.2) / 2) ∈ openSegment ℝ a b := by
  rcases hax with h | h
  · have hne' : a.2 ≠ b.2 := fun h' => hne (Prod.ext h h')
    rw [memV h] at hp hq
    rw [openV h hne']
    have h2 : p.2 ≠ q.2 := fun h' => hpq (Prod.ext (hp.1.trans hq.1.symm) h')
    refine ⟨?_, ?_, ?_⟩
    · show (p.1 + q.1) / 2 = a.1
      rw [hp.1, hq.1]; ring
    · show _ < (p.2 + q.2) / 2
      rcases lt_or_gt_of_ne h2 with h3 | h3 <;> linarith [hp.2.1, hq.2.1]
    · show (p.2 + q.2) / 2 < _
      rcases lt_or_gt_of_ne h2 with h3 | h3 <;> linarith [hp.2.2, hq.2.2]
  · have hne' : a.1 ≠ b.1 := fun h' => hne (Prod.ext h' h)
    rw [memH h] at hp hq
    rw [openH h hne']
    have h2 : p.1 ≠ q.1 := fun h' => hpq (Prod.ext h' (hp.1.trans hq.1.symm))
    refine ⟨?_, ?_, ?_⟩
    · show (p.2 + q.2) / 2 = a.2
      rw [hp.1, hq.1]; ring
    · show _ < (p.1 + q.1) / 2
      rcases lt_or_gt_of_ne h2 with h3 | h3 <;> linarith [hp.2.1, hq.2.1]
    · show (p.1 + q.1) / 2 < _
      rcases lt_or_gt_of_ne h2 with h3 | h3 <;> linarith [hp.2.2, hq.2.2]

theorem uniq {a b a' b' p q : ℝ × ℝ} (hne : a ≠ b) (hax : a.1 = b.1 ∨ a.2 = b.2)
    (hne' : a' ≠ b') (hax' : a'.1 = b'.1 ∨ a'.2 = b'.2)
    (hd : Disjoint (openSegment ℝ a b) (openSegment ℝ a' b'))
    (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ a b)
    (hp' : p ∈ segment ℝ a' b') (hq' : q ∈ segment ℝ a' b') : q = p := by
  by_contra hqp
  exact Set.disjoint_left.1 hd (mid hne hax hp hq (Ne.symm hqp))
    (mid hne' hax' hp' hq' (Ne.symm hqp))

/-- The four grid directions. -/
def dir : Fin 4 → ℝ × ℝ := ![(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- The segment `[a, b]` leaves `p` in direction `k`. -/
def HasDir (a b p : ℝ × ℝ) (k : Fin 4) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → p + t • dir k ∈ openSegment ℝ a b

theorem hasDir_disj {a b a' b' p : ℝ × ℝ} {k : Fin 4} (h : HasDir a b p k) (h' : HasDir a' b' p k) :
    ¬ Disjoint (openSegment ℝ a b) (openSegment ℝ a' b') := by
  obtain ⟨e, he, h⟩ := h
  obtain ⟨e', he', h'⟩ := h'
  intro hd
  have ht : 0 < min e e' / 2 := by positivity
  exact Set.disjoint_left.1 hd
    (h _ ht (by linarith [min_le_left e e']))
    (h' _ ht (by linarith [min_le_right e e']))

theorem dirs {a b p : ℝ × ℝ} (hne : a ≠ b) (hax : a.1 = b.1 ∨ a.2 = b.2)
    (hp : p ∈ segment ℝ a b) :
    (∃ k, HasDir a b p k) ∧
      (p ≠ a → p ≠ b → ∃ k k', k ≠ k' ∧ HasDir a b p k ∧ HasDir a b p k') := by
  rcases hax with h | h
  · have hne' : a.2 ≠ b.2 := fun h' => hne (Prod.ext h h')
    rw [memV h] at hp
    have hlt : min a.2 b.2 < max a.2 b.2 := min_lt_max.2 hne'
    have hN : p.2 < max a.2 b.2 → HasDir a b p 2 := by
      intro hlt'
      refine ⟨max a.2 b.2 - p.2, by linarith, fun t ht ht' => ?_⟩
      have he : p + t • dir 2 = (p.1, p.2 + t) := by
        ext <;> simp [dir]
      rw [he, openV h hne']
      refine ⟨hp.1, ?_, ?_⟩
      · show _ < p.2 + t
        linarith [hp.2.1, hp.2.2]
      · show p.2 + t < _
        linarith [hp.2.1, hp.2.2]
    have hS : min a.2 b.2 < p.2 → HasDir a b p 3 := by
      intro hlt'
      refine ⟨p.2 - min a.2 b.2, by linarith, fun t ht ht' => ?_⟩
      have he : p + t • dir 3 = (p.1, p.2 - t) := by
        ext <;> simp [dir, sub_eq_add_neg]
      rw [he, openV h hne']
      refine ⟨hp.1, ?_, ?_⟩
      · show _ < p.2 - t
        linarith [hp.2.1, hp.2.2]
      · show p.2 - t < _
        linarith [hp.2.1, hp.2.2]
    refine ⟨?_, fun ha hb => ?_⟩
    · by_cases hc : p.2 < max a.2 b.2
      · exact ⟨2, hN hc⟩
      · exact ⟨3, hS (by linarith)⟩
    · have h1 : p.2 ≠ a.2 := fun h' => ha (Prod.ext hp.1 h')
      have h2 : p.2 ≠ b.2 := fun h' => hb (Prod.ext (hp.1.trans h) h')
      refine ⟨2, 3, by decide, hN ?_, hS ?_⟩
      · rcases max_choice a.2 b.2 with hm | hm <;> rw [hm] <;>
          [exact lt_of_le_of_ne (hm ▸ hp.2.2) h1; exact lt_of_le_of_ne (hm ▸ hp.2.2) h2]
      · rcases min_choice a.2 b.2 with hm | hm <;> rw [hm] <;>
          [exact lt_of_le_of_ne (hm ▸ hp.2.1) (Ne.symm h1);
           exact lt_of_le_of_ne (hm ▸ hp.2.1) (Ne.symm h2)]
  · have hne' : a.1 ≠ b.1 := fun h' => hne (Prod.ext h' h)
    rw [memH h] at hp
    have hlt : min a.1 b.1 < max a.1 b.1 := min_lt_max.2 hne'
    have hN : p.1 < max a.1 b.1 → HasDir a b p 0 := by
      intro hlt'
      refine ⟨max a.1 b.1 - p.1, by linarith, fun t ht ht' => ?_⟩
      have he : p + t • dir 0 = (p.1 + t, p.2) := by
        ext <;> simp [dir]
      rw [he, openH h hne']
      refine ⟨hp.1, ?_, ?_⟩
      · show _ < p.1 + t
        linarith [hp.2.1, hp.2.2]
      · show p.1 + t < _
        linarith [hp.2.1, hp.2.2]
    have hS : min a.1 b.1 < p.1 → HasDir a b p 1 := by
      intro hlt'
      refine ⟨p.1 - min a.1 b.1, by linarith, fun t ht ht' => ?_⟩
      have he : p + t • dir 1 = (p.1 - t, p.2) := by
        ext <;> simp [dir, sub_eq_add_neg]
      rw [he, openH h hne']
      refine ⟨hp.1, ?_, ?_⟩
      · show _ < p.1 - t
        linarith [hp.2.1, hp.2.2]
      · show p.1 - t < _
        linarith [hp.2.1, hp.2.2]
    refine ⟨?_, fun ha hb => ?_⟩
    · by_cases hc : p.1 < max a.1 b.1
      · exact ⟨0, hN hc⟩
      · exact ⟨1, hS (by linarith)⟩
    · have h1 : p.1 ≠ a.1 := fun h' => ha (Prod.ext h' hp.1)
      have h2 : p.1 ≠ b.1 := fun h' => hb (Prod.ext h' (hp.1.trans h))
      refine ⟨0, 1, by decide, hN ?_, hS ?_⟩
      · rcases max_choice a.1 b.1 with hm | hm <;> rw [hm] <;>
          [exact lt_of_le_of_ne (hm ▸ hp.2.2) h1; exact lt_of_le_of_ne (hm ▸ hp.2.2) h2]
      · rcases min_choice a.1 b.1 with hm | hm <;> rw [hm] <;>
          [exact lt_of_le_of_ne (hm ▸ hp.2.1) (Ne.symm h1);
           exact lt_of_le_of_ne (hm ▸ hp.2.1) (Ne.symm h2)]

end OMA.P_arxiv_2610_05838

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_05838.main := by
  constructor
  · intro a b hne hax hint hd
    obtain ⟨p, hp⟩ := OMA.P_arxiv_2610_05838.common a b hax hint
    exact ⟨p, hp, fun q hq => OMA.P_arxiv_2610_05838.uniq (hne 0) (hax 0) (hne 1) (hax 1) (hd 0 1 (by decide))
      (hp 0) (hq 0) (hp 1) (hq 1)⟩
  · intro a b hne hax hint hd
    obtain ⟨p, hp⟩ := OMA.P_arxiv_2610_05838.common a b hax hint
    refine ⟨p, fun i => ⟨hp i, ?_⟩, fun q hq => OMA.P_arxiv_2610_05838.uniq (hne 0) (hax 0) (hne 1) (hax 1)
      (hd 0 1 (by decide)) (hp 0) (hq 0) (hp 1) (hq 1)⟩
    by_contra hcon
    push Not at hcon
    have hall := fun i => (OMA.P_arxiv_2610_05838.dirs (hne i) (hax i) (hp i)).1
    choose f hf using hall
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne'
      exact OMA.P_arxiv_2610_05838.hasDir_disj (hf i) (hij ▸ hf j) (hd i j hne')
    have hsurj : Function.Surjective f := Finite.injective_iff_surjective.1 hinj
    obtain ⟨k, k', hkk, hk, hk'⟩ := (OMA.P_arxiv_2610_05838.dirs (hne i) (hax i) (hp i)).2 hcon.1 hcon.2
    have key : ∀ k, OMA.P_arxiv_2610_05838.HasDir (a i) (b i) p k → k = f i := by
      intro k hk
      obtain ⟨j, rfl⟩ := hsurj k
      by_contra hne2
      have hji : i ≠ j := fun h => hne2 (h ▸ rfl)
      exact OMA.P_arxiv_2610_05838.hasDir_disj hk (hf j) (hd i j hji)
    exact hkk ((key k hk).trans (key k' hk').symm)
