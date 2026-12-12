import OMAReductions.R_arxiv_2001_06995_R1_H1_R2

/-!
# Lifting unsigned block placements to every orientation

Credit: @tyagishubham177
-/

open Finset OMA.S_arxiv_2001_06995

-- Translation identities adapted from reductions/arxiv-2001.06995.R1.H1.R1.lean.
private lemma novakMem {v : ℕ} (x a : ZMod v) (B : Finset (ZMod v)) :
    x ∈ translate a B ↔ ∃ y ∈ B, y + a = x := by
  exact Finset.mem_map (f := (Equiv.addRight a).toEmbedding) (s := B) (b := x)

private lemma novakAdd {v : ℕ} (a b : ZMod v) (B : Finset (ZMod v)) :
    translate b (translate a B) = translate (a+b) B := by
  ext x
  simp only [novakMem]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, (add_assoc y a b).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y+a, ⟨y, hy, rfl⟩, add_assoc y a b⟩

theorem OMA.solution : OMA.R_arxiv_2001_06995_R1_H1_R2.H1 := by
  classical
  rintro v n blocks hs A B mem uniq orient ⟨t, good⟩
  have pick : ∀ i, ∃ s : ZMod v,
      (∀ x ∈ translate s (B i), x ∈ translate (t i) (A i)) ∨
      (∀ x ∈ translate s (B i), -x ∈ translate (t i) (A i)) := by
    intro i
    rcases orient i with h | h
    · refine ⟨t i, Or.inl ?_⟩
      rw [h]
      exact fun _ hx => hx
    · refine ⟨-(t i), Or.inr ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := (novakMem _ _ _).mp hx
      exact (novakMem _ _ _).mpr ⟨-y, h y hy, by abel⟩
  choose s hrep using pick
  let R := fun i => translate (s i) (B i)
  have sep : ∀ i j, ∀ x ∈ R i, ∀ y ∈ R j, (x = y → i = j) ∧ x ≠ -y := by
    intro i j x hx y hy
    by_cases ij : i = j
    · subst j
      refine ⟨fun _ => rfl, ?_⟩
      rcases hrep i with h | h
      · exact (good i i _ (h x hx) _ (h y hy)).2
      · intro e
        exact (good i i _ (h x hx) _ (h y hy)).2 (congrArg Neg.neg e)
    rcases hrep i with h | h <;> rcases hrep j with g | g
    · exact good i j _ (h x hx) _ (g y hy)
    · have r := good i j _ (h x hx) _ (g y hy)
      have ne : x ≠ y := by simpa only [neg_neg] using r.2
      exact ⟨fun e => (ne e).elim, fun e => ij (r.1 e)⟩
    · have r := good i j _ (h x hx) _ (g y hy)
      exact ⟨fun e => (r.2 (congrArg Neg.neg e)).elim,
        fun e => ij (r.1 (by rw [e, neg_neg]))⟩
    · have r := good i j _ (h x hx) _ (g y hy)
      exact ⟨fun e => r.1 (congrArg Neg.neg e), fun e => r.2 (congrArg Neg.neg e)⟩
  refine ⟨univ.image R, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨i, _, rfl⟩ := mem_image.mp hC
    exact hs.2.2 (B i) (mem i) (s i)
  · intro C hC
    obtain ⟨i, ⟨a, ha⟩, uniqueIdx⟩ := uniq C hC
    refine ⟨R i, ⟨mem_image_of_mem R (mem_univ i), a-s i, ?_⟩, ?_⟩
    · dsimp only [R]
      rw [novakAdd, show s i + (a-s i) = a by abel, ha]
    · rintro D ⟨hD, b, hb⟩
      obtain ⟨j, _, rfl⟩ := mem_image.mp hD
      exact congrArg R (uniqueIdx j ⟨s j+b, (novakAdd (s j) b (B j)).symm.trans hb⟩)
  · intro C hC D hD hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hC
    obtain ⟨j, _, rfl⟩ := mem_image.mp hD
    exact disjoint_left.mpr fun {x} hx hy => hne (congrArg R ((sep i j x hx x hy).1 rfl))
  · intro C hC hzero
    obtain ⟨i, _, rfl⟩ := mem_image.mp hC
    exact (sep i i 0 hzero 0 hzero).2 (by simp)
  · intro C hC D hD x hx hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hC
    obtain ⟨j, _, rfl⟩ := mem_image.mp hD
    exact (sep j i (-x) hy x hx).2 rfl
