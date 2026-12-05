import OMAReductions.R_oeis_a379399_R1

open scoped BigOperators
open OMA.S_oeis_a379399

namespace OMA.CubePartitions455

private def cubes : Finset ℕ := {1, 8, 27, 64, 125, 216, 343}

private lemma supported (p : Nat.Partition 455)
    (h : ∀ x ∈ p.parts, ∃ k : ℕ, x = k ^ 3) : ∀ x ∈ p.parts, x ∈ cubes := by
  intro x hx
  have hpos := p.parts_pos hx
  have hbound := p.le_of_mem_parts hx
  obtain ⟨k, rfl⟩ := h x hx
  have hlo : 1 ≤ k := by
    by_contra! hn
    have : k = 0 := by omega
    simp [this] at hpos
  have hhi : k ≤ 7 := by
    by_contra! hn
    have hp : 8 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  interval_cases k <;> decide

private lemma reconstruct {s : Multiset ℕ} (hs : ∀ x ∈ s, x ∈ cubes) :
    ∑ x ∈ cubes, s.count x • ({x} : Multiset ℕ) = s := by
  calc
    _ = ∑ x ∈ s.toFinset, s.count x • ({x} : Multiset ℕ) := by
      symm
      apply Finset.sum_subset (fun x hx => hs x (Multiset.mem_toFinset.mp hx))
      intro x _ hnx
      simp [Multiset.count_eq_zero_of_notMem (by simpa using hnx)]
    _ = s := Multiset.toFinset_sum_count_nsmul_eq s

private def weight (b c d e f g : ℕ) : ℕ := 8*b + 27*c + 64*d + 125*e + 216*f + 343*g

-- The number of ones is forced by the weighted sum of the other six counts.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma countTable (f : Fin 3) (g : Fin 2) :
    ∀ t : Fin 10 × Fin 10 × Fin 8 × Fin 4,
    let (b, c, d, e) := t
    let w := weight b c d e f g
    w ≤ 455 → 455 - w + b.val + c.val + d.val + e.val + f.val + g.val ≤ 9 →
    ((b.val = 1 ∧ c.val = 0 ∧ d.val = 5 ∧ e.val = 1 ∧ f.val = 0 ∧ g.val = 0) ∨
     (b.val = 2 ∧ c.val = 0 ∧ d.val = 1 ∧ e.val = 3 ∧ f.val = 0 ∧ g.val = 0) ∨
     (b.val = 0 ∧ c.val = 4 ∧ d.val = 0 ∧ e.val = 0 ∧ f.val = 0 ∧ g.val = 1) ∨
     (b.val = 6 ∧ c.val = 0 ∧ d.val = 1 ∧ e.val = 0 ∧ f.val = 0 ∧ g.val = 1)) := by
  fin_cases g <;> fin_cases f <;> decide +kernel

private def p0 : Nat.Partition 455 := .ofSums 455 ([125, 64, 64, 64, 64, 64, 8, 1, 1] : List ℕ) (by decide)
private def p1 : Nat.Partition 455 := .ofSums 455 ([125, 125, 125, 64, 8, 8] : List ℕ) (by decide)
private def p2 : Nat.Partition 455 := .ofSums 455 ([343, 27, 27, 27, 27, 1, 1, 1, 1] : List ℕ) (by decide)
private def p3 : Nat.Partition 455 := .ofSums 455 ([343, 64, 8, 8, 8, 8, 8, 8] : List ℕ) (by decide)

private def reps : Finset (Nat.Partition 455) := {p0, p1, p2, p3}

private lemma countPartition (p : Nat.Partition 455) (hlen : p.parts.card ≤ 9)
    (hcube : ∀ x ∈ p.parts, ∃ k : ℕ, x = k ^ 3) : p ∈ reps := by
  have hs := supported p hcube
  let a := p.parts.count 1
  let b := p.parts.count 8
  let c := p.parts.count 27
  let d := p.parts.count 64
  let e := p.parts.count 125
  let f := p.parts.count 216
  let g := p.parts.count 343
  have hsum : a + weight b c d e f g = 455 := by
    have h : ∑ x ∈ cubes, p.parts.count x * x = 455 := by
      calc
        _ = ∑ x ∈ p.parts.toFinset, p.parts.count x * x := by
          symm
          apply Finset.sum_subset (fun x hx => hs x (Multiset.mem_toFinset.mp hx))
          intro x _ hnx
          simp [Multiset.count_eq_zero_of_notMem (by simpa using hnx)]
        _ = p.parts.sum := by simpa using (Finset.sum_multiset_map_count p.parts id).symm
        _ = 455 := p.parts_sum
    simpa [cubes, weight, a, b, c, d, e, f, g, Finset.sum_insert, add_assoc, mul_comm] using h
  have hcard : a + b + c + d + e + f + g ≤ 9 := by
    have h := (Multiset.sum_count_eq_card hs).le.trans hlen
    simpa [cubes, a, b, c, d, e, f, g, Finset.sum_insert, add_assoc] using h
  have hw : weight b c d e f g ≤ 455 := by omega
  have ha : 455 - weight b c d e f g = a := by omega
  have hrem : 455 - weight b c d e f g + b + c + d + e + f + g ≤ 9 := by rwa [ha]
  have hr := countTable ⟨f, by unfold weight at hsum; omega⟩ ⟨g, by unfold weight at hsum; omega⟩
    (⟨b, by omega⟩, ⟨c, by omega⟩, ⟨d, by unfold weight at hsum; omega⟩,
      ⟨e, by unfold weight at hsum; omega⟩) hw hrem
  dsimp only at hr
  have hparts : p.parts = a • {1} + (b • {8} + (c • {27} + (d • {64} +
      (e • {125} + (f • {216} + g • {343}))))) := by
    simpa [cubes, a, b, c, d, e, f, g, Finset.sum_insert] using (reconstruct hs).symm
  simp only [reps, Finset.mem_insert, Finset.mem_singleton]
  rcases hr with ⟨hb, hc, hd, he, hf, hg⟩ | ⟨hb, hc, hd, he, hf, hg⟩ |
    ⟨hb, hc, hd, he, hf, hg⟩ | ⟨hb, hc, hd, he, hf, hg⟩
  · left
    apply Nat.Partition.ext
    have ha : a = 2 := by unfold weight at hsum; omega
    rw [hparts, ha, hb, hc, hd, he, hf, hg]
    decide
  · right; left
    apply Nat.Partition.ext
    have ha : a = 0 := by unfold weight at hsum; omega
    rw [hparts, ha, hb, hc, hd, he, hf, hg]
    decide
  · right; right; left
    apply Nat.Partition.ext
    have ha : a = 4 := by unfold weight at hsum; omega
    rw [hparts, ha, hb, hc, hd, he, hf, hg]
    decide
  · right; right; right
    apply Nat.Partition.ext
    have ha : a = 0 := by unfold weight at hsum; omega
    rw [hparts, ha, hb, hc, hd, he, hf, hg]
    decide

private lemma rep_valid (p : Nat.Partition 455) (hp : p ∈ reps) :
    p.parts.card ≤ 9 ∧ ∀ x ∈ p.parts, ∃ k : ℕ, x = k ^ 3 := by
  have cert : p.parts.card ≤ 9 ∧ p.parts.toFinset ⊆ cubes := by
    simp only [reps, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  refine ⟨cert.1, fun x hx => ?_⟩
  have h := cert.2 (Multiset.mem_toFinset.mpr hx)
  simp [cubes] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩

end OMA.CubePartitions455

open OMA.CubePartitions455 in
theorem OMA.solution : OMA.R_oeis_a379399_R1.H1 := by
  change ways 455 = 4
  unfold ways
  have h : {p : Nat.Partition 455 | p.parts.card ≤ 9 ∧ ∀ x ∈ p.parts, ∃ k : ℕ, x = k ^ 3} =
      (reps : Set (Nat.Partition 455)) := by
    ext p
    exact ⟨fun hp => countPartition p hp.1 hp.2, rep_valid p⟩
  rw [h, Set.ncard_coe_finset]
  decide
