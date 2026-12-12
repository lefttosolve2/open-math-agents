import OMAReductions.R_arxiv_2610_32789_R1_H2_R1

/-!
# Shape and fiber bound for distance-four triangles

Credit: @tyagishubham177
Source for the overlap classification: arXiv:2610.32789, Section 2.
The induced-clique and fiber counting arguments generalize @DevinWatson's
binary distance-two argument in the parent file.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2610.32789.R1.lean
-/

open OMA.S_arxiv_2610_32789 Finset

private lemma overlap_options {n q : ℕ} (x y z : Fin n → Fin q)
    (dxy : hammingDist x y = 4) (dxz : hammingDist x z = 4)
    (dyz : hammingDist y z = 4) :
    let s := (univ.filter fun i => x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i).card
    s = 0 ∨ s = 2 ∨ s = 4 := by
  let lone := fun i => x i ≠ y i ∧ y i = z i
  let diff := fun i => x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i
  have each (i : Fin n) :
      (if x i ≠ y i then 1 else 0 : ℕ) + (if x i ≠ z i then 1 else 0) =
      (if y i ≠ z i then 1 else 0) + (if diff i then 1 else 0) +
      2 * (if lone i then 1 else 0) := by
    by_cases a : x i = y i
    · simp [lone, diff, a]
    by_cases b : y i = z i
    · have c : x i ≠ z i := fun h => a (h.trans b.symm)
      simp [lone, diff, a, b, c]
    by_cases c : x i = z i
    · have h : z i ≠ y i := Ne.symm b
      simp [lone, diff, a, b, c, h]
    · simp [lone, diff, a, b, c]
  have total :
      (∑ i : Fin n, ((if x i ≠ y i then 1 else 0 : ℕ) + (if x i ≠ z i then 1 else 0))) =
      ∑ i : Fin n, ((if y i ≠ z i then 1 else 0 : ℕ) + (if diff i then 1 else 0) +
        2 * (if lone i then 1 else 0)) := sum_congr rfl (fun i _ => each i)
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id] at total
  change hammingDist x y + hammingDist x z =
    hammingDist y z + (univ.filter diff).card + 2 * (univ.filter lone).card at total
  change (univ.filter diff).card = 0 ∨ (univ.filter diff).card = 2 ∨
    (univ.filter diff).card = 4
  omega

private lemma count_fiber {n q : ℕ} (f : (Fin n → Fin q) → ℕ) (c : ℕ)
    (block : ∀ x y z, f x = f y → f x = f z →
      hammingDist x y = 4 → hammingDist x z = 4 → hammingDist y z = 4 → False) :
    (univ.filter fun x => f x = c).card ≤ T q n 4 := by
  let A := univ.filter fun x => f x = c
  apply le_csSup
  · refine ⟨q ^ n, ?_⟩
    rintro k ⟨B, rfl, _⟩
    calc
      B.card ≤ Fintype.card (Fin n → Fin q) := card_le_univ B
      _ = q ^ n := by simp
  · refine ⟨A, rfl, ?_⟩
    intro S hS
    obtain ⟨a, b, d, hab, had, hbd, eq⟩ := card_eq_three.mp hS.card_eq
    have ha : f a.1 = c := (mem_filter.mp a.2).2
    have hb : f b.1 = c := (mem_filter.mp b.2).2
    have hd : f d.1 = c := (mem_filter.mp d.2).2
    have dist : ∀ u v : Fin n → Fin q, (hammingGraph q n 4).Adj u v →
        hammingDist u v = 4 := by
      intro u v huv
      rcases huv.2 with h | h
      · exact h
      · rw [hammingDist_comm]
        exact h
    exact block a.1 b.1 d.1 (ha.trans hb.symm) (ha.trans hd.symm)
      (dist a.1 b.1 (hS.isClique (by rw [eq]; simp) (by rw [eq]; simp) hab))
      (dist a.1 d.1 (hS.isClique (by rw [eq]; simp) (by rw [eq]; simp) had))
      (dist b.1 d.1 (hS.isClique (by rw [eq]; simp) (by rw [eq]; simp) hbd))

theorem OMA.solution : OMA.R_arxiv_2610_32789_R1_H2_R1.H1 := by
  intro q n L f hf hfree
  have noTri : ∀ x y z, f x = f y → f x = f z →
      hammingDist x y = 4 → hammingDist x z = 4 → hammingDist y z = 4 → False := by
    intro x y z h k a b c
    exact hfree x y z h k a b c (overlap_options x y z a b c)
  have hr : ∀ x ∈ (univ : Finset (Fin n → Fin q)), f x ∈ range L :=
    fun x _ => mem_range.mpr (hf x)
  calc
    q ^ n = (univ : Finset (Fin n → Fin q)).card := by simp
    _ = ∑ c ∈ range L, (univ.filter fun x => f x = c).card :=
      card_eq_sum_card_fiberwise hr
    _ ≤ ∑ _c ∈ range L, T q n 4 := sum_le_sum (fun c _ => count_fiber f c noTri)
    _ = _ := by simp [sum_const, smul_eq_mul]
