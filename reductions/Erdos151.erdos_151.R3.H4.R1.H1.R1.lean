import OMAReductions.R_Erdos151_erdos_151_R3_H4_R1

-- Reduction Erdos151.erdos_151.R3.H4.R1.H1.R1 of Erdos Problem 151 (step R3.H4.R1.H1)

/-!
# Reduction of `Erdos151.erdos_151.R3.H4.R1.H1` (`R(3, 8) ≤ 28`)

Reduces `OMA.R_Erdos151_erdos_151_R3_H4_R1.H1` (`∀ m, 28 ≤ m → 8 ≤ Erdos151.H m`) to:
- `H1`: The `R(3, 7) ≤ 23` Ramsey bound (`∀ m, 23 ≤ m → 7 ≤ Erdos151.H m`).
- `H2`: Every triangle-free graph `G` on `Fin 28` satisfying:
  1. `∀ v, 5 ≤ deg(v) ∧ deg(v) ≤ 7`,
  2. `140 ≤ ∑ v, deg(v) ∧ ∑ v, deg(v) ≤ 196`, and
  3. for every non-edge `u ≠ v`, `8 ≤ |(N(u) ∪ N(v))|` (equivalently `|N(u) ∩ N(v)| ≤ deg(u) + deg(v) - 8`),
  contains an independent set of size `8`.

Unconditionally proved inside this file (zero `sorry`, standard axioms only):
1. Monotonicity and independence-number characterization of `Erdos151.H`.
2. Classical Ramsey upper bounds `R(3, 3) ≤ 6`, `R(3, 4) ≤ 9` (via handshaking parity),
   `R(3, 5) ≤ 14`, and `R(3, 6) ≤ 19` (via handshaking parity `19 * 5 = 95` odd).
3. Degree bounds `5 ≤ deg(v) ≤ 7`, degree-sum bounds `140 ≤ ∑ deg(v) ≤ 196`, and
   non-edge neighborhood-union lower bound `8 ≤ |N(u) ∪ N(v)|` for every `R(3, 8)`-critical
   triangle-free graph on `Fin 28`.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H4_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

/-- H1: Every triangle-free graph on `m ≥ 23` vertices has an independent set of size `7`
(`R(3, 7) ≤ 23`). -/
def H1 : Prop :=
  ∀ m, 23 ≤ m → 7 ≤ Erdos151.H m

/-- H2: Every triangle-free graph on `Fin 28` with vertex degrees in `[5, 7]`, degree sum in
`[140, 196]`, and `8 ≤ |N(u) ∪ N(v)|` for every non-edge `{u, v}` has an independent 8-set. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 28),
    G.CliqueFree 3 →
    (∀ v : Fin 28, 5 ≤ (univ.filter (G.Adj v)).card ∧ (univ.filter (G.Adj v)).card ≤ 7) →
    (140 ≤ ∑ v : Fin 28, (univ.filter (G.Adj v)).card ∧
      ∑ v : Fin 28, (univ.filter (G.Adj v)).card ≤ 196) →
    (∀ u v : Fin 28, u ≠ v → ¬ G.Adj u v →
      8 ≤ (univ.filter (fun w => G.Adj u w ∨ G.Adj v w)).card) →
    ∃ s : Finset (Fin 28), G.IsNIndepSet 8 s

section Helpers

/- ## Part 1: Basic `Erdos151.H` & Induced-Subgraph Independent Set Lemmas -/

private lemma indep_of_subset_ramsey {n m k : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3)
    (W : Finset (Fin n)) (hW : m ≤ W.card)
    (hR : ∀ F : SimpleGraph (Fin m), F.CliqueFree 3 → ∃ s : Finset (Fin m), F.IsNIndepSet k s) :
    ∃ s : Finset (Fin n), s ⊆ W ∧ G.IsNIndepSet k s := by
  obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq hW
  let f : ↥W' ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hW'card])
  let e : Fin m ↪ Fin n :=
    f.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ W'))
  let F : SimpleGraph (Fin m) := G.comap e
  have hF : F.CliqueFree 3 := by
    intro t ht
    apply hG (t.image e)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      exact ht.isClique ha hb (fun hab => hxy (by rw [hab]))
    · rw [card_image_of_injective _ e.injective, ht.card_eq]
  obtain ⟨s, hs⟩ := hR F hF
  refine ⟨s.image e, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact hW'sub (f.symm a).2
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact hs.isIndepSet ha hb (fun hab => hxy (by rw [hab]))
  · rw [card_image_of_injective _ e.injective, hs.card_eq]

private lemma indep_of_H {m k : ℕ} (hk : k ≤ Erdos151.H m)
    (F : SimpleGraph (Fin m)) (hF : F.CliqueFree 3) :
    ∃ s : Finset (Fin m), F.IsNIndepSet k s := by
  obtain ⟨t, ht⟩ := OMA.R_Erdos151_erdos_151_R3.H_attained F hF
  have hle : k ≤ t.card := by rw [ht.card_eq]; exact hk
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hle
  exact ⟨s, ht.isIndepSet.mono (by exact_mod_cast hs_sub), hs_card⟩

private lemma le_H_of_all_indep {m k : ℕ}
    (hall : ∀ G : SimpleGraph (Fin m), G.CliqueFree 3 → ∃ s : Finset (Fin m), G.IsNIndepSet k s) :
    k ≤ Erdos151.H m := by
  unfold Erdos151.H
  apply le_csSup
  · refine ⟨m, ?_⟩
    rintro r hr
    have hbot : (⊥ : SimpleGraph (Fin m)).CliqueFree 3 := by
      intro t ht
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by rw [ht.card_eq]; omega)
      exact ht.isClique hx hy hxy
    obtain ⟨s, hs⟩ := hr ⊥ hbot
    calc r = s.card := hs.card_eq.symm
      _ ≤ (univ : Finset (Fin m)).card := card_le_univ s
      _ = m := by simp
  · exact hall

private lemma H_mono {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) : Erdos151.H m₁ ≤ Erdos151.H m₂ := by
  apply le_H_of_all_indep
  intro G hG
  have hW : m₁ ≤ (univ : Finset (Fin m₂)).card := by simpa using hle
  obtain ⟨s, _, hs⟩ := indep_of_subset_ramsey G hG univ hW (indep_of_H le_rfl)
  exact ⟨s, hs⟩

/- ## Part 2: Neighborhood Independence & Handshaking Parity -/

private lemma neighbor_indep {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) (v : Fin n) :
    G.IsIndepSet ((univ.filter (G.Adj v) : Finset (Fin n)) : Set (Fin n)) := by
  intro x hx y hy hxy hadj
  have hxv : G.Adj v x := (mem_filter.mp hx).2
  have hyv : G.Adj v y := (mem_filter.mp hy).2
  have hxv_ne : v ≠ x := G.ne_of_adj hxv
  have hyv_ne : v ≠ y := G.ne_of_adj hyv
  apply hG {v, x, y}
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact hxv
    · exact hyv
    · exact hxv.symm
    · exact (hab rfl).elim
    · exact hadj
    · exact hyv.symm
    · exact hadj.symm
    · exact (hab rfl).elim
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa using hxy
    · simp [hxv_ne, hyv_ne]

private lemma deg_lt_of_no_indep {n k : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3)
    (hno : ∀ s : Finset (Fin n), ¬ G.IsNIndepSet k s) (v : Fin n) :
    (univ.filter (G.Adj v)).card < k := by
  by_contra h
  push Not at h
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h
  exact hno s ⟨(neighbor_indep G hG v).mono (by exact_mod_cast hs_sub), hs_card⟩

private lemma even_sum_deg {n : ℕ} (G : SimpleGraph (Fin n)) :
    Even (∑ v : Fin n, (univ.filter (G.Adj v)).card) := by
  have hsum : ∑ v : Fin n, (univ.filter (G.Adj v)).card = ∑ v : Fin n, G.degree v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  rw [hsum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

private lemma exists_deg_lt_of_odd {n d : ℕ} (G : SimpleGraph (Fin n))
    (hle : ∀ v : Fin n, (univ.filter (G.Adj v)).card ≤ d)
    (hodd : Odd (n * d)) :
    ∃ v : Fin n, (univ.filter (G.Adj v)).card < d := by
  by_contra h
  push Not at h
  have heq : ∀ v : Fin n, (univ.filter (G.Adj v)).card = d := fun v => le_antisymm (hle v) (h v)
  have hsum : ∑ v : Fin n, (univ.filter (G.Adj v)).card = n * d := by
    simp [heq]
  have heven : Even (n * d) := hsum ▸ even_sum_deg G
  exact (Nat.not_even_iff_odd.mpr hodd) heven

private lemma extend_indep_with_vertex {n k : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (s : Finset (Fin n))
    (hs_sub : s ⊆ univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w))
    (hs : G.IsNIndepSet k s) :
    G.IsNIndepSet (k + 1) (insert v s) := by
  have hv_not : v ∉ s := fun hv => (mem_filter.mp (hs_sub hv)).2.1 rfl
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [mem_coe, mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · exact (mem_filter.mp (hs_sub hy)).2.2
    · exact fun hadj => (mem_filter.mp (hs_sub hx)).2.2 hadj.symm
    · exact hs.isIndepSet hx hy hxy
  · rw [card_insert_of_notMem hv_not, hs.card_eq]

private lemma card_nonneighbors {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)).card + (univ.filter (G.Adj v)).card + 1 = n := by
  have hdisj1 : Disjoint (univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)) (univ.filter (G.Adj v)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact (mem_filter.mp hw1).2.2 (mem_filter.mp hw2).2
  have hv_not : v ∉ (univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)) ∪ (univ.filter (G.Adj v)) := by
    simp
  have hunion : insert v ((univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)) ∪ (univ.filter (G.Adj v))) =
      (univ : Finset (Fin n)) := by
    ext w
    simp only [mem_insert, mem_union, mem_filter, mem_univ, true_and, iff_true]
    by_cases hwv : w = v
    · exact Or.inl hwv
    · by_cases hadj : G.Adj v w
      · exact Or.inr (Or.inr hadj)
      · exact Or.inr (Or.inl ⟨hwv, hadj⟩)
  have hcard := congrArg Finset.card hunion
  rw [card_insert_of_notMem hv_not, card_union_of_disjoint hdisj1, card_univ, Fintype.card_fin] at hcard
  omega

/- ## Part 3: Classical Ramsey Upper Bounds `R(3, 3) ≤ 6`, `R(3, 4) ≤ 9`, `R(3, 5) ≤ 14`, `R(3, 6) ≤ 19` -/

private lemma ramsey_3_2 : ∀ F : SimpleGraph (Fin 3), F.CliqueFree 3 →
    ∃ s : Finset (Fin 3), F.IsNIndepSet 2 s := by
  intro F hF
  by_contra h
  have h01 : F.Adj 0 1 := by
    by_contra hna
    apply h ⟨{0, 1}, ?_, by decide⟩
    intro x hx y hy hxy
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hna
    · exact fun hadj => hna hadj.symm
    · exact (hxy rfl).elim
  have h02 : F.Adj 0 2 := by
    by_contra hna
    apply h ⟨{0, 2}, ?_, by decide⟩
    intro x hx y hy hxy
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hna
    · exact fun hadj => hna hadj.symm
    · exact (hxy rfl).elim
  have h12 : F.Adj 1 2 := by
    by_contra hna
    apply h ⟨{1, 2}, ?_, by decide⟩
    intro x hx y hy hxy
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hna
    · exact fun hadj => hna hadj.symm
    · exact (hxy rfl).elim
  apply hF {0, 1, 2}
  refine ⟨?_, by decide⟩
  intro x hx y hy hxy
  simp only [mem_coe, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact (hxy rfl).elim
  · exact h01
  · exact h02
  · exact h01.symm
  · exact (hxy rfl).elim
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact (hxy rfl).elim

private lemma ramsey_3_3 : ∀ F : SimpleGraph (Fin 6), F.CliqueFree 3 →
    ∃ s : Finset (Fin 6), F.IsNIndepSet 3 s := by
  intro F hF
  by_contra h
  push Not at h
  have hdeg : (univ.filter (F.Adj 0)).card ≤ 2 :=
    Nat.lt_succ_iff.mp (deg_lt_of_no_indep F hF h 0)
  have hW : 3 ≤ (univ.filter (fun w => w ≠ 0 ∧ ¬ F.Adj 0 w)).card := by
    have := card_nonneighbors F 0; omega
  obtain ⟨s, hs_sub, hs⟩ := indep_of_subset_ramsey F hF _ hW ramsey_3_2
  exact h (insert 0 s) (extend_indep_with_vertex F 0 s hs_sub hs)

private lemma ramsey_3_4 : ∀ F : SimpleGraph (Fin 9), F.CliqueFree 3 →
    ∃ s : Finset (Fin 9), F.IsNIndepSet 4 s := by
  intro F hF
  by_contra h
  push Not at h
  have hdeg : ∀ v : Fin 9, (univ.filter (F.Adj v)).card ≤ 3 :=
    fun v => Nat.lt_succ_iff.mp (deg_lt_of_no_indep F hF h v)
  obtain ⟨v, hv⟩ := exists_deg_lt_of_odd F hdeg (by decide)
  have hW : 6 ≤ (univ.filter (fun w => w ≠ v ∧ ¬ F.Adj v w)).card := by
    have := card_nonneighbors F v; omega
  obtain ⟨s, hs_sub, hs⟩ := indep_of_subset_ramsey F hF _ hW ramsey_3_3
  exact h (insert v s) (extend_indep_with_vertex F v s hs_sub hs)

private lemma ramsey_3_5 : ∀ F : SimpleGraph (Fin 14), F.CliqueFree 3 →
    ∃ s : Finset (Fin 14), F.IsNIndepSet 5 s := by
  intro F hF
  by_contra h
  push Not at h
  have hdeg : (univ.filter (F.Adj 0)).card ≤ 4 :=
    Nat.lt_succ_iff.mp (deg_lt_of_no_indep F hF h 0)
  have hW : 9 ≤ (univ.filter (fun w => w ≠ 0 ∧ ¬ F.Adj 0 w)).card := by
    have := card_nonneighbors F 0; omega
  obtain ⟨s, hs_sub, hs⟩ := indep_of_subset_ramsey F hF _ hW ramsey_3_4
  exact h (insert 0 s) (extend_indep_with_vertex F 0 s hs_sub hs)

private lemma ramsey_3_6_weak : ∀ F : SimpleGraph (Fin 19), F.CliqueFree 3 →
    ∃ s : Finset (Fin 19), F.IsNIndepSet 6 s := by
  intro F hF
  by_contra h
  push Not at h
  have hdeg : ∀ v : Fin 19, (univ.filter (F.Adj v)).card ≤ 5 :=
    fun v => Nat.lt_succ_iff.mp (deg_lt_of_no_indep F hF h v)
  obtain ⟨v, hv⟩ := exists_deg_lt_of_odd F hdeg (by decide)
  have hW : 14 ≤ (univ.filter (fun w => w ≠ v ∧ ¬ F.Adj v w)).card := by
    have := card_nonneighbors F v; omega
  obtain ⟨s, hs_sub, hs⟩ := indep_of_subset_ramsey F hF _ hW ramsey_3_5
  exact h (insert v s) (extend_indep_with_vertex F v s hs_sub hs)

/- ## Part 4: Structural Constraints on `Fin 28` Critical Graphs -/

private lemma extend_indep_with_nonedge {n k : ℕ} (G : SimpleGraph (Fin n))
    (u v : Fin n) (huv : u ≠ v) (hna : ¬ G.Adj u v)
    (s : Finset (Fin n))
    (hs_sub : s ⊆ univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w))
    (hs : G.IsNIndepSet k s) :
    G.IsNIndepSet (k + 2) (insert u (insert v s)) := by
  have hv_not : v ∉ s := fun hv => (mem_filter.mp (hs_sub hv)).2.2.1 rfl
  have hu_not : u ∉ insert v s := by
    simp only [mem_insert, not_or]
    exact ⟨huv, fun hu => (mem_filter.mp (hs_sub hu)).2.1 rfl⟩
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [mem_coe, mem_insert] at hx hy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
    · exact (hxy rfl).elim
    · exact hna
    · exact (mem_filter.mp (hs_sub hy)).2.2.2.1
    · exact fun hadj => hna hadj.symm
    · exact (hxy rfl).elim
    · exact (mem_filter.mp (hs_sub hy)).2.2.2.2
    · exact fun hadj => (mem_filter.mp (hs_sub hx)).2.2.2.1 hadj.symm
    · exact fun hadj => (mem_filter.mp (hs_sub hx)).2.2.2.2 hadj.symm
    · exact hs.isIndepSet hx hy hxy
  · rw [card_insert_of_notMem hu_not, card_insert_of_notMem hv_not, hs.card_eq]

private lemma card_common_nonneighbors {n : ℕ} (G : SimpleGraph (Fin n))
    (u v : Fin n) (huv : u ≠ v) (hna : ¬ G.Adj u v) :
    (univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w)).card +
      (univ.filter (fun w => G.Adj u w ∨ G.Adj v w)).card + 2 = n := by
  let A := univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w)
  let B := univ.filter (fun w => G.Adj u w ∨ G.Adj v w)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    have hA := (mem_filter.mp hwA).2
    rcases (mem_filter.mp hwB).2 with hu | hv
    · exact hA.2.2.1 hu
    · exact hA.2.2.2 hv
  have hv_not : v ∉ A ∪ B := by
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and, not_or]
    exact ⟨fun h => h.2.1 rfl, ⟨hna, G.loopless.irrefl v⟩⟩
  have hu_not : u ∉ insert v (A ∪ B) := by
    simp only [A, B, mem_insert, mem_union, mem_filter, mem_univ, true_and, not_or]
    exact ⟨huv, fun h => h.1 rfl, ⟨G.loopless.irrefl u, fun hvu => hna hvu.symm⟩⟩
  have hunion : insert u (insert v (A ∪ B)) = (univ : Finset (Fin n)) := by
    ext w
    simp only [A, B, mem_insert, mem_union, mem_filter, mem_univ, true_and, iff_true]
    by_cases hwu : w = u
    · exact Or.inl hwu
    · by_cases hwv : w = v
      · exact Or.inr (Or.inl hwv)
      · by_cases h1 : G.Adj u w ∨ G.Adj v w
        · exact Or.inr (Or.inr (Or.inr h1))
        · push Not at h1
          exact Or.inr (Or.inr (Or.inl ⟨hwu, hwv, h1.1, h1.2⟩))
  have hcard := congrArg Finset.card hunion
  rw [card_insert_of_notMem hu_not, card_insert_of_notMem hv_not,
    card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hcard
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R3_H4_R1.H1 := by
  intro hR37 h28 m hm
  have h8 : 8 ≤ Erdos151.H 28 := by
    apply le_H_of_all_indep
    intro G hG
    by_contra hno
    push Not at hno
    have hdeg_le : ∀ v : Fin 28, (univ.filter (G.Adj v)).card ≤ 7 :=
      fun v => Nat.lt_succ_iff.mp (deg_lt_of_no_indep G hG hno v)
    have hdeg_ge : ∀ v : Fin 28, 5 ≤ (univ.filter (G.Adj v)).card := by
      intro v
      by_contra hlt
      push Not at hlt
      have hW : 23 ≤ (univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)).card := by
        have := card_nonneighbors G v; omega
      obtain ⟨s, hs_sub, hs⟩ :=
        indep_of_subset_ramsey G hG _ hW (indep_of_H (hR37 23 le_rfl))
      exact hno (insert v s) (extend_indep_with_vertex G v s hs_sub hs)
    have hdeg : ∀ v : Fin 28,
        5 ≤ (univ.filter (G.Adj v)).card ∧ (univ.filter (G.Adj v)).card ≤ 7 :=
      fun v => ⟨hdeg_ge v, hdeg_le v⟩
    have hsum_ge : 140 ≤ ∑ v : Fin 28, (univ.filter (G.Adj v)).card := by
      calc 140 = ∑ _v : Fin 28, 5 := by simp
        _ ≤ ∑ v : Fin 28, (univ.filter (G.Adj v)).card :=
          Finset.sum_le_sum (fun v _ => hdeg_ge v)
    have hsum_le : ∑ v : Fin 28, (univ.filter (G.Adj v)).card ≤ 196 := by
      calc ∑ v : Fin 28, (univ.filter (G.Adj v)).card
          ≤ ∑ _v : Fin 28, 7 := Finset.sum_le_sum (fun v _ => hdeg_le v)
        _ = 196 := by simp
    have hunion : ∀ u v : Fin 28, u ≠ v → ¬ G.Adj u v →
        8 ≤ (univ.filter (fun w => G.Adj u w ∨ G.Adj v w)).card := by
      intro u v huv hna
      by_contra hlt
      push Not at hlt
      have hW : 19 ≤ (univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w)).card := by
        have := card_common_nonneighbors G u v huv hna; omega
      obtain ⟨s, hs_sub, hs⟩ := indep_of_subset_ramsey G hG _ hW ramsey_3_6_weak
      exact hno (insert u (insert v s)) (extend_indep_with_nonedge G u v huv hna s hs_sub hs)
    obtain ⟨s, hs⟩ := h28 G hG hdeg ⟨hsum_ge, hsum_le⟩ hunion
    exact hno s hs
  exact h8.trans (H_mono hm)

end OMA.R_Erdos151_erdos_151_R3_H4_R1_H1_R1
