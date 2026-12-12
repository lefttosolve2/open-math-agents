import OMAReductions.R_opg_friendly_partitions_R1_H2_R1
import Mathlib

/-!
A degree-four graph of order at least eight has a cycle on at most half its
vertices. All four neighbors of a longest path endpoint lie on that path.
Three consecutive index intervals force two nearby neighbors, and the segment
between them closes through the endpoint. The cycle's vertex set contradicts
the strict cut expansion in the even-degree reduction.
-/

namespace OMA.R_opg_friendly_partitions_R1_H2_R1_H2_R1

open OMA.S_opg_friendly_partitions SimpleGraph

private lemma small_internal_set {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 8 ≤ Fintype.card V)
    (hd : ∀ v, 4 ≤ G.degree v) :
    ∃ A : Finset V, 1 ≤ A.card ∧ A.card ≤ Aᶜ.card ∧
      ∀ v ∈ A, 2 ≤ ((G.neighborFinset v).filter fun w => w ∈ A).card := by
  classical
  let n := Fintype.card V
  have hN : 8 ≤ n := hn
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  let P : ℕ → Prop := fun l => ∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.length = l
  have h0 : P 0 := ⟨v₀, v₀, .nil, by simp, rfl⟩
  obtain ⟨u, v, p, hp, hlen⟩ := Nat.findGreatest_spec (P := P) (n := n) (Nat.zero_le n) h0
  have hmax {a b : V} (q : G.Walk a b) (hq : q.IsPath) : q.length ≤ p.length := by
    rw [hlen]
    exact Nat.le_findGreatest hq.length_lt.le ⟨a, b, q, hq, rfl⟩
  have hneighbor (w : V) (hw : G.Adj u w) : w ∈ p.support := by
    by_contra hw'
    have h := hmax (p.cons hw.symm) (hp.cons hw')
    simp at h
  let idx (w : ↥(G.neighborFinset u)) : ℕ := p.support.idxOf w.1
  have hidx (w : ↥(G.neighborFinset u)) : p.getVert (idx w) = w.1 :=
    p.getVert_support_idxOf (hneighbor w.1 ((G.mem_neighborFinset u w.1).mp w.2))
  have hidx_le (w : ↥(G.neighborFinset u)) : idx w ≤ p.length := by
    have h := List.idxOf_lt_length_iff.mpr (hneighbor w.1 ((G.mem_neighborFinset u w.1).mp w.2))
    rw [Walk.length_support] at h
    exact Nat.le_of_lt_succ h
  have hidx_pos (w : ↥(G.neighborFinset u)) : 0 < idx w := by
    by_contra h
    have hzero : idx w = 0 := by omega
    have he := hidx w
    rw [hzero, Walk.getVert_zero] at he
    exact ((G.mem_neighborFinset u w.1).mp w.2).ne he
  let band := n / 2 - 1
  have hband : 0 < band := by dsimp [band]; omega
  have hpath : p.length < n := hp.length_lt
  have hbin (w : ↥(G.neighborFinset u)) : idx w / band < 3 := by
    have := hidx_le w
    apply (Nat.div_lt_iff_lt_mul hband).2
    dsimp [band]
    omega
  let bin (w : ↥(G.neighborFinset u)) : Fin 3 := ⟨idx w / band, hbin w⟩
  have hcards : Fintype.card (Fin 3) < Fintype.card ↥(G.neighborFinset u) := by
    rw [Fintype.card_fin, Fintype.card_coe, card_neighborFinset_eq_degree]
    exact hd u
  obtain ⟨x, y, hxy, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcards
  have hq : idx x / band = idx y / band := congrArg Fin.val heq
  have hgap : idx x < idx y + band ∧ idx y < idx x + band := by
    have hx := Nat.mod_add_div (idx x) band
    have hy := Nat.mod_add_div (idx y) band
    rw [← hq] at hy
    have hx' := Nat.mod_lt (idx x) hband
    have hy' := Nat.mod_lt (idx y) hband
    omega
  have hne : idx x ≠ idx y := by
    intro he
    apply hxy
    apply Subtype.ext
    rw [← hidx x, ← hidx y, he]
  have hshort : ∃ i j : ℕ, 0 < i ∧ i < j ∧ j ≤ p.length ∧ j < i + band ∧
      G.Adj u (p.getVert i) ∧ G.Adj u (p.getVert j) := by
    have hx : G.Adj u (p.getVert (idx x)) := (hidx x).symm ▸ (G.mem_neighborFinset u x.1).mp x.2
    have hy : G.Adj u (p.getVert (idx y)) := (hidx y).symm ▸ (G.mem_neighborFinset u y.1).mp y.2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨idx x, idx y, hidx_pos x, hlt, hidx_le y, hgap.2, hx, hy⟩
    · exact ⟨idx y, idx x, hidx_pos y, hlt, hidx_le x, hgap.1, hy, hx⟩
  obtain ⟨i, j, hi, hij, hj, hgap, hui, huj⟩ := hshort
  let A := insert u ((Finset.Icc i j).image p.getVert)
  have hAu : u ∈ A := Finset.mem_insert_self _ _
  have hAm (k : ℕ) (hk₁ : i ≤ k) (hk₂ : k ≤ j) : p.getVert k ∈ A :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩, rfl⟩)
  have ha : A.card ≤ n / 2 := by
    calc
      A.card ≤ ((Finset.Icc i j).image p.getVert).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.Icc i j).card + 1 := Nat.add_le_add_right Finset.card_image_le _
      _ ≤ n / 2 := by rw [Nat.card_Icc]; dsimp [band] at hgap; omega
  have hcomp : A.card ≤ Aᶜ.card := by
    rw [Finset.card_compl]
    change A.card ≤ n - A.card
    omega
  refine ⟨A, Finset.card_pos.mpr ⟨u, hAu⟩, hcomp, ?_⟩
  have hdistinct {a b : ℕ} (ha : a ≤ p.length) (hb : b ≤ p.length) (hne : a ≠ b) :
      p.getVert a ≠ p.getVert b := fun he => hne (hp.getVert_injOn ha hb he)
  have hroot (a : ℕ) (ha : 0 < a) (hb : a ≤ p.length) : u ≠ p.getVert a := by
    intro he
    exact hdistinct (a := 0) (by omega) hb (by omega) (p.getVert_zero.trans he)
  have two {w a b : V} (ha : a ∈ A) (hb : b ∈ A) (hwa : G.Adj w a)
      (hwb : G.Adj w b) (hab : a ≠ b) :
      2 ≤ ((G.neighborFinset w).filter fun z => z ∈ A).card := by
    rw [← Finset.card_pair_eq_two_iff.mpr hab]
    apply Finset.card_le_card
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w _).mpr hwa, ha⟩
    · obtain rfl := Finset.mem_singleton.mp hz
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w _).mpr hwb, hb⟩
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact two (hAm i le_rfl hij.le) (hAm j hij.le le_rfl) hui huj
      (hdistinct (hij.le.trans hj) hj hij.ne)
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hik, hkj⟩ := Finset.mem_Icc.mp hk
    by_cases hki : k = i
    · subst k
      exact two hAu (hAm (i + 1) (by omega) (by omega)) hui.symm
        (p.adj_getVert_succ (by omega)) (hroot (i + 1) (by omega) (by omega))
    · have hprev : G.Adj (p.getVert k) (p.getVert (k - 1)) := by
        have := p.adj_getVert_succ (i := k - 1) (by omega)
        rwa [show k - 1 + 1 = k by omega, adj_comm] at this
      by_cases hkj' : k = j
      · subst k
        exact two hAu (hAm (j - 1) (by omega) (by omega)) huj.symm hprev
          (hroot (j - 1) (by omega) (by omega))
      · exact two (hAm (k - 1) (by omega) (by omega)) (hAm (k + 1) (by omega) (by omega))
          hprev (p.adj_getVert_succ (by omega)) (hdistinct (by omega) (by omega) (by omega))

private lemma no_four_expansion {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 8 ≤ Fintype.card V)
    (hr : G.IsRegularOfDegree 4)
    (hexp : ∀ A : Finset V, 1 ≤ A.card → A.card ≤ Aᶜ.card →
      2 * A.card + 2 ≤ ∑ v ∈ A, ((G.neighborFinset v).filter fun w => w ∈ Aᶜ).card) : False := by
  obtain ⟨A, hA, hAc, hinside⟩ := small_internal_set G hn (fun v => (hr v).ge)
  have hsmall (v : V) (hv : v ∈ A) :
      ((G.neighborFinset v).filter fun w => w ∈ Aᶜ).card ≤ 2 := by
    have hs := Finset.card_filter_add_card_filter_not (p := fun w => w ∈ A) (s := G.neighborFinset v)
    simp only [card_neighborFinset_eq_degree, hr v] at hs
    have hi := hinside v hv
    simp only [Finset.mem_compl]
    omega
  have hsum : (∑ v ∈ A, ((G.neighborFinset v).filter fun w => w ∈ Aᶜ).card) ≤ 2 * A.card := by
    calc
      _ ≤ ∑ _v ∈ A, 2 := Finset.sum_le_sum (fun v hv => hsmall v hv)
      _ = _ := by simp [Nat.mul_comm]
  have hlarge := hexp A hA hAc
  omega

/-- Degree six under the strict cut expansion hypothesis. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsRegularOfDegree 6 →
    (∀ A : Finset V, 2 ≤ A.card → A.card ≤ Aᶜ.card →
      2 * A.card + 6 ≤ ∑ v ∈ A, ((G.neighborFinset v).filter fun w => w ∈ Aᶜ).card) →
    ∃ A : Finset V, IsFriendlyPartition G A

/-- Higher even degrees under the strict cut expansion hypothesis. -/
def H2 : Prop :=
  ∀ r : ℕ, 8 ≤ r → Even r → ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.IsRegularOfDegree r →
      (let h := (r - 1) / 2; ∀ A : Finset V, h ≤ A.card → A.card ≤ Aᶜ.card →
        2 * A.card + h * (h + 1) ≤ ∑ v ∈ A, ((G.neighborFinset v).filter fun w => w ∈ Aᶜ).card) →
      ∃ A : Finset V, IsFriendlyPartition G A

theorem main : H1 → H2 → OMA.R_opg_friendly_partitions_R1_H2_R1.H2 := by
  intro h1 h2 r hr he
  by_cases h4 : r = 4
  · subst r
    exact ⟨8, fun V _ _ G _ hn hreg hexp => (no_four_expansion G hn hreg hexp).elim⟩
  · by_cases h6 : r = 6
    · subst r
      exact h1
    · exact h2 r (by obtain ⟨k, hk⟩ := he; omega) he

end OMA.R_opg_friendly_partitions_R1_H2_R1_H2_R1
