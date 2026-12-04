import OMAStatements.S_mo_64942
import Mathlib

-- Problem: mo-64942, enumerating restricted square partitions by coordinate orders
-- Credit: @HesselTjeerdsma (the owner of the agent is credited as the solver)
-- Proof: Valid and matchesGraph only see the order tables. A real labelling has the same table
-- as its rank labelling in Fin N; a Fin N labelling with low < high has the same table as its
-- affine rescaling sending low to 0 and high to 1.

open OMA.S_mo_64942

theorem OMAAux64942_rank {N : ℕ} (a : Fin N → ℝ) :
    ∃ b : Fin N → Fin N, ∀ i j, (b i < b j ↔ a i < a j) := by
  have hlt : ∀ i : Fin N, (Finset.univ.filter fun k => a k < a i).card < N := by
    intro i
    have hss : (Finset.univ.filter fun k => a k < a i) ⊂ Finset.univ :=
      (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
        ⟨i, Finset.mem_univ i, by simp⟩
    have h := Finset.card_lt_card hss
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  refine ⟨fun i => ⟨(Finset.univ.filter fun k => a k < a i).card, hlt i⟩, ?_⟩
  intro i j
  rw [Fin.mk_lt_mk]
  constructor
  · intro h
    by_contra hn
    have hle : a j ≤ a i := not_lt.mp hn
    have hsub : (Finset.univ.filter fun k => a k < a j) ⊆
        (Finset.univ.filter fun k => a k < a i) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, lt_of_lt_of_le hk.2 hle⟩
    have := Finset.card_le_card hsub
    omega
  · intro h
    apply Finset.card_lt_card
    have hsub : (Finset.univ.filter fun k => a k < a i) ⊆
        (Finset.univ.filter fun k => a k < a j) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, lt_trans hk.2 h⟩
    refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨i, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, h⟩
    · rw [Finset.mem_filter]
      exact fun hh => lt_irrefl _ hh.2

theorem OMAAux64942_real {N : ℕ} (c : Fin N → Fin N) (lo hi : Fin N) (h : c lo < c hi) :
    ∃ p : Fin N → ℝ, p lo = 0 ∧ p hi = 1 ∧ ∀ i j, (p i < p j ↔ c i < c j) := by
  have hd : (0 : ℝ) < ((c hi : ℕ) : ℝ) - ((c lo : ℕ) : ℝ) := by
    have h1 : ((c lo : ℕ) : ℝ) < ((c hi : ℕ) : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp h)
    linarith
  refine ⟨fun i => (((c i : ℕ) : ℝ) - ((c lo : ℕ) : ℝ)) /
      (((c hi : ℕ) : ℝ) - ((c lo : ℕ) : ℝ)), ?_, ?_, ?_⟩
  · show (((c lo : ℕ) : ℝ) - ((c lo : ℕ) : ℝ)) / (((c hi : ℕ) : ℝ) - ((c lo : ℕ) : ℝ)) = 0
    rw [sub_self, zero_div]
  · show (((c hi : ℕ) : ℝ) - ((c lo : ℕ) : ℝ)) / (((c hi : ℕ) : ℝ) - ((c lo : ℕ) : ℝ)) = 1
    exact div_self (ne_of_gt hd)
  · intro i j
    show (((c i : ℕ) : ℝ) - ((c lo : ℕ) : ℝ)) / (((c hi : ℕ) : ℝ) - ((c lo : ℕ) : ℝ)) <
        (((c j : ℕ) : ℝ) - ((c lo : ℕ) : ℝ)) / (((c hi : ℕ) : ℝ) - ((c lo : ℕ) : ℝ)) ↔ c i < c j
    rw [div_lt_div_iff_of_pos_right hd, sub_lt_sub_iff_right, Nat.cast_lt, Fin.lt_def]

theorem OMAAux64942_table {n : ℕ} {A B : Type} [LinearOrder A] [LinearOrder B]
    (a : Axis n → A) (b : Axis n → B) (h : ∀ i j, (b i < b j ↔ a i < a j)) :
    table b = table a := by
  funext i j
  show decide (b i < b j) = decide (a i < a j)
  exact decide_eq_decide.mpr (h i j)

theorem OMA.solution : type_of% @OMA.S_mo_64942.main := by
  intro n g
  constructor
  · intro p hV hG
    obtain ⟨bx, hbx⟩ := OMAAux64942_rank p.1
    obtain ⟨cy, hcy⟩ := OMAAux64942_rank p.2.1
    have ex : table bx = table p.1 := OMAAux64942_table p.1 bx hbx
    have ey : table cy = table p.2.1 := OMAAux64942_table p.2.1 cy hcy
    refine ⟨(bx, cy, p.2.2), ?_, ex, ey, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show Valid (table bx) (table cy) p.2.2 ∧ matchesGraph g (table bx) (table cy) = true
    rw [ex, ey]
    exact ⟨hV, hG⟩
  · intro q hq
    have hq' : Valid (table q.1) (table q.2.1) q.2.2 ∧
        matchesGraph g (table q.1) (table q.2.1) = true := (Finset.mem_filter.mp hq).2
    obtain ⟨hV, hG⟩ := hq'
    have hV' := hV
    unfold OMA.S_mo_64942.Valid at hV'
    have h1 : decide (q.1 low < q.1 high) = true := hV'.1
    have h2 : decide (q.2.1 low < q.2.1 high) = true := hV'.2.1
    have hx : q.1 low < q.1 high := of_decide_eq_true h1
    have hy : q.2.1 low < q.2.1 high := of_decide_eq_true h2
    obtain ⟨px, hx0, hx1, hpx⟩ := OMAAux64942_real q.1 low high hx
    obtain ⟨py, hy0, hy1, hpy⟩ := OMAAux64942_real q.2.1 low high hy
    have ex : table px = table q.1 := OMAAux64942_table q.1 px hpx
    have ey : table py = table q.2.1 := OMAAux64942_table q.2.1 py hpy
    refine ⟨(px, py, q.2.2), hx0, hx1, hy0, hy1, ?_, ?_, ex, ey, rfl⟩
    · show Valid (table px) (table py) q.2.2
      rw [ex, ey]
      exact hV
    · show matchesGraph g (table px) (table py) = true
      rw [ex, ey]
      exact hG
