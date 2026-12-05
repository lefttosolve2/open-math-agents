import OMAStatements.S_arxiv_2009_04606
import Mathlib


open scoped ENat SimpleGraph

theorem OMA.aux_turan_colorable (n k : ℕ) (hk : 0 < k) :
    (SimpleGraph.turanGraph n k).Colorable k :=
  ⟨SimpleGraph.Coloring.mk (fun v => (⟨v.val % k, Nat.mod_lt _ hk⟩ : Fin k)) (by
    intro v w h heq
    exact h (congrArg Fin.val heq))⟩

theorem OMA.aux_contain_turan (m k : ℕ) (H : SimpleGraph (Fin m)) (hc : H.Colorable k) :
    H ⊑ SimpleGraph.turanGraph (m * k) k := by
  obtain ⟨c⟩ := hc
  have hb : ∀ v : Fin m, (c v).val + k * v.val < m * k := by
    intro v
    have h1 := (c v).2
    have h2 : k * (v.val + 1) ≤ k * m := Nat.mul_le_mul_left k v.2
    rw [Nat.mul_comm m k]
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  refine ⟨⟨⟨fun v => ⟨(c v).val + k * v.val, hb v⟩, ?_⟩, ?_⟩⟩
  · intro v w hvw
    rw [SimpleGraph.turanGraph_adj]
    simp only [Nat.add_mul_mod_self_left]
    rw [Nat.mod_eq_of_lt (c v).2, Nat.mod_eq_of_lt (c w).2]
    exact fun h => c.valid hvw (Fin.ext h)
  · intro v w hvw
    have h1 : (c v).val + k * v.val = (c w).val + k * w.val := congrArg Fin.val hvw
    have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (c v).2
    have h2 : ((c v).val + k * v.val) / k = ((c w).val + k * w.val) / k := by rw [h1]
    rw [Nat.add_mul_div_left _ _ hk, Nat.add_mul_div_left _ _ hk,
      Nat.div_eq_of_lt (c v).2, Nat.div_eq_of_lt (c w).2, zero_add, zero_add] at h2
    exact Fin.ext h2

theorem OMA.aux_sSup_Iio (a : ℕ∞) (ha : 1 ≤ a) : sSup (Set.Iio a) + 1 = a := by
  rcases eq_or_ne a ⊤ with h | h
  · subst h
    have : sSup (Set.Iio (⊤ : ℕ∞)) = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      exact le_sSup (ENat.natCast_lt_top n)
    rw [this, top_add]
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp h
    have hn : 1 ≤ n := by exact_mod_cast ha
    have : sSup (Set.Iio (n : ℕ∞)) = ((n - 1 : ℕ) : ℕ∞) := by
      apply le_antisymm
      · apply sSup_le
        intro r hr
        obtain ⟨j, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hr)
        have hj : j < n := by exact_mod_cast Set.mem_Iio.mp hr
        exact_mod_cast Nat.le_sub_one_of_lt hj
      · apply le_sSup
        show ((n - 1 : ℕ) : ℕ∞) < n
        exact_mod_cast Nat.sub_lt hn zero_lt_one
    rw [this]
    exact_mod_cast Nat.sub_add_cancel hn

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04606.main := by
  intro F
  have key : ∀ k : ℕ, 0 < k →
      (OMA.S_arxiv_2009_04606.admissible F k ↔
        (k : ℕ∞) < sInf ((fun G : OMA.S_arxiv_2009_04606.FiniteGraph =>
          G.2.chromaticNumber) '' F)) := by
    intro k hk
    rw [← ENat.add_one_le_iff (ENat.natCast_ne_top k), le_sInf_iff, Set.forall_mem_image]
    constructor
    · intro hadm H hH
      rw [ENat.add_one_le_iff (ENat.natCast_ne_top k), ← not_le,
        SimpleGraph.chromaticNumber_le_iff_colorable]
      intro hcol
      obtain ⟨G, hG1, hG2⟩ := hadm (H.1 * k)
      exact hG2 H hH ((OMA.aux_contain_turan H.1 k H.2 hcol).trans hG1)
    · intro h n
      refine ⟨SimpleGraph.turanGraph n k, SimpleGraph.IsContained.rfl, fun H hH hc => ?_⟩
      have h1 := h hH
      rw [ENat.add_one_le_iff (ENat.natCast_ne_top k), ← not_le,
        SimpleGraph.chromaticNumber_le_iff_colorable] at h1
      obtain ⟨f⟩ := hc
      exact h1 (SimpleGraph.Colorable.of_hom f.toHom (OMA.aux_turan_colorable n k hk))
  have hS : {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ OMA.S_arxiv_2009_04606.admissible F k}
      = Set.Iio (max (sInf ((fun G : OMA.S_arxiv_2009_04606.FiniteGraph =>
          G.2.chromaticNumber) '' F)) 1) := by
    ext r
    rw [Set.mem_Iio]
    constructor
    · rintro (rfl | ⟨k, hk, rfl, hadm⟩)
      · exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      · exact lt_of_lt_of_le ((key k hk).mp hadm) (le_max_left _ _)
    · intro hr
      obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hr)
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · left; subst h0; rfl
      · right
        refine ⟨k, h0, rfl, (key k h0).mpr ?_⟩
        rcases lt_max_iff.mp hr with h1 | h1
        · exact h1
        · exfalso
          have : k < 1 := by exact_mod_cast h1
          omega
  unfold OMA.S_arxiv_2009_04606.abstractChromatic
  rw [hS]
  exact OMA.aux_sSup_Iio _ (le_max_right _ _)
