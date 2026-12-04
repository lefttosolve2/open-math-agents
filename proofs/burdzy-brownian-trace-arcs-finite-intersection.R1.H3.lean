import OMAReductions.R_burdzy_brownian_trace_arcs_finite_intersection_R1
import Mathlib

open Set Topology Filter

namespace ArcExtract

variable {X : Type*} [MetricSpace X]

/-- Closed subsets of `[0,1]` containing both ends, on whose gaps `P` takes equal end values. -/
def Good (P : ℝ → X) (C : Set ℝ) : Prop :=
  C ⊆ Icc 0 1 ∧ IsClosed C ∧ (0:ℝ) ∈ C ∧ (1:ℝ) ∈ C ∧
    ∀ a ∈ C, ∀ b ∈ C, a < b → (∀ z ∈ C, z ≤ a ∨ b ≤ z) → P a = P b

lemma good_Icc (P : ℝ → X) : Good P (Icc 0 1) := by
  refine ⟨subset_rfl, isClosed_Icc, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ?_⟩
  intro a ha b hb hab hgap
  exfalso
  rcases hgap ((a + b) / 2) ⟨by linarith [ha.1], by linarith [hb.2]⟩ with h | h <;> linarith

lemma shrink {P : ℝ → X} {C : Set ℝ} (hC : Good P C) {a b ε : ℝ} (ha : a ∈ C) (hb : b ∈ C)
    (hε : 0 < ε) (hab : a + ε < b - ε) (hK : ∀ z ∈ C, z ∉ Icc (a + ε) (b - ε)) :
    ∃ a' b', a ≤ a' ∧ a' ≤ a + ε ∧ b - ε ≤ b' ∧ b' ≤ b ∧ P a' = P b' := by
  obtain ⟨-, hcl, -, -, hgap⟩ := hC
  have hAc : IsClosed (C ∩ Icc a (a + ε)) := hcl.inter isClosed_Icc
  have hBc : IsClosed (C ∩ Icc (b - ε) b) := hcl.inter isClosed_Icc
  have hAne : (C ∩ Icc a (a + ε)).Nonempty := ⟨a, ha, le_rfl, by linarith⟩
  have hBne : (C ∩ Icc (b - ε) b).Nonempty := ⟨b, hb, by linarith, le_rfl⟩
  have hAbdd : BddAbove (C ∩ Icc a (a + ε)) := ⟨a + ε, fun z hz => hz.2.2⟩
  have hBbdd : BddBelow (C ∩ Icc (b - ε) b) := ⟨b - ε, fun z hz => hz.2.1⟩
  have ha' := hAc.csSup_mem hAne hAbdd
  have hb' := hBc.csInf_mem hBne hBbdd
  refine ⟨_, _, ha'.2.1, ha'.2.2, hb'.2.1, hb'.2.2, ?_⟩
  apply hgap _ ha'.1 _ hb'.1 (by linarith [ha'.2.2, hb'.2.1])
  intro z hz
  by_cases h1 : z < a
  · left; linarith [ha'.2.1]
  by_cases h2 : z ≤ a + ε
  · left; exact le_csSup hAbdd ⟨hz, not_lt.mp h1, h2⟩
  by_cases h3 : z < b - ε
  · exact absurd ⟨(not_le.mp h2).le, h3.le⟩ (hK z hz)
  by_cases h4 : z ≤ b
  · right; exact csInf_le hBbdd ⟨hz, not_lt.mp h3, h4⟩
  · right; linarith [hb'.2.2, not_le.mp h4]

lemma good_sInter {P : ℝ → X} (hP : Continuous P) {c : Set (Set ℝ)} (hc : c ⊆ {C | Good P C})
    (hch : IsChain (· ⊆ ·) c) (hne : c.Nonempty) : Good P (⋂₀ c) := by
  obtain ⟨C0, hC0⟩ := hne
  refine ⟨(sInter_subset_of_mem hC0).trans (hc hC0).1, isClosed_sInter fun C hC => (hc hC).2.1,
    mem_sInter.2 fun C hC => (hc hC).2.2.1, mem_sInter.2 fun C hC => (hc hC).2.2.2.1, ?_⟩
  intro a ha b hb hab hgap
  by_contra hne
  have hd : 0 < dist (P a) (P b) := dist_pos.2 hne
  obtain ⟨δa, hδa, hA⟩ := Metric.continuous_iff.1 hP a (dist (P a) (P b) / 2) (by linarith)
  obtain ⟨δb, hδb, hB⟩ := Metric.continuous_iff.1 hP b (dist (P a) (P b) / 2) (by linarith)
  obtain ⟨ε, hε, hεa, hεb, hεab⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < δa ∧ ε < δb ∧ a + ε < b - ε :=
    ⟨min (min δa δb / 2) ((b - a) / 3), lt_min (by positivity) (by linarith),
      by linarith [min_le_left (min δa δb / 2) ((b - a) / 3), min_le_left δa δb],
      by linarith [min_le_left (min δa δb / 2) ((b - a) / 3), min_le_right δa δb],
      by linarith [min_le_right (min δa δb / 2) ((b - a) / 3)]⟩
  have : Nonempty c := ⟨⟨C0, hC0⟩⟩
  obtain ⟨i, hi⟩ := (isCompact_Icc (a := a + ε) (b := b - ε)).elim_directed_family_closed
    (fun i : c => (i : Set ℝ)) (fun i => (hc i.2).2.1) (by
      ext z
      simp only [mem_inter_iff, mem_iInter, mem_empty_iff_false, iff_false, not_and]
      intro hz hall
      have hz' : z ∈ ⋂₀ c := mem_sInter.2 fun C hC => hall ⟨C, hC⟩
      rcases hgap z hz' with h | h
      · linarith [hz.1]
      · linarith [hz.2]) (by
      intro i j
      rcases hch.total i.2 j.2 with h | h
      · exact ⟨i, subset_rfl, h⟩
      · exact ⟨j, h, subset_rfl⟩)
  obtain ⟨a', b', h1, h2, h3, h4, heq⟩ := shrink (hc i.2) (mem_sInter.1 ha _ i.2)
    (mem_sInter.1 hb _ i.2) hε hεab (fun z hz hzK => by
      have : z ∈ Icc (a + ε) (b - ε) ∩ (i : Set ℝ) := ⟨hzK, hz⟩
      rw [hi] at this
      exact this)
  have ha1 : dist (P a') (P a) < dist (P a) (P b) / 2 := hA a' (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hb1 : dist (P b') (P b) < dist (P a) (P b) / 2 := hB b' (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h5 := dist_triangle4 (P a) (P a') (P b') (P b)
  have h6 : dist (P a') (P b') = 0 := by rw [heq, dist_self]
  have h7 : dist (P a) (P a') = dist (P a') (P a) := dist_comm _ _
  linarith

lemma exists_minimal_good {P : ℝ → X} (hP : Continuous P) :
    ∃ C, Minimal (fun C => C ∈ {C | Good P C}) C := by
  apply zorn_superset
  intro c hc hch
  rcases c.eq_empty_or_nonempty with h | h
  · exact ⟨Icc 0 1, good_Icc P, by simp [h]⟩
  · exact ⟨⋂₀ c, good_sInter hP hc hch h, fun s hs => sInter_subset_of_mem hs⟩

lemma noLoop {P : ℝ → X} {C : Set ℝ} (hmin : Minimal (fun C => C ∈ {C | Good P C}) C)
    {a b : ℝ} (ha : a ∈ C) (hb : b ∈ C) (hab : a < b) (hP : P a = P b) :
    ∀ z ∈ C, z ≤ a ∨ b ≤ z := by
  have hC : Good P C := hmin.1
  obtain ⟨hsub, hcl, h0, h1, hgap⟩ := hC
  have hgood : Good P (C \ Ioo a b) := by
    refine ⟨sdiff_subset.trans hsub, hcl.sdiff isOpen_Ioo, ⟨h0, fun h => ?_⟩, ⟨h1, fun h => ?_⟩, ?_⟩
    · linarith [h.1, (hsub ha).1]
    · linarith [h.2, (hsub hb).2]
    intro a1 ha1 b1 hb1 hab1 hgap1
    by_cases hall : ∀ z ∈ C, z ≤ a1 ∨ b1 ≤ z
    · exact hgap a1 ha1.1 b1 hb1.1 hab1 hall
    push_neg at hall
    obtain ⟨z, hz, hz1, hz2⟩ := hall
    have hzab : z ∈ Ioo a b := by
      by_contra hn
      rcases hgap1 z ⟨hz, hn⟩ with h | h <;> linarith
    have haa : a ≤ a1 := by
      rcases hgap1 a ⟨ha, fun h => lt_irrefl a h.1⟩ with h | h
      · exact h
      · linarith [hzab.1]
    have hbb : b1 ≤ b := by
      rcases hgap1 b ⟨hb, fun h => lt_irrefl b h.2⟩ with h | h
      · linarith [hzab.2]
      · exact h
    have ha1' : a1 = a := by
      by_contra hne
      exact ha1.2 ⟨lt_of_le_of_ne haa (Ne.symm hne), by linarith [hzab.2]⟩
    have hb1' : b1 = b := by
      by_contra hne
      exact hb1.2 ⟨by linarith [hzab.1], lt_of_le_of_ne hbb hne⟩
    rw [ha1', hb1']
    exact hP
  have key := hmin.2 hgood sdiff_subset
  intro z hz
  by_contra hn
  push_neg at hn
  exact (key hz).2 ⟨hn.1, hn.2⟩

/-- The last point of `C` at or below `s` (clamped at `0`). -/
noncomputable def rho (C : Set ℝ) (s : ℝ) : ℝ := sSup (C ∩ Iic (max s 0))

section rho

variable {P : ℝ → X} {C : Set ℝ}

lemma rho_ne (hC : Good P C) (s : ℝ) : (C ∩ Iic (max s 0)).Nonempty :=
  ⟨0, hC.2.2.1, show (0:ℝ) ≤ max s 0 from le_max_right s 0⟩

lemma rho_bdd (s : ℝ) : BddAbove (C ∩ Iic (max s 0)) := ⟨max s 0, fun _ hz => hz.2⟩

lemma rho_mem (hC : Good P C) (s : ℝ) : rho C s ∈ C ∩ Iic (max s 0) :=
  (hC.2.1.inter isClosed_Iic).csSup_mem (rho_ne hC s) (rho_bdd s)

lemma le_rho {s z : ℝ} (hz : z ∈ C) (hzs : z ≤ max s 0) : z ≤ rho C s :=
  le_csSup (rho_bdd s) ⟨hz, hzs⟩

lemma rho_mono (hC : Good P C) {s t : ℝ} (h : s ≤ t) : rho C s ≤ rho C t :=
  csSup_le_csSup (rho_bdd t) (rho_ne hC s)
    (inter_subset_inter_right _ (Iic_subset_Iic.2 (max_le_max h le_rfl)))

lemma rho_self (hC : Good P C) {s : ℝ} (hs : s ∈ C) : rho C s = s := by
  have h0 : 0 ≤ s := (hC.1 hs).1
  apply le_antisymm
  · have := (rho_mem hC s).2
    rwa [max_eq_left h0] at this
  · exact le_rho hs (le_max_left _ _)

lemma cont_Q (hP : Continuous P) (hC : Good P C) : Continuous (fun s => P (rho C s)) := by
  rw [Metric.continuous_iff]
  intro s0 ε hε
  have hright : ∃ δ > 0, ∀ s, s0 ≤ s → s < s0 + δ →
      dist (P (rho C s)) (P (rho C s0)) < ε := by
    obtain ⟨η, hη, hPη⟩ := Metric.continuous_iff.1 hP (rho C s0) ε hε
    by_cases hgap : ∃ δ > 0, ∀ z ∈ C, ¬ (max s0 0 < z ∧ z < max s0 0 + δ)
    · obtain ⟨δ, hδ, hz⟩ := hgap
      refine ⟨δ, hδ, fun s hs1 hs2 => ?_⟩
      have hms : max s 0 < max s0 0 + δ := by
        rcases le_total s 0 with h | h
        · rw [max_eq_right h]; linarith [le_max_right s0 0]
        · rw [max_eq_left h]; linarith [le_max_left s0 0]
      have : rho C s = rho C s0 := by
        unfold rho
        congr 1
        ext z
        simp only [mem_inter_iff, mem_Iic]
        constructor
        · rintro ⟨hzC, hzs⟩
          refine ⟨hzC, ?_⟩
          by_contra hlt
          exact hz z hzC ⟨not_le.mp hlt, by linarith⟩
        · rintro ⟨hzC, hzs⟩
          exact ⟨hzC, hzs.trans (max_le_max hs1 le_rfl)⟩
      rw [this, dist_self]
      exact hε
    · push_neg at hgap
      have hm : max s0 0 ∈ C := by
        apply hC.2.1.closure_subset
        rw [Metric.mem_closure_iff]
        intro δ hδ
        obtain ⟨z, hz, h1, h2⟩ := hgap δ hδ
        exact ⟨z, hz, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
      have hr0 : rho C s0 = max s0 0 := le_antisymm (rho_mem hC s0).2 (le_rho hm le_rfl)
      refine ⟨η, hη, fun s hs1 hs2 => hPη _ ?_⟩
      have h1 : rho C s0 ≤ rho C s := rho_mono hC hs1
      have h2 : rho C s ≤ max s 0 := (rho_mem hC s).2
      have h3 : max s 0 - max s0 0 ≤ s - s0 := by
        rcases le_total s 0 with h | h
        · rw [max_eq_right h, max_eq_right (hs1.trans h)]; linarith
        · rw [max_eq_left h]; linarith [le_max_left s0 0]
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  have hleft : ∃ δ > 0, ∀ s, s0 - δ < s → s ≤ s0 →
      dist (P (rho C s)) (P (rho C s0)) < ε := by
    by_cases hs0 : s0 ≤ 0
    · refine ⟨1, one_pos, fun s _ hs => ?_⟩
      have : rho C s = rho C s0 := by
        unfold rho
        rw [max_eq_right (hs.trans hs0), max_eq_right hs0]
      rw [this, dist_self]
      exact hε
    push_neg at hs0
    by_cases hs0C : s0 ∈ C
    · have hr0 : rho C s0 = s0 := rho_self hC hs0C
      have hLne : (C ∩ Iio s0).Nonempty := ⟨0, hC.2.2.1, hs0⟩
      have hLbdd : BddAbove (C ∩ Iio s0) := ⟨s0, fun z hz => hz.2.le⟩
      have hLle : sSup (C ∩ Iio s0) ≤ s0 := csSup_le hLne (fun z hz => hz.2.le)
      rcases lt_or_eq_of_le hLle with hLt | hLeq
      · set L := sSup (C ∩ Iio s0) with hL
        have hLC : L ∈ C :=
          hC.2.1.closure_subset (closure_mono inter_subset_left (csSup_mem_closure hLne hLbdd))
        have hL0 : 0 ≤ L := le_csSup hLbdd ⟨hC.2.2.1, hs0⟩
        have hPL : P L = P s0 := by
          apply hC.2.2.2.2 L hLC s0 hs0C hLt
          intro z hz
          by_cases hzs : z < s0
          · left; exact le_csSup hLbdd ⟨hz, hzs⟩
          · right; exact not_lt.mp hzs
        refine ⟨s0 - L, by linarith, fun s hs1 hs2 => ?_⟩
        rcases lt_or_eq_of_le hs2 with hlt | heq
        · have hs_pos : 0 ≤ s := by linarith
          have hrs : rho C s = L := by
            apply le_antisymm
            · have hm := rho_mem hC s
              rw [max_eq_left hs_pos] at hm
              exact le_csSup hLbdd ⟨hm.1, lt_of_le_of_lt hm.2 hlt⟩
            · exact le_rho hLC (by rw [max_eq_left hs_pos]; linarith)
          rw [hrs, hr0, hPL, dist_self]
          exact hε
        · rw [heq, dist_self]
          exact hε
      · obtain ⟨η, hη, hPη⟩ := Metric.continuous_iff.1 hP s0 ε hε
        obtain ⟨z, ⟨hzC, hzs0⟩, hzL⟩ := exists_lt_of_lt_csSup hLne (show s0 - η < sSup (C ∩ Iio s0) by
          rw [hLeq]; linarith)
        refine ⟨s0 - z, by linarith [mem_Iio.1 hzs0], fun s hs1 hs2 => ?_⟩
        have hz0 : 0 ≤ z := (hC.1 hzC).1
        have hs_pos : 0 ≤ s := by linarith
        have h1 : z ≤ rho C s := le_rho hzC (by rw [max_eq_left hs_pos]; linarith)
        have h2 : rho C s ≤ s := by
          have := (rho_mem hC s).2
          rwa [max_eq_left hs_pos] at this
        rw [hr0]
        apply hPη
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hC.2.1.isOpen_compl s0 hs0C
      refine ⟨min δ s0, lt_min hδ hs0, fun s hs1 hs2 => ?_⟩
      have hs_pos : 0 ≤ s := by linarith [min_le_right δ s0]
      have : rho C s = rho C s0 := by
        unfold rho
        rw [max_eq_left hs_pos, max_eq_left hs0.le]
        congr 1
        ext z
        simp only [mem_inter_iff, mem_Iic]
        constructor
        · rintro ⟨hzC, hzs⟩
          exact ⟨hzC, hzs.trans hs2⟩
        · rintro ⟨hzC, hzs⟩
          refine ⟨hzC, ?_⟩
          by_contra hlt
          push_neg at hlt
          exact hball (show z ∈ Metric.ball s0 δ by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [min_le_left δ s0]) hzC
      rw [this, dist_self]
      exact hε
  obtain ⟨δ1, hδ1, h1⟩ := hright
  obtain ⟨δ2, hδ2, h2⟩ := hleft
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s hs => ?_⟩
  rw [Real.dist_eq, abs_lt] at hs
  rcases le_total s0 s with h | h
  · exact h1 s h (by linarith [min_le_left δ1 δ2])
  · exact h2 s (by linarith [min_le_right δ1 δ2]) h

lemma propR (hmin : Minimal (fun C => C ∈ {C | Good P C}) C) {s t : ℝ} (hst : s < t)
    (heq : P (rho C s) = P (rho C t)) : ∀ u ∈ Icc s t, P (rho C u) = P (rho C s) := by
  have hC : Good P C := hmin.1
  intro u hu
  have h1 := rho_mono hC hu.1
  have h2 := rho_mono hC hu.2
  rcases lt_or_eq_of_le (rho_mono hC hst.le) with hlt | heq'
  · rcases noLoop hmin (rho_mem hC s).1 (rho_mem hC t).1 hlt heq (rho C u) (rho_mem hC u).1 with h | h
    · rw [le_antisymm h h1]
    · rw [le_antisymm h2 h, heq]
  · rw [le_antisymm (h2.trans heq'.symm.le) h1]

end rho

lemma arc_of_R (Q : ℝ → X) (hQ : Continuous Q)
    (hR : ∀ s t, s < t → Q s = Q t → ∀ u ∈ Icc s t, Q u = Q s) (h01 : Q 0 ≠ Q 1) :
    ∃ γ : unitInterval → X, Continuous γ ∧ Function.Injective γ ∧ γ 0 = Q 0 ∧ γ 1 = Q 1 ∧
      ∀ v, ∃ u ∈ Icc (0:ℝ) 1, γ v = Q u := by
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq unitInterval
  let f : ℕ → ℝ → ℝ → ℝ := fun k t v => min 1 (dist (Q (q k)) (Q (max t v)))
  let g : ℕ → ℝ → ℝ := fun k t => sInf (f k t '' Icc 0 1)
  have hf_cont : ∀ k, Continuous (fun p : ℝ × ℝ => f k p.1 p.2) := fun k =>
    continuous_const.min (continuous_const.dist (hQ.comp (continuous_fst.max continuous_snd)))
  have hf_nn : ∀ k t v, 0 ≤ f k t v := fun k t v => le_min zero_le_one dist_nonneg
  have hf_le : ∀ k t v, f k t v ≤ 1 := fun k t v => min_le_left _ _
  have hS_ne : ∀ k t, (f k t '' Icc 0 1).Nonempty := fun k t =>
    (nonempty_Icc.2 zero_le_one).image _
  have hS_bdd : ∀ k t, BddBelow (f k t '' Icc 0 1) := fun k t =>
    ⟨0, by rintro _ ⟨v, -, rfl⟩; exact hf_nn k t v⟩
  have hS_cpt : ∀ k t, IsCompact (f k t '' Icc 0 1) := fun k t =>
    isCompact_Icc.image ((hf_cont k).comp (continuous_const.prodMk continuous_id))
  have hg_cont : ∀ k, Continuous (g k) := fun k => isCompact_Icc.continuous_sInf (hf_cont k)
  have hg_nn : ∀ k t, 0 ≤ g k t := fun k t =>
    le_csInf (hS_ne k t) (by rintro _ ⟨v, -, rfl⟩; exact hf_nn k t v)
  have hg_le : ∀ k t, g k t ≤ 1 := fun k t =>
    (csInf_le (hS_bdd k t) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩).trans (hf_le k t 0)
  have hg_zero : ∀ k t, g k t = 0 → ∃ v ∈ Icc (0:ℝ) 1, Q (max t v) = Q (q k) := by
    intro k t h
    obtain ⟨v, hv, hfv⟩ := (hS_cpt k t).sInf_mem (hS_ne k t)
    refine ⟨v, hv, ?_⟩
    have h0 : min 1 (dist (Q (q k)) (Q (max t v))) = 0 := hfv.trans h
    have hd : dist (Q (q k)) (Q (max t v)) = 0 := by
      rcases le_total 1 (dist (Q (q k)) (Q (max t v))) with h1 | h1
      · rw [min_eq_left h1] at h0
        exact absurd h0 one_ne_zero
      · rwa [min_eq_right h1] at h0
    exact (dist_eq_zero.1 hd).symm
  have hg_at : ∀ k t, ∀ v ∈ Icc (0:ℝ) 1, Q (max t v) = Q (q k) → g k t = 0 := by
    intro k t v hv he
    apply le_antisymm _ (hg_nn k t)
    refine (csInf_le (hS_bdd k t) ⟨v, hv, rfl⟩).trans (le_of_eq ?_)
    show min 1 (dist (Q (q k)) (Q (max t v))) = 0
    rw [he, dist_self, min_eq_right zero_le_one]
  have hg_mono : ∀ k, ∀ s t, s ≤ t → t ≤ 1 → g k s ≤ g k t := by
    intro k s t hst ht1
    apply csInf_le_csInf (hS_bdd k s) (hS_ne k t)
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨max t v, ⟨le_trans hv.1 (le_max_right _ _), max_le ht1 hv.2⟩, ?_⟩
    show min 1 (dist (Q (q k)) (Q (max s (max t v)))) = min 1 (dist (Q (q k)) (Q (max t v)))
    rw [max_eq_right (le_trans hst (le_max_left t v))]
  have hg_const : ∀ k, ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → (∀ u ∈ Icc s t, Q u = Q t) →
      g k t ≤ g k s := by
    intro k s t hs0 hst ht1 hc
    apply csInf_le_csInf (hS_bdd k t) (hS_ne k s)
    rintro _ ⟨v, hv, rfl⟩
    by_cases h : t ≤ max s v
    · refine ⟨max s v, ⟨le_trans hv.1 (le_max_right _ _), max_le (hst.trans ht1) hv.2⟩, ?_⟩
      show min 1 (dist (Q (q k)) (Q (max t (max s v)))) = min 1 (dist (Q (q k)) (Q (max s v)))
      rw [max_eq_right h]
    · push_neg at h
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have h1 : Q (max s v) = Q t := hc _ ⟨le_max_left _ _, h.le⟩
      show min 1 (dist (Q (q k)) (Q (max t 0))) = min 1 (dist (Q (q k)) (Q (max s v)))
      rw [max_eq_left (hs0.trans hst), h1]
  let F : ℝ → ℝ := fun t => ∑' k, (1/2:ℝ)^k * g k t
  have hterm_nn : ∀ k t, 0 ≤ (1/2:ℝ)^k * g k t := fun k t =>
    mul_nonneg (by positivity) (hg_nn k t)
  have hterm_le : ∀ k t, (1/2:ℝ)^k * g k t ≤ (1/2:ℝ)^k := fun k t =>
    mul_le_of_le_one_right (by positivity) (hg_le k t)
  have hsum : ∀ t, Summable (fun k => (1/2:ℝ)^k * g k t) := fun t =>
    Summable.of_nonneg_of_le (fun k => hterm_nn k t) (fun k => hterm_le k t) summable_geometric_two
  have hF_cont : Continuous F := continuous_tsum (fun k => continuous_const.mul (hg_cont k))
    summable_geometric_two (fun k t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hterm_nn k t)]
      exact hterm_le k t)
  have hF_mono : ∀ s t, s ≤ t → t ≤ 1 → F s ≤ F t := fun s t hst ht1 =>
    Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (hg_mono k s t hst ht1)
      (by positivity)) (hsum s) (hsum t)
  have hF_strict : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → Q s ≠ Q t → F s < F t := by
    intro s t hs0 hst ht1 hne
    have hnot : Q s ∉ Q '' Icc t 1 := by
      rintro ⟨u, hu, hQu⟩
      exact hne (hR s u (lt_of_lt_of_le hst hu.1) hQu.symm t ⟨hst.le, hu.1⟩).symm
    have hU : IsOpen {r : ℝ | Q r ∉ Q '' Icc t 1} :=
      ((isCompact_Icc.image hQ).isClosed.isOpen_compl).preimage hQ
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU s hnot
    obtain ⟨m, hsm, hmt, hmδ⟩ : ∃ m, s < m ∧ m ≤ t ∧ m ≤ s + δ :=
      ⟨min (s + δ) t, lt_min (by linarith) hst, min_le_right _ _, min_le_left _ _⟩
    have hV : IsOpen {r : unitInterval | s < (r:ℝ) ∧ (r:ℝ) < m} :=
      (isOpen_Ioo (a := s) (b := m)).preimage continuous_subtype_val
    have hVne : ({r : unitInterval | s < (r:ℝ) ∧ (r:ℝ) < m}).Nonempty := by
      refine ⟨⟨(s + m) / 2, ⟨by linarith, by linarith⟩⟩, ?_⟩
      show s < (s + m) / 2 ∧ (s + m) / 2 < m
      constructor <;> linarith
    obtain ⟨k, hk1, hk2⟩ := hq.exists_mem_open hV hVne
    have hgs : g k s = 0 := hg_at k s (q k) (q k).2 (by rw [max_eq_right hk1.le])
    have hgt : 0 < g k t := by
      rcases lt_or_eq_of_le (hg_nn k t) with h | h
      · exact h
      · obtain ⟨v, hv, hQv⟩ := hg_zero k t h.symm
        exfalso
        have hmem : (q k : ℝ) ∈ Metric.ball s δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith
        exact hball hmem ⟨max t v, ⟨le_max_left _ _, max_le ht1 hv.2⟩, hQv⟩
    exact Summable.tsum_lt_tsum (i := k)
      (fun j => mul_le_mul_of_nonneg_left (hg_mono j s t hst.le ht1) (by positivity))
      (by rw [hgs, mul_zero]; exact mul_pos (by positivity) hgt) (hsum s) (hsum t)
  have hF_eq : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → Q s = Q t → F s = F t := by
    intro s t hs0 hst ht1 he
    rcases lt_or_eq_of_le hst with hlt | rfl
    · have hc : ∀ u ∈ Icc s t, Q u = Q t := fun u hu => (hR s t hlt he u hu).trans he
      have hk : ∀ k, g k s = g k t := fun k =>
        le_antisymm (hg_mono k s t hst ht1) (hg_const k s t hs0 hst ht1 hc)
      show (∑' k, (1/2:ℝ)^k * g k s) = ∑' k, (1/2:ℝ)^k * g k t
      simp only [hk]
    · rfl
  have hF01 : F 0 < F 1 := hF_strict 0 1 le_rfl zero_lt_one le_rfl h01
  have hd : 0 < F 1 - F 0 := sub_pos.2 hF01
  have hFI : ∀ t : unitInterval, F 0 ≤ F t ∧ F t ≤ F 1 := fun t =>
    ⟨hF_mono 0 t t.2.1 t.2.2, hF_mono t 1 t.2.2 le_rfl⟩
  let Gh : unitInterval → unitInterval := fun t =>
    ⟨(F t - F 0) / (F 1 - F 0), div_nonneg (sub_nonneg.2 (hFI t).1) hd.le,
      (div_le_one hd).2 (by linarith [(hFI t).2])⟩
  have hGh_cont : Continuous Gh :=
    Continuous.subtype_mk (((hF_cont.comp continuous_subtype_val).sub continuous_const).div_const _) _
  have hGh_key : ∀ s t : unitInterval, Gh s = Gh t ↔ Q s = Q t := by
    intro s t
    have hiff : Gh s = Gh t ↔ F s = F t := by
      rw [Subtype.ext_iff]
      show (F s - F 0) / (F 1 - F 0) = (F t - F 0) / (F 1 - F 0) ↔ F s = F t
      rw [div_left_inj' hd.ne']
      constructor <;> intro h <;> linarith
    rw [hiff]
    constructor
    · intro hFe
      by_contra hne
      rcases lt_trichotomy (s:ℝ) t with h | h | h
      · exact absurd hFe (hF_strict s t s.2.1 h t.2.2 hne).ne
      · exact hne (by rw [h])
      · exact absurd hFe (hF_strict t s t.2.1 h s.2.2 (Ne.symm hne)).ne'
    · intro he
      rcases le_total (s:ℝ) t with h | h
      · exact hF_eq s t s.2.1 h t.2.2 he
      · exact (hF_eq t s t.2.1 h s.2.2 he.symm).symm
  have hGh_surj : Function.Surjective Gh := by
    intro v
    have hv1 : 0 ≤ (v:ℝ) * (F 1 - F 0) := mul_nonneg v.2.1 hd.le
    have hv2 : 0 ≤ (1 - (v:ℝ)) * (F 1 - F 0) := mul_nonneg (sub_nonneg.2 v.2.2) hd.le
    have hv : F 0 + v * (F 1 - F 0) ∈ Icc (F 0) (F 1) := ⟨by linarith, by linarith⟩
    obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc zero_le_one hF_cont.continuousOn hv
    refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
    show (F t - F 0) / (F 1 - F 0) = v
    rw [hFt, show F 0 + (v:ℝ) * (F 1 - F 0) - F 0 = v * (F 1 - F 0) by ring, mul_div_assoc,
      div_self hd.ne', mul_one]
  let σ := Function.surjInv hGh_surj
  have hσ : ∀ v, Gh (σ v) = v := Function.surjInv_eq hGh_surj
  refine ⟨fun v => Q (σ v), ?_, ?_, ?_, ?_, fun v => ⟨σ v, (σ v).2, rfl⟩⟩
  · have hq' := (hGh_cont.isClosedMap).isQuotientMap hGh_cont hGh_surj
    rw [hq'.continuous_iff]
    have : (fun v => Q (σ v)) ∘ Gh = fun u : unitInterval => Q u := by
      funext u
      exact (hGh_key _ _).1 (hσ (Gh u))
    rw [this]
    exact hQ.comp continuous_subtype_val
  · intro v w h
    have := (hGh_key (σ v) (σ w)).2 h
    rwa [hσ, hσ] at this
  · have h0 : Gh 0 = 0 := Subtype.ext (by
      show (F 0 - F 0) / (F 1 - F 0) = 0
      rw [sub_self, zero_div])
    exact (hGh_key (σ 0) 0).1 (by rw [hσ, h0])
  · have h1 : Gh 1 = 1 := Subtype.ext (by
      show (F 1 - F 0) / (F 1 - F 0) = 1
      exact div_self hd.ne')
    exact (hGh_key (σ 1) 1).1 (by rw [hσ, h1])

theorem arc_extraction {x y : X} (hxy : x ≠ y) (p : Path x y) :
    ∃ γ : Path x y, Function.Injective γ ∧ range γ ⊆ range p := by
  have hP : Continuous p.extend := p.continuous_extend
  obtain ⟨C, hmin⟩ := exists_minimal_good hP
  have hC : Good p.extend C := hmin.1
  have hQ : Continuous (fun s => p.extend (rho C s)) := cont_Q hP hC
  have hQ0 : p.extend (rho C 0) = x := by rw [rho_self hC hC.2.2.1]; exact p.extend_zero
  have hQ1 : p.extend (rho C 1) = y := by rw [rho_self hC hC.2.2.2.1]; exact p.extend_one
  obtain ⟨γ, hγc, hγi, hγ0, hγ1, hγr⟩ := arc_of_R (fun s => p.extend (rho C s)) hQ
    (fun s t hst h => propR hmin hst h) (by rw [hQ0, hQ1]; exact hxy)
  let γp : Path x y := ⟨⟨γ, hγc⟩, hγ0.trans hQ0, hγ1.trans hQ1⟩
  refine ⟨γp, hγi, ?_⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨u, -, hv⟩ := hγr v
  rw [← p.extend_range]
  exact ⟨rho C u, hv.symm⟩

end ArcExtract

theorem OMA.solution : OMA.R_burdzy_brownian_trace_arcs_finite_intersection_R1.H3 := by
  intro x y hxy p
  exact ArcExtract.arc_extraction hxy p
