import OMAStatements.S_arxiv_2611_19679
import Mathlib

open OMA.S_arxiv_2611_19679

lemma OMA.aux_ttc_2611 (Z : Prediction) (T s : ℝ) (x : State) (c : ℝ)
    (h : firstContact Z T s x c) : ttc Z T s x = c - s := by
  unfold ttc
  congr 1
  obtain ⟨⟨⟨hc1, hc2⟩, hlb⟩, hcT, hneg⟩ := h
  apply IsLeast.csInf_eq
  refine ⟨Set.mem_insert_of_mem _ ⟨hc1, hc2, hneg⟩, ?_⟩
  rintro r (hrT | ⟨hr1, hr2, -⟩)
  · rw [hrT]
    exact hcT.le
  · exact hlb ⟨hr1, hr2⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19679.main := by
  intro Z T hid hsemi hcont s x hdom k hk0 hk
  obtain ⟨hs0, hsT, hx1, c, hfc⟩ := hdom
  have httc := OMA.aux_ttc_2611 Z T s x c hfc
  rw [httc] at hk ⊢
  obtain ⟨⟨⟨⟨hsc, hcT'⟩, hc0⟩, hlb⟩, hcT, hneg⟩ := hfc
  have hsI : s ∈ Set.Icc 0 (T + 1) := ⟨hs0, by linarith⟩
  have hskI : s + k ∈ Set.Icc 0 (T + 1) := ⟨by linarith, by linarith⟩
  have heq : ∀ r ∈ Set.Icc (s + k) T, Z (s + k) (Z s x (s + k)) r = Z s x r := by
    intro r hr
    exact hsemi s hsI x (s + k) hskI r ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hfc' : firstContact Z T (s + k) (Z s x (s + k)) c := by
    unfold firstContact
    refine ⟨⟨⟨⟨by linarith, hcT'⟩, ?_⟩, ?_⟩, hcT, ?_⟩
    · rw [heq c ⟨by linarith, hcT'⟩]
      exact hc0
    · rintro r ⟨hr, hr0⟩
      rw [heq r hr] at hr0
      exact hlb ⟨⟨by linarith [hr.1], hr.2⟩, hr0⟩
    · rw [heq c ⟨by linarith, hcT'⟩]
      exact hneg
  have hpos : 0 < (Z s x (s + k)).1 := by
    by_contra hneg'
    push_neg at hneg'
    have hcont' : ContinuousOn (fun r => (Z s x r).1) (Set.Icc s (s + k)) :=
      (hcont s hsI x).mono (Set.Icc_subset_Icc hs0 (by linarith))
    have hmem : (0:ℝ) ∈ Set.Icc ((fun r => (Z s x r).1) (s + k))
        ((fun r => (Z s x r).1) s) := by
      refine ⟨hneg', ?_⟩
      show 0 ≤ (Z s x s).1
      rw [hid s hsI x]
      exact hx1.le
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' (by linarith : s ≤ s + k) hcont' hmem
    have hcr : c ≤ r := hlb ⟨⟨hr.1, by linarith [hr.2]⟩, hr0⟩
    linarith [hr.2]
  have hdom' : transversalDomain Z T (s + k) (Z s x (s + k)) := by
    unfold transversalDomain
    exact ⟨by linarith, by linarith, hpos, c, hfc'⟩
  refine ⟨hdom', ?_⟩
  rw [OMA.aux_ttc_2611 Z T (s + k) _ c hfc']
  ring
