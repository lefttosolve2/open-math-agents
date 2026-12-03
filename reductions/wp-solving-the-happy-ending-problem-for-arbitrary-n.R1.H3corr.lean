import Mathlib

open scoped Classical Finset
open Finset Set Convex

namespace Sub4eC1

abbrev Plane := Fin 2 -> ℝ

noncomputable def pa : Plane := fun _ => 0
noncomputable def pb : Plane := Fin.cases (1 : ℝ) fun _ => 0
noncomputable def pc : Plane := Fin.cases (0 : ℝ) fun _ => 1

lemma pa0 : pa 0 = (0 : ℝ) := rfl
lemma pa1 : pa 1 = (0 : ℝ) := rfl
lemma pb0 : pb 0 = (1 : ℝ) := rfl
lemma pb1 : pb 1 = (0 : ℝ) := rfl
lemma pc0 : pc 0 = (0 : ℝ) := rfl
lemma pc1 : pc 1 = (1 : ℝ) := rfl

lemma plane_ext (p q : Plane)
    (h0 : p (0 : Fin 2) = q (0 : Fin 2)) (h1 : p (1 : Fin 2) = q (1 : Fin 2)) : p = q := by
  refine funext fun i => ?_
  fin_cases i
  · exact h0
  · exact h1

lemma ne_of_coord (p q : Plane) (i : Fin 2) (h : p i ≠ q i) : p ≠ q :=
  fun hpq => h (congrFun hpq i)
lemma pa_ne_pb : pa ≠ pb := ne_of_coord pa pb 0 (by norm_num : (0 : ℝ) ≠ 1)
lemma pa_ne_pc : pa ≠ pc := ne_of_coord pa pc 1 (by norm_num : (0 : ℝ) ≠ 1)
lemma pb_ne_pc : pb ≠ pc := ne_of_coord pb pc 0 (by norm_num : (1 : ℝ) ≠ 0)

lemma memF_pa : pa ∈ ({pa, pb, pc} : Finset Plane) :=
  Finset.mem_insert.mpr (Or.inl rfl)
lemma memF_pb : pb ∈ ({pa, pb, pc} : Finset Plane) :=
  Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))
lemma memF_pc : pc ∈ ({pa, pb, pc} : Finset Plane) :=
  Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))))
lemma notMem_singleton (x a : Plane) (h : x ≠ a) : x ∉ ({a} : Finset Plane) :=
  fun hm => h (Finset.mem_singleton.mp hm)
lemma notMem_pair (x a b : Plane) (ha : x ≠ a) (hb : x ≠ b) :
    x ∉ ({a, b} : Finset Plane) := by
  intro hx
  exact (Finset.mem_insert.mp hx).elim (fun e => ha e)
    fun h2 => hb (Finset.mem_singleton.mp h2)

-- Évaluations de sommes sur le triple
lemma sum_triple_eval (l : Plane -> ℝ) :
    (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z) = l pa + l pb + l pc := by
  show (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z) = _
  rw [Finset.sum_insert (notMem_pair pa pb pc pa_ne_pb pa_ne_pc),
    Finset.sum_insert (notMem_singleton pb pc pb_ne_pc), Finset.sum_singleton]
  abel

lemma sum_triple_smul (l : Plane -> ℝ) :
    (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z • z) = l pa • pa + l pb • pb + l pc • pc := by
  show (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z • z) = _
  rw [Finset.sum_insert (notMem_pair pa pb pc pa_ne_pb pa_ne_pc),
    Finset.sum_insert (notMem_singleton pb pc pb_ne_pc), Finset.sum_singleton]
  abel

lemma cadd (f g : Plane) (i : Fin 2) : (f + g) i = f i + g i := Pi.add_apply f g i
lemma csmul (a : ℝ) (p : Plane) (i : Fin 2) : (a • p) i = a * p i := Pi.smul_apply a p i

-- Poids convexes extraits de hull(triple). Binder hull au patron h3corr
-- ((... : Finset Plane) : Set Plane) : forme coercée ↑ compatible
-- Finset.mem_convexHull' (qui produit convexHull ℝ s sur Finset s).
lemma mem_triple_weights (q : Plane)
    (hq : q ∈ convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane)) :
    ∃ l : Plane -> ℝ, (∀ z ∈ ({pa, pb, pc} : Finset Plane), 0 ≤ l z) ∧
      (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z) = 1 ∧
      (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z • z) = q := by
  exact Finset.mem_convexHull'.mp hq

-- Helpers : poids (0,0,1) ⟹ somme = sommet (coord-evalué)
lemma comb_eq_pc (l : Plane -> ℝ) (hA : l pa = 0) (hB : l pb = 0) (hC1 : l pc = 1) :
    (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z • z) = pc := by
  refine plane_ext ?_ pc ?_ ?_
  · rw [sum_triple_smul, hA, hB, hC1]
    rw [cadd, cadd, csmul, csmul, csmul, pa0, pb0, pc0]
    ring
  · rw [sum_triple_smul, hA, hB, hC1]
    rw [cadd, cadd, csmul, csmul, csmul, pa1, pb1, pc1]
    ring

lemma comb_eq_pb (l : Plane -> ℝ) (hA : l pa = 0) (hC : l pc = 0) (hB1 : l pb = 1) :
    (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z • z) = pb := by
  refine plane_ext ?_ pb ?_ ?_
  · rw [sum_triple_smul, hA, hC, hB1]
    rw [cadd, cadd, csmul, csmul, csmul, pa0, pb0, pc0]
    ring
  · rw [sum_triple_smul, hA, hC, hB1]
    rw [cadd, cadd, csmul, csmul, csmul, pa1, pb1, pc1]
    ring

lemma comb_eq_pa (l : Plane -> ℝ) (hB : l pb = 0) (hC : l pc = 0) (hA1 : l pa = 1) :
    (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z • z) = pa := by
  refine plane_ext ?_ pa ?_ ?_
  · rw [sum_triple_smul, hB, hC, hA1]
    rw [cadd, cadd, csmul, csmul, csmul, pa0, pb0, pc0]
    ring
  · rw [sum_triple_smul, hB, hC, hA1]
    rw [cadd, cadd, csmul, csmul, csmul, pa1, pb1, pc1]
    ring

-- ============================================================
-- Cas strict : trois poids > 0
-- ============================================================

theorem openSegment_of_strict (q : Plane) (l : Plane -> ℝ)
    (hsum : (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z) = 1)
    (hsupp : ∀ z ∈ ({pa, pb, pc} : Finset Plane), 0 ≤ l z)
    (heq : (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z • z) = q)
    (ha : 0 < l pa) (hb : 0 < l pb) (hc : 0 < l pc) :
    ∃ (v : Plane) (w : Plane), v ∈ (({pa, pb, pc} : Finset Plane) : Set Plane) ∧
      w ∈ convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane) ∧ v ≠ q ∧
      q ∈ openSegment ℝ v w := by
  have hs : 0 < l pb + l pc := by linarith
  have hden : l pb + l pc ≠ 0 := ne_of_gt hs
  set w := (l pb / (l pb + l pc)) • pb + (l pc / (l pb + l pc)) • pc with hwd
  have hwseg : w ∈ segment ℝ pb pc := by
    exact ⟨l pb / (l pb + l pc), l pc / (l pb + l pc), by positivity, by positivity,
      by field_simp [hden], rfl⟩
  have hwsub : segment ℝ pb pc ⊆
      convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane) := by
    refine Convex.segment_subset (convex_convexHull ℝ _) ?_ ?_
    · exact subset_convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane)
        (Finset.mem_coe.mpr memF_pb)
    · exact subset_convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane)
        (Finset.mem_coe.mpr memF_pc)
  have hwmem : w ∈ convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane) := hwsub hwseg
  have hvmem : pa ∈ (({pa, pb, pc} : Finset Plane) : Set Plane) :=
    Finset.mem_coe.mpr memF_pa
  have hq1 : q 1 = l pc := by
    have h := congrFun heq (1 : Fin 2)
    rw [sum_triple_smul, cadd, cadd, csmul, csmul, csmul, pa1, pb1, pc1] at h
    linarith
  have hvne : pa ≠ q := by
    intro hv
    have hq1z : q 1 = (0 : ℝ) := by
      rw [← hv, pa1]
    linarith [hq1z, hq1, hc]
  have hsum2 : l pa + (l pb + l pc) = 1 := by
    have := sum_triple_eval l
    linarith
  have hwlast : (l pb + l pc) • w = l pb • pb + l pc • pc := by
    rw [hwd, smul_add, smul_smul, smul_smul,
      show (l pb + l pc) * (l pb / (l pb + l pc)) = l pb by field_simp [hden],
      show (l pb + l pc) * (l pc / (l pb + l pc)) = l pc by field_simp [hden]]
  have hqeq : l pa • pa + (l pb + l pc) • w = q := by
    show l pa • pa + (l pb + l pc) • w = q
    have h := heq
    rw [sum_triple_smul] at h
    rw [← h, hwlast]
    abel
  have hopen : q ∈ openSegment ℝ pa w := by
    show ∃ a b, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • pa + b • w = q
    exact ⟨l pa, l pb + l pc, ha, hs, hsum2, hqeq⟩
  exact ⟨pa, w, hvmem, hwmem, hvne, hopen⟩

-- ============================================================
-- Cas pairés : un poids nul, deux poids > 0
-- ============================================================

theorem openSegment_of_pair_bc (q : Plane) (l : Plane -> ℝ)
    (hsum : (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z) = 1)
    (heq : (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z • z) = q)
    (hla : l pa = 0) (hb : 0 < l pb) (hc : 0 < l pc) :
    ∃ (v : Plane) (w : Plane), v ∈ (({pa, pb, pc} : Finset Plane) : Set Plane) ∧
      w ∈ convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane) ∧ v ≠ q ∧
      q ∈ openSegment ℝ v w := by
  have hsum2 : l pb + l pc = 1 := by
    have := sum_triple_eval l
    linarith
  have hqeq : l pb • pb + l pc • pc = q := by
    show l pb • pb + l pc • pc = q
    rw [← heq, sum_triple_smul]
    rw [show l pa • pa + l pb • pb + l pc • pc = (0 : ℝ) • pa + l pb • pb + l pc • pc
      from congrArg (fun t => t • pa + l pb • pb + l pc • pc) hla]
    rw [show (0 : ℝ) • pa = 0 from zero_smul ℝ pa,
      show (0 : Plane) + l pb • pb = l pb • pb from zero_add _]
  have hpbne : pb ≠ q := by
    intro h
    subst h
    -- après subst : hqeq : l pb • pb + l pc • pc = pb ; coord 1 : l pc = 0
    have h1 : l pb * 0 + l pc * 1 = 0 := by
      have := congrFun hqeq (1 : Fin 2)
      rwa [cadd, csmul, csmul, pb1, pc1] at this
    have : l pc = 0 := by linarith
    linarith [this, hc]
  have hv1 : pb ∈ (({pa, pb, pc} : Finset Plane) : Set Plane) :=
    Finset.mem_coe.mpr memF_pb
  have hv2 : pc ∈ convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane) :=
    subset_convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane)
      (Finset.mem_coe.mpr memF_pc)
  have hopen : q ∈ openSegment ℝ pb pc := by
    show ∃ a b, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • pb + b • pc = q
    exact ⟨l pb, l pc, hb, hc, hsum2, hqeq⟩
  exact ⟨pb, pc, hv1, hv2, hpbne, hopen⟩

theorem openSegment_of_pair_ac (q : Plane) (l : Plane -> ℝ)
    (hsum : (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z) = 1)
    (heq : (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z • z) = q)
    (hlb : l pb = 0) (ha : 0 < l pa) (hc : 0 < l pc) :
    ∃ (v : Plane) (w : Plane), v ∈ (({pa, pb, pc} : Finset Plane) : Set Plane) ∧
      w ∈ convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane) ∧ v ≠ q ∧
      q ∈ openSegment ℝ v w := by
  have hsum2 : l pa + l pc = 1 := by
    have := sum_triple_eval l
    linarith
  have hqeq : l pa • pa + l pc • pc = q := by
    rw [← heq, sum_triple_smul, hlb]
    simp only [zero_smul, add_zero]
  have hpane : pa ≠ q := by
    intro h
    subst h
    have h1 : l pa * 0 + l pc * 1 = 0 := by
      have := congrFun hqeq (1 : Fin 2)
      rwa [cadd, csmul, csmul, pa1, pc1] at this
    have : l pc = 0 := by linarith
    linarith [this, hc]
  have hv1 : pa ∈ (({pa, pb, pc} : Finset Plane) : Set Plane) :=
    Finset.mem_coe.mpr memF_pa
  have hv2 : pc ∈ convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane) :=
    subset_convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane)
      (Finset.mem_coe.mpr memF_pc)
  have hopen : q ∈ openSegment ℝ pa pc := by
    show ∃ a b, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • pa + b • pc = q
    exact ⟨l pa, l pc, ha, hc, hsum2, hqeq⟩
  exact ⟨pa, pc, hv1, hv2, hpane, hopen⟩

theorem openSegment_of_pair_ab (q : Plane) (l : Plane -> ℝ)
    (hsum : (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z) = 1)
    (heq : (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z • z) = q)
    (hlc : l pc = 0) (ha : 0 < l pa) (hb : 0 < l pb) :
    ∃ (v : Plane) (w : Plane), v ∈ (({pa, pb, pc} : Finset Plane) : Set Plane) ∧
      w ∈ convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane) ∧ v ≠ q ∧
      q ∈ openSegment ℝ v w := by
  have hsum2 : l pa + l pb = 1 := by
    have := sum_triple_eval l
    linarith
  have hqeq : l pa • pa + l pb • pb = q := by
    rw [← heq, sum_triple_smul, hlc]
    simp only [zero_smul, add_zero]
  have hpane : pa ≠ q := by
    intro h
    subst h
    have h1 : l pa * 0 + l pb * 1 = 0 := by
      have := congrFun hqeq (0 : Fin 2)
      rwa [cadd, csmul, csmul, pa0, pb0] at this
    have : l pb = 0 := by linarith
    linarith [this, hb]
  have hv1 : pa ∈ (({pa, pb, pc} : Finset Plane) : Set Plane) :=
    Finset.mem_coe.mpr memF_pa
  have hv2 : pb ∈ convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane) :=
    subset_convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane)
      (Finset.mem_coe.mpr memF_pb)
  have hopen : q ∈ openSegment ℝ pa pb := by
    show ∃ a b, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • pa + b • pb = q
    exact ⟨l pa, l pb, ha, hb, hsum2, hqeq⟩
  exact ⟨pa, pb, hv1, hv2, hpane, hopen⟩

-- ============================================================
-- Cas général : q ∈ hull(triple) \ triple ⟹ openSegment(v, w)
-- ============================================================

theorem openSegment_exists_of_absorbed (q : Plane)
    (hq : q ∈ convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane))
    (hqnot : q ∉ ({pa, pb, pc} : Finset Plane)) :
    ∃ (v : Plane) (w : Plane), v ∈ (({pa, pb, pc} : Finset Plane) : Set Plane) ∧
      w ∈ convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane) ∧ v ≠ q ∧
      q ∈ openSegment ℝ v w := by
  obtain ⟨l, h0supp, h0sum, h0eq⟩ := mem_triple_weights q hq
  have hsum0 : l pa + l pb + l pc = 1 := by
    have h1 := sum_triple_eval l
    linarith [h0sum, h1]
  by_cases hA : l pa = 0
  · by_cases hB : l pb = 0
    · -- pa = pb = 0 ⟹ l pc = 1 ⟹ q = pc ⟹ contradiction
      have hpc1 : l pc = 1 := by linarith [hsum0, hA, hB]
      have hqpc : q = pc := by
        have h := h0eq
        rw [comb_eq_pc l (by linarith [hA] : l pa = 0)
          (by linarith [hB] : l pb = 0) hpc1] at h
        exact h.symm
      refine absurd ?_ hqnot
      show q ∈ ({pa, pb, pc} : Finset Plane)
      rw [show q = pc from hqpc]
      exact memF_pc
    · -- pa nul ; pb > 0 ; pc ≠ 0 (si pc = 0 alors q = pb, contradiction)
      refine openSegment_of_pair_bc q l h0sum h0eq (by linarith [hA] : l pa = 0)
        (lt_of_le_of_ne (h0supp pb memF_pb) (Ne.symm hB))
        (lt_of_le_of_ne (h0supp pc memF_pc) ?_)
      intro hc0
      have hpc0 : l pc = 0 := by linarith [hc0]
      have hpb1 : l pb = 1 := by linarith [hsum0, hpc0, hA]
      have hqpb : q = pb := by
        have h := h0eq
        rw [comb_eq_pb l (by linarith [hA] : l pa = 0) hpc0 hpb1] at h
        exact h.symm
      exact hqnot (by rw [hqpb]; exact memF_pb)
  · by_cases hB : l pb = 0
    · -- pb nul ; pa > 0 ; pc ≠ 0 (si pc = 0 alors q = pa, contradiction)
      refine openSegment_of_pair_ac q l h0sum h0eq (by linarith [hB] : l pb = 0)
        (lt_of_le_of_ne (h0supp pa memF_pa) (Ne.symm hA))
        (lt_of_le_of_ne (h0supp pc memF_pc) ?_)
      intro hc0
      have hpc0 : l pc = 0 := by linarith [hc0]
      have hpa1' : l pa = 1 := by linarith [hsum0, hB, hpc0]
      have hqpa : q = pa := by
        have h := h0eq
        rw [comb_eq_pa l (by linarith [hB] : l pb = 0) hpc0 hpa1'] at h
        exact h.symm
      exact hqnot (by rw [hqpa]; exact memF_pa)
    · by_cases hC : l pc = 0
      · -- pc nul ; pa > 0, pb > 0
        refine openSegment_of_pair_ab q l h0sum h0eq (by linarith [hC] : l pc = 0)
          (lt_of_le_of_ne (h0supp pa memF_pa) (Ne.symm hA))
          (lt_of_le_of_ne (h0supp pb memF_pb) (Ne.symm hB))
      · -- trois poids > 0
        exact openSegment_of_strict q l h0sum h0supp h0eq
          (lt_of_le_of_ne (h0supp pa memF_pa) (Ne.symm hA))
          (lt_of_le_of_ne (h0supp pb memF_pb) (Ne.symm hB))
          (lt_of_le_of_ne (h0supp pc memF_pc) (Ne.symm hC))

-- ============================================================
-- hull_pair_decomp : forme « poids ≥ 2 stricts »
-- ============================================================

theorem hull_pair_decomp (q : Plane)
    (hq : q ∈ convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane))
    (hqnot : q ∉ ({pa, pb, pc} : Finset Plane)) :
    ∃ (l : Plane -> ℝ), (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z) = 1 ∧
      (∀ z ∈ ({pa, pb, pc} : Finset Plane), 0 ≤ l z) ∧
      (∑ z ∈ ({pa, pb, pc} : Finset Plane), l z • z) = q ∧
      ((0 < l pa ∧ 0 < l pb) ∨ (0 < l pa ∧ 0 < l pc) ∨ (0 < l pb ∧ 0 < l pc)) := by
  obtain ⟨l, h0supp, h0sum, h0eq⟩ := mem_triple_weights q hq
  refine ⟨l, h0sum, h0supp, h0eq, ?_⟩
  have hsum0 : l pa + l pb + l pc = 1 := by
    have h1 := sum_triple_eval l
    linarith [h0sum, h1]
  by_cases hA : l pa = 0
  · by_cases hB : l pb = 0
    · -- pa = pb = 0 ⟹ l pc = 1 ⟹ q = pc : contredit hqnot
      have hpc1 : l pc = 1 := by linarith [hsum0, hA, hB]
      have hqpc : q = pc := by
        have h := h0eq
        rw [comb_eq_pc l (by linarith [hA] : l pa = 0)
          (by linarith [hB] : l pb = 0) hpc1] at h
        exact h.symm
      exfalso
      exact hqnot (by rw [hqpc]; exact memF_pc)
    · by_cases hC : l pc = 0
      · -- pa = pc = 0 ⟹ l pb = 1 ⟹ q = pb : contredit hqnot
        have hpb1 : l pb = 1 := by linarith [hsum0, hA, hC]
        have hqpb : q = pb := by
          have h := h0eq
          rw [comb_eq_pb l (by linarith [hA] : l pa = 0)
            (by linarith [hC] : l pc = 0) hpb1] at h
          exact h.symm
        exfalso
        exact hqnot (by rw [hqpb]; exact memF_pb)
      · -- pa = 0, pb > 0, pc > 0
        right; right
        exact ⟨lt_of_le_of_ne (h0supp pb memF_pb) (Ne.symm hB),
          lt_of_le_of_ne (h0supp pc memF_pc) (Ne.symm hC)⟩
  · by_cases hB : l pb = 0
    · by_cases hC : l pc = 0
      · -- pb = pc = 0 ⟹ l pa = 1 ⟹ q = pa : contredit hqnot
        have hpa1 : l pa = 1 := by linarith [hsum0, hB, hC]
        have hqpa : q = pa := by
          have h := h0eq
          rw [comb_eq_pa l (by linarith [hB] : l pb = 0)
            (by linarith [hC] : l pc = 0) hpa1] at h
          exact h.symm
        exfalso
        exact hqnot (by rw [hqpa]; exact memF_pa)
      · -- pb = 0, pa > 0, pc > 0
        right; left
        exact ⟨lt_of_le_of_ne (h0supp pa memF_pa) (Ne.symm hA),
          lt_of_le_of_ne (h0supp pc memF_pc) (Ne.symm hC)⟩
    · by_cases hC : l pc = 0
      · -- pc = 0, pa > 0, pb > 0
        left
        exact ⟨lt_of_le_of_ne (h0supp pa memF_pa) (Ne.symm hA),
          lt_of_le_of_ne (h0supp pb memF_pb) (Ne.symm hB)⟩
      · -- trois poids > 0
        left
        exact ⟨lt_of_le_of_ne (h0supp pa memF_pa) (Ne.symm hA),
          lt_of_le_of_ne (h0supp pb memF_pb) (Ne.symm hB)⟩

-- ============================================================
-- C1_kernel : assemblage complet
-- ============================================================

lemma not_hull_sommet_of_openSegment (s : Finset Plane) (p x y : Plane)
    (hx : x ∈ convexHull ℝ ((s : Finset Plane) : Set Plane))
    (hy : y ∈ convexHull ℝ ((s : Finset Plane) : Set Plane))
    (hz : p ∈ openSegment ℝ x y) (hne : x ≠ p) :
    ¬ p ∈ (convexHull ℝ ((s : Finset Plane) : Set Plane)).extremePoints ℝ := by
  rintro h
  exact hne ((mem_extremePoints_iff_left.mp h).2 x hx y hy hz)

/-- C1 : énoncé exact (identique à sub4d_h3corr.lean). -/
def C1 : Prop :=
  ∀ (S : Finset Plane),
    (∀ x ∈ ({pa, pb, pc} : Finset Plane), x ∈ S) →
    (∀ q ∈ S \ ({pa, pb, pc} : Finset Plane),
      q ∈ convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane)) →
    ∀ (q : Plane), q ∈ S → q ∉ ({pa, pb, pc} : Finset Plane) →
      ¬ q ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set Plane))

theorem C1_kernel : C1 := by
  intro S htripleS habs q hqS hqnot
  have hqF : q ∈ S \ ({pa, pb, pc} : Finset Plane) :=
    Finset.mem_sdiff.mpr ⟨hqS, hqnot⟩
  have hqtri : q ∈ convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane) :=
    habs q hqF
  obtain ⟨v, w, hv, hw, hvne, hseg⟩ := openSegment_exists_of_absorbed q hqtri hqnot
  -- pincée : hull(S) = hull(triple)
  have cTriple : (({pa, pb, pc} : Finset Plane) : Set Plane) ⊆ (S : Set Plane) := by
    intro x hx
    exact Finset.mem_coe.mpr (htripleS x (Finset.mem_coe.mp hx))
  have hS_le : convexHull ℝ (S : Set Plane) ⊆
      convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane) := by
    refine convexHull_min ?_ (convex_convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane))
    intro x hx
    have hxF : x ∈ S := Finset.mem_coe.mp hx
    by_cases hxc : x ∈ ({pa, pb, pc} : Finset Plane)
    · exact subset_convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane)
        (Finset.mem_coe.mpr hxc)
    · exact habs x (Finset.mem_sdiff.mpr ⟨hxF, hxc⟩)
  have hS_eq : convexHull ℝ (S : Set Plane) =
      convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane) :=
    Set.Subset.antisymm hS_le (convexHull_mono cTriple)
  refine not_hull_sommet_of_openSegment S q v w ?_ ?_ hseg hvne
  · rw [hS_eq]
    exact subset_convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane)
      (Finset.mem_coe.mpr hv)
  · rw [hS_eq]
    exact hw

def hull_sommet (p : Plane) (s : Finset Plane) : Prop :=
  p ∈ Set.extremePoints ℝ (convexHull ℝ (s : Set Plane))

def Position_Convexe (N : ℕ) (s : Finset Plane) : Prop :=
  s.card = N ∧ ∀ p ∈ s, hull_sommet p s

/-- H3 corrigee, kernel-jugee SANS hypothese : C1_kernel clos dans ce fichier,
    pincee d'enveloppes convexes (hull(T) = hull(S) = hull(triple) quand
    triple ⊆ T ⊆ S) ⟹ aucun T de taille ≥ 4 contenant le triple n'est en
    position convexe. -/
theorem h3_corrected
    (S : Finset Plane) (htripleS : ∀ x ∈ ({pa, pb, pc} : Finset Plane), x ∈ S)
    (habs : ∀ q ∈ S \ ({pa, pb, pc} : Finset Plane),
      q ∈ convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane))
    (T : Finset Plane) (hTS : T ⊆ S)
    (hTsub : ({pa, pb, pc} : Finset Plane) ⊆ T) (hTcard : T.card ≥ 4) :
    ¬ Position_Convexe T.card T := by
  obtain ⟨q, hqT, hqnot⟩ : ∃ q ∈ T, q ∉ ({pa, pb, pc} : Finset Plane) := by
    by_contra h
    push_neg at h
    have hle : T.card ≤ ({pa, pb, pc} : Finset Plane).card :=
      Finset.card_le_card (fun x hx => h x hx)
    have h1 : ({pa, pb, pc} : Finset Plane).card ≤ ({pb, pc} : Finset Plane).card + 1 :=
      Finset.card_insert_le pa {pb, pc}
    have h2 : ({pb, pc} : Finset Plane).card ≤ ({pc} : Finset Plane).card + 1 :=
      Finset.card_insert_le pb {pc}
    have h4 : ({pc} : Finset Plane).card = 1 := Finset.card_singleton pc
    omega
  have hqF : q ∈ S := hTS hqT
  -- pincee : hull(T) ⊆ hull(S) ⊆ hull(triple) ⊆ hull(T)
  have cTS : (T : Set Plane) ⊆ (S : Set Plane) := by
    intro x hx; exact Finset.mem_coe.mpr (hTS (Finset.mem_coe.mp hx))
  have cSub : (({pa, pb, pc} : Finset Plane) : Set Plane) ⊆ (T : Set Plane) := by
    intro x hx; exact Finset.mem_coe.mpr (hTsub (Finset.mem_coe.mp hx))
  have cSubS : (({pa, pb, pc} : Finset Plane) : Set Plane) ⊆ (S : Set Plane) := by
    intro x hx; exact Finset.mem_coe.mpr (htripleS x (Finset.mem_coe.mp hx))
  have hS_le : convexHull ℝ (S : Set Plane) ⊆
      convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane) := by
    refine convexHull_min ?_ (convex_convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane))
    intro x hx
    have hxF : x ∈ S := Finset.mem_coe.mp hx
    by_cases hxc : x ∈ ({pa, pb, pc} : Finset Plane)
    · exact subset_convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane)
        (Finset.mem_coe.mpr hxc)
    · exact habs x (Finset.mem_sdiff.mpr ⟨hxF, hxc⟩)
  have hS_eq : convexHull ℝ (S : Set Plane) =
      convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane) :=
    Set.Subset.antisymm hS_le (convexHull_mono cSubS)
  have hT_eq : convexHull ℝ (T : Set Plane) =
      convexHull ℝ (({pa, pb, pc} : Finset Plane) : Set Plane) := by
    refine Set.Subset.antisymm ?_ (convexHull_mono cSub)
    intro x hx
    exact hS_le (convexHull_mono cTS hx)
  intro hPC
  obtain ⟨hcard, hpos⟩ := hPC
  have hpos' : q ∈ Set.extremePoints ℝ (convexHull ℝ (T : Set Plane)) := hpos q hqT
  rw [hT_eq] at hpos'
  refine C1_kernel S htripleS habs q hqF hqnot ?_
  rw [hS_eq]
  exact hpos'

end Sub4eC1
