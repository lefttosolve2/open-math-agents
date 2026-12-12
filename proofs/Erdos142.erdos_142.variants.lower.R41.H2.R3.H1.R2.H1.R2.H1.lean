import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R2_H1_R2

-- Credit: @NathanNT
open Finset Real
open scoped ENat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H2.R3.H1.lean#L161-L178 (via LTS Wiki)
private lemma apFree_translate {s : Set ℕ} {l : ℕ∞} (M : ℕ) (hs : s.IsAPOfLengthFree l) :
    {x | x + M ∈ s}.IsAPOfLengthFree l := by
  intro u hu hap
  obtain ⟨a, d, hcard, heq⟩ := hap
  apply hs ((fun x => x + M) '' u)
  · rintro _ ⟨x, hx, rfl⟩
    exact hu hx
  · refine ⟨a + M, d, ?_, ?_⟩
    · rw [← hcard]
      exact (add_left_injective M).injOn.encard_image
    · rw [heq]
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by ring⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n • d, ⟨n, hn, rfl⟩, by ring⟩

-- Maximize the normalized weight over all admissible sets at *all*
-- smaller lengths. Every translated interval slice competes in this
-- same finite maximization, even when the interval extends past M.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R2_H1_R2.H1 := by
  classical
  intro k N hN A hA hfree
  let valid := ((Icc 1 N) ×ˢ (Icc 1 N).powerset).filter
    (fun p => p.2 ⊆ Icc 1 p.1 ∧ (p.2 : Set ℕ).IsAPOfLengthFree k)
  have candidate (m : ℕ) (C : Finset ℕ) (hm : 0 < m) (hmN : m ≤ N)
      (hC : C ⊆ Icc 1 m) (hcf : (C : Set ℕ).IsAPOfLengthFree k) :
      (m,C) ∈ valid := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hm,hmN⟩,
      mem_powerset.mpr ?_⟩, hC, hcf⟩
    exact hC.trans (Icc_subset_Icc le_rfl hmN)
  let score := fun p : ℕ × Finset ℕ =>
    (p.2.card : ℝ) * log (p.1 : ℝ) ^ 3 / p.1
  have ha := candidate N A hN le_rfl hA hfree
  obtain ⟨⟨M,B⟩, hb, hmax⟩ := valid.exists_max_image score ⟨_,ha⟩
  obtain ⟨hmb,hB,hbf⟩ := mem_filter.mp hb
  obtain ⟨hM,hMN⟩ := mem_Icc.mp (mem_product.mp hmb).1
  have hM0 : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M from hM)
  refine ⟨M,hM,hMN,B,hB,hbf,?_,?_⟩
  · exact (div_le_div_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N) hM0).mp
      (hmax (N,A) ha)
  intro m hm hmM a
  let C := (Icc 1 m).filter fun x => x + a ∈ B
  have hc : (C : Set ℕ).IsAPOfLengthFree k := by
    intro t ht
    apply apFree_translate a hbf t
    intro x hx
    exact (mem_filter.mp (ht hx)).2
  have heq : C.image (fun x => x + a) = B ∩ Icc (a + 1) (a + m) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hy',hby⟩ := mem_filter.mp hy
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hy'
      exact mem_inter.mpr ⟨hby,mem_Icc.mpr (by omega)⟩
    · intro hx
      obtain ⟨hbx,hx'⟩ := mem_inter.mp hx
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hx'
      refine mem_image.mpr ⟨x-a, mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩, by omega⟩
      rwa [Nat.sub_add_cancel (by omega)]
  have he : (B ∩ Icc (a+1) (a+m)).card = C.card := by
    rw [← heq, card_image_of_injective _ (add_left_injective a)]
  rw [he]
  have hmp : 0 < m := by omega
  have hv := candidate m C hmp (hmM.le.trans hMN) (filter_subset _ _) hc
  exact (div_le_div_iff₀ (by exact_mod_cast hmp : (0 : ℝ) < m) hM0).mp
    (hmax (m,C) hv)
