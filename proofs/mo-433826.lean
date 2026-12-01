import OMAStatements.S_mo_433826
import Mathlib

open Set MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433826.main) := by
  rintro ⟨D, _, μ, h1, h2⟩
  set L : Set ℝ := {x | Liouville x} with hLdef
  have hL0 : volume L = 0 := volume_setOfPred_liouville
  have hLm : NullMeasurableSet L volume := NullMeasurableSet.of_null hL0
  obtain ⟨hD, hμ⟩ := h1 L hLm
  have hS : OMA.S_mo_433826.Small L := (h2 L).2 ⟨hD, by rw [hμ, hL0]⟩
  obtain ⟨a, b, t, hcov, -, hdisj, hsub⟩ := hS 1 one_pos
  let A : ℕ → Set ℝ := fun i => (fun x => x + t i) ⁻¹' L
  have hAG : ∀ i, IsGδ (A i) := fun i =>
    IsGδ.setOfPred_liouville.preimage (continuous_add_const (t i))
  have hAD : ∀ i, Dense (A i) := fun i => dense_liouville.preimage (isOpenMap_add_right (t i))
  let U : ℕ → Set ℝ := fun i => Ioo (a i - t i) (b i - t i)
  have hUo : ∀ i, IsOpen (U i) := fun i => isOpen_Ioo
  have hmem : ∀ i x, x ∈ U i → x ∈ A i → x ∈ OMA.S_mo_433826.piece L (a i) (b i) (t i) :=
    fun i x hx hA => ⟨Ioo_subset_Ico_self hx, hA⟩
  have hUd : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    by_contra hc
    rw [Set.not_disjoint_iff] at hc
    obtain ⟨y, hyi, hyj⟩ := hc
    have hd := Dense.inter_of_Gδ (hAG i) (hAG j) (hAD i) (hAD j)
    obtain ⟨x, ⟨hxi, hxj⟩, hxa, hxb⟩ :=
      hd.inter_open_nonempty (U i ∩ U j) ((hUo i).inter (hUo j)) ⟨y, hyi, hyj⟩
    exact Set.disjoint_left.1 (hdisj hij) (hmem i x hxi hxa) (hmem j x hxj hxb)
  have hUs : ∀ i, U i ⊆ Icc 0 1 := by
    intro i
    refine ((hAD i).open_subset_closure_inter (hUo i)).trans ?_
    refine (closure_mono ?_).trans (closure_Ico (zero_ne_one (α := ℝ))).subset
    rintro x ⟨hx, hA⟩
    exact hsub (Set.mem_iUnion.2 ⟨i, hmem i x hx hA⟩)
  have hvol : ∀ i, volume (Ico (a i) (b i)) = volume (U i) := by
    intro i
    simp only [U, Real.volume_Ico, Real.volume_Ioo]
    congr 1; ring
  have e1 : volume (univ : Set ℝ) ≤ ∑' i, volume (U i) := by
    rw [← hcov]
    refine (measure_iUnion_le _).trans (le_of_eq ?_)
    exact tsum_congr hvol
  have e2 : ∑' i, volume (U i) ≤ 1 := by
    rw [← measure_iUnion hUd (fun i => measurableSet_Ioo)]
    refine (measure_mono (Set.iUnion_subset hUs)).trans ?_
    simp
  have := e1.trans e2
  rw [Real.volume_univ] at this
  exact absurd this (by simp)
