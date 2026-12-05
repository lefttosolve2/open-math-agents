import OMAStatements.S_arxiv_2406_17619
import Mathlib

open OMA.S_arxiv_2406_17619 Set MeasureTheory ProbabilityTheory

/-- Nondecreasing boundaries give disjoint half-open cells, including when
some cells are empty. The positive endpoint labels identify the cells. -/
private theorem endpoint_fiber {S : ℕ → ℝ} (hS : Monotone S) (i : ℕ) :
    endpoint S ⁻¹' {i+1} = Ico (S i) (S (i+1)) := by
  classical
  ext x
  change endpoint S x = i+1 ↔ _
  unfold endpoint
  split
  next h =>
    have hx := Nat.find_spec h
    constructor
    · intro heq
      rwa [show Nat.find h = i by omega] at hx
    · intro hi
      congr 1
      rcases lt_trichotomy (Nat.find h) i with hl | he | hr
      · exact False.elim ((not_lt_of_ge (le_trans (hS (Nat.succ_le_of_lt hl)) hi.1)) hx.2)
      · exact he
      · exact False.elim ((not_lt_of_ge (le_trans (hS (Nat.succ_le_of_lt hr)) hx.1)) hi.2)
  next h => exact ⟨by omega,fun hi => False.elim (h ⟨i,hi⟩)⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_17619.main := by
  classical
  intro Ω _ P _ T m hT _ ψ hOne hψ U hU hind hlaw
  let S := tailMass ψ T
  have nextS {i : ℕ} (hi : i+1 ≤ T) : S i = (1-ψ (i+1))*S (i+1) := by
    unfold S tailMass
    rw [← Finset.prod_Ioc_consecutive _ (Nat.le_succ i) hi, Nat.Ioc_succ_singleton, Finset.prod_singleton]
  have pos {i : ℕ} (hi : 0 < i) : 0 < S i := by
    apply Finset.prod_pos
    intro j hj
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hj
    exact sub_pos.mpr (hψ j (by omega) hr).2
  have hz : S 0=0 := by rw [nextS (by omega),hOne,sub_self,zero_mul]
  have mono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases hi : i+1 ≤ T
    · rw [nextS hi]
      have h : 0 ≤ ψ (i+1) := by
        rcases i with _|i
        · simp [hOne]
        · exact (hψ _ (by omega) hi).1.le
      nlinarith [mul_nonneg h (pos (Nat.succ_pos i)).le]
    · simp [S,tailMass,Finset.Ioc_eq_empty_of_le (show T ≤ i by omega),
        Finset.Ioc_eq_empty_of_le (show T ≤ i+1 by omega)]
  have hm : Measurable (endpoint S) := by
    apply measurable_to_countable'
    intro i
    cases i with
    | succ j => rw [endpoint_fiber mono]; exact measurableSet_Ico
    | zero =>
      have hzero : endpoint S ⁻¹' {0} = (⋃ j, Ico (S j) (S (j+1)))ᶜ := by
        ext x
        simp only [mem_preimage,mem_singleton_iff,mem_compl_iff,mem_iUnion]
        unfold endpoint
        split
        next hex => exact ⟨fun hh => False.elim (Nat.succ_ne_zero _ hh), fun nh => False.elim (nh hex)⟩
        next hn => exact ⟨fun _ => hn, fun _ => rfl⟩
      rw [hzero]
      exact (MeasurableSet.iUnion fun _ => measurableSet_Ico).compl
  refine ⟨hind.comp (fun _ => endpoint S) (fun _ => hm),?_⟩
  intro e v hv hvt
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  let t := e.1.val-1
  have ht : 0<t := by have h := e.1.property.1; dsimp [t]; omega
  have he : i+1 ≤ t := by dsimp [t]; omega
  have hi : i+1 ≤ T := he.trans ((Nat.sub_le _ _).trans e.1.property.2)
  have hsub : Ico (S i) (S (i+1)) ⊆ Ico 0 (S t) :=
    Ico_subset_Ico (hz ▸ mono (Nat.zero_le i)) (mono he)
  change P ((endpoint S ∘ U e) ⁻¹' {i+1}) = _
  rw [preimage_comp,endpoint_fiber mono,← Measure.map_apply (hU e) measurableSet_Ico,hlaw]
  change (cond volume (Ico 0 (S t))) (Ico (S i) (S (i+1))) = _
  rw [cond_apply' measurableSet_Ico,inter_eq_right.mpr hsub,Real.volume_Ico,Real.volume_Ico,
    sub_zero,nextS hi]
  rw [show S (i+1)-(1-ψ (i+1))*S (i+1) = ψ (i+1)*S (i+1) by ring]
  rw [ENNReal.ofReal_div_of_pos (pos ht), div_eq_mul_inv, mul_comm]
