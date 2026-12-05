import OMAStatements.S_mo_167493
import Mathlib
open MeasureTheory Set Filter OMA.S_mo_167493
open scoped BigOperators Topology
namespace Counter
noncomputable section
private def t (n : ℕ) : ℝ := 1 - 1 / (n + 1 : ℝ)
private theorem tinc : StrictMono t := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold t
  push_cast
  have h : 0 < (n : ℝ) + 1 := by positivity
  apply sub_lt_sub_left
  apply one_div_lt_one_div_of_lt h
  linarith
private def I (n : ℕ) : Set ℝ := Ioo (t n) (t (n+1))
private theorem subD (n : ℕ) : I n ⊆ D := by
  intro x hx
  obtain ⟨h,k⟩ := hx
  have h0 := tinc.monotone (Nat.zero_le n)
  have ht : t 0 = 0 := by norm_num [t]
  rw [ht] at h0
  exact ⟨lt_of_le_of_lt h0 h, k.trans (by unfold t; linarith [show 0 < 1 / ((↑(n+1) : ℝ) + 1) by positivity])⟩
private theorem uniq {x : ℝ} {i j : ℕ} (hi : x ∈ I i) (hj : x ∈ I j) : i = j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact (not_lt_of_ge (tinc.monotone (Nat.succ_le_of_lt h))) (hj.1.trans hi.2)
  · exact (not_lt_of_ge (tinc.monotone (Nat.succ_le_of_lt h))) (hi.1.trans hj.2)
private def a (n : ℕ) : ℝ := if Even n then 1 / (n+1 : ℝ) else -(1 / (n+1 : ℝ))
private theorem absa (n : ℕ) : |a n| = 1 / (n+1 : ℝ) := by unfold a; split <;> simp <;> positivity
private def f (x : ℝ) : ℝ := open Classical in if h : ∃ i, x ∈ I i then a h.choose else 0
private theorem val {x : ℝ} {i : ℕ} (hi : x ∈ I i) : f x = a i := by
  classical
  have h : ∃ j, x ∈ I j := ⟨i, hi⟩
  rw [f, dif_pos h]
  exact congrArg a (uniq h.choose_spec hi)
private theorem nice : Nice f := by
  classical
  intro ε he
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  refine ⟨n, fun i => a i, fun i => I i, fun i => ⟨isOpen_Ioo, isConnected_Ioo (tinc (Nat.lt_succ_self _)), subD _⟩, Eventually.of_forall fun x => ?_⟩
  by_cases hx : ∃ i, x ∈ I i
  · obtain ⟨j,hj⟩ := hx
    rw [val hj]
    by_cases hjn : j < n
    · let k : Fin n := ⟨j,hjn⟩
      rw [Finset.sum_eq_single k]
      · simpa [k, indicator_of_mem hj] using he.le
      · intro b _ hbk
        apply indicator_of_notMem
        exact fun h => hbk (Fin.ext (uniq h hj))
      · simp
    · have hz : ∀ i : Fin n, x ∉ I i := fun i h => hjn ((uniq h hj) ▸ i.isLt)
      simp only [indicator_of_notMem (hz _), Finset.sum_const_zero, sub_zero, absa]
      apply (div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)).2
      have h := (div_lt_iff₀ he).1 hn
      have hk : (n:ℝ) ≤ j := by exact_mod_cast (le_of_not_gt hjn)
      nlinarith
  · have hz : ∀ i : Fin n, x ∉ I i := fun i h => hx ⟨i,h⟩
    simp [f,hx, indicator_of_notMem (hz _),he.le]
private theorem meas : Measurable f := by
  classical
  have aux : f = fun x => ∑' i : ℕ, (I i).indicator (fun _ => a i) x := by
    funext x
    by_cases hx : ∃ i, x ∈ I i
    · obtain ⟨i,hi⟩ := hx
      rw [val hi, tsum_eq_single i]
      · simp [hi]
      · exact fun j hj => indicator_of_notMem (fun h => hj (uniq h hi)) _
    · have hz : ∀ i, x ∉ I i := fun i h => hx ⟨i,h⟩
      simp [f,hx,indicator_of_notMem (hz _)]
  rw [aux]
  exact Measurable.tsum fun i => measurable_const.indicator measurableSet_Ioo
private theorem lp : MemLp f ⊤ (volume.restrict D) := by
  apply MemLp.of_bound meas.aestronglyMeasurable 1
  apply Eventually.of_forall
  intro x
  by_cases hx : ∃ i, x ∈ I i
  · obtain ⟨i,hi⟩ := hx
    rw [Real.norm_eq_abs,val hi,absa]
    exact (div_le_iff₀ (by positivity)).2 (by simp)
  · simp [f,hx]
private theorem bad (g : ℝ → ℝ) (hg : f =ᵐ[volume.restrict D] g) (hb : BoundedVariationOn g D) : False := by
  have he := (ae_restrict_iff' measurableSet_Ioo).1 hg
  have ex (i : ℕ) : ∃ x ∈ I i, f x = g x := by
    by_contra! h
    have hz : ∀ᵐ x : ℝ, x ∉ I i := he.mono fun x hx hi => h x hi (hx (subD i hi))
    have hpos : 0 < volume (I i) := volume.measure_Ioo_pos.mpr (tinc (Nat.lt_succ_self i))
    have hzero : volume (I i) = 0 := by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hz
    exact hpos.ne' hzero
  choose u hu hfg using ex
  have mono : Monotone u := monotone_nat_of_le_succ fun i => (hu i).2.le.trans (hu (i+1)).1.le
  have ga (i : ℕ) : g (u i) = a i := (hfg i).symm.trans (val (hu i))
  have lower (i : ℕ) : 1 / (i+1 : ℝ) ≤ dist (g (u (i+1))) (g (u i)) := by
    rw [ga,ga, Real.dist_eq]
    have hp : 0 < ((i:ℝ)+1)⁻¹ := by positivity
    have hq : 0 < ((i:ℝ)+1+1)⁻¹ := by positivity
    by_cases hi : Even i
    · simp [a,hi, Nat.even_add_one]
      rw [abs_of_nonpos] <;> linarith
    · simp [a,hi, Nat.even_add_one]
      rw [abs_of_nonneg] <;> linarith
  have hs : Summable (fun i : ℕ => 1 / (i+1 : ℝ)) := by
    apply summable_of_sum_range_le (c := (eVariationOn g D).toReal) (fun _ => by positivity)
    intro n
    apply (Finset.sum_le_sum fun i _ => lower i).trans
    have h := eVariationOn.sum_le (n := n) (f := g) mono (fun i => subD i (hu i))
    simpa [ENNReal.toReal_sum, edist_dist, dist_nonneg] using ENNReal.toReal_mono hb h
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (by simpa using hs))
end
end Counter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_167493.main) := by
  intro h
  obtain ⟨g,hg,hb⟩ := (h _ Counter.lp).mp Counter.nice
  exact Counter.bad g hg hb
