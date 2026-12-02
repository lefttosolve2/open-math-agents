import OMAStatements.S_mo_69419
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Sequences
import Mathlib.Tactic

namespace D8Toeplitz
open Filter Topology
open scoped ENNReal
abbrev H := lp (fun _ : ℕ => ℝ) 2

lemma coords_zero (v : H) : Tendsto (fun n : ℕ => v n) atTop (𝓝 0) := by
  have hs : Summable (fun n : ℕ => ‖v n‖^2) := by
    simpa using (lp.memℓp v).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hz := hs.tendsto_atTop_zero
  have hn : Tendsto (fun n : ℕ => ‖v n‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hz.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hn

lemma compact_zero (a : ℕ → ℝ) (T : H →L[ℝ] H)
    (h : ∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ)-(j : ℤ))))
    (hc : IsCompactOperator T) : ∀ k, a k=0 := by
  let u : ℕ → H := fun j => T (lp.single 2 j 1)
  obtain ⟨K,hK,huK⟩ := hc.image_closedBall_subset_compact 1
  have hu : ∀ j, u j ∈ K := by
    intro j
    apply huK
    refine ⟨lp.single 2 j 1,?_,rfl⟩
    simpa [Metric.mem_closedBall,dist_zero_right,lp.norm_single] using (le_refl (1 : ℝ))
  obtain ⟨v,hv,φ,hφ,hl⟩ := hK.tendsto_subseq hu
  have hdiff : Tendsto (fun m => ‖u (φ m)-v‖) atTop (𝓝 0) := by
    simpa using (hl.sub (tendsto_const_nhds (x:=v))).norm
  intro k
  have hidx : Tendsto (fun m => φ m+k) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_right (φ m) k) hφ.tendsto_atTop
  have hcoord := (coords_zero v).comp hidx
  have hlim : Tendsto (fun m => ‖u (φ m)-v‖+‖v (φ m+k)‖) atTop (𝓝 0) := by
    simpa using hdiff.add hcoord.norm
  have hb : ∀ m, ‖a k‖ ≤ ‖u (φ m)-v‖+‖v (φ m+k)‖ := by
    intro m
    have he : u (φ m) (φ m+k)=a k := by
      dsimp [u]
      rw [h]
      congr 1
      norm_num
    have ha := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (u (φ m)-v) (φ m+k)
    change ‖u (φ m) (φ m+k)-v (φ m+k)‖ ≤ _ at ha
    rw [he] at ha
    calc
      ‖a k‖ = ‖(a k-v (φ m+k))+v (φ m+k)‖ := by rw [sub_add_cancel]
      _ ≤ ‖a k-v (φ m+k)‖+‖v (φ m+k)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add ha le_rfl
  have hnon : ‖a k‖ ≤ 0 := ge_of_tendsto hlim (Filter.Eventually.of_forall hb)
  exact norm_eq_zero.mp (le_antisymm hnon (norm_nonneg _))


lemma entries_zero (a : ℕ → ℝ) (T : H →L[ℝ] H)
    (h : ∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ)-(j : ℤ))))
    (ha : ∀ k, a k=0) : T=0 := by
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro i
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  funext j
  change T (lp.single 2 i x) j=0
  have he : lp.single (E:=fun _ : ℕ => ℝ) 2 i x=x • lp.single (E:=fun _ : ℕ => ℝ) 2 i (1 : ℝ) := by
    rw [← lp.single_smul]
    simp
  rw [he,map_smul]
  change x*T (lp.single 2 i 1) j=0
  rw [h,ha,mul_zero]

lemma full :
    (∀ (a : ℕ → ℝ) (T : H →L[ℝ] H),
      (∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ)))) →
      (IsCompactOperator T ↔ ∀ k, a k = 0)) ∧
    ¬ (∀ a : ℕ → ℝ, Summable (fun i => a i ^ 2) →
      ∀ T : H →L[ℝ] H,
        (∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ)))) →
        IsCompactOperator T) := by
  constructor
  · intro a T h
    constructor
    · exact compact_zero a T h
    · intro ha
      rw [entries_zero a T h ha]
      exact isCompactOperator_zero
  · intro hc
    let a : ℕ → ℝ := fun i => if i=0 then 1 else 0
    have hs : Summable (fun i => a i^2) := by
      apply summable_of_ne_finset_zero (s:={0})
      intro i hi
      simp_all [a]
    have hmatrix : ∀ i j : ℕ, (ContinuousLinearMap.id ℝ H) (lp.single 2 j 1) i =
        a (Int.natAbs ((i : ℤ)-(j : ℤ))) := by
      intro i j
      by_cases hij : i=j
      · subst j
        simp [a,lp.single_apply]
      · have hne : Int.natAbs ((i : ℤ)-(j : ℤ)) ≠ 0 := by
          rw [Int.natAbs_ne_zero,sub_ne_zero]
          exact_mod_cast hij
        simp [a,lp.single_apply,hij,Ne.symm hij,hne]
    have hbad := compact_zero a (ContinuousLinearMap.id ℝ H) hmatrix
      (hc a hs (ContinuousLinearMap.id ℝ H) hmatrix) 0
    norm_num [a] at hbad

end D8Toeplitz

theorem OMA.solution : type_of% @OMA.S_mo_69419.main := by
  exact D8Toeplitz.full
