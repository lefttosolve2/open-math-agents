import OMAStatements.S_mo_373895
import Mathlib

namespace OMA.S_mo_373895
open Set Filter Topology

lemma vv (n : ℕ) : ((vertex n : X) : ℝ) = 1 / ((n : ℝ) + 1) := rfl

lemma vpos (n : ℕ) : (0 : ℝ) < (vertex n : ℝ) := by rw [vv]; positivity

lemma vanti {m n : ℕ} (h : m ≤ n) : ((vertex n : X) : ℝ) ≤ (vertex m : ℝ) := by
  rw [vv, vv]
  apply one_div_le_one_div_of_le (by positivity)
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  linarith

lemma coe_max' (a b : X) : ((max a b : X) : ℝ) = max (a : ℝ) (b : ℝ) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Subtype.coe_le_coe.mpr h)]
  · rw [max_eq_left h, max_eq_left (Subtype.coe_le_coe.mpr h)]

lemma qv (n : ℕ) (x : X) : ((q n x : X) : ℝ) = max (vertex n : ℝ) (x : ℝ) := coe_max' _ _

lemma qcont (n : ℕ) : Continuous (q n) := continuous_const.max continuous_id

lemma qcompat (n : ℕ) (x : X) : q n (q (n+1) x) = q n x := by
  apply Subtype.ext
  rw [qv, qv, qv]
  have := vanti (Nat.le_succ n)
  rcases le_total (vertex (n+1) : ℝ) (x : ℝ) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, max_eq_left this, max_eq_left (h.trans this)]

noncomputable def toLim (x : X) : Limit :=
  ⟨fun n => ⟨q n x, x, rfl⟩, fun n => by simp only; exact qcompat n x⟩

lemma toLim_cont : Continuous toLim := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  exact (qcont n).subtype_mk _

lemma toLim_inj : Function.Injective toLim := by
  intro x y hxy
  by_contra hne
  have key : ∀ n, max (vertex n : ℝ) (x : ℝ) = max (vertex n : ℝ) (y : ℝ) := by
    intro n
    have := congrArg (fun z : Limit => ((z.val n).val : ℝ)) hxy
    simp only [toLim] at this
    rwa [qv, qv] at this
  have hne' : (x : ℝ) ≠ (y : ℝ) := fun h => hne (Subtype.ext h)
  rcases lt_or_gt_of_ne hne' with h | h
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    have h1 : (vertex n : ℝ) < y := by
      rw [vv]; linarith [x.2.1]
    have := key n
    rw [max_eq_right h1.le] at this
    have h2 : max (vertex n : ℝ) (x : ℝ) < y := max_lt h1 h
    linarith
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    have h1 : (vertex n : ℝ) < x := by
      rw [vv]; linarith [y.2.1]
    have := key n
    rw [max_eq_right h1.le] at this
    have h2 : max (vertex n : ℝ) (y : ℝ) < x := max_lt h1 h
    linarith

lemma toLim_surj : Function.Surjective toLim := by
  intro z
  let s : ℕ → ℝ := fun n => ((z.val n).val : ℝ)
  have hstep : ∀ n, s n = max (vertex n : ℝ) (s (n+1)) := by
    intro n
    have := z.2 n
    have h2 := congrArg Subtype.val this
    simp only [s]
    rw [← h2, qv]
  have hanti : Antitone s := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hstep n]
    exact le_max_right _ _
  have hlow : ∀ n, 0 ≤ s n := fun n => (z.val n).val.2.1
  have hbdd : BddBelow (range s) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hlow n⟩
  set L := ⨅ n, s n with hL
  have hLlim : Tendsto s atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hL0 : 0 ≤ L := le_ciInf hlow
  have hL1 : L ≤ 1 := (ciInf_le hbdd 0).trans (z.val 0).val.2.2
  have hmax : ∀ n m, n ≤ m → s n = max (vertex n : ℝ) (s m) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base =>
      have := hstep n
      have hv : (vertex n : ℝ) ≤ s n := by rw [this]; exact le_max_left _ _
      rw [max_eq_right hv]
    | succ m hm ih =>
      rw [ih, hstep m]
      have := vanti hm
      rcases le_total (vertex m : ℝ) (s (m+1)) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, max_eq_left this, max_eq_left (h.trans this)]
  refine ⟨⟨L, hL0, hL1⟩, ?_⟩
  apply Subtype.ext
  funext n
  apply Subtype.ext
  apply Subtype.ext
  show ((q n ⟨L, hL0, hL1⟩ : X) : ℝ) = s n
  rw [qv]
  have ht : Tendsto (fun m => max (vertex n : ℝ) (s m)) atTop (𝓝 (max (vertex n : ℝ) L)) :=
    (continuous_const.max continuous_id).continuousAt.tendsto.comp hLlim
  have ht2 : Tendsto (fun m => max (vertex n : ℝ) (s m)) atTop (𝓝 (s n)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hmax n m hm
  exact tendsto_nhds_unique ht ht2

end OMA.S_mo_373895

open Set Filter Topology OMA.S_mo_373895 in
theorem OMA.solution : type_of% @OMA.S_mo_373895.main := by
  have hK : ∀ n, K n = Subtype.val ⁻¹' Icc (0:ℝ) (vertex n : ℝ) := by
    intro n; ext x
    simp only [K, mem_setOf_eq, mem_preimage, mem_Icc]
    exact ⟨fun h => ⟨x.2.1, h⟩, fun h => h.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · exact (isClosed_Iic : IsClosed (Iic (vertex n))).isCompact
    · refine ⟨⟨p, ?_⟩, ?_⟩
      · exact (Subtype.coe_le_coe (x := p) (y := vertex n)).mp (vpos n).le
      · have himg : Subtype.val '' K n = Icc (0:ℝ) (vertex n : ℝ) := by
          rw [hK, image_preimage_eq_inter_range, Subtype.range_coe]
          ext t
          simp only [mem_inter_iff, mem_Icc]
          constructor
          · exact fun h => h.1
          · intro h
            refine ⟨h, h.1, h.2.trans ?_⟩
            exact (vertex n).2.2
        rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
        exact isPreconnected_Icc
    · intro x hx
      exact hx.trans (Subtype.coe_le_coe.mp (vanti (Nat.le_succ n)))
  · ext x
    simp only [mem_iInter, mem_singleton_iff]
    constructor
    · intro h
      apply Subtype.ext
      show (x : ℝ) = 0
      by_contra hne
      have hxpos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hne)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hxpos
      have := h n
      have h2 : (x : ℝ) ≤ (vertex n : ℝ) := Subtype.coe_le_coe.mpr this
      rw [vv] at h2
      linarith
    · rintro rfl n
      exact (Subtype.coe_le_coe (x := p) (y := vertex n)).mp (vpos n).le
  · intro n x y
    have hxK : x ∈ K n ↔ (x : ℝ) ≤ (vertex n : ℝ) := by
      show x ≤ vertex n ↔ _; exact Subtype.coe_le_coe.symm
    have hyK : y ∈ K n ↔ (y : ℝ) ≤ (vertex n : ℝ) := by
      show y ≤ vertex n ↔ _; exact Subtype.coe_le_coe.symm
    rw [hxK, hyK, Subtype.ext_iff, qv, qv, Subtype.ext_iff]
    constructor
    · intro h
      by_cases hx : (x : ℝ) ≤ vertex n
      · by_cases hy : (y : ℝ) ≤ vertex n
        · exact Or.inr ⟨hx, hy⟩
        · push_neg at hy
          rw [max_eq_left hx, max_eq_right hy.le] at h
          linarith
      · push_neg at hx
        rw [max_eq_right hx.le] at h
        by_cases hy : (y : ℝ) ≤ vertex n
        · rw [max_eq_left hy] at h; linarith
        · push_neg at hy
          rw [max_eq_right hy.le] at h
          exact Or.inl h
    · rintro (h | ⟨hx, hy⟩)
      · rw [h]
      · rw [max_eq_left hx, max_eq_left hy]
  · let e : X ≃ Limit := Equiv.ofBijective toLim ⟨toLim_inj, toLim_surj⟩
    refine ⟨Continuous.homeoOfEquivCompactToT2 (f := e) toLim_cont, fun x n => rfl⟩
  · refine ⟨{ toFun := fun t => ⟨t.1, t.2⟩, source' := ?_, target' := ?_ }⟩
    · apply Subtype.ext; rfl
    · apply Subtype.ext; show ((1 : unitInterval) : ℝ) = 1 / (((0:ℕ):ℝ) + 1); simp
  · have hne : (⟨p, Or.inl rfl⟩ : V) ≠ ⟨vertex 0, Or.inr ⟨0, rfl⟩⟩ := by
      intro h
      have := congrArg (fun v : V => ((v.1 : X) : ℝ)) h
      simp only at this
      have h0 := vpos 0
      have hp : ((p : X) : ℝ) = 0 := rfl
      linarith
    unfold cycle
    rw [sub_eq_add_neg, ← Finsupp.single_neg, Finsupp.sum_add_index' (fun _ => rfl)
      (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    norm_num
  · intro hmem
    let pV : V := ⟨p, Or.inl rfl⟩
    have hpv : ∀ n, pV ≠ ⟨vertex n, Or.inr ⟨n, rfl⟩⟩ := by
      intro n h
      have := congrArg (fun v : V => ((v.1 : X) : ℝ)) h
      simp only [pV] at this
      have h0 := vpos n
      have hp : ((p : X) : ℝ) = 0 := rfl
      linarith
    let φ : (V →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.lapply pV
    have hle : Submodule.span ℤ (range boundary) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, φ, Finsupp.lapply_apply, boundary,
        Finsupp.sub_apply, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · exact absurd h1.symm (hpv n)
      · exact absurd h1.symm (hpv n)
      · exact absurd h2.symm (hpv (n+1))
      · simp
    have := hle hmem
    simp only [LinearMap.mem_ker, φ, Finsupp.lapply_apply, cycle, Finsupp.sub_apply,
      Finsupp.single_apply] at this
    split_ifs at this with h1 h2
    · exact absurd h2.symm (hpv 0)
    · simp at this
    · exact h1 rfl
    · exact h1 rfl
