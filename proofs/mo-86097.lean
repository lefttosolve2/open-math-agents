import OMAStatements.S_mo_86097

namespace OMA.X_mo_86097
open OMA.S_mo_86097 Filter Topology

lemma cm_add (a b : ℕ → ℚ) (n : ℕ) : cesaroMean (a + b) n = cesaroMean a n + cesaroMean b n := by
  simp [cesaroMean, Finset.sum_add_distrib, add_div]

lemma cm_smul (c : ℚ) (a : ℕ → ℚ) (n : ℕ) : cesaroMean (c • a) n = c * cesaroMean a n := by
  simp [cesaroMean, ← Finset.mul_sum, mul_div_assoc]

lemma memC (a : ℕ → ℚ) : a ∈ cesaroSpace ↔
    ∃ L : ℝ, Tendsto (fun n => (cesaroMean a n : ℝ)) atTop (𝓝 L) := Iff.rfl

noncomputable def Lim (a : cesaroSpace) : ℝ := Classical.choose ((memC a.1).mp a.2)

lemma hLim (a : cesaroSpace) :
    Tendsto (fun n => (cesaroMean a.1 n : ℝ)) atTop (𝓝 (Lim a)) :=
  Classical.choose_spec ((memC a.1).mp a.2)

noncomputable def LimL : cesaroSpace →ₗ[ℚ] ℝ where
  toFun := Lim
  map_add' a b := by
    refine tendsto_nhds_unique (hLim (a + b)) ?_
    convert (hLim a).add (hLim b) using 2 with n
    simp [cm_add]
  map_smul' c a := by
    rw [RingHom.id_apply, Rat.smul_def]
    refine tendsto_nhds_unique (hLim (c • a)) ?_
    convert (hLim a).const_mul (c : ℝ) using 2 with n
    simp [cm_smul]

lemma LimL_apply (a : cesaroSpace) : LimL a = Lim a := rfl

lemma unc : Uncountable (ℕ → Bool) := by
  rw [← not_countable_iff]
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨m, hm⟩ := hf (fun n => !(f n n))
  have := congrFun hm m
  cases h' : f m m <;> simp_all

lemma LimL_eq (a : cesaroSpace) (x : ℝ)
    (h : Tendsto (fun n => (cesaroMean a.1 n : ℝ)) atTop (𝓝 x)) : LimL a = x :=
  tendsto_nhds_unique (hLim a) h

noncomputable def fl (x : ℝ) (k : ℕ) : ℚ := ((⌊(k : ℝ) * x⌋ : ℤ) : ℚ)

noncomputable def seqOf (x : ℝ) (n : ℕ) : ℚ := fl x (n + 1) - fl x n

lemma cm_seqOf (x : ℝ) (n : ℕ) :
    (cesaroMean (seqOf x) n : ℝ) = (⌊((n : ℝ) + 1) * x⌋ : ℝ) / ((n : ℝ) + 1) := by
  unfold cesaroMean seqOf
  rw [Finset.sum_range_sub (fl x) (n + 1)]
  simp [fl]

lemma tend_seqOf (x : ℝ) :
    Tendsto (fun n => (cesaroMean (seqOf x) n : ℝ)) atTop (𝓝 x) := by
  simp only [cm_seqOf]
  have hlow : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have := Int.lt_floor_add_one (((n : ℝ) + 1) * x)
    rw [show x - 1 / ((n : ℝ) + 1) = (((n : ℝ) + 1) * x - 1) / ((n : ℝ) + 1) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  · have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have := Int.floor_le (((n : ℝ) + 1) * x)
    rw [div_le_iff₀ hp]
    nlinarith

lemma surj : Function.Surjective LimL := by
  intro x
  exact ⟨⟨seqOf x, ⟨x, tend_seqOf x⟩⟩, LimL_eq _ _ (tend_seqOf x)⟩

/-- Block sequences used for the uncountability claims. -/
def cc (s : ℕ → Bool) (k : ℕ) : ℚ := if s k.unpair.1 then 1 else 0

def A (s : ℕ → Bool) (n : ℕ) : ℚ := if n % 2 = 0 then cc s (n / 2) else -cc s (n / 2)

lemma A_even (s : ℕ → Bool) (k : ℕ) : A s (2 * k) = cc s k := by
  simp [A]

lemma A_odd (s : ℕ → Bool) (k : ℕ) : A s (2 * k + 1) = -cc s k := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [A, h1, h2]

lemma sum_even (s : ℕ → Bool) (m : ℕ) : ∑ k ∈ Finset.range (2 * m), A s k = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      A_even, A_odd]
    ring

lemma cc_bound (s : ℕ → Bool) (k : ℕ) : 0 ≤ cc s k ∧ cc s k ≤ 1 := by
  unfold cc; split_ifs <;> norm_num

lemma sum_bound (s : ℕ → Bool) (N : ℕ) : |∑ k ∈ Finset.range N, A s k| ≤ 1 := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · rw [sum_even]; norm_num
  · rw [Finset.sum_range_succ, sum_even, A_even, zero_add]
    rw [abs_le]; constructor <;> linarith [cc_bound s m]

lemma tend_A (s : ℕ → Bool) : Tendsto (fun n => (cesaroMean (A s) n : ℝ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hb := sum_bound s (n + 1)
  have hb' : |((∑ k ∈ Finset.range (n + 1), A s k : ℚ) : ℝ)| ≤ 1 := by
    rw [← Rat.cast_abs]; exact_mod_cast hb
  show |(cesaroMean (A s) n : ℝ)| ≤ 1 / ((n : ℝ) + 1)
  unfold cesaroMean
  push_cast at hb' ⊢
  rw [abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right hb' hp.le

def Ael (s : ℕ → Bool) : cesaroSpace := ⟨A s, ⟨0, tend_A s⟩⟩

lemma nonconv (s t : ℕ → Bool) (hst : s ≠ t) :
    ¬ ∃ L : ℝ, Tendsto (fun n => ((A s n - A t n : ℚ) : ℝ)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hst
  set d : ℕ → ℝ := fun n => ((A s n - A t n : ℚ) : ℝ) with hd
  have h2 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
  have h3 : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
  have hdiff : Tendsto (fun k : ℕ => d (2 * k) - d (2 * k + 1)) atTop (𝓝 (L - L)) :=
    (hL.comp h2).sub (hL.comp h3)
  rw [sub_self] at hdiff
  have hev := (Metric.tendsto_atTop.mp hdiff) 1 one_pos
  obtain ⟨N, hN⟩ := hev
  have hk := hN (Nat.pair i N) (Nat.right_le_pair i N)
  rw [Real.dist_eq, sub_zero] at hk
  simp only [hd, A_even, A_odd, cc, Nat.unpair_pair] at hk
  cases hs : s i <;> cases ht : t i <;> simp_all <;> norm_num at hk

end OMA.X_mo_86097

open OMA.S_mo_86097 OMA.X_mo_86097 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_86097.main := by
  have hker : LinearMap.ker LimL = cesaroZeroSubmodule := by
    ext a
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      show Tendsto (fun n => (cesaroMean a.1 n : ℝ)) atTop (𝓝 0)
      have := hLim a
      rwa [show Lim a = 0 from h] at this
    · intro h
      exact LimL_eq a 0 h
  have hnull : nullSeqSubmodule ≤ LinearMap.ker LimL := by
    intro a ha
    rw [LinearMap.mem_ker]
    apply LimL_eq
    have hc := Filter.Tendsto.cesaro (u := fun n => (a.1 n : ℝ)) ha
    have hc' := (tendsto_add_atTop_iff_nat 1).mpr hc
    refine hc'.congr (fun n => ?_)
    simp only [cesaroMean]
    push_cast
    rw [div_eq_inv_mul]
  refine ⟨⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (LimL.quotKerEquivOfSurjective surj),
    fun a => ?_⟩, ⟨nullSeqSubmodule.liftQ LimL hnull, ?_, ?_, fun a => ?_⟩, ?_⟩
  · simpa [LimL_apply] using hLim a
  · intro x
    obtain ⟨a, ha⟩ := surj x
    exact ⟨Submodule.Quotient.mk a, by simpa using ha⟩
  · let g : (ℕ → Bool) → LinearMap.ker (nullSeqSubmodule.liftQ LimL hnull) := fun s =>
      ⟨Submodule.Quotient.mk (Ael s), by
        rw [LinearMap.mem_ker, Submodule.liftQ_apply]; exact LimL_eq _ 0 (tend_A s)⟩
    have hg : Function.Injective g := by
      intro s t hst
      by_contra hne
      have h := congrArg Subtype.val hst
      simp only [g] at h
      rw [Submodule.Quotient.eq] at h
      have h' : Tendsto (fun n => ((Ael s - Ael t).1 n : ℝ)) atTop (𝓝 0) := h
      exact nonconv s t hne ⟨0, by simpa [Ael] using h'⟩
    have := unc
    exact hg.uncountable
  · simpa [LimL_apply] using hLim a
  · let g : (ℕ → Bool) → (cesaroSpace ⧸ cauchySubmodule) := fun s =>
      Submodule.Quotient.mk (Ael s)
    have hg : Function.Injective g := by
      intro s t hst
      by_contra hne
      simp only [g] at hst
      rw [Submodule.Quotient.eq] at hst
      obtain ⟨L, hL⟩ := hst
      exact nonconv s t hne ⟨L, by simpa [Ael] using hL⟩
    have := unc
    exact hg.uncountable
