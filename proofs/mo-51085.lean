import OMAStatements.S_mo_51085
import Mathlib

namespace Mo51085Proof

open OMA.S_mo_51085 Set Filter Cardinal MeasureTheory
open scoped Topology ENNReal

/-! ### Step 1: `DCOmega1`, rigidity of `ℝ →+* ℝ`, and the standard real subfield of `ℂ` -/

private lemma dcOmega1_holds : DCOmega1 := by
  intro T r _
  left
  obtain ⟨B, hB⟩ := zorn_subset {C : Set T | IsTreeChain r C} fun K hK hchain => by
    refine ⟨⋃₀ K, ?_, fun C hC => subset_sUnion_of_mem hC⟩
    intro x hx y hy hxy
    rcases mem_sUnion.mp hx with ⟨Cx, hCx, hxC⟩
    rcases mem_sUnion.mp hy with ⟨Cy, hCy, hyC⟩
    rcases hchain.total hCx hCy with hsub | hsub
    · exact hK hCy (hsub hxC) hyC hxy
    · exact hK hCx hxC (hsub hyC) hxy
  exact ⟨B, hB.prop, fun C hC hBC => Subset.antisymm (hB.le_of_ge hC hBC) hBC⟩

private lemma hasBaireProperty_of_isMeagre {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsMeagre S) : HasBaireProperty S :=
  ⟨∅, isOpen_empty, by
    have : symmDiff S (∅ : Set X) = S := symmDiff_bot S
    rwa [this]⟩

private noncomputable def ringEquivFieldRange {K L : Type*} [DivisionRing K] [DivisionRing L]
    (φ : K →+* L) : φ.fieldRange ≃+* K :=
  (RingEquiv.ofBijective
    ({ toFun := fun x => ⟨φ x, ⟨x, rfl⟩⟩
       map_one' := Subtype.ext φ.map_one
       map_mul' := fun a b => Subtype.ext (φ.map_mul a b)
       map_zero' := Subtype.ext φ.map_zero
       map_add' := fun a b => Subtype.ext (φ.map_add a b) } : K →+* φ.fieldRange)
    ⟨fun _ _ hxy => φ.injective (congrArg Subtype.val hxy),
      fun z => by rcases z.2 with ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩⟩).symm

private noncomputable def realSubfield : Subfield ℂ :=
  (Complex.ofRealHom : ℝ →+* ℂ).fieldRange

private lemma realSubfield_carrier : (realSubfield : Set ℂ) = {z : ℂ | z.im = 0} := by
  ext z; constructor
  · rintro ⟨x, rfl⟩; simp
  · intro hz; exact ⟨z.re, Complex.ext rfl hz.symm⟩

private lemma realSubfield_iso : Nonempty (realSubfield ≃+* ℝ) :=
  ⟨ringEquivFieldRange (Complex.ofRealHom : ℝ →+* ℂ)⟩

private lemma realSubfield_baire : HasBaireProperty (realSubfield : Set ℂ) := by
  refine hasBaireProperty_of_isMeagre (IsNowhereDense.isMeagre ?_)
  have hclosed : IsClosed (realSubfield : Set ℂ) := by
    rw [realSubfield_carrier]
    exact isClosed_eq Complex.continuous_im continuous_const
  change interior (closure (realSubfield : Set ℂ)) = ∅
  rw [hclosed.closure_eq]
  refine eq_empty_of_forall_notMem fun z hz => ?_
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz) with ⟨ε, hε, hsub⟩
  have hw : z + ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_self_add_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  have him : (z + ((ε / 2 : ℝ) : ℂ) * Complex.I).im = 0 := by
    have := hsub hw; rwa [realSubfield_carrier] at this
  have hz0 : z.im = 0 := by
    have := hsub (Metric.mem_ball_self hε); rwa [realSubfield_carrier] at this
  simp [hz0] at him; linarith

private lemma ringHom_real_apply (g : ℝ →+* ℝ) (x : ℝ) : g x = x := by
  have hmono : Monotone g := by
    intro a b hab
    have hnn : 0 ≤ g (b - a) := by
      have hsq : b - a = Real.sqrt (b - a) * Real.sqrt (b - a) :=
        (Real.mul_self_sqrt (sub_nonneg.mpr hab)).symm
      rw [hsq, map_mul]; exact mul_self_nonneg _
    linarith [map_sub g b a]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases exists_rat_btwn hlt with ⟨q, hq1, hq2⟩
    have := hmono hq2.le; rw [map_ratCast] at this; linarith
  · rcases exists_rat_btwn hgt with ⟨q, hq1, hq2⟩
    have := hmono hq1.le; rw [map_ratCast] at this; linarith

private lemma apply_eq_of_fieldRange_eq_real (φ : ℝ →+* ℂ)
    (hφ : φ.fieldRange = realSubfield) (x : ℝ) : φ x = (x : ℂ) := by
  have him : ∀ y : ℝ, (φ y).im = 0 := fun y => by
    have : φ y ∈ (realSubfield : Set ℂ) := by rw [← hφ]; exact ⟨y, rfl⟩
    rwa [realSubfield_carrier] at this
  let g : ℝ →+* ℝ :=
    { toFun := fun y => (φ y).re
      map_one' := by simp
      map_mul' := fun a b => by simp [Complex.mul_re, him a, him b]
      map_zero' := by simp
      map_add' := fun a b => by simp }
  exact Complex.ext (ringHom_real_apply g x) (by simpa using him x)

/-! ### Step 2: Explicit super-Liouville algebraically independent continuum `vSeq` -/

private def tower : ℕ → ℕ
  | 0 => 16
  | n + 1 => 2 ^ tower n

private def code (s : ℕ → Bool) (n : ℕ) : ℕ :=
  2 * ∑ j : Fin n, if s j.1 then 3 ^ (n - 1 - j.1) else 0

private def expAt (s : ℕ → Bool) (n : ℕ) : ℕ :=
  tower n - code s n

private noncomputable def term (s : ℕ → Bool) (n : ℕ) : ℝ :=
  ((2 : ℝ) ^ expAt s n)⁻¹

private noncomputable def vSeq (s : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, term s n

private noncomputable def vPart (s : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, term s k

private noncomputable def vTail (s : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑' k : ℕ, term s (n + k)

private lemma two_pow_gt_eight_mul : ∀ k : ℕ, 16 ≤ k → 8 * k + 4 < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [Nat.pow_succ]; omega

private lemma two_pow_gt_sq : ∀ k : ℕ, 16 ≤ k → k * k < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h8 := two_pow_gt_eight_mul m hm
    rw [Nat.pow_succ]
    nlinarith

private lemma tower_ge_add : ∀ n : ℕ, n + 16 ≤ tower n
  | 0 => by simp [tower]
  | n + 1 => by
    have ih := tower_ge_add n
    have h8 := two_pow_gt_eight_mul (tower n) (by omega)
    dsimp [tower]; omega

private lemma tower_ge_sixteen (n : ℕ) : 16 ≤ tower n := by
  have := tower_ge_add n; omega

private lemma tower_strictMono : StrictMono tower := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have h8 := two_pow_gt_eight_mul (tower n) (tower_ge_sixteen n)
  dsimp [tower]; omega

private lemma two_mul_pow_four_le_tower : ∀ n : ℕ, 2 * 4 ^ n ≤ tower n
  | 0 => by simp [tower]
  | n + 1 => by
    have ih := two_mul_pow_four_le_tower n
    have h8 := two_pow_gt_eight_mul (tower n) (tower_ge_sixteen n)
    dsimp [tower]; omega

private lemma two_mul_sum_pow_three : ∀ m : ℕ,
    2 * ∑ k ∈ Finset.range m, 3 ^ k = 3 ^ m - 1
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, mul_add, two_mul_sum_pow_three m]
    have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
    rw [Nat.pow_succ]; omega

private lemma code_lt_pow_three (s : ℕ → Bool) (n : ℕ) : code s n < 3 ^ n := by
  have hle : (∑ j : Fin n, if s j.1 then 3 ^ (n - 1 - j.1) else 0) ≤
      ∑ j : Fin n, 3 ^ (n - 1 - j.1) :=
    Finset.sum_le_sum fun j _ => by split_ifs <;> simp
  have hrev : (∑ j : Fin n, 3 ^ (n - 1 - j.1)) = ∑ k ∈ Finset.range n, 3 ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv (Fin.revPerm) _ _ fun j => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]; congr 1; omega
  have h2 := two_mul_sum_pow_three n
  have hpos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
  dsimp [code]; omega

private lemma code_lt_pow_four (s : ℕ → Bool) (n : ℕ) : code s n < 4 ^ n :=
  lt_of_lt_of_le (code_lt_pow_three s n) (Nat.pow_le_pow_left (by norm_num) n)

private lemma expAt_le_tower (s : ℕ → Bool) (n : ℕ) : expAt s n ≤ tower n :=
  Nat.sub_le _ _

private lemma tower_sub_pow_four_le_expAt (s : ℕ → Bool) (n : ℕ) :
    tower n - 4 ^ n ≤ expAt s n := by
  have := code_lt_pow_four s n; dsimp [expAt]; omega

private lemma half_tower_le_sub_pow_four (n : ℕ) :
    tower n ≤ 2 * (tower n - 4 ^ n) := by
  have := two_mul_pow_four_le_tower n; omega

private lemma expAt_step (s : ℕ → Bool) (n : ℕ) : expAt s n + 1 ≤ expAt s (n + 1) := by
  have h1 := code_lt_pow_four s (n + 1)
  have h2 := two_mul_pow_four_le_tower n
  have h3 := two_pow_gt_eight_mul (tower n) (tower_ge_sixteen n)
  have h4 := expAt_le_tower s n
  change expAt s n + 1 ≤ 2 ^ tower n - code s (n + 1)
  omega

private lemma expAt_add_ge (s : ℕ → Bool) (n : ℕ) : ∀ k : ℕ, expAt s n + k ≤ expAt s (n + k)
  | 0 => by simp
  | k + 1 => by
    have ih := expAt_add_ge s n k
    have hs := expAt_step s (n + k)
    rw [show n + (k + 1) = n + k + 1 by omega]; omega

private lemma term_nonneg (s : ℕ → Bool) (n : ℕ) : 0 ≤ term s n := by
  dsimp [term]; positivity

private lemma term_add_le (s : ℕ → Bool) (n k : ℕ) :
    term s (n + k) ≤ ((2 : ℝ) ^ expAt s n)⁻¹ * ((1 / 2 : ℝ) ^ k) := by
  dsimp [term]
  have hle : ((2 : ℝ) ^ (expAt s n + k)) ≤ (2 : ℝ) ^ expAt s (n + k) :=
    pow_le_pow_right₀ (by norm_num) (expAt_add_ge s n k)
  have hinv : ((2 : ℝ) ^ expAt s (n + k))⁻¹ ≤ ((2 : ℝ) ^ (expAt s n + k))⁻¹ :=
    inv_anti₀ (by positivity) hle
  rw [pow_add, mul_inv] at hinv
  simpa only [one_div, inv_pow] using hinv

private lemma summable_term (s : ℕ → Bool) : Summable (term s) := by
  refine Summable.of_nonneg_of_le (term_nonneg s) (fun k => ?_)
    ((summable_geometric_two).mul_left ((2 : ℝ) ^ expAt s 0)⁻¹)
  simpa using term_add_le s 0 k

private lemma summable_term_shift (s : ℕ → Bool) (n : ℕ) :
    Summable (fun k : ℕ => term s (n + k)) :=
  (summable_term s).comp_injective (add_right_injective n)

private lemma vSeq_eq_part_add_tail (s : ℕ → Bool) (n : ℕ) :
    vSeq s = vPart s n + vTail s n := by
  have h := (summable_term s).sum_add_tsum_nat_add n
  simpa [vSeq, vPart, vTail, add_comm] using h.symm

private lemma vTail_lower (s : ℕ → Bool) (n : ℕ) :
    ((2 : ℝ) ^ expAt s n)⁻¹ ≤ vTail s n := by
  have h0 : term s (n + 0) ≤ vTail s n :=
    (summable_term_shift s n).le_tsum 0 fun k _ => term_nonneg s (n + k)
  simpa [term] using h0

private lemma vTail_upper (s : ℕ → Bool) (n : ℕ) :
    vTail s n ≤ 2 * ((2 : ℝ) ^ expAt s n)⁻¹ := by
  have hle : vTail s n ≤ ∑' k : ℕ, ((2 : ℝ) ^ expAt s n)⁻¹ * ((1 / 2 : ℝ) ^ k) :=
    (summable_term_shift s n).tsum_le_tsum (term_add_le s n)
      (summable_geometric_two.mul_left _)
  rw [tsum_mul_left, tsum_geometric_two] at hle
  linarith

private lemma vTail_pos (s : ℕ → Bool) (n : ℕ) : 0 < vTail s n :=
  lt_of_lt_of_le (by positivity) (vTail_lower s n)

private lemma vTail_le_eps (s : ℕ → Bool) (n : ℕ) :
    vTail s n ≤ 2 * ((2 : ℝ) ^ (tower n - 4 ^ n))⁻¹ := by
  refine (vTail_upper s n).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num) (tower_sub_pow_four_le_expAt s n))

private lemma vSeq_le_two (s : ℕ → Bool) : vSeq s ≤ 2 := by
  rw [vSeq_eq_part_add_tail s 0]
  have hp : vPart s 0 = 0 := by simp [vPart]
  have ht := vTail_upper s 0
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ expAt s 0 := one_le_pow₀ (by norm_num)
  have hinv : ((2 : ℝ) ^ expAt s 0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  linarith

private lemma abs_vPart_le_two (s : ℕ → Bool) (n : ℕ) : |vPart s n| ≤ 2 := by
  have hnn : 0 ≤ vPart s n := Finset.sum_nonneg fun k _ => term_nonneg s k
  have hle : vPart s n ≤ vSeq s := by
    rw [vSeq_eq_part_add_tail s n]; linarith [vTail_pos s n]
  rw [abs_of_nonneg hnn]; exact hle.trans (vSeq_le_two s)

private lemma abs_vSeq_le_two (s : ℕ → Bool) : |vSeq s| ≤ 2 := by
  have hnn : 0 ≤ vSeq s := tsum_nonneg (term_nonneg s)
  rw [abs_of_nonneg hnn]; exact vSeq_le_two s

/-- Strict lexicographic order on `ℕ → Bool`. -/
private def SeqLt (s₁ s₂ : ℕ → Bool) : Prop :=
  ∃ j₀ : ℕ, (∀ j < j₀, s₁ j = s₂ j) ∧ s₁ j₀ = false ∧ s₂ j₀ = true

private lemma seqLt_irrefl (s : ℕ → Bool) : ¬ SeqLt s s := by
  rintro ⟨j₀, -, h1, h2⟩; rw [h1] at h2; cases h2

private lemma seqLt_trans {a b c : ℕ → Bool} (h1 : SeqLt a b) (h2 : SeqLt b c) : SeqLt a c := by
  rcases h1 with ⟨i, hi, hai, hbi⟩
  rcases h2 with ⟨j, hj, hbj, hcj⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨i, fun k hk => (hi k hk).trans (hj k (lt_trans hk hij)),
      hai, (hj i hij).symm.trans hbi⟩
  · rw [hbi] at hbj; cases hbj
  · exact ⟨j, fun k hk => (hi k (lt_trans hk hji)).trans (hj k hk),
      (hi j hji).trans hbj, hcj⟩

private lemma seqLt_trichotomous (a b : ℕ → Bool) : SeqLt a b ∨ a = b ∨ SeqLt b a := by
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  · have hex : ∃ j : ℕ, a j ≠ b j := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    classical
    let j₀ := Nat.find hex
    have hj₀ : a j₀ ≠ b j₀ := Nat.find_spec hex
    have hlt : ∀ j < j₀, a j = b j := fun j hj => not_not.mp (Nat.find_min hex hj)
    cases ha : a j₀ <;> cases hb : b j₀
    · exact absurd (ha.trans hb.symm) hj₀
    · exact Or.inl ⟨j₀, hlt, ha, hb⟩
    · exact Or.inr (Or.inr ⟨j₀, fun j hj => (hlt j hj).symm, hb, ha⟩)
    · exact absurd (ha.trans hb.symm) hj₀

private lemma code_gap_of_seqLt {s₁ s₂ : ℕ → Bool} {j₀ n : ℕ}
    (heq : ∀ j < j₀, s₁ j = s₂ j) (h1 : s₁ j₀ = false) (h2 : s₂ j₀ = true) (hn : j₀ < n) :
    code s₁ n + 3 ^ (n - 1 - j₀) + 1 ≤ code s₂ n := by
  let f (s : ℕ → Bool) (j : Fin n) : ℕ := if s j.1 then 3 ^ (n - 1 - j.1) else 0
  have split_sum (s : ℕ → Bool) :
      (∑ j : Fin n, f s j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < j₀), f s j) +
        f s ⟨j₀, hn⟩ +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j₀ < j.1), f s j) := by
    have h12 : (∑ j : Fin n, f s j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ j₀), f s j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 ≤ j₀), f s j) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.1 ≤ j₀) (f s)).symm
    have hnot : Finset.univ.filter (fun j : Fin n => ¬ j.1 ≤ j₀) =
        Finset.univ.filter (fun j : Fin n => j₀ < j.1) := by ext j; simp
    have hle : Finset.univ.filter (fun j : Fin n => j.1 ≤ j₀) =
        insert (⟨j₀, hn⟩ : Fin n) (Finset.univ.filter (fun j : Fin n => j.1 < j₀)) := by
      ext j; simp [Fin.ext_iff]; omega
    have hnm : (⟨j₀, hn⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => j.1 < j₀) := by simp
    rw [h12, hnot, hle, Finset.sum_insert hnm, add_comm (f s ⟨j₀, hn⟩)]
  have hpre : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < j₀), f s₁ j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < j₀), f s₂ j) :=
    Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [f, heq j.1 hj]
  have hmid1 : f s₁ ⟨j₀, hn⟩ = 0 := by simp [f, h1]
  have hmid2 : f s₂ ⟨j₀, hn⟩ = 3 ^ (n - 1 - j₀) := by simp [f, h2]
  have htail1 : 2 * (∑ j ∈ Finset.univ.filter (fun j : Fin n => j₀ < j.1), f s₁ j) ≤
      3 ^ (n - 1 - j₀) - 1 := by
    let m := n - 1 - j₀
    have hle' : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j₀ < j.1), f s₁ j) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j₀ < j.1), 3 ^ (n - 1 - j.1) :=
      Finset.sum_le_sum fun j _ => by dsimp [f]; split_ifs <;> simp
    have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j₀ < j.1), 3 ^ (n - 1 - j.1)) =
        ∑ k ∈ Finset.range m, 3 ^ k := by
      refine Finset.sum_nbij' (fun j => n - 1 - j.1)
        (fun k => ⟨n - 1 - k, by omega⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr (by have := j.2; dsimp [m]; omega)
      · intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp [m] at hkm; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        ext; have := j.2; dsimp; omega
      · intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        dsimp [m] at hkm ⊢; omega
    have hmul := Nat.mul_le_mul_left 2 (hle'.trans_eq hbij)
    rwa [two_mul_sum_pow_three m] at hmul
  change 2 * (∑ j : Fin n, f s₁ j) + 3 ^ (n - 1 - j₀) + 1 ≤ 2 * (∑ j : Fin n, f s₂ j)
  rw [split_sum s₁, split_sum s₂, hpre, hmid1, hmid2]
  have hpos : 1 ≤ 3 ^ (n - 1 - j₀) := Nat.one_le_pow _ 3 (by norm_num)
  omega

private lemma vSeq_injective : Function.Injective vSeq := by
  have hlt : ∀ {a b : ℕ → Bool}, SeqLt a b → vSeq a < vSeq b := by
    intro a b ⟨j₀, heq, ha, hb⟩
    let n := j₀ + 1
    have hpart : vPart a n = vPart b n := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ j₀ := by have := Finset.mem_range.mp hk; dsimp [n] at this; omega
      have hc : code a k = code b k := by
        dsimp [code]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [heq j.1 (lt_of_lt_of_le j.2 hkn)]
      simp [term, expAt, hc]
    have hcg := code_gap_of_seqLt heq ha hb (show j₀ < n by dsimp [n]; omega)
    have hcb : code b n < tower n :=
      (code_lt_pow_four b n).trans_le (by have := two_mul_pow_four_le_tower n; omega)
    have hexp : expAt b n + 2 ≤ expAt a n := by
      have : 1 ≤ 3 ^ (n - 1 - j₀) := Nat.one_le_pow _ 3 (by norm_num)
      dsimp [expAt]; omega
    have hta := vTail_upper a n
    have htb := vTail_lower b n
    have hpow : (4 : ℝ) * (2 : ℝ) ^ expAt b n ≤ (2 : ℝ) ^ expAt a n := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
      rw [pow_add] at this; linarith
    have hinv : ((2 : ℝ) ^ expAt a n)⁻¹ ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ expAt b n)⁻¹ := by
      have := inv_anti₀ (by positivity) hpow
      rw [mul_inv] at this; linarith
    have hp1 : (0 : ℝ) < ((2 : ℝ) ^ expAt b n)⁻¹ := by positivity
    rw [vSeq_eq_part_add_tail a n, vSeq_eq_part_add_tail b n, hpart]
    linarith
  intro a b hab
  rcases seqLt_trichotomous a b with h | h | h
  · exact absurd hab (hlt h).ne
  · exact h
  · exact absurd hab (hlt h).ne'

private lemma tendsto_vTail_div_of_seqLt {a b : ℕ → Bool} (h : SeqLt a b) :
    Tendsto (fun n : ℕ => vTail a n / vTail b n) atTop (𝓝 0) := by
  rcases h with ⟨j₀, heq, ha, hb⟩
  have hpow3 : ∀ k : ℕ, k ≤ 3 ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
      rw [Nat.pow_succ]; omega
  refine squeeze_zero' (Eventually.of_forall fun n =>
      div_nonneg (vTail_pos a n).le (vTail_pos b n).le) ?_
    (by
      have h0 : Tendsto (fun n : ℕ => (2 : ℝ) * ((1 / 2 : ℝ) ^ (n - j₀))) atTop (𝓝 (2 * 0)) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_sub_atTop_nat j₀)).const_mul 2
      simpa only [mul_zero] using h0)
  filter_upwards [eventually_gt_atTop j₀] with n hn
  have hcg := code_gap_of_seqLt heq ha hb hn
  have hcb : code b n < tower n :=
    (code_lt_pow_four b n).trans_le (by have := two_mul_pow_four_le_tower n; omega)
  have h3 := hpow3 (n - 1 - j₀)
  have hexp : expAt b n + (n - j₀) ≤ expAt a n := by dsimp [expAt]; omega
  have hta := vTail_upper a n
  have htb := vTail_lower b n
  calc vTail a n / vTail b n
      ≤ (2 * ((2 : ℝ) ^ expAt a n)⁻¹) / ((2 : ℝ) ^ expAt b n)⁻¹ :=
        div_le_div₀ (by positivity) hta (by positivity) htb
    _ = 2 * ((2 : ℝ) ^ expAt b n / (2 : ℝ) ^ expAt a n) := by
        rw [div_inv_eq_mul, mul_assoc, inv_mul_eq_div]
    _ ≤ 2 * ((1 / 2 : ℝ) ^ (n - j₀)) := by
        have h1 : (2 : ℝ) ^ expAt b n / (2 : ℝ) ^ expAt a n ≤ (1 / 2 : ℝ) ^ (n - j₀) := by
          rw [div_le_iff₀ (by positivity), one_div, inv_pow,
            ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        linarith

private lemma vPart_int_mul (s : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    ∃ z : ℤ, ((2 : ℝ) ^ tower (n - 1)) * vPart s n = (z : ℝ) := by
  refine ⟨∑ k ∈ Finset.range n, (2 : ℤ) ^ (tower (n - 1) - expAt s k), ?_⟩
  dsimp [vPart, term]
  rw [Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
  have hle : expAt s k ≤ tower (n - 1) :=
    (expAt_le_tower s k).trans (tower_strictMono.monotone hkn)
  have hsplit : (2 : ℝ) ^ tower (n - 1) =
      (2 : ℝ) ^ (tower (n - 1) - expAt s k) * (2 : ℝ) ^ expAt s k := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hsplit, mul_inv_cancel_right₀ (by positivity)]
  push_cast; rfl

private lemma mvPoly_int_mul {m d : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (hd : P.totalDegree ≤ d) (s : Fin m → (ℕ → Bool)) {n : ℕ} (hn : 1 ≤ n) :
    ∃ z : ℤ,
      ((2 : ℝ) ^ (d * tower (n - 1))) *
        MvPolynomial.aeval (fun i => vPart (s i) n) P = (z : ℝ) := by
  classical
  let M := tower (n - 1)
  choose z hz using fun i : Fin m => vPart_int_mul (s i) hn
  rw [MvPolynomial.as_sum P, map_sum, Finset.mul_sum]
  refine ⟨∑ α ∈ P.support,
      MvPolynomial.coeff α P * (2 : ℤ) ^ ((d - α.sum fun _ c => c) * M) *
        ∏ i : Fin m, (z i) ^ (α i), ?_⟩
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : (α.sum fun _ c => c) ≤ d :=
    (MvPolynomial.le_totalDegree hα).trans hd
  have hsum_eq : (α.sum fun _ c => c) = ∑ i : Fin m, α i := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hpow_split : (2 : ℝ) ^ (d * M) =
      (2 : ℝ) ^ ((d - α.sum fun _ c => c) * M) * ∏ i : Fin m, ((2 : ℝ) ^ M) ^ (α i) := by
    have hpr : (∏ i : Fin m, ((2 : ℝ) ^ M) ^ (α i)) = (2 : ℝ) ^ ((∑ i : Fin m, α i) * M) := by
      calc ∏ i : Fin m, ((2 : ℝ) ^ M) ^ (α i)
          = ∏ i : Fin m, (2 : ℝ) ^ (M * α i) :=
            Finset.prod_congr rfl fun i _ => (pow_mul (2 : ℝ) M (α i)).symm
        _ = (2 : ℝ) ^ (∑ i : Fin m, M * α i) :=
            Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin m => M * α i) (2 : ℝ)
        _ = (2 : ℝ) ^ ((∑ i : Fin m, α i) * M) := by
            rw [← Finset.mul_sum, mul_comm]
    rw [hpr, ← hsum_eq, ← pow_add, ← add_mul, Nat.sub_add_cancel hdeg]
  have hprod : (∏ i : Fin m, ((2 : ℝ) ^ M) ^ (α i)) *
      (α.prod fun i e => vPart (s i) n ^ e) =
      ∏ i : Fin m, ((z i : ℝ) ^ (α i)) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_pow, hz i]
  set cα : ℤ := MvPolynomial.coeff α P
  have haev_m : MvPolynomial.aeval (fun i => vPart (s i) n)
      (MvPolynomial.monomial α cα) =
      (cα : ℝ) * α.prod fun i e => vPart (s i) n ^ e := by
    simp [MvPolynomial.aeval_monomial]
  rw [haev_m]
  calc (2 : ℝ) ^ (d * M) * ((cα : ℝ) * α.prod fun i e => vPart (s i) n ^ e)
      = (cα : ℝ) * (2 : ℝ) ^ ((d - α.sum fun _ c => c) * M) *
          ((∏ i : Fin m, ((2 : ℝ) ^ M) ^ (α i)) * α.prod fun i e => vPart (s i) n ^ e) := by
        rw [hpow_split]; ring
    _ = _ := by rw [hprod]; push_cast; ring

private lemma hasDerivAt_mvPoly_line {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (a b : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => MvPolynomial.aeval (fun i => a i + u * b i) P)
      (∑ i : Fin m,
        MvPolynomial.aeval (fun j => a j + t * b j) (MvPolynomial.pderiv i P) * b i) t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
    exact hasDerivAt_const t _
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p k hp =>
    have hk : HasDerivAt (fun u : ℝ => a k + u * b k) (b k) t := by
      simpa using ((hasDerivAt_id t).mul_const (b k)).const_add (a k)
    have hmul := hp.mul hk
    have hfn : (fun u : ℝ => MvPolynomial.aeval (fun i => a i + u * b i) (p * MvPolynomial.X k)) =
        fun u : ℝ => MvPolynomial.aeval (fun i => a i + u * b i) p * (a k + u * b k) := by
      ext u; simp
    have hder :
        (∑ i : Fin m,
          MvPolynomial.aeval (fun j => a j + t * b j)
            (MvPolynomial.pderiv i (p * MvPolynomial.X k)) * b i) =
        (∑ i : Fin m,
          MvPolynomial.aeval (fun j => a j + t * b j) (MvPolynomial.pderiv i p) * b i) *
            (a k + t * b k) +
        MvPolynomial.aeval (fun j => a j + t * b j) p * b k := by
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, map_add,
        Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply, map_mul, add_mul]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ i : Fin m,
          MvPolynomial.aeval (fun j => a j + t * b j) p *
            MvPolynomial.aeval (fun j => a j + t * b j)
              (if k = i then (1 : MvPolynomial (Fin m) ℤ) else 0) * b i) =
          MvPolynomial.aeval (fun j => a j + t * b j) p * b k := by
        have hite : ∀ i : Fin m,
            MvPolynomial.aeval (fun j => a j + t * b j) p *
              MvPolynomial.aeval (fun j => a j + t * b j)
                (if k = i then (1 : MvPolynomial (Fin m) ℤ) else 0) * b i =
            if k = i then MvPolynomial.aeval (fun j => a j + t * b j) p * b k else 0 := by
          intro i; split_ifs with h
          · subst h; simp
          · simp
        simp_rw [hite]; simp
      have h2 : (∑ i : Fin m,
          MvPolynomial.aeval (fun j => a j + t * b j)
              (MvPolynomial.X k : MvPolynomial (Fin m) ℤ) *
            MvPolynomial.aeval (fun j => a j + t * b j) (MvPolynomial.pderiv i p) * b i) =
          (∑ i : Fin m,
            MvPolynomial.aeval (fun j => a j + t * b j) (MvPolynomial.pderiv i p) * b i) *
            (a k + t * b k) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [MvPolynomial.aeval_X]; ring
      rw [h1, h2]; ring
    rw [hfn, hder]; exact hmul

private lemma continuous_mvPoly_aeval {m : ℕ} (Q : MvPolynomial (Fin m) ℤ) :
    Continuous (fun z : Fin m → ℝ => MvPolynomial.aeval z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add p q hp hq =>
    have h := hp.add hq
    exact h.congr fun z => (map_add _ p q).symm
  | mul_X p i hp =>
    have h := hp.mul (continuous_apply i)
    exact h.congr fun z => by simp

private lemma mvPoly_lipschitz_box {m : ℕ} (P : MvPolynomial (Fin m) ℤ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Fin m → ℝ,
      (∀ i, |x i| ≤ 2) → (∀ i, |y i| ≤ 2) →
      |MvPolynomial.aeval x P - MvPolynomial.aeval y P| ≤ L * ∑ i : Fin m, |x i - y i| := by
  let Bbox : Set (Fin m → ℝ) := pi univ fun _ => Icc (-2 : ℝ) 2
  have hBcpt : IsCompact Bbox := isCompact_univ_pi fun _ => isCompact_Icc
  have hcont (i : Fin m) : Continuous (fun z : Fin m → ℝ =>
      |MvPolynomial.aeval z (MvPolynomial.pderiv i P)|) :=
    continuous_abs.comp (continuous_mvPoly_aeval _)
  have hbd (i : Fin m) : ∃ Mi : ℝ, 0 ≤ Mi ∧
      ∀ z ∈ Bbox, |MvPolynomial.aeval z (MvPolynomial.pderiv i P)| ≤ Mi := by
    rcases hBcpt.exists_bound_of_continuousOn (hcont i).continuousOn with ⟨Mi, hMi⟩
    refine ⟨max Mi 0, le_max_right _ _, fun z hz => ?_⟩
    have := hMi z hz; rw [Real.norm_eq_abs, abs_abs] at this
    exact this.trans (le_max_left _ _)
  choose Mi hMi_nn hMi using hbd
  let L : ℝ := ∑ i : Fin m, Mi i
  refine ⟨L, Finset.sum_nonneg fun i _ => hMi_nn i, fun x y hx hy => ?_⟩
  let g : ℝ → ℝ := fun u => MvPolynomial.aeval (fun i => y i + u * (x i - y i)) P
  have hdiff : ∀ u : ℝ, HasDerivAt g
      (∑ i : Fin m,
        MvPolynomial.aeval (fun j => y j + u * (x j - y j)) (MvPolynomial.pderiv i P) *
          (x i - y i)) u :=
    hasDerivAt_mvPoly_line P y (fun i => x i - y i)
  have hcont_g : ContinuousOn g (Icc 0 1) :=
    fun u _ => (hdiff u).continuousAt.continuousWithinAt
  have hdiff_g : DifferentiableOn ℝ g (Ioo 0 1) :=
    fun u _ => (hdiff u).differentiableAt.differentiableWithinAt
  rcases exists_deriv_eq_slope g zero_lt_one hcont_g hdiff_g with ⟨t, ht, hslope⟩
  have hg1 : g 1 = MvPolynomial.aeval x P := by
    dsimp [g]; congr 1; ext i; ring
  have hg0 : g 0 = MvPolynomial.aeval y P := by
    dsimp [g]; congr 1; ext i; ring
  rw [hg1, hg0, sub_zero, div_one, (hdiff t).deriv] at hslope
  have hzt : (fun j : Fin m => y j + t * (x j - y j)) ∈ Bbox := by
    intro j _
    rcases abs_le.mp (hx j) with ⟨hx1, hx2⟩
    rcases abs_le.mp (hy j) with ⟨hy1, hy2⟩
    constructor <;> nlinarith [ht.1, ht.2]
  rw [← hslope]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin m,
        |MvPolynomial.aeval (fun j => y j + t * (x j - y j)) (MvPolynomial.pderiv i P) *
          (x i - y i)|
      ≤ ∑ i : Fin m, Mi i * |x i - y i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hMi i _ hzt) (abs_nonneg _)
    _ ≤ ∑ i : Fin m, L * |x i - y i| := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact Finset.single_le_sum (fun k _ => hMi_nn k) (Finset.mem_univ i)
    _ = L * ∑ i : Fin m, |x i - y i| := (Finset.mul_sum _ _ _).symm

private lemma exists_pderiv_ne_zero {m : ℕ} {P : MvPolynomial (Fin m) ℤ}
    (hd : 1 ≤ P.totalDegree) : ∃ i : Fin m, MvPolynomial.pderiv i P ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsupp : ∀ α ∈ P.support, (α.sum fun _ c => c) = 0 := by
    intro α hα
    by_contra hne
    have hex : ∃ i : Fin m, α i ≠ 0 := by
      by_contra h0; push Not at h0
      exact hne (Finset.sum_eq_zero fun i _ => by simp [h0 i])
    rcases hex with ⟨i, hi⟩
    have hc : MvPolynomial.coeff (α - Finsupp.single i 1) (MvPolynomial.pderiv i P) = 0 := by
      rw [hall i]; simp
    rw [MvPolynomial.coeff_pderiv] at hc
    have hadd : α - Finsupp.single i 1 + Finsupp.single i 1 = α := by
      ext j; by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
    rw [hadd] at hc
    set β : Fin m →₀ ℕ := α - Finsupp.single i 1
    have hpos : (β i : ℤ) + 1 ≠ 0 := by
      have : (0 : ℤ) ≤ (β i : ℤ) := Int.natCast_nonneg _
      omega
    have hp0 : MvPolynomial.coeff α P = 0 :=
      (mul_eq_zero.mp hc).resolve_right hpos
    exact (MvPolynomial.mem_support_iff.mp hα) hp0
  have htd : P.totalDegree = 0 := by
    rw [MvPolynomial.totalDegree]
    exact le_antisymm (Finset.sup_le fun α hα => (hsupp α hα).le) (Nat.zero_le _)
  omega

private lemma pderiv_totalDegree_lt {m : ℕ} (i : Fin m) {P : MvPolynomial (Fin m) ℤ}
    (hd : 1 ≤ P.totalDegree) : (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine (Finset.sup_lt_iff (show ⊥ < P.totalDegree from Nat.pos_of_ne_zero (by omega))).mpr
    fun β hβ => ?_
  have hc : MvPolynomial.coeff β (MvPolynomial.pderiv i P) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hβ
  rw [MvPolynomial.coeff_pderiv] at hc
  have hα : β + Finsupp.single i 1 ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr fun h0 => hc (by simp [h0])
  have hle := MvPolynomial.le_totalDegree hα
  have hsum : ((β + Finsupp.single i 1).sum fun _ c => c) = (β.sum fun _ c => c) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

private lemma mvPoly_eval_vSeq_ne_zero :
    ∀ (d m : ℕ) (s : Fin m → (ℕ → Bool)),
      (∀ i j : Fin m, i < j → SeqLt (s i) (s j)) →
      ∀ P : MvPolynomial (Fin m) ℤ, P.totalDegree ≤ d → P ≠ 0 →
        MvPolynomial.aeval (fun i => vSeq (s i)) P ≠ 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro m s hs P hd hP hval
    by_cases hd0 : P.totalDegree = 0
    · have hC : P = MvPolynomial.C (MvPolynomial.coeff 0 P) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
      have hc0 : MvPolynomial.coeff 0 P ≠ 0 := fun h0 =>
        hP (by rw [hC, h0, map_zero])
      rw [hC, MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast] at hval
      exact hc0 (Int.cast_eq_zero.mp hval)
    · have hd1 : 1 ≤ P.totalDegree := Nat.pos_of_ne_zero hd0
      -- First prove `aeval (vPart (s ·) n) P = 0` for all sufficiently large `n`.
      rcases mvPoly_lipschitz_box P with ⟨L, hL, hLip⟩
      obtain ⟨Cnat, hCnat⟩ := exists_nat_gt (2 * L * (m : ℝ) + 1)
      have hpart_zero : ∃ N₁ : ℕ, ∀ n ≥ N₁,
          MvPolynomial.aeval (fun i => vPart (s i) n) P = 0 := by
        refine ⟨d + Cnat + 4, fun n hn => ?_⟩
        have hn1 : 1 ≤ n := by omega
        rcases mvPoly_int_mul P hd s hn1 with ⟨z, hz⟩
        have hdiff := hLip (fun i => vPart (s i) n) (fun i => vSeq (s i))
          (fun i => abs_vPart_le_two (s i) n) (fun i => abs_vSeq_le_two (s i))
        rw [hval, sub_zero] at hdiff
        have hsum_le : (∑ i : Fin m, |vPart (s i) n - vSeq (s i)|) ≤
            (m : ℝ) * (2 * ((2 : ℝ) ^ (tower n - 4 ^ n))⁻¹) := by
          calc ∑ i : Fin m, |vPart (s i) n - vSeq (s i)|
              ≤ ∑ _i : Fin m, (2 * ((2 : ℝ) ^ (tower n - 4 ^ n))⁻¹) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hsub : vPart (s i) n - vSeq (s i) = -vTail (s i) n := by
                  linarith [vSeq_eq_part_add_tail (s i) n]
                rw [hsub, abs_neg, abs_of_pos (vTail_pos (s i) n)]
                exact vTail_le_eps (s i) n
            _ = _ := by simp
        have hbd1 : |MvPolynomial.aeval (fun i => vPart (s i) n) P| ≤
            (Cnat : ℝ) * ((2 : ℝ) ^ (tower n - 4 ^ n))⁻¹ := by
          have h1 := hdiff.trans (mul_le_mul_of_nonneg_left hsum_le hL)
          have h2 : L * ((m : ℝ) * (2 * ((2 : ℝ) ^ (tower n - 4 ^ n))⁻¹)) =
              (2 * L * (m : ℝ)) * ((2 : ℝ) ^ (tower n - 4 ^ n))⁻¹ := by ring
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        -- Show `d * tower (n - 1) + Cnat + 1 ≤ tower n - 4 ^ n`
        set k := tower (n - 1)
        have hkn : n - 1 + 16 ≤ k := tower_ge_add (n - 1)
        have hsq : k * k < tower n := by
          have : tower n = 2 ^ k := by
            cases n with
            | zero => omega
            | succ n' => rfl
          rw [this]; exact two_pow_gt_sq k (by omega)
        have hhalf : tower n ≤ 2 * (tower n - 4 ^ n) := half_tower_le_sub_pow_four n
        have hexp_big : d * k + Cnat + 1 ≤ tower n - 4 ^ n := by
          have hdk : 2 * (d * k + Cnat + 1) ≤ k * k := by
            have h1 : 2 * d + 2 ≤ k := by
              have hn2 : 2 ≤ n := by omega
              have hk_eq : k = 2 ^ tower (n - 2) := by
                dsimp [k]
                obtain ⟨r, hr⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
                rw [hr]; rfl
              have ht2 : n - 2 + 16 ≤ tower (n - 2) := tower_ge_add (n - 2)
              have h2p : ∀ t : ℕ, 2 * t ≤ 2 ^ (t + 2) := fun t => by
                induction t with
                | zero => norm_num
                | succ t iht =>
                  have hge : 2 ≤ 2 ^ (t + 2) :=
                    le_trans (by norm_num : 2 ≤ 2 ^ 1)
                      (Nat.pow_le_pow_right (by norm_num) (by omega))
                  rw [Nat.pow_succ]; omega
              have hle1 : 2 * (d + 1) ≤ 2 ^ (d + 3) := h2p (d + 1)
              have hle2 : 2 ^ (d + 3) ≤ 2 ^ tower (n - 2) :=
                Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            have h2 : 2 * Cnat + 2 ≤ 2 * k := by omega
            calc 2 * (d * k + Cnat + 1)
                = (2 * d) * k + (2 * Cnat + 2) := by ring
              _ ≤ (2 * d) * k + 2 * k := Nat.add_le_add_left h2 _
              _ = (2 * d + 2) * k := by ring
              _ ≤ k * k := Nat.mul_le_mul_right k h1
          have htw := two_mul_pow_four_le_tower n
          omega
        have hCpow : (Cnat : ℝ) < (2 : ℝ) ^ (Cnat + 1) := by
          have hnat : Cnat < 2 ^ (Cnat + 1) :=
            lt_trans Nat.lt_two_pow_self
              (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self Cnat))
          exact_mod_cast hnat
        have hz_lt : |(z : ℝ)| < 1 := by
          rw [← hz, abs_mul, abs_of_pos (by positivity)]
          calc (2 : ℝ) ^ (d * k) * |MvPolynomial.aeval (fun i => vPart (s i) n) P|
              ≤ (2 : ℝ) ^ (d * k) * ((Cnat : ℝ) * ((2 : ℝ) ^ (tower n - 4 ^ n))⁻¹) :=
                mul_le_mul_of_nonneg_left hbd1 (by positivity)
            _ < (2 : ℝ) ^ (d * k) * ((2 : ℝ) ^ (Cnat + 1) * ((2 : ℝ) ^ (tower n - 4 ^ n))⁻¹) := by
                refine mul_lt_mul_of_pos_left ?_ (by positivity)
                exact mul_lt_mul_of_pos_right hCpow (by positivity)
            _ = (2 : ℝ) ^ (d * k + Cnat + 1) / (2 : ℝ) ^ (tower n - 4 ^ n) := by
                rw [← mul_assoc, ← pow_add, ← add_assoc, div_eq_mul_inv]
            _ ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) hexp_big)
        have hz0 : z = 0 := by
          have hzi : |z| < 1 := by exact_mod_cast hz_lt
          rcases abs_lt.mp hzi with ⟨_, _⟩; omega
        rw [hz0, Int.cast_zero] at hz
        exact (mul_eq_zero.mp hz).resolve_left (by positivity)
      rcases hpart_zero with ⟨N₁, hN₁⟩
      -- Pick the largest variable index `i₀` with `pderiv i₀ P ≠ 0`.
      classical
      let S : Finset (Fin m) := Finset.univ.filter fun i => MvPolynomial.pderiv i P ≠ 0
      have hSne : S.Nonempty := by
        rcases exists_pderiv_ne_zero hd1 with ⟨i, hi⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i₀ : Fin m := S.max' hSne
      have hi₀_ne : MvPolynomial.pderiv i₀ P ≠ 0 :=
        (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hi₀_max : ∀ i : Fin m, i₀ < i → MvPolynomial.pderiv i P = 0 := by
        intro i hi
        by_contra hne
        exact not_le.mpr hi (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
      have hi₀_deg : (MvPolynomial.pderiv i₀ P).totalDegree < d :=
        lt_of_lt_of_le (pderiv_totalDegree_lt i₀ hd1) hd
      have hc_ne : MvPolynomial.aeval (fun i => vSeq (s i)) (MvPolynomial.pderiv i₀ P) ≠ 0 :=
        ih _ hi₀_deg m s hs _ le_rfl hi₀_ne
      -- Apply MVT along segment from `vPart (s ·) n` to `vSeq (s ·)` for each `n ≥ N₁`.
      have hmvt : ∀ n ≥ N₁, ∃ t ∈ Ioo (0 : ℝ) 1,
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => i ≤ i₀),
            MvPolynomial.aeval
              (fun j => vPart (s j) n + t * vTail (s j) n)
              (MvPolynomial.pderiv i P) * vTail (s i) n) = 0 := by
        intro n hn
        let g : ℝ → ℝ := fun u =>
          MvPolynomial.aeval (fun j => vPart (s j) n + u * vTail (s j) n) P
        have hdg := hasDerivAt_mvPoly_line P (fun j => vPart (s j) n) (fun j => vTail (s j) n)
        rcases exists_deriv_eq_slope g zero_lt_one
          (fun u _ => (hdg u).continuousAt.continuousWithinAt)
          (fun u _ => (hdg u).differentiableAt.differentiableWithinAt) with ⟨t, ht, hsl⟩
        have hg0 : g 0 = 0 := by simpa [g] using hN₁ n hn
        have hg1 : g 1 = 0 := by
          have : (fun j : Fin m => vPart (s j) n + 1 * vTail (s j) n) =
              fun j => vSeq (s j) := by
            ext j; simpa using (vSeq_eq_part_add_tail (s j) n).symm
          dsimp [g]; rw [this]; exact hval
        rw [hg0, hg1, sub_zero, zero_div, (hdg t).deriv] at hsl
        refine ⟨t, ht, ?_⟩
        rw [← hsl]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
        simp [hi₀_max i hi]
      let tSeq : ℕ → ℝ := fun k => Classical.choose (hmvt (N₁ + k) (Nat.le_add_right N₁ k))
      have htSeq : ∀ k : ℕ, tSeq k ∈ Ioo (0 : ℝ) 1 :=
        fun k => (Classical.choose_spec (hmvt (N₁ + k) (Nat.le_add_right N₁ k))).1
      have hzeroSeq : ∀ k : ℕ,
          MvPolynomial.aeval
            (fun j => vPart (s j) (N₁ + k) + tSeq k * vTail (s j) (N₁ + k))
            (MvPolynomial.pderiv i₀ P) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => i < i₀),
            MvPolynomial.aeval
              (fun j => vPart (s j) (N₁ + k) + tSeq k * vTail (s j) (N₁ + k))
              (MvPolynomial.pderiv i P) *
              (vTail (s i) (N₁ + k) / vTail (s i₀) (N₁ + k))) = 0 := by
        intro k
        have hs0 := (Classical.choose_spec (hmvt (N₁ + k) (Nat.le_add_right N₁ k))).2
        have hpos : (vTail (s i₀) (N₁ + k)) ≠ 0 := (vTail_pos (s i₀) (N₁ + k)).ne'
        have hfilt : Finset.univ.filter (fun i : Fin m => i ≤ i₀) =
            insert i₀ (Finset.univ.filter (fun i : Fin m => i < i₀)) := by
          ext i; simp [le_iff_eq_or_lt]
        have hnm : i₀ ∉ Finset.univ.filter (fun i : Fin m => i < i₀) := by simp
        have hs0' :
            MvPolynomial.aeval
              (fun j => vPart (s j) (N₁ + k) + tSeq k * vTail (s j) (N₁ + k))
              (MvPolynomial.pderiv i₀ P) * vTail (s i₀) (N₁ + k) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin m => i < i₀),
              MvPolynomial.aeval
                (fun j => vPart (s j) (N₁ + k) + tSeq k * vTail (s j) (N₁ + k))
                (MvPolynomial.pderiv i P) * vTail (s i) (N₁ + k)) = 0 := by
          let fk : Fin m → ℝ := fun i =>
            MvPolynomial.aeval
              (fun j => vPart (s j) (N₁ + k) + tSeq k * vTail (s j) (N₁ + k))
              (MvPolynomial.pderiv i P) * vTail (s i) (N₁ + k)
          change fk i₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i < i₀), fk i = 0
          rw [← Finset.sum_insert hnm, ← hfilt]; exact hs0
        have hdiv : (MvPolynomial.aeval
              (fun j => vPart (s j) (N₁ + k) + tSeq k * vTail (s j) (N₁ + k))
              (MvPolynomial.pderiv i₀ P) * vTail (s i₀) (N₁ + k) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => i < i₀),
              MvPolynomial.aeval
                (fun j => vPart (s j) (N₁ + k) + tSeq k * vTail (s j) (N₁ + k))
                (MvPolynomial.pderiv i P) * vTail (s i) (N₁ + k)) /
            vTail (s i₀) (N₁ + k) = 0 := by rw [hs0', zero_div]
        rw [add_div, mul_div_cancel_right₀ _ hpos, Finset.sum_div] at hdiv
        simpa only [mul_div_assoc] using hdiv
      have hpt_lim : Tendsto
          (fun k : ℕ => fun j : Fin m =>
            vPart (s j) (N₁ + k) + tSeq k * vTail (s j) (N₁ + k))
          atTop (𝓝 fun j : Fin m => vSeq (s j)) := by
        rw [tendsto_pi_nhds]
        intro j
        have htail0 : Tendsto (fun k : ℕ => vTail (s j) (N₁ + k)) atTop (𝓝 0) := by
          refine squeeze_zero (fun k => (vTail_pos (s j) (N₁ + k)).le)
            (fun k => vTail_le_eps (s j) (N₁ + k)) ?_
          have hsub_ge : ∀ n : ℕ, n ≤ tower n - 4 ^ n := fun n => by
            have h1 := half_tower_le_sub_pow_four n
            have h2 := tower_ge_add n
            have h3 : 2 * n ≤ tower n := by
              cases n with
              | zero => simp [tower]
              | succ r =>
                have hr : r + 16 ≤ tower r := tower_ge_add r
                have h2p : ∀ t : ℕ, 2 * (t + 1) ≤ 2 ^ (t + 3) := fun t => by
                  induction t with
                  | zero => norm_num
                  | succ t iht => rw [Nat.pow_succ]; omega
                have ha := h2p r
                have hb : 2 ^ (r + 3) ≤ 2 ^ tower r :=
                  Nat.pow_le_pow_right (by norm_num) (by omega)
                change 2 * (r + 1) ≤ 2 ^ tower r
                omega
            omega
          refine squeeze_zero (fun _ => by positivity)
            (fun k => show 2 * ((2 : ℝ) ^ (tower (N₁ + k) - 4 ^ (N₁ + k)))⁻¹ ≤
                2 * ((1 / 2 : ℝ) ^ k) by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              rw [one_div, inv_pow]
              exact inv_anti₀ (by positivity)
                (pow_le_pow_right₀ (by norm_num)
                  ((Nat.le_add_left k N₁).trans (hsub_ge (N₁ + k))))) ?_
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (2 : ℝ)
        have hdiff0 : Tendsto (fun k : ℕ =>
            (vPart (s j) (N₁ + k) + tSeq k * vTail (s j) (N₁ + k)) - vSeq (s j))
            atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) htail0
          rw [Real.norm_eq_abs, vSeq_eq_part_add_tail (s j) (N₁ + k)]
          have : vPart (s j) (N₁ + k) + tSeq k * vTail (s j) (N₁ + k) -
              (vPart (s j) (N₁ + k) + vTail (s j) (N₁ + k)) =
              -(1 - tSeq k) * vTail (s j) (N₁ + k) := by ring
          rw [this, abs_mul, abs_neg,
            abs_of_pos (sub_pos.mpr (htSeq k).2),
            abs_of_pos (vTail_pos (s j) (N₁ + k))]
          exact mul_le_of_le_one_left (vTail_pos (s j) (N₁ + k)).le (by linarith [(htSeq k).1])
        simpa using hdiff0.add_const (vSeq (s j))
      have hpoly_lim (i : Fin m) : Tendsto
          (fun k : ℕ => MvPolynomial.aeval
            (fun j => vPart (s j) (N₁ + k) + tSeq k * vTail (s j) (N₁ + k))
            (MvPolynomial.pderiv i P))
          atTop (𝓝 (MvPolynomial.aeval (fun j => vSeq (s j)) (MvPolynomial.pderiv i P))) :=
        ((continuous_mvPoly_aeval _).tendsto _).comp hpt_lim
      have hsum_lim : Tendsto
          (fun k : ℕ =>
            MvPolynomial.aeval
              (fun j => vPart (s j) (N₁ + k) + tSeq k * vTail (s j) (N₁ + k))
              (MvPolynomial.pderiv i₀ P) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => i < i₀),
              MvPolynomial.aeval
                (fun j => vPart (s j) (N₁ + k) + tSeq k * vTail (s j) (N₁ + k))
                (MvPolynomial.pderiv i P) *
                (vTail (s i) (N₁ + k) / vTail (s i₀) (N₁ + k)))
          atTop (𝓝 (MvPolynomial.aeval (fun j => vSeq (s j)) (MvPolynomial.pderiv i₀ P))) := by
        have hrest : Tendsto
            (fun k : ℕ => ∑ i ∈ Finset.univ.filter (fun i : Fin m => i < i₀),
              MvPolynomial.aeval
                (fun j => vPart (s j) (N₁ + k) + tSeq k * vTail (s j) (N₁ + k))
                (MvPolynomial.pderiv i P) *
                (vTail (s i) (N₁ + k) / vTail (s i₀) (N₁ + k)))
            atTop (𝓝 0) := by
          have h0 : (0 : ℝ) = ∑ _i ∈ Finset.univ.filter (fun i : Fin m => i < i₀), (0 : ℝ) := by
            simp
          rw [h0]
          refine tendsto_finsetSum
            (Finset.univ.filter fun i : Fin m => i < i₀) fun i hi => ?_
          have hlt : i < i₀ := (Finset.mem_filter.mp hi).2
          have hadd : Tendsto (fun k : ℕ => N₁ + k) atTop atTop := by
            simpa only [add_comm N₁] using tendsto_add_atTop_nat N₁
          have hrat : Tendsto
              (fun k : ℕ => vTail (s i) (N₁ + k) / vTail (s i₀) (N₁ + k))
              atTop (𝓝 0) :=
            (tendsto_vTail_div_of_seqLt (hs i i₀ hlt)).comp hadd
          simpa using (hpoly_lim i).mul hrat
        simpa using (hpoly_lim i₀).add hrest
      have hconst0 : Tendsto
          (fun _ : ℕ => (0 : ℝ)) atTop
          (𝓝 (MvPolynomial.aeval (fun j => vSeq (s j)) (MvPolynomial.pderiv i₀ P))) :=
        hsum_lim.congr fun k => hzeroSeq k
      exact hc_ne (tendsto_nhds_unique hconst0 tendsto_const_nhds)

private lemma clear_rat_denom {ι : Type*} (Q : MvPolynomial ι ℚ) (hQ : Q ≠ 0) :
    ∃ (D : ℕ) (P : MvPolynomial ι ℤ), 0 < D ∧ P ≠ 0 ∧
      MvPolynomial.C (D : ℚ) * Q = MvPolynomial.map (Int.castRingHom ℚ) P := by
  classical
  let D : ℕ := ∏ α ∈ Q.support, (MvPolynomial.coeff α Q).den
  have hD : 0 < D := Finset.prod_pos fun α _ => (MvPolynomial.coeff α Q).pos
  have hint : ∀ α : ι →₀ ℕ, ∃ z : ℤ, (D : ℚ) * MvPolynomial.coeff α Q = (z : ℚ) := by
    intro α
    by_cases hα : α ∈ Q.support
    · have hdvd : (MvPolynomial.coeff α Q).den ∣ D := Finset.dvd_prod_of_mem _ hα
      rcases hdvd with ⟨k, hk⟩
      refine ⟨(k : ℤ) * (MvPolynomial.coeff α Q).num, ?_⟩
      rw [hk]; push_cast
      have hmul := Rat.mul_den_eq_num (MvPolynomial.coeff α Q)
      calc ((MvPolynomial.coeff α Q).den : ℚ) * (k : ℚ) * MvPolynomial.coeff α Q
          = (k : ℚ) * (MvPolynomial.coeff α Q * ((MvPolynomial.coeff α Q).den : ℚ)) := by ring
        _ = (k : ℚ) * ((MvPolynomial.coeff α Q).num : ℚ) := by rw [hmul]
    · simp only [MvPolynomial.mem_support_iff, not_not] at hα
      exact ⟨0, by simp [hα]⟩
  choose z hz using hint
  let P : MvPolynomial ι ℤ :=
    ∑ α ∈ Q.support, MvPolynomial.monomial α (z α)
  have hmap : MvPolynomial.C (D : ℚ) * Q = MvPolynomial.map (Int.castRingHom ℚ) P := by
    ext α
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, eq_intCast]
    dsimp [P]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hα : α ∈ Q.support
    · simp [hα, hz α]
    · simp only [hα, ↓reduceIte, Finset.sum_ite_eq', Int.cast_zero]
      simp only [MvPolynomial.mem_support_iff, not_not] at hα
      simp [hα]
  have hP : P ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hmap
    have hD0 : (MvPolynomial.C (D : ℚ) : MvPolynomial ι ℚ) ≠ 0 := by
      intro hc
      have h0c : MvPolynomial.coeff 0 (MvPolynomial.C (D : ℚ) : MvPolynomial ι ℚ) = 0 := by
        simp [hc]
      rw [MvPolynomial.coeff_C, if_pos rfl] at h0c
      exact (Nat.cast_ne_zero.mpr hD.ne') h0c
    exact hQ ((mul_eq_zero.mp hmap).resolve_left hD0)
  exact ⟨D, P, hD, hP, hmap⟩

private lemma sort_finset_seq :
    ∀ S : Finset (ℕ → Bool),
      ∃ e : Fin S.card ≃ S, ∀ i j : Fin S.card, i < j → SeqLt (e i).1 (e j).1 := by
  classical
  intro S
  obtain ⟨n, hn⟩ : ∃ n, S.card = n := ⟨S.card, rfl⟩
  induction n generalizing S with
  | zero =>
    have : IsEmpty (Fin S.card) := by rw [hn]; infer_instance
    have : IsEmpty S := by
      refine ⟨fun x => ?_⟩
      have : 0 < S.card := Finset.card_pos.mpr ⟨x.1, x.2⟩
      omega
    exact ⟨Equiv.equivOfIsEmpty (Fin S.card) S, fun i => absurd i.2 (by simp [hn])⟩
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hex_min : ∃ m ∈ S, ∀ x ∈ S, x = m ∨ SeqLt m x := by
      revert hne; refine Finset.induction_on S (by simp) ?_
      intro a T ha ihT _
      by_cases hT : T.Nonempty
      · rcases ihT hT with ⟨m, hm, hmin⟩
        rcases seqLt_trichotomous a m with ham | rfl | hma
        · refine ⟨a, Finset.mem_insert_self a T, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact Or.inl rfl
          · rcases hmin x hxT with rfl | hmx
            · exact Or.inr ham
            · exact Or.inr (seqLt_trans ham hmx)
        · exact absurd hm ha
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact Or.inr hma
          · exact hmin x hxT
      · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
        exact ⟨a, Finset.mem_singleton_self a, fun x hx => Or.inl (Finset.mem_singleton.mp hx)⟩
    rcases hex_min with ⟨m, hm, hmin⟩
    let T := S.erase m
    have hcardT : T.card = k := by rw [Finset.card_erase_of_mem hm, hn]; omega
    rcases ih T hcardT with ⟨eT, heT⟩
    let toF : Fin (k + 1) → S :=
      Fin.cases ⟨m, hm⟩ fun i =>
        ⟨(eT (i.cast hcardT.symm)).1, Finset.mem_of_mem_erase (eT (i.cast hcardT.symm)).2⟩
    have htoF_inj : Function.Injective toF := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · intro _; rfl
      · intro hij
        have hne' : (eT (j'.cast hcardT.symm)).1 ≠ m :=
          Finset.ne_of_mem_erase (eT (j'.cast hcardT.symm)).2
        exact absurd (congrArg Subtype.val hij).symm hne'
      · intro hij
        have hne' : (eT (i'.cast hcardT.symm)).1 ≠ m :=
          Finset.ne_of_mem_erase (eT (i'.cast hcardT.symm)).2
        exact absurd (congrArg Subtype.val hij) hne'
      · intro hij
        have hv : (eT (i'.cast hcardT.symm)).1 = (eT (j'.cast hcardT.symm)).1 := by
          simpa [toF] using congrArg Subtype.val hij
        have := eT.injective (Subtype.ext hv)
        exact congrArg Fin.succ (Fin.ext (by simpa using congrArg Fin.val this))
    have htoF_surj : Function.Surjective toF := by
      rintro ⟨x, hx⟩
      by_cases hxm : x = m
      · subst hxm; exact ⟨0, rfl⟩
      · let y : T := ⟨x, Finset.mem_erase.mpr ⟨hxm, hx⟩⟩
        let i : Fin k := (eT.symm y).cast hcardT
        refine ⟨i.succ, Subtype.ext ?_⟩
        change (eT (eT.symm y)).1 = x
        rw [eT.apply_symm_apply]
    let e0 : Fin S.card ≃ S := (finCongr hn).trans (Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩)
    refine ⟨e0, fun i j hij => ?_⟩
    let i1 : Fin (k + 1) := i.cast hn
    let j1 : Fin (k + 1) := j.cast hn
    have h12 : i1 < j1 := hij
    change SeqLt (toF i1).1 (toF j1).1
    revert h12
    refine Fin.cases ?_ (fun i' => ?_) i1 <;> refine Fin.cases ?_ (fun j' => ?_) j1
    · intro h; exact absurd h (lt_irrefl _)
    · intro _
      have hy := (eT (j'.cast hcardT.symm)).2
      rcases hmin _ (Finset.mem_of_mem_erase hy) with heq | hlt
      · exact absurd heq (Finset.ne_of_mem_erase hy)
      · exact hlt
    · intro h; exact absurd h (Nat.not_lt_zero _)
    · intro h
      have hij' : i'.cast hcardT.symm < j'.cast hcardT.symm := Fin.succ_lt_succ_iff.mp h
      exact heT _ _ hij'

private lemma mvPoly_int_eval_inj {m : ℕ} (s : Fin m → (ℕ → Bool)) (hs : Function.Injective s)
    (P : MvPolynomial (Fin m) ℤ) (hP : P ≠ 0) :
    MvPolynomial.aeval (fun i => vSeq (s i)) P ≠ 0 := by
  classical
  let S : Finset (ℕ → Bool) := Finset.univ.image s
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ hs, Finset.card_fin]
  rcases sort_finset_seq S with ⟨e, he⟩
  let σ : Fin m ≃ Fin S.card :=
    (Equiv.ofBijective
      (fun i : Fin m => (⟨s i, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩ : S))
      ⟨fun i j hij => hs (congrArg Subtype.val hij),
        fun y => by
          rcases Finset.mem_image.mp y.2 with ⟨i, -, hi⟩
          exact ⟨i, Subtype.ext hi⟩⟩).trans e.symm
  let P' : MvPolynomial (Fin S.card) ℤ := MvPolynomial.rename σ P
  have hP' : P' ≠ 0 := fun h0 => hP ((MvPolynomial.renameEquiv ℤ σ).injective (by simpa using h0))
  have hne := mvPoly_eval_vSeq_ne_zero P'.totalDegree S.card (fun k => (e k).1) he P' le_rfl hP'
  intro hzero
  apply hne
  dsimp [P']
  rw [MvPolynomial.aeval_rename]
  have hcomp : ((fun k : Fin S.card => vSeq (e k).1) ∘ σ) = fun i : Fin m => vSeq (s i) := by
    ext i
    have : e (σ i) = ⟨s i, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩ := by
      dsimp [σ]; exact e.apply_symm_apply _
    exact congrArg (fun u : S => vSeq u.1) this
  rwa [hcomp]

private lemma algebraicIndependent_vSeq_complex :
    AlgebraicIndependent ℚ (fun s : ℕ → Bool => (vSeq s : ℂ)) := by
  classical
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra hne
  let S : Finset (ℕ → Bool) := Q.vars
  rcases sort_finset_seq S with ⟨e, he⟩
  have hrange : ∃ Q₀ : MvPolynomial (Fin S.card) ℚ,
      MvPolynomial.rename (fun i : Fin S.card => (e i).1) Q₀ = Q := by
    have h1 : Q ∈ Set.range (MvPolynomial.rename ((↑) : S → (ℕ → Bool))) := by
      rw [← AlgHom.coe_range, ← MvPolynomial.supported_eq_range_rename]
      exact MvPolynomial.mem_supported_vars Q
    rcases h1 with ⟨Q₁, hQ₁⟩
    refine ⟨MvPolynomial.rename e.symm Q₁, ?_⟩
    rw [MvPolynomial.rename_rename, ← hQ₁]
    have : ((fun i : Fin S.card => (e i).1) ∘ e.symm) = ((↑) : S → (ℕ → Bool)) := by
      ext x; simp
    rw [this]
  rcases hrange with ⟨Q₀, hQ₀⟩
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 => hne (by rw [← hQ₀, h0, map_zero])
  rcases clear_rat_denom Q₀ hQ₀_ne with ⟨D, P, hD, hP, hDP⟩
  have hevalQ₀ : MvPolynomial.aeval (fun i : Fin S.card => (vSeq (e i).1 : ℂ)) Q₀ = 0 := by
    rw [← hQ₀, MvPolynomial.aeval_rename] at hQ; exact hQ
  have hevalP_C : (MvPolynomial.aeval (fun i : Fin S.card => vSeq (e i).1) P : ℂ) = 0 := by
    have h1 : MvPolynomial.aeval (fun i : Fin S.card => (vSeq (e i).1 : ℂ))
        (MvPolynomial.map (Int.castRingHom ℚ) P) = 0 := by
      rw [← hDP, map_mul, hevalQ₀, mul_zero]
    have h2 : ∀ R : MvPolynomial (Fin S.card) ℤ,
        MvPolynomial.aeval (fun i : Fin S.card => (vSeq (e i).1 : ℂ))
          (MvPolynomial.map (Int.castRingHom ℚ) R) =
        (MvPolynomial.aeval (fun i : Fin S.card => vSeq (e i).1) R : ℂ) := fun R => by
      induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp only [map_add, hp, hq, Complex.ofReal_add]
      | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X,
          Complex.ofReal_mul]
    rwa [← h2 P]
  have hevalP_R : MvPolynomial.aeval (fun i : Fin S.card => vSeq (e i).1) P = 0 :=
    Complex.ofReal_eq_zero.mp hevalP_C
  exact mvPoly_eval_vSeq_ne_zero P.totalDegree S.card (fun i => (e i).1) he P le_rfl hP hevalP_R

/-! ### Step 3: The algebraic closure `algClosureV` of `ℚ(range vSeq)` in `ℂ` is meagre -/

private def algClosureV : Set ℂ :=
  {z : ℂ | ∃ (m r : ℕ) (P : Fin (r + 2) → MvPolynomial (Fin m) ℤ)
      (s : Fin m → (ℕ → Bool)),
      MvPolynomial.aeval (fun i => vSeq (s i)) (P (Fin.last (r + 1))) ≠ 0 ∧
      (∑ j : Fin (r + 2),
        (MvPolynomial.aeval (fun i => vSeq (s i)) (P j) : ℂ) * z ^ j.1) = 0}

private def pieceSet (m r : ℕ) (P : Fin (r + 2) → MvPolynomial (Fin m) ℤ) (M : ℕ) : Set ℂ :=
  {z : ℂ | ‖z‖ ≤ (M + 1 : ℝ) ∧
    ∃ s : Fin m → (ℕ → Bool),
      (1 : ℝ) / (M + 1 : ℝ) ≤
        |MvPolynomial.aeval (fun i => vSeq (s i)) (P (Fin.last (r + 1)))| ∧
      (∑ j : Fin (r + 2),
        (MvPolynomial.aeval (fun i => vSeq (s i)) (P j) : ℂ) * z ^ j.1) = 0}

private def extWord {n : ℕ} (w : Fin n → Bool) : ℕ → Bool :=
  fun k => if h : k < n then w ⟨k, h⟩ else false

private lemma vPart_eq_extWord (s : ℕ → Bool) (n : ℕ) :
    vPart s n = vPart (extWord (fun j : Fin n => s j.1)) n := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have hc : code s k = code (extWord (fun j : Fin n => s j.1)) k := by
    dsimp [code]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have hjn : j.1 < n := lt_trans j.2 hkn
    simp [extWord, hjn]
  simp [term, expAt, hc]

private lemma exists_root_close {Q : Polynomial ℂ} {d : ℕ} (hd : 1 ≤ d)
    (hdeg : Q.natDegree = d) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hlc : c ≤ ‖Q.leadingCoeff‖) {z : ℂ} (heval : ‖Q.eval z‖ ≤ B) :
    ∃ a ∈ Q.roots, ‖z - a‖ ≤ (B / c) ^ ((1 : ℝ) / (d : ℝ)) := by
  have hQne : Q ≠ 0 := by intro h0; simp [h0] at hdeg; omega
  have hsplit := IsAlgClosed.splits Q
  have hcard : Q.roots.card = d := hsplit.natDegree_eq_card_roots.symm.trans hdeg
  have hfac := hsplit.eq_prod_roots
  have hev := congrArg (fun p : Polynomial ℂ => ‖p.eval z‖) hfac
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
    Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
    norm_mul] at hev
  have hnorm_prod : ∀ R : Multiset ℂ, ‖R.prod‖ = (R.map (fun w : ℂ => ‖w‖)).prod := fun R => by
    induction R using Multiset.induction_on with
    | empty => simp
    | cons w R ih => simp [ih]
  rw [hnorm_prod, Multiset.map_map] at hev
  change ‖Q.eval z‖ = ‖Q.leadingCoeff‖ * (Q.roots.map fun a => ‖z - a‖).prod at hev
  set ρ : ℝ := (B / c) ^ ((1 : ℝ) / (d : ℝ))
  have hρ_nn : 0 ≤ ρ := Real.rpow_nonneg (div_nonneg hB hc.le) _
  have hprod_le : (Q.roots.map fun a => ‖z - a‖).prod ≤ B / c := by
    rw [le_div_iff₀ hc, mul_comm]
    calc c * (Q.roots.map fun a => ‖z - a‖).prod
        ≤ ‖Q.leadingCoeff‖ * (Q.roots.map fun a => ‖z - a‖).prod :=
          mul_le_mul_of_nonneg_right hlc (Multiset.prod_nonneg fun x hx => by
            rcases Multiset.mem_map.mp hx with ⟨a, -, rfl⟩; exact norm_nonneg _)
      _ = ‖Q.eval z‖ := hev.symm
      _ ≤ B := heval
  by_contra hall
  push Not at hall
  have hne_roots : Q.roots ≠ 0 := by intro h0; simp [h0] at hcard; omega
  have hstrict : ρ ^ Q.roots.card < (Q.roots.map fun a => ‖z - a‖).prod := by
    have : ∀ R : Multiset ℂ, R ≠ 0 → (∀ a ∈ R, ρ < ‖z - a‖) →
        ρ ^ R.card < (R.map fun a => ‖z - a‖).prod := by
      intro R
      induction R using Multiset.induction_on with
      | empty => intro h; exact absurd rfl h
      | cons a R ih =>
        intro _ hR
        have ha : ρ < ‖z - a‖ := hR a (Multiset.mem_cons_self a R)
        by_cases hR0 : R = 0
        · subst hR0; simpa using ha
        · have hih := ih hR0 (fun b hb => hR b (Multiset.mem_cons_of_mem hb))
          rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
          calc ρ * ρ ^ R.card
              ≤ ρ * (R.map fun b => ‖z - b‖).prod :=
                mul_le_mul_of_nonneg_left hih.le hρ_nn
            _ < ‖z - a‖ * (R.map fun b => ‖z - b‖).prod :=
                mul_lt_mul_of_pos_right ha (lt_of_le_of_lt (pow_nonneg hρ_nn _) hih)
    exact this Q.roots hne_roots hall
  have hρ_pow : ρ ^ Q.roots.card = B / c := by
    rw [hcard, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hB hc.le),
      one_div_mul_cancel (by exact_mod_cast (show d ≠ 0 by omega)), Real.rpow_one]
  linarith

private lemma isNowhereDense_pieceSet (m r : ℕ)
    (P : Fin (r + 2) → MvPolynomial (Fin m) ℤ) (M : ℕ) :
    IsNowhereDense (pieceSet m r P M) := by
  classical
  change interior (closure (pieceSet m r P M)) = ∅
  refine eq_empty_of_forall_notMem fun z₀ hz₀ => ?_
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀) with ⟨δ₀, hδ₀, hball⟩
  set δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hseg : ∀ x ∈ Icc (-δ) δ, z₀ + (x : ℂ) ∈ closure (pieceSet m r P M) := by
    intro x hx
    refine hball ?_
    rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    rcases hx with ⟨hx1, hx2⟩
    dsimp [δ] at hx1 hx2; constructor <;> linarith
  choose Lj hLj_nn hLj using fun j : Fin (r + 2) => mvPoly_lipschitz_box (P j)
  let Lmax : ℝ := 1 + ∑ j : Fin (r + 2), Lj j
  have hLmax_pos : 0 < Lmax := by
    have : 0 ≤ ∑ j : Fin (r + 2), Lj j := Finset.sum_nonneg fun j _ => hLj_nn j
    dsimp [Lmax]; linarith
  have hLj_le (j : Fin (r + 2)) : Lj j ≤ Lmax := by
    have : Lj j ≤ ∑ k : Fin (r + 2), Lj k :=
      Finset.single_le_sum (fun k _ => hLj_nn k) (Finset.mem_univ j)
    dsimp [Lmax]; linarith
  let C : ℝ := 1 + ∑ j : Fin (r + 2), Lmax * (2 * (m : ℝ)) * ((M + 1 : ℝ) ^ j.1)
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ j : Fin (r + 2), Lmax * (2 * (m : ℝ)) * ((M + 1 : ℝ) ^ j.1) :=
      Finset.sum_nonneg fun j _ => by positivity
    dsimp [C]; linarith
  let c₀ : ℝ := 1 / (2 * (M + 1 : ℝ))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let epsN : ℕ → ℝ := fun n => ((2 : ℝ) ^ (tower n - 4 ^ n))⁻¹
  let ρN : ℕ → ℝ := fun n => (C * epsN n / c₀) ^ ((1 : ℝ) / (r + 1 : ℝ))
  let Qpoly (n : ℕ) (w : Fin m → (Fin n → Bool)) : Polynomial ℂ :=
    ∑ j : Fin (r + 2),
      Polynomial.C
        (MvPolynomial.aeval (fun i => vPart (extWord (w i)) n) (P j) : ℂ) *
      Polynomial.X ^ j.1
  -- Show `δ ≤ (r + 1) * 2 ^ (m * n) * ρN n` whenever `Lmax * (2 * m) * epsN n ≤ c₀`.
  have hbound : ∀ n : ℕ, Lmax * (2 * (m : ℝ)) * epsN n ≤ c₀ →
      δ ≤ (r + 1 : ℝ) * ((2 : ℝ) ^ (m * n)) * ρN n := by
    intro n hn_small
    let Fn : Set ℂ :=
      ⋃ w : Fin m → (Fin n → Bool),
        ⋃ a ∈ (Qpoly n w).roots.toFinset, Metric.closedBall a (ρN n)
    have hFn_closed : IsClosed Fn :=
      isClosed_iUnion_of_finite fun w =>
        (Qpoly n w).roots.toFinset.finite_toSet.isClosed_biUnion fun _ _ =>
          Metric.isClosed_closedBall
    have hsub : pieceSet m r P M ⊆ Fn := by
      intro z ⟨hz_norm, s, hlast, hsum0⟩
      let w : Fin m → (Fin n → Bool) := fun i j => s i j.1
      have hdiff_j (j : Fin (r + 2)) :
          |MvPolynomial.aeval (fun i => vPart (extWord (w i)) n) (P j) -
            MvPolynomial.aeval (fun i => vSeq (s i)) (P j)| ≤
          Lmax * (2 * (m : ℝ)) * epsN n := by
        have h1 := hLj j (fun i => vPart (extWord (w i)) n) (fun i => vSeq (s i))
          (fun i => abs_vPart_le_two _ n) (fun i => abs_vSeq_le_two _)
        have h2 : (∑ i : Fin m, |vPart (extWord (w i)) n - vSeq (s i)|) ≤
            (2 * (m : ℝ)) * epsN n := by
          calc ∑ i : Fin m, |vPart (extWord (w i)) n - vSeq (s i)|
              ≤ ∑ _i : Fin m, (2 * epsN n) := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [← vPart_eq_extWord (s i) n]
                have hsub' : vPart (s i) n - vSeq (s i) = -vTail (s i) n := by
                  linarith [vSeq_eq_part_add_tail (s i) n]
                rw [hsub', abs_neg, abs_of_pos (vTail_pos (s i) n)]
                exact vTail_le_eps (s i) n
            _ = _ := by simp; ring
        calc _ ≤ Lj j * ((2 * (m : ℝ)) * epsN n) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (hLj_nn j))
          _ ≤ Lmax * ((2 * (m : ℝ)) * epsN n) :=
              mul_le_mul_of_nonneg_right (hLj_le j) (by dsimp [epsN]; positivity)
          _ = _ := by ring
      have hcr : c₀ ≤
          |MvPolynomial.aeval (fun i => vPart (extWord (w i)) n) (P (Fin.last (r + 1)))| := by
        have hd := hdiff_j (Fin.last (r + 1))
        have htri : |MvPolynomial.aeval (fun i => vSeq (s i)) (P (Fin.last (r + 1)))| -
            |MvPolynomial.aeval (fun i => vPart (extWord (w i)) n) (P (Fin.last (r + 1))) -
              MvPolynomial.aeval (fun i => vSeq (s i)) (P (Fin.last (r + 1)))| ≤
            |MvPolynomial.aeval (fun i => vPart (extWord (w i)) n) (P (Fin.last (r + 1)))| := by
          have := abs_sub_abs_le_abs_sub
            (MvPolynomial.aeval (fun i => vSeq (s i)) (P (Fin.last (r + 1))))
            (MvPolynomial.aeval (fun i => vPart (extWord (w i)) n) (P (Fin.last (r + 1))))
          rw [abs_sub_comm] at this; linarith
        have h2c : (1 : ℝ) / (M + 1 : ℝ) = 2 * c₀ := by
          dsimp [c₀]; field_simp
        linarith
      have hcoeff : ∀ k : ℕ, (Qpoly n w).coeff k =
          if hk : k < r + 2 then
            (MvPolynomial.aeval (fun i => vPart (extWord (w i)) n) (P ⟨k, hk⟩) : ℂ)
          else 0 := by
        intro k
        dsimp [Qpoly]
        rw [Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
        split_ifs with hk
        · have hite : ∀ j : Fin (r + 2),
              (if k = j.1 then
                (MvPolynomial.aeval (fun i => vPart (extWord (w i)) n) (P j) : ℂ)
              else 0) =
              if j = ⟨k, hk⟩ then
                (MvPolynomial.aeval (fun i => vPart (extWord (w i)) n) (P ⟨k, hk⟩) : ℂ)
              else 0 := by
            intro j
            by_cases hj : j = ⟨k, hk⟩
            · subst hj; simp
            · have hne : k ≠ j.1 := fun he => hj (Fin.ext he.symm)
              simp [hj, hne]
          simp_rw [hite]; simp
        · refine Finset.sum_eq_zero fun j _ => ?_
          have hne : k ≠ j.1 := fun he => hk (he ▸ j.2)
          simp [hne]
      have hcr_ne : ((Qpoly n w).coeff (r + 1)) ≠ 0 := by
        rw [hcoeff (r + 1), dif_pos (Nat.lt_succ_self (r + 1))]
        intro h0
        have hr0 : MvPolynomial.aeval (fun i => vPart (extWord (w i)) n)
            (P (Fin.last (r + 1))) = 0 := Complex.ofReal_eq_zero.mp h0
        rw [hr0, abs_zero] at hcr; linarith
      have hdeg : (Qpoly n w).natDegree = r + 1 := by
        refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ hcr_ne
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        rw [hcoeff k, dif_neg (by omega)]
      have hlc : c₀ ≤ ‖(Qpoly n w).leadingCoeff‖ := by
        rw [Polynomial.leadingCoeff, hdeg, hcoeff (r + 1), dif_pos (Nat.lt_succ_self (r + 1)),
          Complex.norm_real, Real.norm_eq_abs]
        exact hcr
      have heval : ‖(Qpoly n w).eval z‖ ≤ C * epsN n := by
        have heq : (Qpoly n w).eval z =
            ∑ j : Fin (r + 2),
              ((MvPolynomial.aeval (fun i => vPart (extWord (w i)) n) (P j) -
                MvPolynomial.aeval (fun i => vSeq (s i)) (P j) : ℝ) : ℂ) * z ^ j.1 := by
          dsimp [Qpoly]
          rw [Polynomial.eval_finsetSum]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib,
            hsum0, sub_zero]
        rw [heq]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin (r + 2),
              ‖((MvPolynomial.aeval (fun i => vPart (extWord (w i)) n) (P j) -
                  MvPolynomial.aeval (fun i => vSeq (s i)) (P j) : ℝ) : ℂ) * z ^ j.1‖
            ≤ ∑ j : Fin (r + 2),
                (Lmax * (2 * (m : ℝ)) * ((M + 1 : ℝ) ^ j.1)) * epsN n := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
              have h1 := hdiff_j j
              have h2 : ‖z‖ ^ j.1 ≤ (M + 1 : ℝ) ^ j.1 :=
                pow_le_pow_left₀ (norm_nonneg z) hz_norm j.1
              calc _ ≤ (Lmax * (2 * (m : ℝ)) * epsN n) * ((M + 1 : ℝ) ^ j.1) :=
                    mul_le_mul h1 h2 (by positivity) (by dsimp [epsN]; positivity)
                _ = _ := by ring
          _ ≤ C * epsN n := by
              rw [← Finset.sum_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by dsimp [epsN]; positivity)
              dsimp [C]; linarith
      rcases exists_root_close (Nat.succ_pos r) hdeg hc₀_pos
        (by dsimp [epsN]; positivity) hlc heval with ⟨a, ha, hza⟩
      refine mem_iUnion.mpr ⟨w, mem_biUnion (Multiset.mem_toFinset.mpr ha) ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa only [ρN, Nat.cast_succ] using hza
    have hcl : closure (pieceSet m r P M) ⊆ Fn := closure_minimal hsub hFn_closed
    have hIcc : Icc (-δ) δ ⊆
        ⋃ w ∈ (Finset.univ : Finset (Fin m → (Fin n → Bool))),
          ⋃ a ∈ (Qpoly n w).roots.toFinset,
            Icc ((a - z₀).re - ρN n) ((a - z₀).re + ρN n) := by
      intro x hx
      have hm := hcl (hseg x hx)
      rcases mem_iUnion.mp hm with ⟨w, hw⟩
      rcases mem_iUnion₂.mp hw with ⟨a, ha, hball_a⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hball_a
      have hre : |x - (a - z₀).re| ≤ ρN n := by
        have h1 : (z₀ + (x : ℂ) - a).re = x - (a - z₀).re := by simp; ring
        rw [← h1]
        exact (Complex.abs_re_le_norm _).trans hball_a
      rw [abs_le] at hre
      exact mem_biUnion (Finset.mem_univ w)
        (mem_biUnion ha ⟨by linarith, by linarith⟩)
    have hρ_nn : 0 ≤ ρN n := by dsimp [ρN, epsN]; positivity
    have hvol : volume (Icc (-δ) δ) ≤
        ∑ w : Fin m → (Fin n → Bool),
          ∑ a ∈ (Qpoly n w).roots.toFinset,
            volume (Icc ((a - z₀).re - ρN n) ((a - z₀).re + ρN n)) := by
      refine (measure_mono hIcc).trans ?_
      refine (measure_biUnion_finset_le _ _).trans ?_
      exact Finset.sum_le_sum fun w _ => measure_biUnion_finset_le _ _
    have hcard_roots (w : Fin m → (Fin n → Bool)) :
        (Qpoly n w).roots.toFinset.card ≤ r + 1 := by
      refine (Multiset.toFinset_card_le _).trans ?_
      by_cases hQ0 : Qpoly n w = 0
      · simp [hQ0]
      · refine (Polynomial.card_roots' _).trans ?_
        dsimp [Qpoly]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.2)
    have hcard_W : Fintype.card (Fin m → (Fin n → Bool)) = 2 ^ (m * n) := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul, mul_comm m n]
    have hsum_le :
        (∑ w : Fin m → (Fin n → Bool),
          ∑ a ∈ (Qpoly n w).roots.toFinset,
            volume (Icc ((a - z₀).re - ρN n) ((a - z₀).re + ρN n))) ≤
        ENNReal.ofReal ((2 : ℝ) * ((r + 1 : ℝ) * ((2 : ℝ) ^ (m * n)) * ρN n)) := by
      have hinter (a : ℂ) :
          volume (Icc ((a - z₀).re - ρN n) ((a - z₀).re + ρN n)) =
            ENNReal.ofReal (2 * ρN n) := by
        rw [Real.volume_Icc]; congr 1; ring
      simp_rw [hinter, Finset.sum_const]
      calc ∑ w : Fin m → (Fin n → Bool),
            (Qpoly n w).roots.toFinset.card • ENNReal.ofReal (2 * ρN n)
          ≤ ∑ _w : Fin m → (Fin n → Bool),
              (r + 1) • ENNReal.ofReal (2 * ρN n) :=
            Finset.sum_le_sum fun w _ => nsmul_le_nsmul_left (by positivity) (hcard_roots w)
        _ = (2 ^ (m * n)) • ((r + 1) • ENNReal.ofReal (2 * ρN n)) := by
            rw [Finset.sum_const, Finset.card_univ, hcard_W]
        _ = ENNReal.ofReal ((2 : ℝ) * ((r + 1 : ℝ) * ((2 : ℝ) ^ (m * n)) * ρN n)) := by
            simp only [nsmul_eq_mul, ← ENNReal.ofReal_natCast]
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            push_cast; ring_nf
    have hfinal := hvol.trans hsum_le
    rw [Real.volume_Icc, show δ - -δ = 2 * δ by ring] at hfinal
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfinal
    linarith
  -- Choose `n` huge so both `Lmax * (2 * m) * epsN n ≤ c₀` and `(r+1) * 2^(m*n) * ρN n < δ`.
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (Lmax * (2 * (m : ℝ)) / c₀)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (C / c₀)
  obtain ⟨K₃, hK₃⟩ := exists_nat_gt (((r + 1 : ℝ) / δ) ^ (r + 1))
  let n : ℕ := (m + 1) * (r + 1) + K₁ + K₂ + K₃ + 6
  have hsub_big : (m * n + K₁ + K₂ + K₃ + 2) * (r + 1) ≤ tower n - 4 ^ n := by
    have hhalf := half_tower_le_sub_pow_four n
    have hn2 : 2 ≤ n := by dsimp [n]; omega
    obtain ⟨u, hu⟩ : ∃ u, n = u + 2 := ⟨n - 2, by omega⟩
    let j : ℕ := tower u
    let k : ℕ := tower (u + 1)
    have hju : u + 16 ≤ j := tower_ge_add u
    have hj_sq : j * j < k := two_pow_gt_sq j (tower_ge_sixteen u)
    have hk_sq : k * k < tower n := by
      rw [hu]; exact two_pow_gt_sq k (tower_ge_sixteen (u + 1))
    have hn_j : n + 14 ≤ j := by omega
    have hm_le : m + 1 ≤ n := by
      have : m + 1 ≤ (m + 1) * (r + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
      dsimp [n]; omega
    have hr_le : r + 1 ≤ n := by
      have : r + 1 ≤ (m + 1) * (r + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
      dsimp [n]; omega
    have hK_le : K₁ + K₂ + K₃ + 2 ≤ n := by dsimp [n]; omega
    have hmn_k : m * n + K₁ + K₂ + K₃ + 2 ≤ k := by nlinarith
    have h2r_k : 2 * (r + 1) ≤ k := by nlinarith
    have hprod_le : 2 * ((m * n + K₁ + K₂ + K₃ + 2) * (r + 1)) ≤ k * k := by nlinarith
    omega
  have hpow_gt (a : ℕ) : (a : ℝ) < (2 : ℝ) ^ a := by
    have : a < 2 ^ a := by
      induction a with
      | zero => norm_num
      | succ a iha => rw [Nat.pow_succ]; omega
    exact_mod_cast this
  have hsmall : Lmax * (2 * (m : ℝ)) * epsN n ≤ c₀ := by
    have h1 : Lmax * (2 * (m : ℝ)) / c₀ < (2 : ℝ) ^ K₁ := lt_trans hK₁ (hpow_gt K₁)
    have hK1_le : K₁ ≤ tower n - 4 ^ n := by
      have : K₁ ≤ (m * n + K₁ + K₂ + K₃ + 2) * (r + 1) :=
        (show K₁ ≤ m * n + K₁ + K₂ + K₃ + 2 by omega).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos r))
      exact this.trans hsub_big
    have h2 : (2 : ℝ) ^ K₁ ≤ (2 : ℝ) ^ (tower n - 4 ^ n) :=
      pow_le_pow_right₀ (by norm_num) hK1_le
    have h3 : Lmax * (2 * (m : ℝ)) ≤ c₀ * (2 : ℝ) ^ (tower n - 4 ^ n) := by
      have := (div_lt_iff₀ hc₀_pos).mp (lt_of_lt_of_le h1 h2); linarith
    dsimp [epsN]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact h3
  have hδ_le := hbound n hsmall
  have hpow_lt : (((r + 1 : ℝ) * ((2 : ℝ) ^ (m * n)) * ρN n) ^ (r + 1)) < δ ^ (r + 1) := by
    rw [mul_pow, mul_pow]
    have hρp : (ρN n) ^ (r + 1) = C * epsN n / c₀ := by
      dsimp [ρN]
      have hnn : 0 ≤ C * epsN n / c₀ := by dsimp [epsN]; positivity
      have hne : (r : ℝ) + 1 ≠ 0 := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, Nat.cast_succ,
        one_div_mul_cancel hne, Real.rpow_one]
    rw [hρp, ← pow_mul]
    have hC2 : C / c₀ < (2 : ℝ) ^ K₂ := lt_trans hK₂ (hpow_gt K₂)
    have hR3 : ((r + 1 : ℝ) / δ) ^ (r + 1) < (2 : ℝ) ^ K₃ := lt_trans hK₃ (hpow_gt K₃)
    have hr3' : (r + 1 : ℝ) ^ (r + 1) < δ ^ (r + 1) * (2 : ℝ) ^ K₃ := by
      rw [div_pow, div_lt_iff₀ (pow_pos hδ (r + 1))] at hR3; linarith
    calc (r + 1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (m * n * (r + 1)) * (C * epsN n / c₀)
        = (r + 1 : ℝ) ^ (r + 1) * (C / c₀) *
            ((2 : ℝ) ^ (m * n * (r + 1)) * epsN n) := by ring
      _ < (δ ^ (r + 1) * (2 : ℝ) ^ K₃) * (2 : ℝ) ^ K₂ *
            ((2 : ℝ) ^ (m * n * (r + 1)) * epsN n) := by
          refine mul_lt_mul_of_pos_right ?_ (by dsimp [epsN]; positivity)
          exact mul_lt_mul'' hr3' hC2 (by positivity) (by positivity)
      _ = δ ^ (r + 1) *
            ((2 : ℝ) ^ (m * n * (r + 1) + K₂ + K₃) / (2 : ℝ) ^ (tower n - 4 ^ n)) := by
          dsimp [epsN]
          rw [div_eq_mul_inv]
          have : (2 : ℝ) ^ (m * n * (r + 1) + K₂ + K₃) =
              (2 : ℝ) ^ K₃ * (2 : ℝ) ^ K₂ * (2 : ℝ) ^ (m * n * (r + 1)) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
          rw [this]; ring
      _ ≤ δ ^ (r + 1) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) ?_)
          have : m * n * (r + 1) + K₂ + K₃ ≤ (m * n + K₁ + K₂ + K₃ + 2) * (r + 1) := by
            have : (K₂ + K₃) * 1 ≤ (K₁ + K₂ + K₃ + 2) * (r + 1) :=
              Nat.mul_le_mul (by omega) (Nat.succ_pos r)
            nlinarith
          exact this.trans hsub_big
      _ = δ ^ (r + 1) := mul_one _
  have hge : δ ^ (r + 1) ≤ ((r + 1 : ℝ) * ((2 : ℝ) ^ (m * n)) * ρN n) ^ (r + 1) :=
    pow_le_pow_left₀ hδ.le hδ_le (r + 1)
  linarith

private lemma isMeagre_algClosureV : IsMeagre algClosureV := by
  have hsub : algClosureV ⊆
      ⋃ m : ℕ, ⋃ r : ℕ, ⋃ P : Fin (r + 2) → MvPolynomial (Fin m) ℤ,
        ⋃ M : ℕ, pieceSet m r P M := by
    intro z ⟨m, r, P, s, hlast, hsum⟩
    have hpos : 0 < |MvPolynomial.aeval (fun i => vSeq (s i)) (P (Fin.last (r + 1)))| :=
      abs_pos.mpr hlast
    obtain ⟨M, hM⟩ := exists_nat_gt
      (max ‖z‖ (1 / |MvPolynomial.aeval (fun i => vSeq (s i)) (P (Fin.last (r + 1)))|))
    have hzM : ‖z‖ ≤ (M + 1 : ℝ) := by
      have := (le_max_left _ _).trans hM.le; linarith
    have hlastM : (1 : ℝ) / (M + 1 : ℝ) ≤
        |MvPolynomial.aeval (fun i => vSeq (s i)) (P (Fin.last (r + 1)))| := by
      have h1 : 1 / |MvPolynomial.aeval (fun i => vSeq (s i)) (P (Fin.last (r + 1)))| <
          (M + 1 : ℝ) := lt_trans (lt_of_le_of_lt (le_max_right _ _) hM) (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ hpos).mp h1
      linarith
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨P,
      mem_iUnion.mpr ⟨M, hzM, s, hlastM, hsum⟩⟩⟩⟩
  have hcntMv : ∀ m : ℕ, Countable (MvPolynomial (Fin m) ℤ) := fun m => by
    classical
    let enc : (Σ k : ℕ, Fin k → ((Fin m → ℕ) × ℤ)) → MvPolynomial (Fin m) ℤ :=
      fun u => ∑ t : Fin u.1,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (u.2 t).1) (u.2 t).2
    have hsurj : Function.Surjective enc := fun q => by
      let e : Fin q.support.card ≃ q.support :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe q.support)).symm
      refine ⟨⟨q.support.card, fun t =>
        (Finsupp.equivFunOnFinite (e t).1, MvPolynomial.coeff (e t).1 q)⟩, ?_⟩
      dsimp [enc]
      simp only [Equiv.symm_apply_apply]
      conv_rhs => rw [MvPolynomial.as_sum q]
      symm
      refine Finset.sum_bij (fun a ha => e.symm ⟨a, ha⟩) (fun _ _ => Finset.mem_univ _)
        (fun a₁ ha₁ a₂ ha₂ h =>
          congrArg Subtype.val (e.symm.injective h))
        (fun t _ => ⟨(e t).1, (e t).2, e.symm_apply_apply t⟩)
        (fun a ha => by
          have : (e (e.symm ⟨a, ha⟩)).1 = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
          rw [this])
    exact hsurj.countable
  have hU : IsMeagre
      (⋃ m : ℕ, ⋃ r : ℕ, ⋃ P : Fin (r + 2) → MvPolynomial (Fin m) ℤ,
        ⋃ M : ℕ, pieceSet m r P M) :=
    isMeagre_iUnion fun m => isMeagre_iUnion fun r => by
      have : Countable (MvPolynomial (Fin m) ℤ) := hcntMv m
      exact isMeagre_iUnion fun P => isMeagre_iUnion fun M =>
        (isNowhereDense_pieceSet m r P M).isMeagre
  exact hU.mono hsub

/-! ### Step 4: Embedding `ℝ` into `algClosureV ⊆ ℂ` along a transcendence basis -/

private lemma card_finsupp_le {α β : Type} [Zero β]
    (hα : ℵ₀ ≤ max (#α) ℵ₀) (hβ : (#β) ≤ max (#α) ℵ₀) :
    (#(α →₀ β)) ≤ max (#α) ℵ₀ := by
  classical
  let idx := Σ s : Finset α, (s → β)
  let g : (α →₀ β) → idx := fun f => ⟨f.support, fun x => f x.1⟩
  have hg : Function.Injective g := by
    intro f₁ f₂ h
    have hs : f₁.support = f₂.support := congrArg Sigma.fst h
    ext a
    by_cases ha : a ∈ f₁.support
    · have hfn : ∀ x : f₁.support, f₁ x.1 = f₂ x.1 := by
        cases f₁ with | mk s₁ t₁ m₁ =>
        cases f₂ with | mk s₂ t₂ m₂ =>
        dsimp [g] at h hs
        subst hs
        have h2 := eq_of_heq (Sigma.mk.inj h).2
        intro x; exact congrFun h2 x
      exact hfn ⟨a, ha⟩
    · have ha₂ : a ∉ f₂.support := hs ▸ ha
      rw [Finsupp.notMem_support_iff.mp ha, Finsupp.notMem_support_iff.mp ha₂]
  set κ : Cardinal.{0} := max (#α) ℵ₀
  have hpow_nat : ∀ n : ℕ, κ ^ (n : Cardinal.{0}) ≤ κ := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero, Cardinal.power_zero]; exact one_le_aleph0.trans hα
    | succ n ihn =>
      rw [Nat.cast_succ, Cardinal.power_add, Cardinal.power_one]
      exact (mul_le_mul_left ihn κ).trans_eq (Cardinal.mul_eq_self hα)
  have hfinset : (#(Finset α)) ≤ κ := by
    let hlist : (Σ n : ℕ, (Fin n → α)) → Finset α := fun p => Finset.univ.image p.2
    have hsurj : Function.Surjective hlist := fun s => by
      let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
      refine ⟨⟨s.card, fun i => (e i).1⟩, ?_⟩
      ext a
      simp only [hlist, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro ha; exact ⟨e.symm ⟨a, ha⟩, congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)⟩
    refine (Cardinal.mk_le_of_surjective hsurj).trans ?_
    rw [Cardinal.mk_sigma]
    have hterm : ∀ n : ℕ, (#(Fin n → α)) ≤ κ := fun n => by
      rw [Cardinal.mk_arrow, Cardinal.mk_fin, Cardinal.lift_id, Cardinal.lift_id]
      exact (Cardinal.power_le_power_right (le_max_left (#α) ℵ₀)).trans (hpow_nat n)
    calc Cardinal.sum (fun n : ℕ => #(Fin n → α))
        ≤ Cardinal.sum (fun _ : ℕ => κ) := Cardinal.sum_le_sum _ _ hterm
      _ = ℵ₀ * κ := by rw [Cardinal.sum_const']; simp
      _ = κ := Cardinal.mul_eq_right hα (le_max_right _ _) (Cardinal.aleph0_pos.ne')
  have hmap : ∀ s : Finset α, (#(s → β)) ≤ κ := fun s => by
    rw [Cardinal.mk_arrow, Cardinal.mk_coe_finset, Cardinal.lift_id, Cardinal.lift_id]
    exact (Cardinal.power_le_power_right hβ).trans (hpow_nat s.card)
  refine (Cardinal.mk_le_of_injective hg).trans ?_
  rw [Cardinal.mk_sigma]
  calc Cardinal.sum (fun s : Finset α => #(s → β))
      ≤ Cardinal.sum (fun _ : Finset α => κ) := Cardinal.sum_le_sum _ _ hmap
    _ = (#(Finset α)) * κ := Cardinal.sum_const' _ _
    _ ≤ κ * κ := mul_le_mul_left hfinset κ
    _ = κ := Cardinal.mul_eq_self hα

private lemma card_transcendenceBasis_real {B : Set ℝ}
    (hB : IsTranscendenceBasis ℚ ((↑) : B → ℝ)) :
    Nonempty (B ≃ (ℕ → Bool)) := by
  have hle : (#B) ≤ Cardinal.continuum := by
    rw [← Cardinal.mk_real]; exact Cardinal.mk_subtype_le B
  have hge : Cardinal.continuum ≤ (#B) := by
    let κ : Cardinal.{0} := max (#B) ℵ₀
    have hκ : ℵ₀ ≤ κ := le_max_right _ _
    have hpow_nat : ∀ n : ℕ, κ ^ (n : Cardinal.{0}) ≤ κ := fun n => by
      induction n with
      | zero => rw [Nat.cast_zero, Cardinal.power_zero]; exact one_le_aleph0.trans hκ
      | succ n ihn =>
        rw [Nat.cast_succ, Cardinal.power_add, Cardinal.power_one]
        exact (mul_le_mul_left ihn κ).trans_eq (Cardinal.mul_eq_self hκ)
    let A : Subalgebra ℚ ℝ := Algebra.adjoin ℚ B
    have hrangeB : Set.range ((↑) : B → ℝ) = B := Subtype.range_coe
    have halg : Algebra.IsAlgebraic A ℝ := by
      have h := hB.isAlgebraic; rwa [hrangeB] at h
    have hcard_exp : (#(B →₀ ℕ)) ≤ κ :=
      card_finsupp_le hκ (by rw [Cardinal.mk_nat]; exact hκ)
    have hκ2 : max (#(B →₀ ℕ)) ℵ₀ ≤ κ := max_le hcard_exp hκ
    have hcard_mv : (#(MvPolynomial B ℚ)) ≤ κ := by
      have hq : (#ℚ) ≤ max (#(B →₀ ℕ)) ℵ₀ := by
        rw [Cardinal.mk_eq_aleph0 ℚ]; exact le_max_right _ _
      let toFs : MvPolynomial B ℚ → ((B →₀ ℕ) →₀ ℚ) := fun p =>
        Finsupp.onFinset p.support (fun μ => MvPolynomial.coeff μ p)
          (fun _ h => MvPolynomial.mem_support_iff.mpr h)
      have hinj : Function.Injective toFs := fun p q h => by
        ext μ
        have hμ := congrArg (fun f : (B →₀ ℕ) →₀ ℚ => f μ) h
        simpa [toFs] using hμ
      exact (Cardinal.mk_le_of_injective hinj).trans
        ((card_finsupp_le (le_max_right _ _) hq).trans hκ2)
    have hcard_A : (#A) ≤ κ := by
      have haev : (MvPolynomial.aeval (R := ℚ) ((↑) : B → ℝ)).range = A := by
        rw [MvPolynomial.aeval_range, hrangeB]
      let f : MvPolynomial B ℚ → A := fun p =>
        ⟨MvPolynomial.aeval (R := ℚ) ((↑) : B → ℝ) p, by rw [← haev]; exact ⟨p, rfl⟩⟩
      have hf : Function.Surjective f := fun a => by
        have ha : a.1 ∈ (MvPolynomial.aeval (R := ℚ) ((↑) : B → ℝ)).range := by
          rw [haev]; exact a.2
        rcases ha with ⟨p, hp⟩; exact ⟨p, Subtype.ext hp⟩
      exact (Cardinal.mk_le_of_surjective hf).trans hcard_mv
    have hcard_poly : (#(Polynomial A)) ≤ κ := by
      let pSurj : (Σ n : ℕ, (Fin n → A)) → Polynomial A :=
        fun s => ∑ i : Fin s.1, Polynomial.C (s.2 i) * Polynomial.X ^ i.1
      have hpSurj : Function.Surjective pSurj := fun p => by
        refine ⟨⟨p.natDegree + 1, fun i => p.coeff i.1⟩, ?_⟩
        ext k
        dsimp [pSurj]
        rw [Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
        by_cases hk : k < p.natDegree + 1
        · have hite : ∀ i : Fin (p.natDegree + 1),
              (if k = i.1 then p.coeff i.1 else 0) =
              if i = ⟨k, hk⟩ then p.coeff k else 0 := fun i => by
            by_cases hi : i = ⟨k, hk⟩
            · subst hi; simp
            · have : k ≠ i.1 := fun he => hi (Fin.ext he.symm)
              simp [hi, this]
          simp_rw [hite]; simp
        · have hzero : (∑ i : Fin (p.natDegree + 1),
              if k = i.1 then p.coeff i.1 else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => if_neg fun he => by have := i.2; omega
          rw [hzero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      refine (Cardinal.mk_le_of_surjective hpSurj).trans ?_
      rw [Cardinal.mk_sigma]
      calc Cardinal.sum (fun n : ℕ => #(Fin n → A))
          ≤ Cardinal.sum (fun _ : ℕ => κ) := Cardinal.sum_le_sum _ _ fun n => by
              rw [Cardinal.mk_arrow, Cardinal.mk_fin, Cardinal.lift_id, Cardinal.lift_id]
              exact (Cardinal.power_le_power_right hcard_A).trans (hpow_nat n)
        _ = ℵ₀ * κ := by rw [Cardinal.sum_const']; simp
        _ = κ := Cardinal.mul_eq_right hκ hκ (Cardinal.aleph0_pos.ne')
    have hcard_R : (#ℝ) ≤ κ := by
      let Pnz := {p : Polynomial A // p ≠ 0}
      let idx := Σ p : Pnz, {x : ℝ // x ∈ (Polynomial.map (algebraMap A ℝ) p.1).roots.toFinset}
      have hg : Function.Surjective (fun u : idx => u.2.1) := fun x => by
        rcases halg.isAlgebraic x with ⟨p, hp, hpx⟩
        have hq : Polynomial.map (algebraMap A ℝ) p ≠ 0 := by
          intro h0; apply hp; ext k
          have hc : (Polynomial.map (algebraMap A ℝ) p).coeff k = 0 := by rw [h0]; simp
          rw [Polynomial.coeff_map] at hc
          rw [Polynomial.coeff_zero]
          exact hc
        have hmem : x ∈ (Polynomial.map (algebraMap A ℝ) p).roots.toFinset := by
          refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr ?_)
          rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
          exact hpx
        exact ⟨⟨⟨p, hp⟩, ⟨x, hmem⟩⟩, rfl⟩
      refine (Cardinal.mk_le_of_surjective hg).trans ?_
      rw [Cardinal.mk_sigma]
      calc Cardinal.sum (fun p : Pnz =>
            #{x : ℝ // x ∈ (Polynomial.map (algebraMap A ℝ) p.1).roots.toFinset})
          ≤ Cardinal.sum (fun _ : Pnz => (ℵ₀ : Cardinal.{0})) :=
            Cardinal.sum_le_sum _ _ fun _ => (Cardinal.lt_aleph0_of_finite _).le
        _ = (#Pnz) * ℵ₀ := Cardinal.sum_const' _ _
        _ ≤ (#(Polynomial A)) * ℵ₀ := mul_le_mul_left (Cardinal.mk_subtype_le _) ℵ₀
        _ ≤ κ * ℵ₀ := mul_le_mul_left hcard_poly ℵ₀
        _ = κ := Cardinal.mul_eq_left hκ hκ (Cardinal.aleph0_pos.ne')
    rw [Cardinal.mk_real] at hcard_R
    by_cases hinf : ℵ₀ ≤ (#B)
    · simpa only [κ, max_eq_left hinf] using hcard_R
    · push Not at hinf
      have hκ0 : κ = ℵ₀ := max_eq_right hinf.le
      rw [hκ0] at hcard_R
      exact absurd hcard_R (not_le.mpr Cardinal.aleph0_lt_continuum)
  have hB_eq : (#B) = Cardinal.continuum := le_antisymm hle hge
  have hseq_eq : (#(ℕ → Bool)) = Cardinal.continuum := by
    rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.mk_bool, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.two_power_aleph0
  exact Cardinal.eq.mp (hB_eq.trans hseq_eq.symm)

private noncomputable def extendSubfieldHom (K₀ : Subfield ℝ) (ψ : K₀ →+* ℂ)
    (_halg : Algebra.IsAlgebraic K₀ ℝ) :
    {φ : ℝ →+* ℂ // ∀ x : K₀, φ x.1 = ψ x} := by
  letI : Algebra K₀ ℂ := ψ.toAlgebra
  have : Algebra.IsAlgebraic K₀ ℝ := _halg
  let liftAlg : ℝ →ₐ[K₀] ℂ := IsAlgClosed.lift
  exact ⟨liftAlg.toRingHom, fun x => liftAlg.commutes x⟩

private lemma exists_embedding_of_equiv {B : Set ℝ}
    (hB : IsTranscendenceBasis ℚ ((↑) : B → ℝ)) (e : B ≃ (ℕ → Bool)) :
    ∃ φ : ℝ →+* ℂ,
      (∀ b : B, φ b.1 = (vSeq (e b) : ℂ)) ∧
      (∀ x : ℝ, φ x ∈ algClosureV) := by
  let A : Subalgebra ℚ ℝ := Algebra.adjoin ℚ B
  have hrangeB : Set.range ((↑) : B → ℝ) = B := Subtype.range_coe
  have haev_range : (MvPolynomial.aeval (R := ℚ) ((↑) : B → ℝ)).range = A := by
    rw [MvPolynomial.aeval_range, hrangeB]
  let α : MvPolynomial B ℚ →ₐ[ℚ] A :=
    (MvPolynomial.aeval (R := ℚ) ((↑) : B → ℝ)).codRestrict A fun p => by
      rw [← haev_range]; exact ⟨p, rfl⟩
  have hα_bij : Function.Bijective α := by
    refine ⟨fun p q hpq => hB.1 (congrArg Subtype.val hpq), fun a => ?_⟩
    have ha : a.1 ∈ (MvPolynomial.aeval (R := ℚ) ((↑) : B → ℝ)).range := by
      rw [haev_range]; exact a.2
    rcases ha with ⟨p, hp⟩; exact ⟨p, Subtype.ext hp⟩
  let αEq : MvPolynomial B ℚ ≃ₐ[ℚ] A := AlgEquiv.ofBijective α hα_bij
  let β : MvPolynomial B ℚ →ₐ[ℚ] ℂ :=
    MvPolynomial.aeval (fun b : B => (vSeq (e b) : ℂ))
  have hβ_inj : Function.Injective β :=
    (algebraicIndependent_vSeq_complex.comp e e.injective)
  let γ : A →ₐ[ℚ] ℂ := β.comp αEq.symm.toAlgHom
  have hγ_inj : Function.Injective γ := hβ_inj.comp αEq.symm.injective
  have hγ_apply : ∀ p : MvPolynomial B ℚ, γ (α p) = β p := fun p => by
    change β (αEq.symm (αEq p)) = β p; simp
  -- Fraction subfield `K₀` of `A` inside `ℝ`
  let K₀ : Subfield ℝ :=
    { carrier := {x : ℝ | ∃ a b : A, b ≠ 0 ∧ x * b.1 = a.1}
      mul_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        change (x * y) * (b₁.1 * b₂.1) = a₁.1 * a₂.1
        calc (x * y) * (b₁.1 * b₂.1) = (x * b₁.1) * (y * b₂.1) := by ring
          _ = a₁.1 * a₂.1 := by rw [h₁, h₂]
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        change (x + y) * (b₁.1 * b₂.1) = a₁.1 * b₂.1 + a₂.1 * b₁.1
        calc (x + y) * (b₁.1 * b₂.1) = (x * b₁.1) * b₂.1 + (y * b₂.1) * b₁.1 := by ring
          _ = a₁.1 * b₂.1 + a₂.1 * b₁.1 := by rw [h₁, h₂]
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro x ⟨a, b, hb, h⟩
        refine ⟨-a, b, hb, ?_⟩; change (-x) * b.1 = -a.1; linarith
      inv_mem' := by
        rintro x ⟨a, b, hb, h⟩
        by_cases hx : x = 0
        · subst hx; exact ⟨0, 1, one_ne_zero, by simp⟩
        · have hb' : b.1 ≠ 0 := fun h0 => hb (Subtype.ext h0)
          have ha : a ≠ 0 := fun h0 => mul_ne_zero hx hb' (by rw [h, h0]; rfl)
          refine ⟨b, a, ha, ?_⟩
          rw [← h, inv_mul_cancel_left₀ hx] }
  have hγ_ne : ∀ {b : A}, b ≠ 0 → γ b ≠ 0 := fun hb h0 =>
    hb (hγ_inj (by rw [h0, map_zero]))
  have hψ_wd : ∀ {x : ℝ} {a₁ b₁ a₂ b₂ : A},
      b₁ ≠ 0 → b₂ ≠ 0 → x * b₁.1 = a₁.1 → x * b₂.1 = a₂.1 →
      γ a₁ / γ b₁ = γ a₂ / γ b₂ := by
    intro x a₁ b₁ a₂ b₂ hb₁ hb₂ h₁ h₂
    have heq : a₁ * b₂ = a₂ * b₁ := Subtype.ext (by
      change a₁.1 * b₂.1 = a₂.1 * b₁.1
      rw [← h₁, ← h₂]; ring)
    rw [div_eq_div_iff (hγ_ne hb₁) (hγ_ne hb₂), ← map_mul, ← map_mul, heq]
  let ψFun : K₀ → ℂ := fun x =>
    let a := Classical.choose x.2
    let b := Classical.choose (Classical.choose_spec x.2)
    γ a / γ b
  have hψ_eq : ∀ (x : K₀) (a b : A) (hb : b ≠ 0), x.1 * b.1 = a.1 →
      ψFun x = γ a / γ b := by
    intro x a b hb h
    let a₀ := Classical.choose x.2
    let b₀ := Classical.choose (Classical.choose_spec x.2)
    rcases Classical.choose_spec (Classical.choose_spec x.2) with ⟨hb₀, h₀⟩
    exact hψ_wd hb₀ hb h₀ h
  let ψ : K₀ →+* ℂ :=
    { toFun := ψFun
      map_one' := by rw [hψ_eq 1 1 1 one_ne_zero (by simp), map_one, div_one]
      map_zero' := by rw [hψ_eq 0 0 1 one_ne_zero (by simp), map_zero, zero_div]
      map_mul' := fun x y => by
        rcases x.2 with ⟨a₁, b₁, hb₁, h₁⟩
        rcases y.2 with ⟨a₂, b₂, hb₂, h₂⟩
        rw [hψ_eq x a₁ b₁ hb₁ h₁, hψ_eq y a₂ b₂ hb₂ h₂,
          hψ_eq (x * y) (a₁ * a₂) (b₁ * b₂) (mul_ne_zero hb₁ hb₂)
            (by change (x.1 * y.1) * (b₁.1 * b₂.1) = a₁.1 * a₂.1; rw [← h₁, ← h₂]; ring),
          map_mul, map_mul, div_mul_div_comm]
      map_add' := fun x y => by
        rcases x.2 with ⟨a₁, b₁, hb₁, h₁⟩
        rcases y.2 with ⟨a₂, b₂, hb₂, h₂⟩
        rw [hψ_eq x a₁ b₁ hb₁ h₁, hψ_eq y a₂ b₂ hb₂ h₂,
          hψ_eq (x + y) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) (mul_ne_zero hb₁ hb₂)
            (by change (x.1 + y.1) * (b₁.1 * b₂.1) = a₁.1 * b₂.1 + a₂.1 * b₁.1
                calc (x.1 + y.1) * (b₁.1 * b₂.1) =
                    (x.1 * b₁.1) * b₂.1 + (y.1 * b₂.1) * b₁.1 := by ring
                  _ = _ := by rw [h₁, h₂]),
          div_add_div _ _ (hγ_ne hb₁) (hγ_ne hb₂), map_add, map_mul, map_mul, map_mul]
        ring }
  have hψ_of_A : ∀ a : A, ∃ ha : a.1 ∈ K₀, ψ ⟨a.1, ha⟩ = γ a := fun a =>
    ⟨⟨a, 1, one_ne_zero, by simp⟩, by
      change ψFun ⟨a.1, _⟩ = γ a
      rw [hψ_eq _ a 1 one_ne_zero (by simp), map_one, div_one]⟩
  -- Extend `ψ : K₀ →+* ℂ` to `φ : ℝ →+* ℂ` via `IsAlgClosed.lift`
  have halgA : Algebra.IsAlgebraic A ℝ := by
    have h := hB.isAlgebraic; rwa [hrangeB] at h
  have halgK : Algebra.IsAlgebraic K₀ ℝ := by
    refine ⟨fun x => ?_⟩
    rcases halgA.isAlgebraic x with ⟨p, hp, hpx⟩
    let incl : A →+* K₀ :=
      { toFun := fun a => ⟨a.1, ⟨a, 1, one_ne_zero, by simp⟩⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨Polynomial.map incl p, ?_, ?_⟩
    · intro h0; apply hp; ext k
      have := congrArg (fun q : Polynomial K₀ => (q.coeff k).1) h0
      simpa [incl] using this
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpx
  let extHom := extendSubfieldHom K₀ ψ halgK
  let φ : ℝ →+* ℂ := extHom.1
  have hφ_A : ∀ a : A, φ a.1 = γ a := by
    intro a
    rcases hψ_of_A a with ⟨ha, hψa⟩
    exact (extHom.2 ⟨a.1, ha⟩).trans hψa
  refine ⟨φ, ?_, ?_⟩
  · intro b
    let bA : A := α (MvPolynomial.X b)
    have hbval : bA.1 = b.1 := by simp [bA, α]
    rw [← hbval, hφ_A bA, hγ_apply (MvPolynomial.X b)]
    simp [β]
  · intro x
    classical
    rcases halgA.isAlgebraic x with ⟨p, hp, hpx⟩
    have hdeg_pos : 1 ≤ p.natDegree := by
      by_contra h0
      have hd0 : p.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hp hpx
      simp only [Polynomial.aeval_C] at hpx
      have hc0 : p.coeff 0 = 0 := Subtype.ext hpx
      exact hp (by simp [hc0])
    obtain ⟨r, hr⟩ : ∃ r : ℕ, p.natDegree = r + 1 := ⟨p.natDegree - 1, by omega⟩
    let Qj : Fin (r + 2) → MvPolynomial B ℚ := fun j => αEq.symm (p.coeff j.1)
    have hαQj : ∀ j : Fin (r + 2), α (Qj j) = p.coeff j.1 := fun j => αEq.apply_symm_apply _
    let S : Finset B := Finset.univ.biUnion fun j : Fin (r + 2) => (Qj j).vars
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    have hren : ∀ j : Fin (r + 2), ∃ Rj : MvPolynomial (Fin S.card) ℚ,
        MvPolynomial.rename (fun i : Fin S.card => (eS i).1) Rj = Qj j := by
      intro j
      have hsub : ((Qj j).vars : Set B) ⊆ (S : Set B) := fun b hb =>
        Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hb⟩)
      have hmem : Qj j ∈ Set.range (MvPolynomial.rename ((↑) : S → B)) := by
        rw [← AlgHom.coe_range, ← MvPolynomial.supported_eq_range_rename]
        exact MvPolynomial.supported_mono hsub (MvPolynomial.mem_supported_vars (Qj j))
      rcases hmem with ⟨R₁, hR₁⟩
      refine ⟨MvPolynomial.rename eS.symm R₁, ?_⟩
      rw [MvPolynomial.rename_rename, ← hR₁]
      have : ((fun i : Fin S.card => (eS i).1) ∘ eS.symm) = ((↑) : S → B) := by ext y; simp
      rw [this]
    choose Rj hRj using hren
    -- Clear rational denominators uniformly across all `j : Fin (r + 2)`
    let Dj : Fin (r + 2) → ℕ := fun j =>
      ∏ μ ∈ (Rj j).support, (MvPolynomial.coeff μ (Rj j)).den
    let D : ℕ := ∏ j : Fin (r + 2), Dj j
    have hD_pos : 0 < D := Finset.prod_pos fun j _ =>
      Finset.prod_pos fun μ _ => (MvPolynomial.coeff μ (Rj j)).pos
    have hint : ∀ (j : Fin (r + 2)) (μ : Fin S.card →₀ ℕ),
        ∃ z : ℤ, (D : ℚ) * MvPolynomial.coeff μ (Rj j) = (z : ℚ) := by
      intro j μ
      by_cases hμ : μ ∈ (Rj j).support
      · have hd1 : (MvPolynomial.coeff μ (Rj j)).den ∣ Dj j :=
          Finset.dvd_prod_of_mem _ hμ
        have hd2 : Dj j ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        rcases dvd_trans hd1 hd2 with ⟨k, hk⟩
        refine ⟨(k : ℤ) * (MvPolynomial.coeff μ (Rj j)).num, ?_⟩
        rw [hk]; push_cast
        have hm := Rat.mul_den_eq_num (MvPolynomial.coeff μ (Rj j))
        calc ((MvPolynomial.coeff μ (Rj j)).den : ℚ) * (k : ℚ) * MvPolynomial.coeff μ (Rj j)
            = (k : ℚ) * (MvPolynomial.coeff μ (Rj j) *
                ((MvPolynomial.coeff μ (Rj j)).den : ℚ)) := by ring
          _ = _ := by rw [hm]
      · simp only [MvPolynomial.mem_support_iff, not_not] at hμ
        exact ⟨0, by simp [hμ]⟩
    choose zc hzc using hint
    let P : Fin (r + 2) → MvPolynomial (Fin S.card) ℤ := fun j =>
      ∑ μ ∈ (Rj j).support, MvPolynomial.monomial μ (zc j μ)
    have hPmap : ∀ j : Fin (r + 2),
        MvPolynomial.map (Int.castRingHom ℚ) (P j) = MvPolynomial.C (D : ℚ) * Rj j := by
      intro j; ext μ
      rw [MvPolynomial.coeff_map, eq_intCast, MvPolynomial.coeff_C_mul]
      dsimp [P]; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
      by_cases hμ : μ ∈ (Rj j).support
      · simp [hμ, hzc j μ]
      · simp only [hμ, ↓reduceIte, Finset.sum_ite_eq', Int.cast_zero]
        simp only [MvPolynomial.mem_support_iff, not_not] at hμ
        simp [hμ]
    let s : Fin S.card → (ℕ → Bool) := fun i => e (eS i).1
    have hs_inj : Function.Injective s := fun i₁ i₂ h =>
      eS.injective (Subtype.ext (e.injective h))
    have hevalP : ∀ j : Fin (r + 2),
        (MvPolynomial.aeval (fun i => vSeq (s i)) (P j) : ℂ) =
          (D : ℂ) * φ (p.coeff j.1).1 := by
      intro j
      have h1 : (MvPolynomial.aeval (fun i => vSeq (s i)) (P j) : ℂ) =
          MvPolynomial.aeval (fun i => (vSeq (s i) : ℂ))
            (MvPolynomial.map (Int.castRingHom ℚ) (P j)) := by
        induction (P j) using MvPolynomial.induction_on with
        | C c => simp
        | add q₁ q₂ h1 h2 => simp [map_add, h1, h2]
        | mul_X q₁ i h1 => simp [map_mul, h1]
      rw [h1, hPmap j, map_mul, MvPolynomial.aeval_C]
      have h2 : MvPolynomial.aeval (fun i => (vSeq (s i) : ℂ)) (Rj j) = β (Qj j) := by
        rw [← hRj j]; dsimp [β]; rw [MvPolynomial.aeval_rename]; rfl
      rw [h2, ← hγ_apply (Qj j), hαQj j, ← hφ_A (p.coeff j.1)]
      simp
    have hPr_ne : P (Fin.last (r + 1)) ≠ 0 := by
      intro h0
      have hmap0 := hPmap (Fin.last (r + 1))
      rw [h0, map_zero] at hmap0
      have hD0 : (MvPolynomial.C (D : ℚ) : MvPolynomial (Fin S.card) ℚ) ≠ 0 := by
        intro hc
        have h0c : MvPolynomial.coeff 0
            (MvPolynomial.C (D : ℚ) : MvPolynomial (Fin S.card) ℚ) = 0 := by simp [hc]
        rw [MvPolynomial.coeff_C, if_pos rfl] at h0c
        exact (Nat.cast_ne_zero.mpr hD_pos.ne') h0c
      have hR0 : Rj (Fin.last (r + 1)) = 0 := (mul_eq_zero.mp hmap0.symm).resolve_left hD0
      have hQ0 : Qj (Fin.last (r + 1)) = 0 := by rw [← hRj (Fin.last (r + 1)), hR0, map_zero]
      have hlc0 : p.coeff (r + 1) = 0 := by
        have hlc := hαQj (Fin.last (r + 1))
        rw [hQ0, map_zero, Fin.val_last] at hlc
        exact hlc.symm
      have : p.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, hr]; exact hlc0
      exact hp (Polynomial.leadingCoeff_eq_zero.mp this)
    refine ⟨S.card, r, P, s, mvPoly_int_eval_inj s hs_inj _ hPr_ne, ?_⟩
    simp_rw [hevalP]
    have hsum_x : (∑ j : Fin (r + 2), (p.coeff j.1).1 * x ^ j.1) = 0 := by
      have h0 := hpx
      rw [Polynomial.aeval_eq_sum_range, hr, ← Fin.sum_univ_eq_sum_range] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Algebra.smul_def]
    have hφ_sum : (∑ j : Fin (r + 2), φ (p.coeff j.1).1 * (φ x) ^ j.1) = 0 := by
      have := congrArg φ hsum_x
      simpa [map_sum, map_mul, map_pow] using this
    calc ∑ j : Fin (r + 2), (D : ℂ) * φ (p.coeff j.1).1 * (φ x) ^ j.1
        = (D : ℂ) * ∑ j : Fin (r + 2), φ (p.coeff j.1).1 * (φ x) ^ j.1 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hφ_sum, mul_zero]

private lemma subfield_good_of_embedding (φ : ℝ →+* ℂ)
    (hmem : ∀ x : ℝ, φ x ∈ algClosureV) :
    Nonempty (φ.fieldRange ≃+* ℝ) ∧ HasBaireProperty (φ.fieldRange : Set ℂ) := by
  refine ⟨⟨ringEquivFieldRange φ⟩, ?_⟩
  refine hasBaireProperty_of_isMeagre (isMeagre_algClosureV.mono ?_)
  rintro _ ⟨x, rfl⟩; exact hmem x

theorem refutation :
    ¬ (DCOmega1 →
        ∃! F : Subfield ℂ, Nonempty (F ≃+* ℝ) ∧ HasBaireProperty (F : Set ℂ)) := by
  intro hmain
  rcases hmain dcOmega1_holds with ⟨F₀, -, huniq⟩
  have hreal : realSubfield = F₀ := huniq realSubfield ⟨realSubfield_iso, realSubfield_baire⟩
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℚ ℝ
  rcases card_transcendenceBasis_real hB with ⟨e₁⟩
  classical
  let s₀ : ℕ → Bool := fun _ => false
  let s₁ : ℕ → Bool := fun _ => true
  have hs_ne : s₀ ≠ s₁ := fun h => by have := congrFun h 0; simp [s₀, s₁] at this
  let e₂ : B ≃ (ℕ → Bool) := e₁.trans (Equiv.swap s₀ s₁)
  rcases exists_embedding_of_equiv hB e₁ with ⟨φ₁, hφ₁_B, hφ₁_alg⟩
  rcases exists_embedding_of_equiv hB e₂ with ⟨φ₂, hφ₂_B, hφ₂_alg⟩
  have hF₁ : φ₁.fieldRange = realSubfield :=
    (huniq φ₁.fieldRange (subfield_good_of_embedding φ₁ hφ₁_alg)).trans hreal.symm
  have hF₂ : φ₂.fieldRange = realSubfield :=
    (huniq φ₂.fieldRange (subfield_good_of_embedding φ₂ hφ₂_alg)).trans hreal.symm
  let b₀ : B := e₁.symm s₀
  have hv₁ : (vSeq s₀ : ℂ) = (b₀.1 : ℂ) := by
    have h1 := hφ₁_B b₀
    simp only [b₀, Equiv.apply_symm_apply] at h1
    exact h1.symm.trans (apply_eq_of_fieldRange_eq_real φ₁ hF₁ b₀.1)
  have hv₂ : (vSeq s₁ : ℂ) = (b₀.1 : ℂ) := by
    have h2 := hφ₂_B b₀
    simp only [b₀, e₂, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left] at h2
    exact h2.symm.trans (apply_eq_of_fieldRange_eq_real φ₂ hF₂ b₀.1)
  exact hs_ne (vSeq_injective (Complex.ofReal_injective (hv₁.trans hv₂.symm)))

end Mo51085Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_51085.main) := Mo51085Proof.refutation
