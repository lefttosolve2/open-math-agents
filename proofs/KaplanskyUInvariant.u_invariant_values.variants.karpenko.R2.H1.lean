import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-!
# Doubling the $u$-invariant via Laurent series fields

If a field $F$ of characteristic not $2$ has $u$-invariant $m$, then the formal Laurent series
field $F((t)) = \mathrm{HahnSeries}\ \mathbb{Z}\ F$ has $u$-invariant $2m$.
-/

namespace H1Proof

open KaplanskyUInvariant QuadraticForm QuadraticMap

private lemma hahn_neZero_two (F : Type*) [Field F] [NeZero (2 : F)] :
    NeZero (2 : HahnSeries ℤ F) := by
  refine ⟨fun h => NeZero.ne (2 : F) ?_⟩
  have h2 : (2 : HahnSeries ℤ F) = HahnSeries.C (2 : F) := by
    rw [map_ofNat]
  rw [h2] at h
  exact HahnSeries.C_injective (h.trans (map_zero _).symm)

private lemma coeff_single_mul_eq {F : Type*} [Field F] (d : ℤ) (c : F)
    (x : HahnSeries ℤ F) (k : ℤ) :
    (HahnSeries.single d c * x).coeff k = c * x.coeff (k - d) := by
  rw [HahnSeries.coeff_mul]
  let T : Finset (ℤ × ℤ) := {(d, k - d)}
  have hsub :
      Finset.antidiagonal (HahnSeries.single d c).isPWO_support x.isPWO_support k ⊆ T := by
    intro ij hij
    rw [Finset.mem_antidiagonal] at hij
    rcases hij with ⟨hi, _, hsum⟩
    have hid : ij.1 = d := by
      by_contra hne
      exact hi (HahnSeries.coeff_single_of_ne hne)
    rw [Finset.mem_singleton]
    ext
    · exact hid
    · dsimp
      omega
  rw [Finset.sum_subset hsub]
  · simp [T]
  · intro ij hijT hij_not
    rw [Finset.mem_singleton] at hijT
    subst hijT
    rw [Finset.mem_antidiagonal] at hij_not
    by_cases h1 : d ∈ (HahnSeries.single d c).support
    · by_cases h2 : k - d ∈ x.support
      · exact False.elim (hij_not ⟨h1, h2, by omega⟩)
      · simp only [HahnSeries.mem_support, not_not] at h2
        rw [h2, mul_zero]
    · simp only [HahnSeries.mem_support, not_not] at h1
      rw [h1, zero_mul]

private lemma hahn_nonneg_mul {F : Type*} [Field F] {a b : HahnSeries ℤ F}
    (ha : ∀ k : ℤ, k < 0 → a.coeff k = 0)
    (hb : ∀ k : ℤ, k < 0 → b.coeff k = 0) :
    (∀ k : ℤ, k < 0 → (a * b).coeff k = 0) ∧ (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
  have ha_ord : ((0 : ℤ) : WithTop ℤ) ≤ a.orderTop :=
    HahnSeries.le_orderTop_iff_forall.mpr fun j hj => ha j (WithTop.coe_lt_coe.mp hj)
  have hb_ord : ((0 : ℤ) : WithTop ℤ) ≤ b.orderTop :=
    HahnSeries.le_orderTop_iff_forall.mpr fun j hj => hb j (WithTop.coe_lt_coe.mp hj)
  have hab_ord : ((0 : ℤ) : WithTop ℤ) ≤ (a * b).orderTop := by
    calc
      ((0 : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) + ((0 : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_add, add_zero]
      _ ≤ a.orderTop + b.orderTop := add_le_add ha_ord hb_ord
      _ ≤ (a * b).orderTop := HahnSeries.orderTop_add_le_mul
  refine ⟨fun k hk => HahnSeries.le_orderTop_iff_forall.mp hab_ord k (WithTop.coe_lt_coe.mpr hk), ?_⟩
  by_cases ha0 : a.coeff 0 = 0
  · have ha1 : ((1 : ℤ) : WithTop ℤ) ≤ a.orderTop := by
      refine HahnSeries.le_orderTop_iff_forall.mpr fun j hj => ?_
      have hj' : j < 1 := WithTop.coe_lt_coe.mp hj
      rcases lt_trichotomy j 0 with hlt | rfl | hgt
      · exact ha j hlt
      · exact ha0
      · omega
    have hab1 : ((1 : ℤ) : WithTop ℤ) ≤ (a * b).orderTop := by
      calc
        ((1 : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) + ((0 : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add, add_zero]
        _ ≤ a.orderTop + b.orderTop := add_le_add ha1 hb_ord
        _ ≤ (a * b).orderTop := HahnSeries.orderTop_add_le_mul
    have h0 : (a * b).coeff 0 = 0 :=
      HahnSeries.le_orderTop_iff_forall.mp hab1 0 (WithTop.coe_lt_coe.mpr (by omega))
    rw [h0, ha0, zero_mul]
  · by_cases hb0 : b.coeff 0 = 0
    · have hb1 : ((1 : ℤ) : WithTop ℤ) ≤ b.orderTop := by
        refine HahnSeries.le_orderTop_iff_forall.mpr fun j hj => ?_
        have hj' : j < 1 := WithTop.coe_lt_coe.mp hj
        rcases lt_trichotomy j 0 with hlt | rfl | hgt
        · exact hb j hlt
        · exact hb0
        · omega
      have hab1 : ((1 : ℤ) : WithTop ℤ) ≤ (a * b).orderTop := by
        calc
          ((1 : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add, zero_add]
          _ ≤ a.orderTop + b.orderTop := add_le_add ha_ord hb1
          _ ≤ (a * b).orderTop := HahnSeries.orderTop_add_le_mul
      have h0 : (a * b).coeff 0 = 0 :=
        HahnSeries.le_orderTop_iff_forall.mp hab1 0 (WithTop.coe_lt_coe.mpr (by omega))
      rw [h0, hb0, mul_zero]
    · have ha_ne : a ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero ha0
      have hb_ne : b ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hb0
      have ha_o : a.order = 0 := le_antisymm
        (HahnSeries.order_le_of_coeff_ne_zero ha0)
        ((HahnSeries.le_order_iff_forall ha_ne).mpr ha)
      have hb_o : b.order = 0 := le_antisymm
        (HahnSeries.order_le_of_coeff_ne_zero hb0)
        ((HahnSeries.le_order_iff_forall hb_ne).mpr hb)
      have h := HahnSeries.coeff_mul_order_add_order a b
      rw [ha_o, hb_o, add_zero] at h
      rwa [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ha_o, hb_o] at h

private lemma hahn_nonneg_inv {F : Type*} [Field F] {u : HahnSeries ℤ F}
    (hu : ∀ k : ℤ, k < 0 → u.coeff k = 0) (hu0 : u.coeff 0 ≠ 0) :
    (∀ k : ℤ, k < 0 → u⁻¹.coeff k = 0) ∧ u⁻¹.coeff 0 = (u.coeff 0)⁻¹ := by
  have hu_ne : u ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hu0
  have hu_o : u.order = 0 := le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero hu0)
    ((HahnSeries.le_order_iff_forall hu_ne).mpr hu)
  have hu_ot : u.orderTop = ((0 : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hu_ne, hu_o]
  have hmul : (u * u⁻¹).orderTop = u.orderTop + u⁻¹.orderTop :=
    HahnSeries.orderTop_mul u u⁻¹
  rw [mul_inv_cancel₀ hu_ne, HahnSeries.orderTop_one, hu_ot, WithTop.coe_zero, zero_add] at hmul
  have hinv_ot : ((0 : ℤ) : WithTop ℤ) ≤ u⁻¹.orderTop := by
    rw [WithTop.coe_zero, ← hmul]
  have hinv : ∀ k : ℤ, k < 0 → u⁻¹.coeff k = 0 :=
    fun k hk => HahnSeries.le_orderTop_iff_forall.mp hinv_ot k (WithTop.coe_lt_coe.mpr hk)
  refine ⟨hinv, ?_⟩
  have hmul0 := (hahn_nonneg_mul hu hinv).2
  rw [mul_inv_cancel₀ hu_ne, HahnSeries.coeff_one, if_pos rfl] at hmul0
  exact eq_inv_of_mul_eq_one_right hmul0.symm

private noncomputable def sqrtSeq {F : Type*} [Field F] (z : HahnSeries ℤ F) : ℕ → F
  | 0 => 1
  | n + 1 =>
      (2 : F)⁻¹ * (z.coeff (n + 1 : ℤ) -
        ∑ k ∈ (Finset.Ioo 0 (n + 1)).attach,
          sqrtSeq z k.1 * sqrtSeq z (n + 1 - k.1))
termination_by n => n
decreasing_by
  · exact (Finset.mem_Ioo.mp k.2).2
  · have hk : 0 < k.1 := (Finset.mem_Ioo.mp k.2).1
    omega

private lemma sqrtSeq_zero {F : Type*} [Field F] (z : HahnSeries ℤ F) :
    sqrtSeq z 0 = 1 := by
  unfold sqrtSeq
  rfl

private lemma sqrtSeq_succ {F : Type*} [Field F] (z : HahnSeries ℤ F) (n : ℕ) :
    sqrtSeq z (n + 1) =
      (2 : F)⁻¹ * (z.coeff (n + 1 : ℤ) -
        ∑ k ∈ Finset.Ioo 0 (n + 1), sqrtSeq z k * sqrtSeq z (n + 1 - k)) := by
  conv_lhs => unfold sqrtSeq
  congr 2
  exact Finset.sum_attach (Finset.Ioo 0 (n + 1)) (fun k => sqrtSeq z k * sqrtSeq z (n + 1 - k))

private lemma hahn_exists_sqrt {F : Type*} [Field F] [NeZero (2 : F)] {z : HahnSeries ℤ F}
    (hz : ∀ k : ℤ, k < 0 → z.coeff k = 0) (hz0 : z.coeff 0 = 1) :
    ∃ y : HahnSeries ℤ F, y * y = z := by
  let f : ℤ → F := fun k => if 0 ≤ k then sqrtSeq z k.toNat else 0
  have hf_bdd : BddBelow (Function.support f) := by
    refine ⟨0, fun k hk => ?_⟩
    by_contra hlt
    push Not at hlt
    have h0 : f k = 0 := if_neg (not_le.mpr hlt)
    exact hk h0
  let y : HahnSeries ℤ F := HahnSeries.ofSuppBddBelow f hf_bdd
  refine ⟨y, HahnSeries.ext (funext fun k => ?_)⟩
  have hy_neg : ∀ m : ℤ, m < 0 → y.coeff m = 0 := fun m hm => by
    simp [y, f, not_le.mpr hm]
  rcases lt_trichotomy k 0 with hk_lt | rfl | hk_gt
  · rw [(hahn_nonneg_mul hy_neg hy_neg).1 k hk_lt, hz k hk_lt]
  · rw [(hahn_nonneg_mul hy_neg hy_neg).2]
    have hy0 : y.coeff 0 = 1 := by
      simp [y, f, sqrtSeq_zero]
    rw [hy0, mul_one, hz0]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = (m : ℤ) :=
      ⟨k.toNat, (Int.toNat_of_nonneg (le_of_lt hk_gt)).symm⟩
    have hm_pos : 0 < m := by omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm_pos)
    rw [hm]
    have hcoeff_mul :
        (y * y).coeff ((n + 1 : ℕ) : ℤ) =
          ∑ j ∈ Finset.range (n + 2), sqrtSeq z j * sqrtSeq z (n + 1 - j) := by
      rw [HahnSeries.coeff_mul]
      let g : ℕ → ℤ × ℤ := fun j => ((j : ℤ), ((n + 1 - j : ℕ) : ℤ))
      let T : Finset (ℤ × ℤ) := (Finset.range (n + 2)).image g
      have hsub : Finset.antidiagonal y.isPWO_support y.isPWO_support ((n + 1 : ℕ) : ℤ) ⊆ T := by
        intro ij hij
        rw [Finset.mem_antidiagonal] at hij
        rcases hij with ⟨hi, hj, hij_sum⟩
        have hi_nonneg : 0 ≤ ij.1 := by
          by_contra hlt
          exact hi (hy_neg ij.1 (lt_of_not_ge hlt))
        have hj_nonneg : 0 ≤ ij.2 := by
          by_contra hlt
          exact hj (hy_neg ij.2 (lt_of_not_ge hlt))
        refine Finset.mem_image.mpr ⟨ij.1.toNat, ?_, ?_⟩
        · rw [Finset.mem_range]
          omega
        · ext <;> dsimp [g] <;> omega
      rw [Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have h1 : y.coeff (j : ℤ) = sqrtSeq z j := by
            simp [y, f]
          have h2 : y.coeff ((n + 1 - j : ℕ) : ℤ) = sqrtSeq z (n + 1 - j) := by
            simp [y, f]
          rw [h1, h2]
        · intro a _ b _ hab
          have hab1 := congrArg Prod.fst hab
          dsimp [g] at hab1
          exact Int.ofNat.inj hab1
      · intro ij hijT hij_not
        rw [Finset.mem_antidiagonal] at hij_not
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hijT
        have hj_sum : (g j).1 + (g j).2 = ((n + 1 : ℕ) : ℤ) := by
          have hj_le : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          dsimp [g]
          omega
        by_cases h1 : (g j).1 ∈ y.support
        · by_cases h2 : (g j).2 ∈ y.support
          · exact False.elim (hij_not ⟨h1, h2, hj_sum⟩)
          · simp only [HahnSeries.mem_support, not_not] at h2
            rw [h2, mul_zero]
        · simp only [HahnSeries.mem_support, not_not] at h1
          rw [h1, zero_mul]
    rw [hcoeff_mul]
    rw [Finset.sum_range_succ]
    have hsplit :
        ∑ j ∈ Finset.range (n + 1), sqrtSeq z j * sqrtSeq z (n + 1 - j) =
          sqrtSeq z 0 * sqrtSeq z (n + 1) +
            ∑ j ∈ Finset.Ioo 0 (n + 1), sqrtSeq z j * sqrtSeq z (n + 1 - j) := by
      rw [Finset.range_eq_Ico]
      have hico : Finset.Ico 0 (n + 1) = insert 0 (Finset.Ioo 0 (n + 1)) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]
        omega
      rw [hico, Finset.sum_insert (by simp)]
      simp
    rw [hsplit, Nat.sub_self, sqrtSeq_zero, one_mul, mul_one]
    have h2 : (2 : F) ≠ 0 := NeZero.ne 2
    have hs_eq := sqrtSeq_succ z n
    have hmul2 : (2 : F) * sqrtSeq z (n + 1) =
        z.coeff (n + 1 : ℤ) - ∑ k ∈ Finset.Ioo 0 (n + 1), sqrtSeq z k * sqrtSeq z (n + 1 - k) := by
      rw [hs_eq, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    have hcast : ((n + 1 : ℕ) : ℤ) = (n + 1 : ℤ) := by push_cast; rfl
    rw [hcast]
    linear_combination hmul2

private lemma exists_anisotropic_weightedSumSquares {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} {Q : QuadraticForm K (Fin n → K)} (hQ : Q.Anisotropic) :
    ∃ w : Fin n → K, (QuadraticMap.weightedSumSquares K w).Anisotropic := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  have hfin : Module.finrank K (Fin n → K) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  refine ⟨fun i => w (Fin.cast hfin.symm i), fun x hx => ?_⟩
  let y : Fin (Module.finrank K (Fin n → K)) → K := fun j => x (Fin.cast hfin j)
  have hy : QuadraticMap.weightedSumSquares K w y = 0 := by
    rw [← hx]
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, y]
    refine Fintype.sum_equiv (finCongr hfin) _ _ fun j => ?_
    simp
  have h0 : e.symm y = 0 := hQ _ (by rw [e.symm.map_app, hy])
  have hy0 : y = 0 := e.symm.toLinearEquiv.map_eq_zero_iff.mp h0
  ext i
  have := congrFun hy0 (Fin.cast hfin.symm i)
  simpa [y] using this

private lemma mem_anisotropicDims_of_weightedSumSquares {K : Type*} [Field K] [NeZero (2 : K)]
    {ι : Type*} [Fintype ι] {k : ℕ} (e : ι ≃ Fin k) {w : ι → K}
    (hw : (QuadraticMap.weightedSumSquares K w).Anisotropic) :
    k ∈ QuadraticForm.anisotropicDims K := by
  rw [QuadraticForm.mem_anisotropicDims_iff]
  refine ⟨QuadraticMap.weightedSumSquares K (w ∘ e.symm), fun x hx => ?_⟩
  have h0 : x ∘ e = 0 := hw (x ∘ e) (by
    rw [← hx]
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Function.comp_apply]
    exact Fintype.sum_equiv e _ _ (fun i => by simp))
  ext j
  have := congrFun h0 (e.symm j)
  simpa using this

private lemma weight_ne_zero_of_anisotropic {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {w : ι → K} (hw : (QuadraticMap.weightedSumSquares K w).Anisotropic)
    (i : ι) : w i ≠ 0 := by
  intro hi
  have h0 : QuadraticMap.weightedSumSquares K w (Pi.single i (1 : K)) = 0 := by
    simp [QuadraticMap.weightedSumSquares_apply, Pi.single_apply, hi]
  have h1 := hw _ h0
  have := congrFun h1 i
  simp at this

private lemma coeff_sq_of_le_order {F : Type*} [Field F] {x : HahnSeries ℤ F} {r : ℤ}
    (hx : x ≠ 0 → r ≤ x.order) :
    (x * x).coeff (2 * r) = x.coeff r * x.coeff r := by
  by_cases h0 : x = 0
  · simp [h0]
  · have hle := hx h0
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have hcx : x.coeff r = 0 := HahnSeries.coeff_eq_zero_of_lt_order hlt
      have hord : (x * x).order = x.order + x.order := HahnSeries.order_mul h0 h0
      have hlt2 : 2 * r < (x * x).order := by omega
      rw [HahnSeries.coeff_eq_zero_of_lt_order hlt2, hcx, zero_mul]
    · have h := HahnSeries.coeff_mul_order_add_order x x
      have h2 : 2 * x.order = x.order + x.order := by ring
      rw [h2, h, HahnSeries.leadingCoeff_eq]

private lemma coeff_single_mul_sq_eq_zero_of_lt {F : Type*} [Field F] {d : ℤ} {c : F}
    {x : HahnSeries ℤ F} {k : ℤ} (hc : c ≠ 0) (hk : x ≠ 0 → k < d + 2 * x.order) :
    (HahnSeries.single d c * (x * x)).coeff k = 0 := by
  by_cases h0 : x = 0
  · simp [h0]
  · have hsingle : HahnSeries.single d c ≠ 0 := by
      intro hs
      have := congrArg (fun s : HahnSeries ℤ F => s.coeff d) hs
      simp at this
      exact hc this
    have hxx : x * x ≠ 0 := mul_ne_zero h0 h0
    have hord : (HahnSeries.single d c * (x * x)).order = d + 2 * x.order := by
      rw [HahnSeries.order_mul hsingle hxx, HahnSeries.order_single hc,
          HahnSeries.order_mul h0 h0]
      ring
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hord]; exact hk h0)

private lemma lower_bound {F : Type} [Field F] [NeZero (2 : F)] {m : ℕ}
    (hm : m ∈ QuadraticForm.anisotropicDims F) :
    2 * m ∈ QuadraticForm.anisotropicDims (HahnSeries ℤ F) := by
  classical
  let _ : NeZero (2 : HahnSeries ℤ F) := hahn_neZero_two F
  rw [QuadraticForm.mem_anisotropicDims_iff] at hm
  obtain ⟨Q, hQ⟩ := hm
  obtain ⟨w, hw⟩ := exists_anisotropic_weightedSumSquares hQ
  have hw_ne : ∀ i : Fin m, w i ≠ 0 := weight_ne_zero_of_anisotropic hw
  let w' : Fin m ⊕ Fin m → HahnSeries ℤ F :=
    Sum.elim (fun i => HahnSeries.single 0 (w i)) (fun i => HahnSeries.single 1 (w i))
  have e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    finSumFinEquiv.trans (finCongr (two_mul m).symm)
  refine mem_anisotropicDims_of_weightedSumSquares e (w := w') (fun x hx => ?_)
  by_contra hx_ne
  let S : Finset (Fin m ⊕ Fin m) := Finset.univ.filter (fun j => x j ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx_ne (funext hall)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let val : Fin m ⊕ Fin m → ℤ :=
    Sum.elim (fun i => 2 * (x (Sum.inl i)).order) (fun i => 2 * (x (Sum.inr i)).order + 1)
  obtain ⟨j₀, hj₀S, hmin⟩ := S.exists_min_image val hS
  have hj₀_ne : x j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
  have hle_all : ∀ j, x j ≠ 0 → val j₀ ≤ val j := fun j hj =>
    hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hcoeff_sum : ∀ k : ℤ,
      ∑ i : Fin m, (HahnSeries.single 0 (w i) * (x (Sum.inl i) * x (Sum.inl i))).coeff k +
      ∑ i : Fin m, (HahnSeries.single 1 (w i) * (x (Sum.inr i) * x (Sum.inr i))).coeff k = 0 := by
    intro k
    have h0 : (QuadraticMap.weightedSumSquares (HahnSeries ℤ F) w' x).coeff k = 0 := by
      rw [hx]; simp
    rw [QuadraticMap.weightedSumSquares_apply] at h0
    simp only [smul_eq_mul, Fintype.sum_sum_type, w', Sum.elim_inl, Sum.elim_inr] at h0
    rw [HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_sum] at h0
    exact h0
  rcases j₀ with i₀ | i₀
  · set r : ℤ := (x (Sum.inl i₀)).order
    have hk := hcoeff_sum (2 * r)
    have hright :
        ∑ i : Fin m, (HahnSeries.single 1 (w i) * (x (Sum.inr i) * x (Sum.inr i))).coeff (2 * r) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      refine coeff_single_mul_sq_eq_zero_of_lt (hw_ne i) fun hi => ?_
      have := hle_all (Sum.inr i) hi
      dsimp [val] at this
      omega
    rw [hright, add_zero] at hk
    have hleft :
        QuadraticMap.weightedSumSquares F w (fun i => (x (Sum.inl i)).coeff r) = 0 := by
      rw [QuadraticMap.weightedSumSquares_apply]
      simp only [smul_eq_mul]
      rw [← hk]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_single_mul_eq, sub_zero, coeff_sq_of_le_order]
      intro hi
      have := hle_all (Sum.inl i) hi
      dsimp [val] at this
      omega
    have hzero := hw _ hleft
    have hi₀ : (x (Sum.inl i₀)).coeff r = 0 := congrFun hzero i₀
    exact hj₀_ne ((HahnSeries.coeff_order_eq_zero (x := x (Sum.inl i₀))).mp hi₀)
  · set r : ℤ := (x (Sum.inr i₀)).order
    have hk := hcoeff_sum (2 * r + 1)
    have hleft :
        ∑ i : Fin m, (HahnSeries.single 0 (w i) * (x (Sum.inl i) * x (Sum.inl i))).coeff (2 * r + 1) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      refine coeff_single_mul_sq_eq_zero_of_lt (hw_ne i) fun hi => ?_
      have := hle_all (Sum.inl i) hi
      dsimp [val] at this
      omega
    rw [hleft, zero_add] at hk
    have hright :
        QuadraticMap.weightedSumSquares F w (fun i => (x (Sum.inr i)).coeff r) = 0 := by
      rw [QuadraticMap.weightedSumSquares_apply]
      simp only [smul_eq_mul]
      rw [← hk]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_single_mul_eq]
      have hsub : 2 * r + 1 - 1 = 2 * r := by ring
      rw [hsub, coeff_sq_of_le_order]
      intro hi
      have := hle_all (Sum.inr i) hi
      dsimp [val] at this
      omega
    have hzero := hw _ hright
    have hi₀ : (x (Sum.inr i₀)).coeff r = 0 := congrFun hzero i₀
    exact hj₀_ne ((HahnSeries.coeff_order_eq_zero (x := x (Sum.inr i₀))).mp hi₀)

private lemma residue_anisotropic {F : Type} [Field F] [NeZero (2 : F)] {n : ℕ}
    {w : Fin n → HahnSeries ℤ F}
    (hw : (QuadraticMap.weightedSumSquares (HahnSeries ℤ F) w).Anisotropic)
    (r : ℤ) (S : Finset (Fin n)) (hS : ∀ i ∈ S, ∃ d : ℤ, (w i).order = 2 * d + r) :
    (QuadraticMap.weightedSumSquares F (fun i : S => (w i.1).leadingCoeff)).Anisotropic := by
  classical
  have hw_ne : ∀ i : Fin n, w i ≠ 0 := weight_ne_zero_of_anisotropic hw
  choose d hd using fun i : S => hS i.1 i.2
  let u : S → HahnSeries ℤ F := fun i => HahnSeries.single (-(2 * d i + r)) 1 * w i.1
  have hu_neg : ∀ i : S, ∀ k : ℤ, k < 0 → (u i).coeff k = 0 := by
    intro i k hk
    dsimp [u]
    rw [coeff_single_mul_eq, one_mul]
    have hlt : k - -(2 * d i + r) < (w i.1).order := by
      rw [hd i]
      omega
    exact HahnSeries.coeff_eq_zero_of_lt_order hlt
  have hu0 : ∀ i : S, (u i).coeff 0 = (w i.1).leadingCoeff := by
    intro i
    dsimp [u]
    rw [coeff_single_mul_eq, one_mul, HahnSeries.leadingCoeff_eq, hd i]
    congr 1
    ring
  have hu0_ne : ∀ i : S, (u i).coeff 0 ≠ 0 := by
    intro i
    rw [hu0 i, HahnSeries.leadingCoeff_eq]
    exact mt (HahnSeries.coeff_order_eq_zero (x := w i.1)).mp (hw_ne i.1)
  intro c hc
  by_contra hc_ne
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : S, c i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc_ne (funext hall)
  let s : HahnSeries ℤ F :=
    - ∑ i ∈ Finset.univ.erase i₀, u i * (HahnSeries.C (c i) * HahnSeries.C (c i))
  have hC_neg : ∀ (a : F) (k : ℤ), k < 0 → (HahnSeries.C a : HahnSeries ℤ F).coeff k = 0 := by
    intro a k hk
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (ne_of_lt hk)]
  have hterm_neg : ∀ i : S, ∀ k : ℤ, k < 0 →
      (u i * (HahnSeries.C (c i) * HahnSeries.C (c i))).coeff k = 0 := by
    intro i
    exact (hahn_nonneg_mul (hu_neg i) (hahn_nonneg_mul (hC_neg (c i)) (hC_neg (c i))).1).1
  have hterm0 : ∀ i : S,
      (u i * (HahnSeries.C (c i) * HahnSeries.C (c i))).coeff 0 =
        (w i.1).leadingCoeff * (c i * c i) := by
    intro i
    have h1 := (hahn_nonneg_mul (hu_neg i) (hahn_nonneg_mul (hC_neg (c i)) (hC_neg (c i))).1).2
    have h2 := (hahn_nonneg_mul (hC_neg (c i)) (hC_neg (c i))).2
    rw [h1, h2, hu0 i, HahnSeries.C_apply, HahnSeries.coeff_single_same]
  have hs_neg : ∀ k : ℤ, k < 0 → s.coeff k = 0 := by
    intro k hk
    change (- ∑ i ∈ Finset.univ.erase i₀, u i * (HahnSeries.C (c i) * HahnSeries.C (c i))).coeff k = 0
    rw [HahnSeries.coeff_neg, HahnSeries.coeff_sum,
      Finset.sum_eq_zero fun i _ => hterm_neg i k hk, neg_zero]
  have hs0 : s.coeff 0 = (w i₀.1).leadingCoeff * (c i₀ * c i₀) := by
    change (- ∑ i ∈ Finset.univ.erase i₀, u i * (HahnSeries.C (c i) * HahnSeries.C (c i))).coeff 0 = _
    rw [HahnSeries.coeff_neg, HahnSeries.coeff_sum]
    have hsum :
        ∑ i ∈ Finset.univ.erase i₀, (u i * (HahnSeries.C (c i) * HahnSeries.C (c i))).coeff 0 =
          ∑ i ∈ Finset.univ.erase i₀, (w i.1).leadingCoeff * (c i * c i) :=
      Finset.sum_congr rfl fun i _ => hterm0 i
    rw [hsum]
    rw [QuadraticMap.weightedSumSquares_apply] at hc
    simp only [smul_eq_mul] at hc
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i : S => (w i.1).leadingCoeff * (c i * c i)) (Finset.mem_univ i₀)
    rw [hc] at hsplit
    linear_combination -hsplit
  let v : HahnSeries ℤ F := (u i₀)⁻¹ * s
  have hinv := hahn_nonneg_inv (hu_neg i₀) (hu0_ne i₀)
  have hv := hahn_nonneg_mul hinv.1 hs_neg
  have hv0 : v.coeff 0 = c i₀ * c i₀ := by
    dsimp [v]
    rw [hv.2, hinv.2, hu0 i₀, hs0]
    have ha0 : (w i₀.1).leadingCoeff ≠ 0 := by
      rw [← hu0 i₀]; exact hu0_ne i₀
    field_simp [ha0]
  let inv_c2 : F := (c i₀)⁻¹ * (c i₀)⁻¹
  let z : HahnSeries ℤ F := HahnSeries.C inv_c2 * v
  have hz := hahn_nonneg_mul (hC_neg inv_c2) hv.1
  have hz0 : z.coeff 0 = 1 := by
    dsimp [z]
    rw [hz.2, HahnSeries.C_apply, HahnSeries.coeff_single_same, hv0]
    dsimp [inv_c2]
    field_simp [hi₀]
  obtain ⟨y₀, hy₀⟩ := hahn_exists_sqrt hz.1 hz0
  let yi₀ : HahnSeries ℤ F := HahnSeries.C (c i₀) * y₀
  have hyi₀_sq : yi₀ * yi₀ = v := by
    calc
      yi₀ * yi₀ = (HahnSeries.C (c i₀) * HahnSeries.C (c i₀)) * (y₀ * y₀) := by ring
      _ = HahnSeries.C (c i₀ * c i₀) * (HahnSeries.C inv_c2 * v) := by
        rw [hy₀, ← map_mul]
      _ = HahnSeries.C ((c i₀ * c i₀) * inv_c2) * v := by rw [← mul_assoc, ← map_mul]
      _ = HahnSeries.C 1 * v := by
        congr 2
        dsimp [inv_c2]
        field_simp [hi₀]
      _ = v := by rw [map_one, one_mul]
  let y : S → HahnSeries ℤ F := fun i => if i = i₀ then yi₀ else HahnSeries.C (c i)
  have huy : ∑ i : S, u i * (y i * y i) = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest :
        ∑ i ∈ Finset.univ.erase i₀, u i * (y i * y i) =
          ∑ i ∈ Finset.univ.erase i₀, u i * (HahnSeries.C (c i) * HahnSeries.C (c i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [y, hne]
    rw [hrest]
    have hu_i₀_ne : u i₀ ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (hu0_ne i₀)
    have hhead : u i₀ * (y i₀ * y i₀) = s := by
      simp only [y, ↓reduceIte, hyi₀_sq, v]
      rw [← mul_assoc, mul_inv_cancel₀ hu_i₀_ne, one_mul]
    rw [hhead]
    dsimp [s]
    ring
  let x : Fin n → HahnSeries ℤ F := fun j =>
    if h : j ∈ S then HahnSeries.single (-d ⟨j, h⟩) 1 * y ⟨j, h⟩ else 0
  have hx_zero : QuadraticMap.weightedSumSquares (HahnSeries ℤ F) w x = 0 := by
    rw [QuadraticMap.weightedSumSquares_apply]
    simp only [smul_eq_mul]
    have hsum1 :
        ∑ j : Fin n, w j * (x j * x j) = ∑ j ∈ S, w j * (x j * x j) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro j _ hj
      simp [x, hj]
    rw [hsum1, ← Finset.sum_coe_sort S]
    have hterm_eq : ∀ i : S,
        w i.1 * (x i.1 * x i.1) = HahnSeries.single r 1 * (u i * (y i * y i)) := by
      intro i
      have hxi : x i.1 = HahnSeries.single (-d i) 1 * y i := by
        simp [x, i.2]
      rw [hxi]
      dsimp [u]
      have hsing1 :
          HahnSeries.single (-d i) (1 : F) * HahnSeries.single (-d i) (1 : F) =
            HahnSeries.single (-(2 * d i)) (1 : F) := by
        rw [HahnSeries.single_mul_single, one_mul]
        congr 1
        ring_nf
      have hsing2 :
          HahnSeries.single r (1 : F) * HahnSeries.single (-(2 * d i + r)) (1 : F) =
            HahnSeries.single (-(2 * d i)) (1 : F) := by
        rw [HahnSeries.single_mul_single, one_mul]
        congr 1
        ring_nf
      calc
        w i.1 * (HahnSeries.single (-d i) 1 * y i * (HahnSeries.single (-d i) 1 * y i))
            = w i.1 * ((HahnSeries.single (-d i) 1 * HahnSeries.single (-d i) 1) * (y i * y i)) := by ring
        _ = w i.1 * (HahnSeries.single (-(2 * d i)) 1 * (y i * y i)) := by rw [hsing1]
        _ = w i.1 * ((HahnSeries.single r 1 * HahnSeries.single (-(2 * d i + r)) 1) * (y i * y i)) := by rw [hsing2]
        _ = HahnSeries.single r 1 * (HahnSeries.single (-(2 * d i + r)) 1 * w i.1 * (y i * y i)) := by ring
    calc
      ∑ i : S, w i.1 * (x i.1 * x i.1)
          = ∑ i : S, HahnSeries.single r 1 * (u i * (y i * y i)) :=
            Finset.sum_congr rfl fun i _ => hterm_eq i
      _ = HahnSeries.single r 1 * ∑ i : S, u i * (y i * y i) := by rw [Finset.mul_sum]
      _ = 0 := by rw [huy, mul_zero]
  have hx0 := hw x hx_zero
  have hxi₀ : x i₀.1 = 0 := congrFun hx0 i₀.1
  have hxi₀_val : x i₀.1 = HahnSeries.single (-d i₀) 1 * yi₀ := by
    simp [x, i₀.2, y]
  rw [hxi₀_val] at hxi₀
  have hsing_ne : HahnSeries.single (-d i₀) (1 : F) ≠ 0 := by
    intro hs
    have := congrArg (fun t : HahnSeries ℤ F => t.coeff (-d i₀)) hs
    simp at this
  have hyi₀_zero : yi₀ = 0 := (mul_eq_zero.mp hxi₀).resolve_left hsing_ne
  have hv_zero : v = 0 := by
    rw [← hyi₀_sq, hyi₀_zero, mul_zero]
  have hv0_zero : v.coeff 0 = 0 := by rw [hv_zero]; simp
  rw [hv0] at hv0_zero
  exact mul_ne_zero hi₀ hi₀ hv0_zero

private lemma upper_bound {F : Type} [Field F] [NeZero (2 : F)] {m : ℕ}
    (hmax : ∀ k ∈ QuadraticForm.anisotropicDims F, k ≤ m)
    {n : ℕ} (hn : n ∈ QuadraticForm.anisotropicDims (HahnSeries ℤ F)) :
    n ≤ 2 * m := by
  let _ : NeZero (2 : HahnSeries ℤ F) := hahn_neZero_two F
  rw [QuadraticForm.mem_anisotropicDims_iff] at hn
  obtain ⟨Q, hQ⟩ := hn
  obtain ⟨w, hw⟩ := exists_anisotropic_weightedSumSquares hQ
  let E : Finset (Fin n) := Finset.univ.filter (fun i => (w i).order % 2 = 0)
  let O : Finset (Fin n) := Finset.univ.filter (fun i => ¬ (w i).order % 2 = 0)
  have hE_aniso := residue_anisotropic hw 0 E (fun i hi => by
    have hmod : (w i).order % 2 = 0 := (Finset.mem_filter.mp hi).2
    exact ⟨(w i).order / 2, by omega⟩)
  have hO_aniso := residue_anisotropic hw 1 O (fun i hi => by
    have hmod : ¬ (w i).order % 2 = 0 := (Finset.mem_filter.mp hi).2
    exact ⟨((w i).order - 1) / 2, by omega⟩)
  have hE_mem : E.card ∈ QuadraticForm.anisotropicDims F :=
    mem_anisotropicDims_of_weightedSumSquares (E.equivFin) hE_aniso
  have hO_mem : O.card ∈ QuadraticForm.anisotropicDims F :=
    mem_anisotropicDims_of_weightedSumSquares (O.equivFin) hO_aniso
  have hE_le : E.card ≤ m := hmax E.card hE_mem
  have hO_le : O.card ≤ m := hmax O.card hO_mem
  have hcard : E.card + O.card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => (w i).order % 2 = 0)
    simpa [E, O] using h
  omega

theorem double_isUInvariant : ∀ m : ℕ, IsUInvariant m → IsUInvariant (2 * m) := by
  intro m ⟨F, hF, h2, hgreatest⟩
  let _ : Field F := hF
  let _ : NeZero (2 : F) := h2
  refine ⟨HahnSeries ℤ F, inferInstance, hahn_neZero_two F, ?_, ?_⟩
  · exact lower_bound hgreatest.1
  · intro n hn
    exact upper_bound (fun k hk => hgreatest.2 hk) hn

end H1Proof

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2.H1 :=
  H1Proof.double_isUInvariant
