import OMAStatements.S_mo_77454
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OMA.P_mo_77454

open OMA.S_mo_77454

private def preimageSet {n : ℕ} (c : Fin n → Fin 4) (A : Finset (Fin 4)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => c x ∈ A)

private lemma image_preimageSet {n : ℕ} (c : Fin n → Fin 4) (hc : Function.Surjective c)
    (A : Finset (Fin 4)) :
    (preimageSet c A).image c = A := by
  ext a
  simp only [Finset.mem_image, preimageSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro ha
    rcases hc a with ⟨x, rfl⟩
    exact ⟨x, ha, rfl⟩

private def fin4KeelSum (a b c d : Fin 4) : ℤ :=
  (Finset.univ.powerset.filter (fun A : Finset (Fin 4) => a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A)).sum
    (fun A => fCurveWeight A.card)

private lemma fin4KeelSum_symm :
    ∀ a b c d : Fin 4, fin4KeelSum a b c d = fin4KeelSum a c b d := by
  decide

private lemma keelHalfSum_eq_fin4KeelSum {n : ℕ} (c : Fin n → Fin 4)
    (hc : Function.Surjective c) (i j k l : Fin n) :
    keelHalfSum c i j k l = fin4KeelSum (c i) (c j) (c k) (c l) := by
  unfold keelHalfSum fin4KeelSum
  let Sset := Finset.univ.powerset.filter (fun S : Finset (Fin n) => i ∈ S ∧ j ∈ S ∧ k ∉ S ∧ l ∉ S)
  let Sfib := Sset.filter (fun S => S = preimageSet c (S.image c))
  have hfilter : Sset.sum (fCurvePairing c) = Sfib.sum (fCurvePairing c) := by
    symm
    apply Finset.sum_filter_of_ne
    intro S _ hne
    by_contra hnot
    apply hne
    unfold fCurvePairing preimageSet at *
    rw [if_neg hnot]
  rw [hfilter]
  refine Finset.sum_bij (fun S _ => S.image c) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Sfib, Sset, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and] at hS ⊢
    rcases hS with ⟨⟨hi, hj, hk, hl⟩, hEq⟩
    refine ⟨Finset.mem_image_of_mem c hi, Finset.mem_image_of_mem c hj, ?_, ?_⟩
    · intro hck
      apply hk
      rw [hEq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩
    · intro hcl
      apply hl
      rw [hEq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, hcl⟩
  · intro S1 hS1 S2 hS2 himg
    simp only [Sfib, Finset.mem_filter] at hS1 hS2
    rw [hS1.2, hS2.2, himg]
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hA
    rcases hA with ⟨hci, hcj, hck, hcl⟩
    refine ⟨preimageSet c A, ?_, image_preimageSet c hc A⟩
    simp only [Sfib, Sset, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [preimageSet, hci]
    · simp [preimageSet, hcj]
    · simp [preimageSet, hck]
    · simp [preimageSet, hcl]
    · rw [image_preimageSet c hc A]
  · intro S hS
    simp only [Sfib, Finset.mem_filter] at hS
    unfold fCurvePairing preimageSet at *
    rw [if_pos hS.2]

private lemma keel_invariance_all_n (n : ℕ) (c : Fin n → Fin 4) (hc : Function.Surjective c)
    (i j k l : Fin n) (_hij : i ≠ j) (_hik : i ≠ k) (_hil : i ≠ l)
    (_hjk : j ≠ k) (_hjl : j ≠ l) (_hkl : k ≠ l) :
    keelHalfSum c i j k l = keelHalfSum c i k j l := by
  rw [keelHalfSum_eq_fin4KeelSum c hc i j k l, keelHalfSum_eq_fin4KeelSum c hc i k j l]
  exact fin4KeelSum_symm (c i) (c j) (c k) (c l)

private def fCurveEval5LM : (BDiv5 → ℤ) →ₗ[ℤ] (BDiv5 → ℤ) where
  toFun := fCurveEval5
  map_add' v w := by
    ext q
    simp only [fCurveEval5, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    ext q
    simp only [fCurveEval5, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      Finset.mul_sum]

private lemma fCurveEval5_keelRel5_aux :
    ∀ (a b c d : Fin 5) (q : BDiv5),
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d →
      fCurveEval5 (keelRel5 a b c d) q = 0 := by
  decide

private lemma keelSubmodule5_le_ker_fCurve :
    keelSubmodule5 ≤ LinearMap.ker fCurveEval5LM := by
  unfold keelSubmodule5
  rw [Submodule.span_le]
  rintro v ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  ext q
  exact fCurveEval5_keelRel5_aux a b c d q ⟨hab, hac, had, hbc, hbd, hcd⟩

private def fCurveMap5 : PicM05 →ₗ[ℤ] (BDiv5 → ℤ) :=
  Submodule.liftQ keelSubmodule5 fCurveEval5LM keelSubmodule5_le_ker_fCurve

private def d04 : BDiv5 := ⟨(0, 4), by decide⟩
private def d34 : BDiv5 := ⟨(3, 4), by decide⟩
private def d12 : BDiv5 := ⟨(1, 2), by decide⟩

private def kapCoordLM : (BDiv5 → ℤ) →ₗ[ℤ] (Fin 5 → ℤ) where
  toFun v := Fin.cons
    (fCurveEval5 v d04 + fCurveEval5 v d34 + fCurveEval5 v d12)
    (fun i : Fin 4 => fCurveEval5 v ⟨(i.castSucc, 4), i.isLt⟩)
  map_add' v w := by
    ext k
    refine Fin.cases ?_ ?_ k
    · change fCurveEval5 (v + w) d04 + fCurveEval5 (v + w) d34 + fCurveEval5 (v + w) d12 =
        (fCurveEval5 v d04 + fCurveEval5 v d34 + fCurveEval5 v d12) +
        (fCurveEval5 w d04 + fCurveEval5 w d34 + fCurveEval5 w d12)
      have h1 := congrFun (fCurveEval5LM.map_add v w) d04
      have h2 := congrFun (fCurveEval5LM.map_add v w) d34
      have h3 := congrFun (fCurveEval5LM.map_add v w) d12
      change fCurveEval5 (v + w) d04 = fCurveEval5 v d04 + fCurveEval5 w d04 at h1
      change fCurveEval5 (v + w) d34 = fCurveEval5 v d34 + fCurveEval5 w d34 at h2
      change fCurveEval5 (v + w) d12 = fCurveEval5 v d12 + fCurveEval5 w d12 at h3
      omega
    · intro i
      exact congrFun (fCurveEval5LM.map_add v w) ⟨(i.castSucc, 4), i.isLt⟩
  map_smul' r v := by
    ext k
    refine Fin.cases ?_ ?_ k
    · change fCurveEval5 (r • v) d04 + fCurveEval5 (r • v) d34 + fCurveEval5 (r • v) d12 =
        r * (fCurveEval5 v d04 + fCurveEval5 v d34 + fCurveEval5 v d12)
      have h1 := congrFun (fCurveEval5LM.map_smul r v) d04
      have h2 := congrFun (fCurveEval5LM.map_smul r v) d34
      have h3 := congrFun (fCurveEval5LM.map_smul r v) d12
      change fCurveEval5 (r • v) d04 = r * fCurveEval5 v d04 at h1
      change fCurveEval5 (r • v) d34 = r * fCurveEval5 v d34 at h2
      change fCurveEval5 (r • v) d12 = r * fCurveEval5 v d12 at h3
      rw [h1, h2, h3, mul_add, mul_add]
    · intro i
      exact congrFun (fCurveEval5LM.map_smul r v) ⟨(i.castSucc, 4), i.isLt⟩

private lemma keelSubmodule5_le_ker_kap :
    keelSubmodule5 ≤ LinearMap.ker kapCoordLM := by
  intro v hv
  have hf : fCurveEval5 v = 0 := keelSubmodule5_le_ker_fCurve hv
  rw [LinearMap.mem_ker]
  ext k
  refine Fin.cases ?_ ?_ k
  · change fCurveEval5 v d04 + fCurveEval5 v d34 + fCurveEval5 v d12 = 0
    simp [hf]
  · intro i
    change fCurveEval5 v ⟨(i.castSucc, 4), i.isLt⟩ = 0
    simp [hf]

private def kapFwd : PicM05 →ₗ[ℤ] (Fin 5 → ℤ) :=
  Submodule.liftQ keelSubmodule5 kapCoordLM keelSubmodule5_le_ker_kap

private def kapInvRaw (w : Fin 5 → ℤ) : BDiv5 → ℤ :=
  fun p =>
    w 0 * kapranovH5 p -
    w 1 * bdivIndicator 0 4 p -
    w 2 * bdivIndicator 1 4 p -
    w 3 * bdivIndicator 2 4 p -
    w 4 * bdivIndicator 3 4 p

private def kapInvLM : (Fin 5 → ℤ) →ₗ[ℤ] (BDiv5 → ℤ) where
  toFun := kapInvRaw
  map_add' x y := by
    ext p
    simp only [kapInvRaw, Pi.add_apply, add_mul]
    omega
  map_smul' r x := by
    ext p
    simp only [kapInvRaw, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_sub, mul_sub, mul_sub, mul_sub, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc]

private def kapInv : (Fin 5 → ℤ) →ₗ[ℤ] PicM05 :=
  (Submodule.mkQ keelSubmodule5).comp kapInvLM

private lemma mem_keelRel5 (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    keelRel5 a b c d ∈ keelSubmodule5 :=
  Submodule.subset_span ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩

private def basisVec (p : BDiv5) : BDiv5 → ℤ :=
  fun q => if q = p then 1 else 0

private lemma basisVec_sub_kapInv_mem (p : BDiv5) :
    basisVec p - kapInvLM (kapCoordLM (basisVec p)) ∈ keelSubmodule5 := by
  have hcheck : ∀ p' : BDiv5,
      basisVec p' - kapInvLM (kapCoordLM (basisVec p')) =
        if p' = ⟨(0, 1), by decide⟩ then keelRel5 0 1 4 2
        else if p' = ⟨(0, 2), by decide⟩ then keelRel5 0 2 4 1
        else if p' = ⟨(0, 3), by decide⟩ then keelRel5 0 3 4 1 + keelRel5 1 3 2 4
        else if p' = ⟨(1, 3), by decide⟩ then keelRel5 1 3 2 4
        else if p' = ⟨(2, 3), by decide⟩ then keelRel5 2 3 1 4
        else 0 := by
    intro p'
    ext q
    revert p' q
    decide
  rw [hcheck p]
  split_ifs
  · exact mem_keelRel5 0 1 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact mem_keelRel5 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact keelSubmodule5.add_mem
      (mem_keelRel5 0 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (mem_keelRel5 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact mem_keelRel5 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact mem_keelRel5 2 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact keelSubmodule5.zero_mem

private lemma vec_eq_sum_basisVec (v : BDiv5 → ℤ) :
    v = Finset.univ.sum (fun p : BDiv5 => v p • basisVec p) := by
  ext q
  simp [basisVec]

private lemma kapInv_comp_kapFwd (x : PicM05) : kapInv (kapFwd x) = x := by
  refine Submodule.Quotient.induction_on keelSubmodule5 x (fun v => ?_)
  change Submodule.Quotient.mk (kapInvLM (kapCoordLM v)) = Submodule.Quotient.mk v
  rw [Submodule.Quotient.eq]
  have hmem : v - kapInvLM (kapCoordLM v) ∈ keelSubmodule5 := by
    have hEq : v - kapInvLM (kapCoordLM v) =
        Finset.univ.sum (fun p : BDiv5 => v p • (basisVec p - kapInvLM (kapCoordLM (basisVec p)))) := by
      conv_lhs => rw [vec_eq_sum_basisVec v]
      rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [map_smul, map_smul, ← smul_sub]
    rw [hEq]
    exact keelSubmodule5.sum_mem (fun p _ => keelSubmodule5.smul_mem (v p) (basisVec_sub_kapInv_mem p))
  have hneg := keelSubmodule5.neg_mem hmem
  rwa [neg_sub] at hneg

private def stdFin5 (k : Fin 5) : Fin 5 → ℤ :=
  fun j => if j = k then 1 else 0

private lemma kapCoord_kapInv_stdFin5 :
    ∀ k j : Fin 5, kapCoordLM (kapInvLM (stdFin5 k)) j = stdFin5 k j := by
  decide

private lemma kapFwd_comp_kapInv (w : Fin 5 → ℤ) : kapFwd (kapInv w) = w := by
  change kapCoordLM (kapInvLM w) = w
  have hw : w = Finset.univ.sum (fun k : Fin 5 => w k • stdFin5 k) := by
    ext j
    simp [stdFin5]
  conv_lhs => rw [hw]
  rw [map_sum, map_sum]
  ext j
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, kapCoord_kapInv_stdFin5]
  simp [stdFin5]

private def kapranovEquiv5 : PicM05 ≃ₗ[ℤ] (Fin 5 → ℤ) :=
  LinearEquiv.ofLinearMap kapFwd kapInv
    (LinearMap.ext kapFwd_comp_kapInv)
    (LinearMap.ext kapInv_comp_kapFwd)

private lemma fCurveMap5_injective : Function.Injective fCurveMap5 := by
  intro x y hxy
  apply kapranovEquiv5.injective
  refine Submodule.Quotient.induction_on keelSubmodule5 x (fun v => ?_) hxy
  refine Submodule.Quotient.induction_on keelSubmodule5 y (fun w h => ?_)
  have hvw : fCurveEval5 v = fCurveEval5 w := h
  ext k
  refine Fin.cases ?_ ?_ k
  · change fCurveEval5 v d04 + fCurveEval5 v d34 + fCurveEval5 v d12 =
      fCurveEval5 w d04 + fCurveEval5 w d34 + fCurveEval5 w d12
    rw [hvw]
  · intro i
    change fCurveEval5 v ⟨(i.castSucc, 4), i.isLt⟩ = fCurveEval5 w ⟨(i.castSucc, 4), i.isLt⟩
    rw [hvw]

private lemma big_counterexample :
    Submodule.Quotient.mk (p := keelSubmodule5) kapranovH5 ≠
      Submodule.Quotient.mk (p := keelSubmodule5) (kapranovH5 + bdivIndicator 0 4) ∧
    (∀ q : BDiv5, 0 ≤ fCurveEval5 kapranovH5 q) ∧
    fCurveEval5 kapranovH5 ⟨(0, 4), by decide⟩ +
      fCurveEval5 kapranovH5 ⟨(3, 4), by decide⟩ +
      fCurveEval5 kapranovH5 ⟨(1, 2), by decide⟩ = 1 ∧
    fCurveEval5 (kapranovH5 + bdivIndicator 0 4) ⟨(0, 4), by decide⟩ = -1 := by
  have hH0 : fCurveEval5 kapranovH5 ⟨(0, 4), by decide⟩ = 0 := by decide
  have hHE0 : fCurveEval5 (kapranovH5 + bdivIndicator 0 4) ⟨(0, 4), by decide⟩ = -1 := by decide
  refine ⟨?_, by decide, by decide, hHE0⟩
  intro heq
  have hval := congrArg (fun x => fCurveMap5 x ⟨(0, 4), by decide⟩) heq
  change fCurveEval5 kapranovH5 ⟨(0, 4), by decide⟩ =
    fCurveEval5 (kapranovH5 + bdivIndicator 0 4) ⟨(0, 4), by decide⟩ at hval
  omega

private lemma fCurvePairing_eq_intMatrix5 (p q : BDiv5) (c : Fin 5 → Fin 4)
    (hc : Function.Surjective c) (hqc : c q.1.1 = c q.1.2) :
    fCurvePairing c ({p.1.1, p.1.2} : Finset (Fin 5)) = intMatrix5 p q := by
  have hqne : q.1.1 ≠ q.1.2 := ne_of_lt q.2
  have hpne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  have hsurj_erase : (Finset.univ.erase q.1.2).image c = Finset.univ := by
    ext a
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
    rcases hc a with ⟨x, rfl⟩
    by_cases hx : x = q.1.2
    · exact ⟨q.1.1, hqne, by rw [hx, hqc]⟩
    · exact ⟨x, hx, rfl⟩
  have hinj_erase : Set.InjOn c (Finset.univ.erase q.1.2 : Set (Fin 5)) := by
    apply Finset.injOn_of_card_image_eq
    rw [hsurj_erase]
    simp
  have hfib : ∀ x y : Fin 5, x ≠ y → c x = c y →
      (x = q.1.1 ∧ y = q.1.2) ∨ (x = q.1.2 ∧ y = q.1.1) := by
    intro x y hxy hcxy
    by_cases hx : x = q.1.2
    · right
      refine ⟨hx, ?_⟩
      have hy : y ≠ q.1.2 := fun h => hxy (hx.trans h.symm)
      have hcy : c y = c q.1.1 := by rw [← hcxy, hx, hqc]
      exact hinj_erase (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩))
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hqne, Finset.mem_univ _⟩)) hcy
    · by_cases hy : y = q.1.2
      · left
        refine ⟨?_, hy⟩
        have hcx : c x = c q.1.1 := by rw [hcxy, hy, hqc]
        exact hinj_erase (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩))
          (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hqne, Finset.mem_univ _⟩)) hcx
      · exfalso
        exact hxy (hinj_erase (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩))
          (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩)) hcxy)
  by_cases hpq : p = q
  · subst hpq
    unfold fCurvePairing intMatrix5
    have himg : ({p.1.1, p.1.2} : Finset (Fin 5)).image c = {c p.1.1} := by
      ext a
      simp [hqc]
    have hfilt : ({p.1.1, p.1.2} : Finset (Fin 5)) =
        Finset.univ.filter (fun x => c x ∈ ({p.1.1, p.1.2} : Finset (Fin 5)).image c) := by
      rw [himg]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (rfl | rfl)
        · rfl
        · exact hqc.symm
      · intro hcx
        by_cases hx1 : x = p.1.1
        · left; exact hx1
        · rcases hfib x p.1.1 hx1 hcx with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hx1
          · right; exact h1
    rw [if_pos hfilt, if_pos rfl, himg, Finset.card_singleton]
    rfl
  · by_cases hdisj : p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2
    · rcases hdisj with ⟨h11, h12, h21, h22⟩
      unfold fCurvePairing intMatrix5
      have hcp : c p.1.1 ≠ c p.1.2 := by
        intro heq
        rcases hfib p.1.1 p.1.2 hpne heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact h11 h
        · exact h12 h
      have himg : ({p.1.1, p.1.2} : Finset (Fin 5)).image c = {c p.1.1, c p.1.2} := by
        ext a; simp
      have hfilt : ({p.1.1, p.1.2} : Finset (Fin 5)) =
          Finset.univ.filter (fun x => c x ∈ ({p.1.1, p.1.2} : Finset (Fin 5)).image c) := by
        rw [himg]
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (rfl | rfl)
          · left; rfl
          · right; rfl
        · rintro (hcx | hcx)
          · by_contra hx
            push Not at hx
            rcases hfib x p.1.1 hx.1 hcx with ⟨_, h⟩ | ⟨_, h⟩
            · exact h12 h
            · exact h11 h
          · by_contra hx
            push Not at hx
            rcases hfib x p.1.2 hx.2 hcx with ⟨_, h⟩ | ⟨_, h⟩
            · exact h22 h
            · exact h21 h
      rw [if_pos hfilt, if_neg hpq, if_pos ⟨h11, h12, h21, h22⟩, himg, Finset.card_pair hcp]
      rfl
    · unfold fCurvePairing intMatrix5
      have hne_filt : ({p.1.1, p.1.2} : Finset (Fin 5)) ≠
          Finset.univ.filter (fun x => c x ∈ ({p.1.1, p.1.2} : Finset (Fin 5)).image c) := by
        intro heq
        have hmem : ∀ x : Fin 5, c x ∈ ({p.1.1, p.1.2} : Finset (Fin 5)).image c →
            x = p.1.1 ∨ x = p.1.2 := by
          intro x hx
          have h1 : x ∈ Finset.univ.filter
              (fun y => c y ∈ ({p.1.1, p.1.2} : Finset (Fin 5)).image c) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
          rw [← heq] at h1
          simpa using h1
        have hq1_or_q2 : (q.1.1 = p.1.1 ∨ q.1.1 = p.1.2) ∧ (q.1.2 = p.1.1 ∨ q.1.2 = p.1.2) := by
          have hshared : q.1.1 = p.1.1 ∨ q.1.1 = p.1.2 ∨ q.1.2 = p.1.1 ∨ q.1.2 = p.1.2 := by
            by_contra hnot
            push Not at hnot
            exact hdisj ⟨hnot.1.symm, hnot.2.2.1.symm, hnot.2.1.symm, hnot.2.2.2.symm⟩
          rcases hshared with h | h | h | h
          · refine ⟨Or.inl h, hmem q.1.2 ?_⟩
            simp [← hqc, h]
          · refine ⟨Or.inr h, hmem q.1.2 ?_⟩
            simp [← hqc, h]
          · refine ⟨hmem q.1.1 ?_, Or.inl h⟩
            simp [hqc, h]
          · refine ⟨hmem q.1.1 ?_, Or.inr h⟩
            simp [hqc, h]
        rcases hq1_or_q2 with ⟨hq1 | hq1, hq2 | hq2⟩
        · exact hqne (hq1.trans hq2.symm)
        · apply hpq
          exact Subtype.ext (Prod.ext hq1.symm hq2.symm)
        · have hlt1 : p.1.1 < p.1.2 := p.2
          have hlt2 : q.1.1 < q.1.2 := q.2
          rw [hq1, hq2] at hlt2
          exact lt_asymm hlt1 hlt2
        · exact hqne (hq1.trans hq2.symm)
      rw [if_neg hne_filt, if_neg hpq, if_neg hdisj]

end OMA.P_mo_77454

theorem OMA.solution : type_of% @OMA.S_mo_77454.main := by
  refine ⟨OMA.P_mo_77454.keel_invariance_all_n,
    ⟨OMA.P_mo_77454.fCurveMap5, fun _ => rfl, OMA.P_mo_77454.fCurveMap5_injective⟩,
    ⟨OMA.P_mo_77454.kapranovEquiv5, fun _ => ⟨rfl, fun _ => rfl⟩⟩,
    OMA.P_mo_77454.big_counterexample,
    OMA.P_mo_77454.fCurvePairing_eq_intMatrix5⟩
