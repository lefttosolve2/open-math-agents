import OMAStatements.S_mo_434087
import Mathlib

namespace OMA.P_mo_434087

noncomputable section

open OMA.S_mo_434087 MeasureTheory Matrix

private def lastFin (d : ℕ) (hd : 5 ≤ d) : Fin d :=
  ⟨d - 1, by omega⟩

private def M0 (d : ℕ) (hd : 5 ≤ d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => if j = lastFin d hd then (1 / 2 : ℝ) else if i = j then 1 else 0

private lemma det_M0 (d : ℕ) (hd : 5 ≤ d) : (M0 d hd).det = 1 / 2 := by
  have htri : (M0 d hd).BlockTriangular id := by
    intro i j hij
    dsimp [M0, lastFin]
    have hj : j ≠ ⟨d - 1, by omega⟩ := by
      intro h
      have : j.val = d - 1 := congrArg Fin.val h
      have : j.val < i.val := hij
      omega
    have hne : i ≠ j := ne_of_gt hij
    simp [hj, hne]
  rw [Matrix.det_of_isUpperTriangular htri]
  have hprod : (∏ i : Fin d, M0 d hd i i) = M0 d hd (lastFin d hd) (lastFin d hd) := by
    rw [Finset.prod_eq_single (lastFin d hd)]
    · intro i _ hi
      simp [M0, hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hprod]
  simp [M0]

private def cScale (d : ℕ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))

private lemma cScale_pos (d : ℕ) : 0 < cScale d :=
  Real.rpow_pos_of_pos (by norm_num) _

private lemma cScale_pow (d : ℕ) (hd : 5 ≤ d) : (cScale d) ^ d = 2 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [cScale, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  simp [inv_mul_cancel₀ hd0]

private def g0 (d : ℕ) (hd : 5 ≤ d) : Matrix.SpecialLinearGroup (Fin d) ℝ :=
  ⟨cScale d • M0 d hd, by
    rw [Matrix.det_smul, Fintype.card_fin, det_M0 d hd, cScale_pow d hd]
    ring⟩

private def frobSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2

private lemma norm_sq_toLp {d : ℕ} (x : Fin d → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_mulVec_sq_le_frobSq {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (A.mulVec u.ofLp)‖ ^ 2 ≤ frobSq A * ‖u‖ ^ 2 := by
  rw [norm_sq_toLp, EuclideanSpace.norm_sq_eq, frobSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin d => A i j)
    (fun j : Fin d => u.ofLp j)
  simpa [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs] using hcs

private def openNbhd (d : ℕ) (hd : 5 ≤ d) : Set (Matrix.SpecialLinearGroup (Fin d) ℝ) :=
  { g | frobSq ((g * (g0 d hd)⁻¹).1 - 1) < (1 / 25 : ℝ) ^ 2 }

private lemma g0_mem_openNbhd (d : ℕ) (hd : 5 ≤ d) : g0 d hd ∈ openNbhd d hd := by
  change frobSq ((g0 d hd * (g0 d hd)⁻¹).1 - 1) < (1 / 25 : ℝ) ^ 2
  rw [mul_inv_cancel]
  have h1 : ((1 : Matrix.SpecialLinearGroup (Fin d) ℝ).1 - 1) = 0 := sub_self _
  rw [h1]
  simp [frobSq]

private lemma isOpen_openNbhd (d : ℕ) (hd : 5 ≤ d) : IsOpen (openNbhd d hd) := by
  have hcont : Continuous (fun g : Matrix.SpecialLinearGroup (Fin d) ℝ =>
      frobSq ((g * (g0 d hd)⁻¹).1 - 1)) := by
    unfold frobSq
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hmul : Continuous (fun g : Matrix.SpecialLinearGroup (Fin d) ℝ => g * (g0 d hd)⁻¹) :=
      continuous_mul_const (g0 d hd)⁻¹
    have hcoe : Continuous (fun g : Matrix.SpecialLinearGroup (Fin d) ℝ => (g : Matrix (Fin d) (Fin d) ℝ)) :=
      continuous_subtype_val
    have h1 : Continuous (fun g : Matrix.SpecialLinearGroup (Fin d) ℝ =>
        (g * (g0 d hd)⁻¹).1 - 1) :=
      (hcoe.comp hmul).sub continuous_const
    exact (((continuous_apply j).comp ((continuous_apply i).comp h1)).pow 2)
  exact isOpen_lt hcont continuous_const

private lemma mulVec_norm_bounds {d : ℕ} {h : Matrix (Fin d) (Fin d) ℝ}
    (hfrob : frobSq (h - 1) < (1 / 25 : ℝ) ^ 2) (u : EuclideanSpace ℝ (Fin d)) :
    (24 / 25 : ℝ) * ‖u‖ ≤ ‖WithLp.toLp 2 (h.mulVec u.ofLp)‖ ∧
      ‖WithLp.toLp 2 (h.mulVec u.ofLp)‖ ≤ (26 / 25 : ℝ) * ‖u‖ := by
  have hdiff_sq : ‖WithLp.toLp 2 ((h - 1).mulVec u.ofLp)‖ ^ 2 ≤ ((1 / 25 : ℝ) * ‖u‖) ^ 2 := by
    calc ‖WithLp.toLp 2 ((h - 1).mulVec u.ofLp)‖ ^ 2
        ≤ frobSq (h - 1) * ‖u‖ ^ 2 := norm_mulVec_sq_le_frobSq (h - 1) u
      _ ≤ (1 / 25 : ℝ) ^ 2 * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_of_lt hfrob) (sq_nonneg _)
      _ = ((1 / 25 : ℝ) * ‖u‖) ^ 2 := by ring
  have hdiff : ‖WithLp.toLp 2 ((h - 1).mulVec u.ofLp)‖ ≤ (1 / 25 : ℝ) * ‖u‖ := by
    nlinarith [norm_nonneg (WithLp.toLp 2 ((h - 1).mulVec u.ofLp)), norm_nonneg u]
  have hsub : WithLp.toLp 2 ((h - 1).mulVec u.ofLp) =
      WithLp.toLp 2 (h.mulVec u.ofLp) - u := by
    ext i
    simp [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [hsub] at hdiff
  constructor
  · have h1 := norm_sub_norm_le u (WithLp.toLp 2 (h.mulVec u.ofLp))
    rw [norm_sub_rev] at h1
    linarith
  · have h2 := norm_sub_norm_le (WithLp.toLp 2 (h.mulVec u.ofLp)) u
    linarith

private lemma M0_mulVec_apply (d : ℕ) (hd : 5 ≤ d) (w : Fin d → ℤ) (i : Fin d) :
    (M0 d hd).mulVec (fun j => (w j : ℝ)) i =
      if i = lastFin d hd then (1 / 2 : ℝ) * (w (lastFin d hd) : ℝ)
      else (w i : ℝ) + (1 / 2 : ℝ) * (w (lastFin d hd) : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, M0]
  by_cases hi : i = lastFin d hd
  · subst hi
    rw [if_pos rfl, Finset.sum_eq_single (lastFin d hd)]
    · simp
    · intro j _ hj
      simp [hj, Ne.symm hj]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hi]
    have hsum : (∑ j : Fin d,
        (if j = lastFin d hd then (1 / 2 : ℝ) else if i = j then 1 else 0) * (w j : ℝ)) =
        (∑ j ∈ ({i, lastFin d hd} : Finset (Fin d)),
          (if j = lastFin d hd then (1 / 2 : ℝ) else if i = j then 1 else 0) * (w j : ℝ)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj1 : j ≠ lastFin d hd := hj.2
      have hj2 : i ≠ j := Ne.symm hj.1
      simp [hj1, hj2]
    rw [hsum, Finset.sum_pair hi]
    simp [hi]

private lemma M0_norm_sq_ge_of_not_even (d : ℕ) (hd : 5 ≤ d) (w : Fin d → ℤ)
    (hodd : ¬ Even (w (lastFin d hd))) :
    (5 / 4 : ℝ) ≤ ‖WithLp.toLp 2 ((M0 d hd).mulVec (fun j => (w j : ℝ)))‖ ^ 2 := by
  rw [norm_sq_toLp]
  have hmod : ∃ m : ℤ, w (lastFin d hd) = 2 * m + 1 := Int.not_even_iff_odd.mp hodd
  rcases hmod with ⟨m, hm⟩
  have hterm : ∀ i : Fin d, (1 / 4 : ℝ) ≤ ((M0 d hd).mulVec (fun j => (w j : ℝ)) i) ^ 2 := by
    intro i
    rw [M0_mulVec_apply, hm]
    by_cases hi : i = lastFin d hd
    · rw [if_pos hi]
      push_cast
      have h1 : (1 / 2 : ℝ) * (2 * (m : ℝ) + 1) = (m : ℝ) + 1 / 2 := by ring
      rw [h1]
      have hdist : |(m : ℝ) + 1 / 2| ≥ 1 / 2 := by
        have hle : (m : ℝ) ≤ -1 ∨ (0 : ℝ) ≤ (m : ℝ) := by
          rcases le_or_gt m (-1) with h | h
          · left; exact_mod_cast h
          · right; have : 0 ≤ m := by omega
            exact_mod_cast this
        rcases hle with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      nlinarith [sq_abs ((m : ℝ) + 1 / 2)]
    · rw [if_neg hi]
      push_cast
      set k : ℤ := w i + m
      have h1 : (w i : ℝ) + (1 / 2 : ℝ) * (2 * (m : ℝ) + 1) = (k : ℝ) + 1 / 2 := by
        simp [k]; ring
      rw [h1]
      have hdist : |(k : ℝ) + 1 / 2| ≥ 1 / 2 := by
        have hle : (k : ℝ) ≤ -1 ∨ (0 : ℝ) ≤ (k : ℝ) := by
          rcases le_or_gt k (-1) with h | h
          · left; exact_mod_cast h
          · right; have : 0 ≤ k := by omega
            exact_mod_cast this
        rcases hle with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      nlinarith [sq_abs ((k : ℝ) + 1 / 2)]
  calc (5 / 4 : ℝ)
      ≤ (d : ℝ) * (1 / 4 : ℝ) := by
        have hd' : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
    _ = ∑ _ : Fin d, (1 / 4 : ℝ) := by simp
    _ ≤ ∑ i : Fin d, ((M0 d hd).mulVec (fun j => (w j : ℝ)) i) ^ 2 :=
        Finset.sum_le_sum fun i _ => hterm i

private def basisPreimage (d : ℕ) (hd : 5 ≤ d) (j : Fin d) : Fin d → ℤ :=
  if j = lastFin d hd then
    fun i => if i = lastFin d hd then 2 else -1
  else
    Pi.single (M := fun _ => ℤ) j 1

private lemma M0_mulVec_basisPreimage (d : ℕ) (hd : 5 ≤ d) (j : Fin d) :
    (M0 d hd).mulVec (fun i => (basisPreimage d hd j i : ℝ)) =
      Pi.single (M := fun _ => ℝ) j (1 : ℝ) := by
  ext i
  rw [M0_mulVec_apply]
  by_cases hj : j = lastFin d hd
  · subst hj
    simp only [basisPreimage]
    by_cases hi : i = lastFin d hd
    · subst hi
      simp [Pi.single_eq_same]
    · simp [hi]
  · simp only [basisPreimage, if_neg hj]
    have hlast : Pi.single (M := fun _ => ℤ) j (1 : ℤ) (lastFin d hd) = 0 :=
      Pi.single_eq_of_ne (Ne.symm hj) _
    rw [hlast]
    by_cases hi : i = lastFin d hd
    · subst hi
      have hne : lastFin d hd ≠ j := Ne.symm hj
      simp [Pi.single_eq_of_ne hne]
    · rw [if_neg hi]
      by_cases hij : i = j
      · subst hij; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hij]

private lemma latticeMap_eq_smul_h_M0 (d : ℕ) (hd : 5 ≤ d)
    (g : Matrix.SpecialLinearGroup (Fin d) ℝ) (w : Fin d → ℤ) :
    latticeMap g w =
      cScale d • WithLp.toLp 2
        ((g * (g0 d hd)⁻¹).1.mulVec ((M0 d hd).mulVec (fun i => (w i : ℝ)))) := by
  have hg : g.1 = (g * (g0 d hd)⁻¹).1 * (g0 d hd).1 := by
    calc g.1 = (g * (g0 d hd)⁻¹ * g0 d hd).1 := by simp
      _ = (g * (g0 d hd)⁻¹).1 * (g0 d hd).1 := rfl
  have hg0 : (g0 d hd).1 = cScale d • M0 d hd := rfl
  ext i
  simp only [latticeMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul]
  rw [hg, hg0, Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma successiveMinimum_le_bound (d : ℕ) (hd : 5 ≤ d)
    (g : Matrix.SpecialLinearGroup (Fin d) ℝ) (hg : g ∈ openNbhd d hd) (i : Fin d) :
    successiveMinimum g (i.val + 1) ≤ cScale d * (26 / 25 : ℝ) := by
  have hc : 0 < cScale d := cScale_pos d
  set h : Matrix (Fin d) (Fin d) ℝ := (g * (g0 d hd)⁻¹).1
  let e : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun j => latticeMap g (basisPreimage d hd j)
  have he_eq : ∀ j : Fin d,
      e j = cScale d • WithLp.toLp 2 (h.mulVec (Pi.single (M := fun _ => ℝ) j (1 : ℝ))) := by
    intro j
    show latticeMap g (basisPreimage d hd j) = _
    rw [latticeMap_eq_smul_h_M0 d hd g (basisPreimage d hd j), M0_mulVec_basisPreimage]
  have he_norm : ∀ j : Fin d, ‖e j‖ ≤ cScale d * (26 / 25 : ℝ) := by
    intro j
    rw [he_eq j, norm_smul, Real.norm_of_nonneg (le_of_lt hc)]
    have hb := (mulVec_norm_bounds hg
      (WithLp.toLp 2 (Pi.single (M := fun _ => ℝ) j (1 : ℝ)))).2
    have hpi : ‖WithLp.toLp 2 (Pi.single (M := fun _ => ℝ) j (1 : ℝ))‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 (Pi.single (M := fun _ => ℝ) j (1 : ℝ))‖ ^ 2 = 1 := by
        rw [norm_sq_toLp]
        rw [Finset.sum_eq_single j]
        · simp [Pi.single_eq_same]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single (M := fun _ => ℝ) j (1 : ℝ)))]
    rw [hpi, mul_one] at hb
    exact mul_le_mul_of_nonneg_left hb (le_of_lt hc)
  have he_indep : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hsum : (∑ j : Fin d, a j • e j) =
        cScale d • WithLp.toLp 2 (h.mulVec a) := by
      ext k
      have hsum_k : (∑ j : Fin d, a j • e j) k = ∑ j : Fin d, (a j • e j) k := by
        simp [Finset.sum_apply]
      rw [hsum_k]
      simp only [PiLp.smul_apply, smul_eq_mul, he_eq, Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsingle : (∑ l : Fin d, h k l * Pi.single (M := fun _ => ℝ) j (1 : ℝ) l) = h k j := by
        rw [Finset.sum_eq_single j]
        · simp [Pi.single_eq_same]
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [hsingle]
      ring
    rw [hsum, smul_eq_zero] at ha
    rcases ha with hc0 | hzero
    · exact absurd hc0 (ne_of_gt hc)
    · have hmul : h.mulVec a = 0 := by
        ext k
        exact congrArg (fun v : EuclideanSpace ℝ (Fin d) => v k) hzero
      have hdet : IsUnit h.det := by
        have : h.det = 1 := (g * (g0 d hd)⁻¹).2
        rw [this]
        exact isUnit_one
      have hinv : h⁻¹.mulVec (h.mulVec a) = a := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      rw [hmul, Matrix.mulVec_zero] at hinv
      intro j
      exact congrFun hinv.symm j
  let emb : Fin (i.val + 1) ↪ Fin d :=
    ⟨fun k => ⟨k.val, by omega⟩, fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩
  refine csInf_le ⟨0, fun r hr => hr.1⟩ ?_
  refine ⟨by positivity, fun k => e (emb k), ?_, ?_, ?_⟩
  · intro k
    exact ⟨basisPreimage d hd (emb k), rfl⟩
  · exact he_indep.comp emb emb.injective
  · intro k
    exact he_norm (emb k)

private lemma latticeMap_injective {d : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin d) ℝ) :
    Function.Injective (latticeMap g) := by
  intro x y hxy
  have hmul : g.1.mulVec (fun i => (x i : ℝ)) = g.1.mulVec (fun i => (y i : ℝ)) := by
    ext i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) hxy
  have hdet : IsUnit g.1.det := by rw [g.2]; exact isUnit_one
  have hx : (fun i => (x i : ℝ)) = (fun i => (y i : ℝ)) := by
    calc (fun i => (x i : ℝ))
        = g.1⁻¹.mulVec (g.1.mulVec (fun i => (x i : ℝ))) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = g.1⁻¹.mulVec (g.1.mulVec (fun i => (y i : ℝ))) := by rw [hmul]
      _ = (fun i => (y i : ℝ)) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  ext i
  exact_mod_cast congrFun hx i

private def evenLastSubmodule (d : ℕ) (hd : 5 ≤ d) : Submodule ℤ (Fin d → ℤ) where
  carrier := { z | Even (z (lastFin d hd)) }
  add_mem' := by
    intro a b ha hb
    simpa [Pi.add_apply] using Even.add ha hb
  zero_mem' := by
    simp
  smul_mem' := by
    intro c a ha
    simpa [Pi.smul_apply, smul_eq_mul] using ha.mul_left c

private lemma openNbhd_subset (d : ℕ) (hd : 5 ≤ d) :
    openNbhd d hd ⊆ nonBasisMinimaSet d := by
  intro g hg hbasis
  rcases hbasis with ⟨v, _, hspan, hnorm⟩
  have hc : 0 < cScale d := cScale_pos d
  have hle : Submodule.span ℤ (Set.range v) ≤
      Submodule.map (latticeMap g) (evenLastSubmodule d hd) := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    have hmem : v i ∈ latticeOf g := by
      rw [← hspan]
      exact Submodule.subset_span (Set.mem_range_self i)
    rcases hmem with ⟨w, hw⟩
    refine ⟨w, ?_, hw⟩
    change Even (w (lastFin d hd))
    by_contra hodd
    have hM0_sq : (5 / 4 : ℝ) ≤
        ‖WithLp.toLp 2 ((M0 d hd).mulVec (fun j => (w j : ℝ)))‖ ^ 2 :=
      M0_norm_sq_ge_of_not_even d hd w hodd
    set u : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 ((M0 d hd).mulVec (fun j => (w j : ℝ)))
    have hv_eq : v i = cScale d • WithLp.toLp 2 ((g * (g0 d hd)⁻¹).1.mulVec u.ofLp) := by
      rw [← hw, latticeMap_eq_smul_h_M0 d hd g w]
    have hlow := (mulVec_norm_bounds hg u).1
    have hnorm_vi : ‖v i‖ ≤ cScale d * (26 / 25 : ℝ) := by
      rw [hnorm i]
      exact successiveMinimum_le_bound d hd g hg i
    rw [hv_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hc)] at hnorm_vi
    have hhu_le : ‖WithLp.toLp 2 ((g * (g0 d hd)⁻¹).1.mulVec u.ofLp)‖ ≤ (26 / 25 : ℝ) :=
      le_of_mul_le_mul_left hnorm_vi hc
    have hu_le : (24 / 25 : ℝ) * ‖u‖ ≤ (26 / 25 : ℝ) := le_trans hlow hhu_le
    have hu_le' : ‖u‖ ≤ (13 / 12 : ℝ) := by linarith
    have hu_sq : ‖u‖ ^ 2 ≤ (13 / 12 : ℝ) ^ 2 := by
      nlinarith [norm_nonneg u]
    linarith
  have he_mem : latticeMap g (Pi.single (M := fun _ => ℤ) (lastFin d hd) (1 : ℤ)) ∈
      Submodule.map (latticeMap g) (evenLastSubmodule d hd) := by
    apply hle
    rw [hspan]
    exact ⟨Pi.single (M := fun _ => ℤ) (lastFin d hd) (1 : ℤ), rfl⟩
  rcases he_mem with ⟨z, hz_even, hz_eq⟩
  have hz : z = Pi.single (M := fun _ => ℤ) (lastFin d hd) (1 : ℤ) :=
    latticeMap_injective g hz_eq
  rw [hz] at hz_even
  change Even ((Pi.single (M := fun _ => ℤ) (lastFin d hd) (1 : ℤ)) (lastFin d hd)) at hz_even
  rw [Pi.single_eq_same] at hz_even
  rcases hz_even with ⟨k, hk⟩
  omega

end

end OMA.P_mo_434087

theorem OMA.solution : type_of% @OMA.S_mo_434087.main := by
  intro d hd
  have hsub : OMA.P_mo_434087.openNbhd d hd ⊆ interior (OMA.S_mo_434087.nonBasisMinimaSet d) :=
    interior_maximal (OMA.P_mo_434087.openNbhd_subset d hd) (OMA.P_mo_434087.isOpen_openNbhd d hd)
  have hne : (interior (OMA.S_mo_434087.nonBasisMinimaSet d)).Nonempty :=
    ⟨OMA.P_mo_434087.g0 d hd, hsub (OMA.P_mo_434087.g0_mem_openNbhd d hd)⟩
  refine ⟨hne, ?_⟩
  intro _ μ _
  have hpos : μ (OMA.P_mo_434087.openNbhd d hd) ≠ 0 :=
    MeasureTheory.Measure.IsOpenPosMeasure.open_pos
      (OMA.P_mo_434087.openNbhd d hd)
      (OMA.P_mo_434087.isOpen_openNbhd d hd)
      ⟨OMA.P_mo_434087.g0 d hd, OMA.P_mo_434087.g0_mem_openNbhd d hd⟩
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos)
    (MeasureTheory.measure_mono (OMA.P_mo_434087.openNbhd_subset d hd))

