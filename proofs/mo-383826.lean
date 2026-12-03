import OMAStatements.S_mo_383826
import Mathlib

-- Credit: @Oceanswave

/-!
# Disproof of `mo-383826`

Refutes both disjuncts of MathOverflow #383826 using the radial rank-1 quadratic
vector field `X_c(p) = (c + p 0 ^ 2 + p 1 ^ 2, 0)` with `c = 0` for the first disjunct
and `c = 1` (nowhere vanishing) for the second disjunct. Along any ray `p_n = r_n • u`
with `r_n = 1 / (n + 1) → 0`, the rescaled covariant derivative
`r_n⁻¹ • ∇_{V_a} X_c(p_n)` converges to `(2 * (u 0 * V_a 0 0 + u 1 * V_a 0 1), 0)`,
because for `c = 0` the Christoffel term is `O(r_n ^ 2)` while for the flat metric
`g = 1` the Christoffel symbols vanish identically. Passing to the limit in the
Sasakian orthogonality condition forces
`(u 0 * V 0 0 0 + u 1 * V 0 0 1) * (u 0 * V 1 0 0 + u 1 * V 1 0 1) = 0`
for all `u : Fin 2 → ℝ`, contradicting that `V 0 0` and `V 1 0` are nonzero.
-/

open Filter Topology
open scoped ContDiff
open OMA.S_mo_383826 (riemannianInner IsSmoothRiemannianMetric christoffel covDeriv
  sasakianInnerDX IsGlobalOrthonormalFrame MapsFrameToSasakianOrth)

namespace OMA.S_mo_383826.DisproofAux

private def field (c : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun k => if k = 0 then c + p 0 ^ 2 + p 1 ^ 2 else 0

private lemma contDiff_field (c : ℝ) : ContDiff ℝ ∞ (field c) := by
  rw [contDiff_pi]
  intro k
  by_cases hk : k = 0
  · subst hk
    have h0 : ContDiff ℝ ∞ (fun p : Fin 2 → ℝ => p 0 ^ 2) :=
      (contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2
    have h1 : ContDiff ℝ ∞ (fun p : Fin 2 → ℝ => p 1 ^ 2) :=
      (contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2
    simpa [field] using ((contDiff_const : ContDiff ℝ ∞ (fun _ : Fin 2 → ℝ => c)).add h0).add h1
  · simpa [field, hk] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin 2 → ℝ => (0 : ℝ)))

private lemma fderiv_field (c : ℝ) (p v : Fin 2 → ℝ) (k : Fin 2) :
    fderiv ℝ (field c) p v k = if k = 0 then 2 * (p 0 * v 0 + p 1 * v 1) else 0 := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let L0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ((2 : ℕ) • p 0 ^ (2 - 1)) • p0 + ((2 : ℕ) • p 1 ^ (2 - 1)) • p1
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin 2 => if j = 0 then L0 else 0
  have hL : HasFDerivAt (field c) L p := by
    refine hasFDerivAt_pi.mpr fun j => ?_
    by_cases hj : j = 0
    · subst hj
      simp only [field, ↓reduceIte]
      have h0 : HasFDerivAt (fun q : Fin 2 → ℝ => q 0 ^ 2)
          (((2 : ℕ) • p 0 ^ (2 - 1)) • p0) p :=
        p0.hasFDerivAt.pow 2
      have h1 : HasFDerivAt (fun q : Fin 2 → ℝ => q 1 ^ 2)
          (((2 : ℕ) • p 1 ^ (2 - 1)) • p1) p :=
        p1.hasFDerivAt.pow 2
      have hc : HasFDerivAt (fun _ : Fin 2 → ℝ => c) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) p :=
        hasFDerivAt_const c p
      have hsum := (hc.add h0).add h1
      rw [zero_add] at hsum
      exact hsum
    · simp only [field, hj, ↓reduceIte]
      exact hasFDerivAt_const (0 : ℝ) p
  rw [hL.fderiv]
  simp only [L, L0, p0, p1, ContinuousLinearMap.pi_apply]
  split_ifs
  · simp only [add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    ring
  · simp

private lemma g00_pos {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) (p : Fin 2 → ℝ) : 0 < g p 0 0 := by
  let e0 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  have he0 : e0 ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [e0] at h0
  have hpos := hg.2.2 p e0 he0
  simpa [riemannianInner, Fin.sum_univ_two, e0] using hpos

private lemma continuous_christoffel {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) (k i j : Fin 2) :
    Continuous (fun p => christoffel g p k i j) := by
  rcases hg with ⟨hg_diff, hg_sym, hg_pos⟩
  have hg_full : IsSmoothRiemannianMetric g := ⟨hg_diff, hg_sym, hg_pos⟩
  have hdet_pos : ∀ p, 0 < (g p).det := by
    intro p
    have hg00 := g00_pos hg_full p
    let v : Fin 2 → ℝ := fun a => if a = 0 then g p 0 1 else -g p 0 0
    have hv : v ≠ 0 := by
      intro h
      have h1 := congr_fun h 1
      simp [v] at h1
      linarith
    have hpos := hg_pos p v hv
    have heval : riemannianInner g p v v = g p 0 0 * (g p).det := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [riemannianInner, Matrix.det_fin_two]
      simp only [Fin.sum_univ_two, v, ↓reduceIte, h10]
      have hsym := hg_sym p 1 0
      nlinarith
    rw [heval] at hpos
    nlinarith
  have hdet_cont : Continuous (fun p => (g p).det) := by
    simp_rw [Matrix.det_fin_two]
    exact ((hg_diff 0 0).continuous.mul (hg_diff 1 1).continuous).sub
      ((hg_diff 0 1).continuous.mul (hg_diff 1 0).continuous)
  have hinv_cont : ∀ l : Fin 2, Continuous (fun p => (g p)⁻¹ k l) := by
    intro l
    have hadj : Continuous (fun p => (g p).adjugate k l) := by
      fin_cases k <;> fin_cases l
      · change Continuous (fun p => (g p).adjugate 0 0)
        simpa [Matrix.adjugate_fin_two] using (hg_diff 1 1).continuous
      · have heq : (fun p => (g p).adjugate 0 1) = fun p => -g p 0 1 := by
          funext p; simp [Matrix.adjugate_fin_two]
        change Continuous (fun p => (g p).adjugate 0 1)
        rw [heq]; exact (hg_diff 0 1).continuous.neg
      · have heq : (fun p => (g p).adjugate 1 0) = fun p => -g p 1 0 := by
          funext p; simp [Matrix.adjugate_fin_two]
        change Continuous (fun p => (g p).adjugate 1 0)
        rw [heq]; exact (hg_diff 1 0).continuous.neg
      · change Continuous (fun p => (g p).adjugate 1 1)
        simpa [Matrix.adjugate_fin_two] using (hg_diff 0 0).continuous
    have heq : (fun p => (g p)⁻¹ k l) = fun p => ((g p).det)⁻¹ * (g p).adjugate k l := by
      funext p
      rw [Matrix.inv_def, show (Ring.inverse (g p).det • (g p).adjugate) k l =
        Ring.inverse (g p).det * (g p).adjugate k l from rfl, Ring.inverse_eq_inv]
    rw [heq]
    exact (hdet_cont.inv₀ fun p => ne_of_gt (hdet_pos p)).mul hadj
  have hfderiv_cont : ∀ a b d : Fin 2,
      Continuous (fun p => fderiv ℝ (fun q => g q a b) p (Pi.single d (1 : ℝ))) := by
    intro a b d
    exact ((hg_diff a b).continuous_fderiv (by simp)).clm_apply continuous_const
  unfold christoffel
  simp only [Fin.sum_univ_two]
  exact continuous_const.mul
    (((hinv_cont 0).mul (((hfderiv_cont 0 j i).add (hfderiv_cont i 0 j)).sub (hfderiv_cont i j 0))).add
     ((hinv_cont 1).mul (((hfderiv_cont 1 j i).add (hfderiv_cont i 1 j)).sub (hfderiv_cont i j 1))))

private lemma no_sasakian_frame {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {c : ℝ}
    (hg : IsSmoothRiemannianMetric g)
    (hV : IsGlobalOrthonormalFrame g V)
    (hOrth : MapsFrameToSasakianOrth g (field c) V)
    (hc : c = 0 ∨ ∀ p k i j, christoffel g p k i j = 0) : False := by
  have hprod : ∀ u : Fin 2 → ℝ,
      (u 0 * V 0 0 0 + u 1 * V 0 0 1) * (u 0 * V 1 0 0 + u 1 * V 1 0 1) = 0 := by
    intro u
    let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hr_pos : ∀ n, 0 < r n := fun n => by positivity
    have hr_tend : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let p : ℕ → (Fin 2 → ℝ) := fun n => r n • u
    have hp_tend : Tendsto p atTop (𝓝 0) := by
      simpa only [zero_smul] using hr_tend.smul_const u
    have hV_tend : ∀ a j : Fin 2, Tendsto (fun n => V a (p n) j) atTop (𝓝 (V a 0 j)) := by
      intro a j
      exact (((continuous_apply j).comp (hV.1 a).continuous).tendsto 0).comp hp_tend
    have hg_tend : ∀ i j : Fin 2, Tendsto (fun n => g (p n) i j) atTop (𝓝 (g 0 i j)) := by
      intro i j
      exact ((hg.1 i j).continuous.tendsto 0).comp hp_tend
    let W : Fin 2 → ℕ → (Fin 2 → ℝ) := fun a n k =>
      (r n)⁻¹ * covDeriv g (field c) (p n) (V a (p n)) k
    have hW_tend : ∀ a k : Fin 2,
        Tendsto (fun n => W a n k) atTop
          (𝓝 (if k = 0 then 2 * (u 0 * V a 0 0 + u 1 * V a 0 1) else 0)) := by
      intro a k
      rcases hc with rfl | hchr0
      · have hW_eq : ∀ n, W a n k =
            (if k = 0 then 2 * (u 0 * V a (p n) 0 + u 1 * V a (p n) 1) else 0) +
            r n * (u 0 ^ 2 + u 1 ^ 2) *
              (christoffel g (p n) k 0 0 * V a (p n) 0 +
               christoffel g (p n) k 1 0 * V a (p n) 1) := by
          intro n
          have hrn : r n ≠ 0 := ne_of_gt (hr_pos n)
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [W, covDeriv, fderiv_field, Fin.sum_univ_two, field, ↓reduceIte,
            h10, mul_zero, add_zero, zero_add]
          have hp0 : p n 0 = r n * u 0 := rfl
          have hp1 : p n 1 = r n * u 1 := rfl
          rw [hp0, hp1]
          split_ifs
          · field_simp [hrn]
          · field_simp [hrn]; ring
        simp_rw [hW_eq]
        have h1 : Tendsto
            (fun n => if k = 0 then 2 * (u 0 * V a (p n) 0 + u 1 * V a (p n) 1) else 0)
            atTop (𝓝 (if k = 0 then 2 * (u 0 * V a 0 0 + u 1 * V a 0 1) else 0)) := by
          split_ifs
          · exact tendsto_const_nhds.mul
              ((tendsto_const_nhds.mul (hV_tend a 0)).add (tendsto_const_nhds.mul (hV_tend a 1)))
          · exact tendsto_const_nhds
        have hc0 : Tendsto (fun n => christoffel g (p n) k 0 0) atTop
            (𝓝 (christoffel g 0 k 0 0)) :=
          ((continuous_christoffel hg k 0 0).tendsto 0).comp hp_tend
        have hc1 : Tendsto (fun n => christoffel g (p n) k 1 0) atTop
            (𝓝 (christoffel g 0 k 1 0)) :=
          ((continuous_christoffel hg k 1 0).tendsto 0).comp hp_tend
        have h2 : Tendsto
            (fun n => r n * (u 0 ^ 2 + u 1 ^ 2) *
              (christoffel g (p n) k 0 0 * V a (p n) 0 +
               christoffel g (p n) k 1 0 * V a (p n) 1))
            atTop (𝓝 0) := by
          simpa using ((hr_tend.mul tendsto_const_nhds).mul
            ((hc0.mul (hV_tend a 0)).add (hc1.mul (hV_tend a 1))))
        simpa using h1.add h2
      · have hW_eq : ∀ n, W a n k =
            if k = 0 then 2 * (u 0 * V a (p n) 0 + u 1 * V a (p n) 1) else 0 := by
          intro n
          have hrn : r n ≠ 0 := ne_of_gt (hr_pos n)
          simp only [W, covDeriv, fderiv_field, hchr0, zero_mul, Finset.sum_const_zero, add_zero]
          have hp0 : p n 0 = r n * u 0 := rfl
          have hp1 : p n 1 = r n * u 1 := rfl
          rw [hp0, hp1]
          split_ifs
          · field_simp [hrn]
          · field_simp [hrn]; ring
        simp_rw [hW_eq]
        split_ifs
        · exact tendsto_const_nhds.mul
            ((tendsto_const_nhds.mul (hV_tend a 0)).add (tendsto_const_nhds.mul (hV_tend a 1)))
        · exact tendsto_const_nhds
    have hinner_zero : ∀ n, riemannianInner g (p n) (W 0 n) (W 1 n) = 0 := by
      intro n
      have hsas := hOrth (p n) 0 1 (by decide)
      have hfr := hV.2 (p n) 0 1
      simp only [sasakianInnerDX] at hsas
      simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] at hfr
      rw [hfr, zero_add] at hsas
      have hscale : riemannianInner g (p n) (W 0 n) (W 1 n) =
          (r n)⁻¹ * (r n)⁻¹ *
            riemannianInner g (p n)
              (covDeriv g (field c) (p n) (V 0 (p n)))
              (covDeriv g (field c) (p n) (V 1 (p n))) := by
        simp only [riemannianInner, W, Fin.sum_univ_two]
        ring
      rw [hscale, hsas, mul_zero]
    have hinner_tend : Tendsto (fun n => riemannianInner g (p n) (W 0 n) (W 1 n)) atTop
        (𝓝 (4 * g 0 0 0 * (u 0 * V 0 0 0 + u 1 * V 0 0 1) *
          (u 0 * V 1 0 0 + u 1 * V 1 0 1))) := by
      have hterm : ∀ i j : Fin 2,
          Tendsto (fun n => g (p n) i j * W 0 n i * W 1 n j) atTop
            (𝓝 (g 0 i j *
              (if i = 0 then 2 * (u 0 * V 0 0 0 + u 1 * V 0 0 1) else 0) *
              (if j = 0 then 2 * (u 0 * V 1 0 0 + u 1 * V 1 0 1) else 0))) := by
        intro i j
        exact ((hg_tend i j).mul (hW_tend 0 i)).mul (hW_tend 1 j)
      have hsum := ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
      have hlim :
          (g 0 0 0 * (if (0 : Fin 2) = 0 then 2 * (u 0 * V 0 0 0 + u 1 * V 0 0 1) else 0) *
              (if (0 : Fin 2) = 0 then 2 * (u 0 * V 1 0 0 + u 1 * V 1 0 1) else 0) +
            g 0 0 1 * (if (0 : Fin 2) = 0 then 2 * (u 0 * V 0 0 0 + u 1 * V 0 0 1) else 0) *
              (if (1 : Fin 2) = 0 then 2 * (u 0 * V 1 0 0 + u 1 * V 1 0 1) else 0)) +
          (g 0 1 0 * (if (1 : Fin 2) = 0 then 2 * (u 0 * V 0 0 0 + u 1 * V 0 0 1) else 0) *
              (if (0 : Fin 2) = 0 then 2 * (u 0 * V 1 0 0 + u 1 * V 1 0 1) else 0) +
            g 0 1 1 * (if (1 : Fin 2) = 0 then 2 * (u 0 * V 0 0 0 + u 1 * V 0 0 1) else 0) *
              (if (1 : Fin 2) = 0 then 2 * (u 0 * V 1 0 0 + u 1 * V 1 0 1) else 0)) =
          4 * g 0 0 0 * (u 0 * V 0 0 0 + u 1 * V 0 0 1) *
            (u 0 * V 1 0 0 + u 1 * V 1 0 1) := by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [↓reduceIte, h10, mul_zero, zero_mul, add_zero]
        ring
      rw [hlim] at hsum
      simpa only [riemannianInner, Fin.sum_univ_two] using hsum
    have hzero_eq : 4 * g 0 0 0 * (u 0 * V 0 0 0 + u 1 * V 0 0 1) *
        (u 0 * V 1 0 0 + u 1 * V 1 0 1) = 0 :=
      tendsto_nhds_unique hinner_tend
        (by simpa only [hinner_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    have hg00 := g00_pos hg 0
    have hmul : (4 * g 0 0 0) * ((u 0 * V 0 0 0 + u 1 * V 0 0 1) *
        (u 0 * V 1 0 0 + u 1 * V 1 0 1)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h4 | hres
    · linarith
    · exact hres
  have hV_ne : ∀ a : Fin 2, 0 < V a 0 0 ^ 2 + V a 0 1 ^ 2 := by
    intro a
    have hnorm := hV.2 0 a a
    simp only [↓reduceIte] at hnorm
    by_contra hle
    have h0 : V a 0 0 = 0 := by nlinarith
    have h1 : V a 0 1 = 0 := by nlinarith
    simp [riemannianInner, Fin.sum_univ_two, h0, h1] at hnorm
  have hs0 := hV_ne 0
  have hs1 := hV_ne 1
  have h00 := hprod (V 0 0)
  have hd : V 0 0 0 * V 1 0 0 + V 0 0 1 * V 1 0 1 = 0 := by
    have : (V 0 0 0 ^ 2 + V 0 0 1 ^ 2) * (V 0 0 0 * V 1 0 0 + V 0 0 1 * V 1 0 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hsum := hprod (fun i => V 0 0 i + V 1 0 i)
  have hprod_pos : (V 0 0 0 ^ 2 + V 0 0 1 ^ 2) * (V 1 0 0 ^ 2 + V 1 0 1 ^ 2) = 0 := by
    nlinarith
  nlinarith

end OMA.S_mo_383826.DisproofAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383826.main) := by
  rintro (h1 | h2)
  · rcases h1 (OMA.S_mo_383826.DisproofAux.field 0)
      (OMA.S_mo_383826.DisproofAux.contDiff_field 0) with ⟨g, hg, V, hV, hOrth⟩
    exact OMA.S_mo_383826.DisproofAux.no_sasakian_frame hg hV hOrth (Or.inl rfl)
  · have hne : ∀ p : Fin 2 → ℝ, OMA.S_mo_383826.DisproofAux.field 1 p ≠ 0 := by
      intro p h
      have h0 := congr_fun h 0
      simp only [OMA.S_mo_383826.DisproofAux.field, ↓reduceIte, Pi.zero_apply] at h0
      nlinarith
    rcases h2 (OMA.S_mo_383826.DisproofAux.field 1)
      (OMA.S_mo_383826.DisproofAux.contDiff_field 1) hne with ⟨V, hV, hOrth⟩
    have hg_eucl : IsSmoothRiemannianMetric (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      refine ⟨fun _ _ => contDiff_const, ?_, ?_⟩
      · intro _ i j
        fin_cases i <;> fin_cases j <;> simp
      · intro p v hv
        have heq : riemannianInner (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) p v v =
            v 0 ^ 2 + v 1 ^ 2 := by
          simp [riemannianInner, Fin.sum_univ_two]
          ring
        rw [heq]
        by_contra hle
        apply hv
        funext i
        fin_cases i
        · show v 0 = 0; nlinarith
        · show v 1 = 0; nlinarith
    have hchr0 : ∀ p k i j,
        christoffel (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) p k i j = 0 := by
      intro p k i j
      simp [christoffel, fderiv_const_apply]
    exact OMA.S_mo_383826.DisproofAux.no_sasakian_frame hg_eucl hV hOrth (Or.inr hchr0)
