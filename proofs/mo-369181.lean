import OMAStatements.S_mo_369181

/-!
Lozio. Source https://mathoverflow.net/questions/369181 by Bruno Peixoto.
Integrate the momentum term by parts. Test each residual against itself
times t(T−t). For the three endpoint calculations use the conserved
linear functional which reads off the final position, and exhibit the
corresponding paths for existence.
-/

open OMA.S_mo_369181 Set MeasureTheory Real
namespace Motion369181

lemma coordinates {n : ℕ} (L : Vec n →L[ℝ] ℝ) (u : Vec n) :
    (∑ k, L (Pi.single k 1) * u k) = L u := by
  have he : (∑ k, u k • (Pi.single k 1 : Vec n)) = u := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = L (∑ k, u k • (Pi.single k 1 : Vec n)) := by simp [mul_comm]
    _ = L u := congrArg L he

lemma christoffel {n : ℕ} (g : Fin n → Fin n → Vec n → ℝ)
    (V : Vec n → ℝ) (R : Vec n → Vec n → ℝ)
    (x v a : ℝ → Vec n) (i : Fin n) (t : ℝ) :
    equation g V R x v a i t ↔ rate g x v a i t = load g V R x v i t := by
  let D := fun j k l => fderiv ℝ (g j k) (x t) (Pi.single l 1)
  have he :
      (∑ j, ∑ k, gamma g i j k (x t) * v t j * v t k) =
        (∑ j, fderiv ℝ (g i j) (x t) (v t) * v t j) -
        (∑ j, ∑ k, D j k i * v t j * v t k) / 2 := by
    have hc : (∑ j, ∑ k, D i j k * v t k * v t j) =
        ∑ j, fderiv ℝ (g i j) (x t) (v t) * v t j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, ← coordinates (fderiv ℝ (g i j) (x t)) (v t)]
    have hc' : (∑ j, ∑ k, D i k j * v t j * v t k) =
        ∑ j, fderiv ℝ (g i j) (x t) (v t) * v t j := by
      rw [Finset.sum_comm]
      exact hc
    have hp (j k) : gamma g i j k (x t) * v t j * v t k =
        (D i k j * v t j * v t k + D i j k * v t k * v t j - D j k i * v t j * v t k) / 2 := by
      unfold gamma D
      ring
    simp only [hp, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hc, hc']
    ring
  unfold equation rate load
  rw [he, Finset.sum_add_distrib]
  unfold D
  dsimp only
  constructor <;> intro e <;> linarith

lemma variation {p d q : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hp : ∀ t ∈ Icc 0 T, HasDerivAt p (d t) t)
    (hd : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 d t) (hq : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 q t) :
    (∀ t ∈ Icc 0 T, d t = q t) ↔ fixedEnds p q T := by
  have hc : ContinuousOn p (Icc 0 T) :=
    fun t ht => (hp t ht).continuousAt.continuousWithinAt
  have dc : ContinuousOn d (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have qc : ContinuousOn q (Icc 0 T) := fun t ht => (hq t ht).continuousAt.continuousWithinAt
  have hr (h : ℝ → ℝ) (hh : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 h t) (h0 : h 0 = 0) (he : h T = 0) :
      (∫ t in (0:ℝ)..T, q t * h t + p t * deriv h t) =
        ∫ t in (0:ℝ)..T, (q t - d t) * h t := by
    have hh' : ContinuousOn h (Icc 0 T) := fun t ht => (hh t ht).continuousAt.continuousWithinAt
    have hhD : ContinuousOn (deriv h) (Icc 0 T) := fun t ht =>
      ((hh t ht).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
    have hc' : ContinuousOn p (uIcc 0 T) := by rwa [uIcc_of_le hT.le]
    have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u' := d) (v := h) (v' := deriv h) hc' (by rwa [uIcc_of_le hT.le])
      (by rw [min_eq_left hT.le, max_eq_right hT.le]; exact fun t ht => hp t (Ioo_subset_Icc_self ht))
      (by
        rw [min_eq_left hT.le, max_eq_right hT.le]
        exact fun t ht => ((hh t (Ioo_subset_Icc_self ht)).differentiableAt one_ne_zero).hasDerivAt)
      (dc.intervalIntegrable_of_Icc hT.le) (hhD.intervalIntegrable_of_Icc hT.le)
    have hq' := (qc.mul hh').intervalIntegrable_of_Icc (μ := volume) hT.le
    have hd' := (dc.mul hh').intervalIntegrable_of_Icc (μ := volume) hT.le
    have hp' := (hc.mul hhD).intervalIntegrable_of_Icc (μ := volume) hT.le
    change IntervalIntegrable (fun t => q t * h t) volume 0 T at hq'
    change IntervalIntegrable (fun t => d t * h t) volume 0 T at hd'
    change IntervalIntegrable (fun t => p t * deriv h t) volume 0 T at hp'
    simp only [sub_mul]
    rw [intervalIntegral.integral_add hq' hp', hi, h0, he,
      intervalIntegral.integral_sub hq' hd']
    ring
  constructor
  · intro hm h hh h0 he
    rw [hr h hh h0 he]
    have eq : EqOn (fun t => (q t - d t) * h t) (fun _ => 0) (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]
      intro t ht
      simp [hm t ht]
    rw [intervalIntegral.integral_congr eq]
    simp
  · intro hm
    let h := fun t => (q t - d t) * (t * (T-t))
    have hh : ∀ s ∈ Icc 0 T, ContDiffAt ℝ 1 h s := fun s hs =>
      ((hq s hs).sub (hd s hs)).mul (contDiffAt_id.mul (contDiffAt_const.sub contDiffAt_id))
    have hh' : ContinuousOn h (Icc 0 T) := fun s hs => (hh s hs).continuousAt.continuousWithinAt
    have h0 : h 0 = 0 := by simp [h]
    have he : h T = 0 := by simp [h]
    have hz := hm h hh h0 he
    rw [hr h hh h0 he] at hz
    have hi : ∀ t ∈ Ioo 0 T, d t = q t := by
      intro t ht
      by_contra hn
      have hpos : 0 < ∫ s in (0:ℝ)..T, (q s - d s) * h s := by
        apply intervalIntegral.integral_pos hT
          ((qc.sub dc).mul hh')
        · intro s hs
          dsimp only [h, Pi.mul_apply, Pi.sub_apply]
          rw [← mul_assoc, ← sq]
          exact mul_nonneg (sq_nonneg _) (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2))
        · refine ⟨t, Ioo_subset_Icc_self ht, ?_⟩
          dsimp only [h, Pi.mul_apply, Pi.sub_apply]
          rw [← mul_assoc, ← sq]
          exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn)))
            (mul_pos ht.1 (sub_pos.mpr ht.2))
      exact hpos.ne' hz
    have heq : EqOn d q (Icc 0 T) :=
      (show EqOn d q (Ioo 0 T) from fun t ht => hi t ht).of_subset_closure dc qc
        Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne])
    exact fun _ ht => heq ht

lemma constant {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (h : ∀ t ∈ Icc 0 T, HasDerivAt g 0 t) : g T = g 0 := by
  have h' := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun _ => 0) (C := 0)
    (fun t ht => (h t ht).hasDerivWithinAt) (fun t _ => by simp)
    (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le)
  simpa [sub_eq_zero] using h'

lemma free (T A u B : ℝ) (hT : 0 < T) : reaches T 0 0 A u B ↔ B = A + T * u := by
  constructor
  · rintro ⟨x,v,hA,hu,hB,h⟩
    have hc : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => x s + (T - s) * v s) 0 t := by
      intro t ht
      obtain ⟨hx,hv⟩ := h t ht
      convert hx.add (((hasDerivAt_id' t).const_sub T).mul hv) using 1 <;> try rfl
      ring
    simpa [hA,hu,hB] using constant hT hc
  · rintro rfl
    refine ⟨fun t => A + t * u, fun _ => u, by simp, rfl, rfl, fun t _ => ?_⟩
    constructor
    · simpa using ((hasDerivAt_id' t).mul_const u).const_add A
    · simp [hasDerivAt_const]

lemma oscillator (T A u B : ℝ) (hT : 0 < T) : reaches T 1 0 A u B ↔ B = A * cos T + u * sin T := by
  constructor
  · rintro ⟨x,v,hA,hu,hB,h⟩
    have hc : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => x s * cos (T-s) + v s * sin (T-s)) 0 t := by
      intro t ht
      obtain ⟨hx,hv⟩ := h t ht
      have hm := (hasDerivAt_id' t).const_sub T
      convert (hx.mul hm.cos).add (hv.mul hm.sin) using 1 <;> try rfl
      ring
    simpa [hA,hu,hB] using constant hT hc
  · rintro rfl
    refine ⟨fun t => A * cos t + u * sin t, fun t => u * cos t - A * sin t,
      by simp, by simp, rfl, fun t _ => ?_⟩
    constructor
    · convert ((hasDerivAt_cos t).const_mul A).add ((hasDerivAt_sin t).const_mul u)
        using 1 <;> try rfl
      ring
    · convert ((hasDerivAt_cos t).const_mul u).sub ((hasDerivAt_sin t).const_mul A)
        using 1 <;> try rfl
      ring

lemma damped (T A u B : ℝ) (hT : 0 < T) :
    reaches T 1 2 A u B ↔ B = (A + T * (A + u)) * exp (-T) := by
  constructor
  · rintro ⟨x,v,hA,hu,hB,h⟩
    have hc : ∀ t ∈ Icc 0 T,
        HasDerivAt (fun s => (x s + (T-s) * (x s + v s)) * exp s) 0 t := by
      intro t ht
      obtain ⟨hx,hv⟩ := h t ht
      convert (hx.add (((hasDerivAt_id' t).const_sub T).mul (hx.add hv))).mul (hasDerivAt_exp t)
        using 1 <;> try rfl
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    have he := constant hT hc
    simp [hA,hu,hB] at he
    rw [exp_neg, ← div_eq_mul_inv, eq_div_iff (exp_pos T).ne']
    exact he
  · rintro rfl
    refine ⟨fun t => (A + t * (A + u)) * exp (-t), fun t => (u - t * (A + u)) * exp (-t),
      by simp, by simp, rfl, fun t _ => ?_⟩
    have hi := (hasDerivAt_id' t).mul_const (A + u)
    have he := (hasDerivAt_id' t).neg.exp
    constructor
    · convert (hi.const_add A).mul he using 1 <;> try rfl
      simp only [Pi.neg_apply]
      ring
    · convert (hi.const_sub u).mul he using 1 <;> try rfl
      simp only [Pi.neg_apply]
      ring

end Motion369181

open Motion369181

theorem OMA.solution : type_of% @OMA.S_mo_369181.main := by
  refine ⟨?_, fun T A u B hT => ⟨free T A u B hT, oscillator T A u B hT, damped T A u B hT⟩⟩
  intro m g V R x v a T hT hs hc
  apply forall_congr'
  intro i
  simp only [christoffel]
  apply variation hT _ (fun t ht => (hc i t ht).1) (fun t ht => (hc i t ht).2)
  intro t ht
  obtain ⟨hx, hv, _, _, hg⟩ := hs t ht
  exact HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j s => g i j (x s) * v s j)
    (A' := fun j => fderiv ℝ (g i j) (x t) (v t) * v t j + g i j (x t) * a t j)
    (fun j _ => ((hg i j).hasFDerivAt.comp_hasDerivAt t hx).mul (hasDerivAt_pi.mp hv j))

