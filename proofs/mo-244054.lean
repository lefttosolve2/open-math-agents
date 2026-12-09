import OMAStatements.S_mo_244054

open OMA.S_mo_244054

open scoped Classical

namespace Fem244054

variable {ι : Type} (pos : ι → ℝ × ℝ) (tris : Finset (ι × ι × ι))

lemma grad_add (t : ι × ι × ι) (u v : ι → ℝ) :
    grad pos t (u + v) = grad pos t u + grad pos t v := by
  ext
  · simp only [grad, Pi.add_apply, Prod.fst_add]; ring
  · simp only [grad, Pi.add_apply, Prod.snd_add]; ring

lemma grad_smul (t : ι × ι × ι) (c : ℝ) (u : ι → ℝ) :
    grad pos t (c • u) = c • grad pos t u := by
  ext
  · simp only [grad, Pi.smul_apply, smul_eq_mul, Prod.smul_fst]; ring
  · simp only [grad, Pi.smul_apply, smul_eq_mul, Prod.smul_snd]; ring

lemma stiff_add_right (u v w : ι → ℝ) :
    stiff pos tris u (v + w) = stiff pos tris u v + stiff pos tris u w := by
  unfold stiff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [grad_add]
  simp only [Prod.fst_add, Prod.snd_add]
  ring

lemma stiff_smul_right (u v : ι → ℝ) (c : ℝ) :
    stiff pos tris u (c • v) = c * stiff pos tris u v := by
  unfold stiff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [grad_smul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma stiff_symm (u v : ι → ℝ) : stiff pos tris u v = stiff pos tris v u := by
  unfold stiff
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

lemma stiff_add_left (u v w : ι → ℝ) :
    stiff pos tris (u + v) w = stiff pos tris u w + stiff pos tris v w := by
  rw [stiff_symm, stiff_add_right, stiff_symm pos tris w u, stiff_symm pos tris w v]

lemma stiff_smul_left (u v : ι → ℝ) (c : ℝ) :
    stiff pos tris (c • u) v = c * stiff pos tris u v := by
  rw [stiff_symm, stiff_smul_right, stiff_symm]

lemma stiff_neg_left (u v : ι → ℝ) :
    stiff pos tris (-u) v = - stiff pos tris u v := by
  have := stiff_smul_left pos tris u v (-1)
  simpa using this

/-- right-linear functional -/
noncomputable def stiffR (u : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun v := stiff pos tris u v
  map_add' := stiff_add_right pos tris u
  map_smul' c v := by simp [stiff_smul_right]

lemma stiff_expand (u v : ι → ℝ) [Fintype ι] :
    stiff pos tris u v = ∑ j, v j * stiff pos tris u (fun k => if j = k then 1 else 0) := by
  have := LinearMap.pi_apply_eq_sum_univ (stiffR pos tris u) v
  simpa [stiffR] using this

lemma energy_zero (hdet : ∀ t ∈ tris, det3 pos t ≠ 0) (w : ι → ℝ)
    (hw : stiff pos tris w w = 0) :
    ∀ t ∈ tris, w t.1 = w t.2.1 ∧ w t.1 = w t.2.2 := by
  intro t ht
  have hnn : ∀ s ∈ tris, 0 ≤ (|det3 pos s| / 2) *
      ((grad pos s w).1 * (grad pos s w).1 + (grad pos s w).2 * (grad pos s w).2) := by
    intro s _
    exact mul_nonneg (by positivity) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hw t ht
  have hd : det3 pos t ≠ 0 := hdet t ht
  have hpos : 0 < |det3 pos t| / 2 := by positivity
  have h1 : (grad pos t w).1 * (grad pos t w).1 + (grad pos t w).2 * (grad pos t w).2 = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hpos.ne'
    · exact h
  have s1 := mul_self_nonneg (grad pos t w).1
  have s2 := mul_self_nonneg (grad pos t w).2
  have hg1 : (grad pos t w).1 = 0 := by nlinarith
  have hg2 : (grad pos t w).2 = 0 := by nlinarith
  simp only [grad] at hg1 hg2
  rw [div_eq_zero_iff] at hg1 hg2
  have e1 : (w t.2.1 - w t.1) * ((pos t.2.2).2 - (pos t.1).2)
      - (w t.2.2 - w t.1) * ((pos t.2.1).2 - (pos t.1).2) = 0 := hg1.resolve_right hd
  have e2 : ((pos t.2.1).1 - (pos t.1).1) * (w t.2.2 - w t.1)
      - ((pos t.2.2).1 - (pos t.1).1) * (w t.2.1 - w t.1) = 0 := hg2.resolve_right hd
  have hd' : ((pos t.2.1).1 - (pos t.1).1) * ((pos t.2.2).2 - (pos t.1).2)
      - ((pos t.2.2).1 - (pos t.1).1) * ((pos t.2.1).2 - (pos t.1).2) ≠ 0 := hd
  have k1 : (w t.2.1 - w t.1) * (((pos t.2.1).1 - (pos t.1).1) * ((pos t.2.2).2 - (pos t.1).2)
      - ((pos t.2.2).1 - (pos t.1).1) * ((pos t.2.1).2 - (pos t.1).2)) = 0 := by
    linear_combination ((pos t.2.1).1 - (pos t.1).1) * e1
      + ((pos t.2.1).2 - (pos t.1).2) * e2
  have k2 : (w t.2.2 - w t.1) * (((pos t.2.1).1 - (pos t.1).1) * ((pos t.2.2).2 - (pos t.1).2)
      - ((pos t.2.2).1 - (pos t.1).1) * ((pos t.2.1).2 - (pos t.1).2)) = 0 := by
    linear_combination ((pos t.2.2).1 - (pos t.1).1) * e1
      + ((pos t.2.2).2 - (pos t.1).2) * e2
  have a1 := (mul_eq_zero.1 k1).resolve_right hd'
  have a2 := (mul_eq_zero.1 k2).resolve_right hd'
  constructor <;> linarith

lemma const_of_energy_zero (hdet : ∀ t ∈ tris, det3 pos t ≠ 0)
    (hconn : ∀ i j : ι, Relation.ReflTransGen
        (fun x y : ι => ∃ t ∈ tris, (x = t.1 ∨ x = t.2.1 ∨ x = t.2.2) ∧
          (y = t.1 ∨ y = t.2.1 ∨ y = t.2.2)) i j)
    (w : ι → ℝ) (hw : stiff pos tris w w = 0) (i j : ι) : w i = w j := by
  have key := energy_zero pos tris hdet w hw
  have := hconn i j
  induction this with
  | refl => rfl
  | @tail b c _ hst ih =>
    obtain ⟨t, ht, hb, hc⟩ := hst
    obtain ⟨h1, h2⟩ := key t ht
    have hbt : w b = w t.1 := by
      rcases hb with rfl | rfl | rfl
      · rfl
      · exact h1.symm
      · exact h2.symm
    have hct : w c = w t.1 := by
      rcases hc with rfl | rfl | rfl
      · rfl
      · exact h1.symm
      · exact h2.symm
    rw [ih, hbt, hct]

end Fem244054

open Fem244054 in
theorem OMA.solution : type_of% @OMA.S_mo_244054.main := by
  classical
  intro ι _ pos tris hdet _ hconn D hD g ℓ
  obtain ⟨i0, hi0⟩ := hD
  -- the delta vectors
  let δ : ι → ι → ℝ := fun j k => if j = k then 1 else 0
  -- zero energy and a Dirichlet zero force zero
  have hzero : ∀ w : ι → ℝ, (∀ i ∈ D, w i = 0) → stiff pos tris w w = 0 → w = 0 := by
    intro w hwD hw
    funext i
    rw [const_of_energy_zero pos tris hdet hconn w hw i i0]
    exact hwD i0 hi0
  -- the square system
  let N : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.pi (fun j => if j ∈ D then LinearMap.proj j else
      { toFun := fun u => stiff pos tris u (δ j)
        map_add' := fun u v => stiff_add_left pos tris u v (δ j)
        map_smul' := fun c u => by simpa using stiff_smul_left pos tris u (δ j) c })
  have hN : ∀ u j, N u j = if j ∈ D then u j else stiff pos tris u (δ j) := by
    intro u j
    by_cases hj : j ∈ D <;> simp [N, hj]
  have hinj : Function.Injective N := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hu' : ∀ j, N u j = 0 := fun j => by simp [hu]
    have hD0 : ∀ i ∈ D, u i = 0 := fun i hi => by
      have := hu' i
      rwa [hN, if_pos hi] at this
    apply hzero u hD0
    rw [stiff_expand pos tris u u]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ D
    · rw [hD0 j hj, zero_mul]
    · have := hu' j
      rw [hN, if_neg hj] at this
      rw [this, mul_zero]
  have hsurj : Function.Surjective N := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨u, hu⟩ := hsurj (fun j => if j ∈ D then g j else ℓ (δ j))
  have hu' : ∀ j, N u j = if j ∈ D then g j else ℓ (δ j) := fun j => by rw [hu]
  have huD : ∀ i ∈ D, u i = g i := fun i hi => by
    have := hu' i
    rwa [hN, if_pos hi, if_pos hi] at this
  have hsol : ∀ v : ι → ℝ, (∀ i ∈ D, v i = 0) → stiff pos tris u v = ℓ v := by
    intro v hv
    rw [stiff_expand pos tris u v]
    have hℓ : ℓ v = ∑ j, v j * ℓ (δ j) := by
      have := LinearMap.pi_apply_eq_sum_univ ℓ v
      simpa [δ] using this
    rw [hℓ]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ D
    · rw [hv j hj, zero_mul, zero_mul]
    · have := hu' j
      rw [hN, if_neg hj, if_neg hj] at this
      rw [this]
  refine ⟨u, ⟨huD, hsol⟩, ?_⟩
  rintro u' ⟨hu'D, hu'sol⟩
  have hdiff : u' - u = 0 := by
    apply hzero
    · intro i hi
      simp [hu'D i hi, huD i hi]
    · have hv : ∀ i ∈ D, (u' - u) i = 0 := fun i hi => by
        simp [hu'D i hi, huD i hi]
      have h1 := hu'sol (u' - u) hv
      have h2 := hsol (u' - u) hv
      have : stiff pos tris (u' - u) (u' - u) = 0 := by
        have e : u' - u = u' + (-u) := sub_eq_add_neg u' u
        rw [e] at h1 h2 ⊢
        rw [stiff_add_left, stiff_neg_left]
        linarith
      exact this
  have := sub_eq_zero.1 hdiff
  exact this
