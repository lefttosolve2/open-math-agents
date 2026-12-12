import OMAStatements.S_mo_149104

open OMA.S_mo_149104
open scoped Matrix Topology Polynomial
open Filter Set

private theorem interval_feasible (n : ℕ) (hn : 4 ≤ n) (p q : Fin n → ℚ)
    (hp : ∀ i, 0 < p i) (hpq : ∀ i, p i ≤ q i) :
    (∃ a : Fin n → ℝ, (∀ i, (p i : ℝ) ≤ a i ∧ a i ≤ (q i : ℝ)) ∧
      ∀ i, a i < ∑ j ∈ other n i, a j) ↔ ∀ i, p i < ∑ j ∈ other n i, q j := by
  classical
  constructor
  · rintro ⟨a, ha, hstrict⟩ i
    have hh : (p i : ℝ) < ∑ j ∈ other n i, (q j : ℝ) :=
      ((ha i).1.trans_lt (hstrict i)).trans_le (Finset.sum_le_sum fun j _ => (ha j).2)
    exact_mod_cast hh
  · intro hstrict
    have hnon : (Finset.univ : Finset (Fin n)).Nonempty := by
      exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ p hnon
    let a (i : Fin n) : ℚ := min (q i) (p k)
    have ha (i) : p i ≤ a i ∧ a i ≤ q i :=
      ⟨le_min (hpq i) (hk i (Finset.mem_univ _)), min_le_left ..⟩
    refine ⟨fun i => (a i : ℝ), ?_, ?_⟩
    · intro i
      change (p i : ℝ) ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ (q i : ℝ)
      exact ⟨by exact_mod_cast (ha i).1, by exact_mod_cast (ha i).2⟩
    · intro i
      have target : a i < ∑ j ∈ other n i, a j := by
        by_cases hj : ∃ j ∈ other n i, p k ≤ q j
        · obtain ⟨j, hj, hq⟩ := hj
          have hcard : 1 < (other n i).card := by
            simp [other, Finset.card_erase_of_mem (Finset.mem_univ i)]
            omega
          have hrest : ((other n i).erase j).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hj]
            omega
          have hs : 0 < ∑ l ∈ (other n i).erase j, a l :=
            Finset.sum_pos (fun l _ => (hp l).trans_le (ha l).1) hrest
          have he : a j = p k := min_eq_right hq
          have heq := Finset.sum_erase_add (s := other n i) a hj
          have hi : a i ≤ p k := min_le_right .. 
          linarith
        · have hik : i = k := by
            by_contra hne
            exact hj ⟨k, by simp [other, Ne.symm hne], hpq k⟩
          have heq : ∑ j ∈ other n i, a j = ∑ j ∈ other n i, q j := by
            apply Finset.sum_congr rfl
            intro j hj'
            exact min_eq_left (le_of_lt (lt_of_not_ge (fun h => hj ⟨j, hj', h⟩)))
          rw [heq]
          exact (min_le_right .. : a i ≤ p k).trans_lt (hik ▸ hstrict i)
      change (a i : ℝ) < ∑ j ∈ other n i, (a j : ℝ)
      exact_mod_cast target

private theorem sign_locally_constant {s : Set ℝ} {P : Finset ℚ[X]} {v : ℝ}
    (hP : ∀ x y : ℝ,
      (∀ p ∈ P, (0 < Polynomial.aeval x p ↔ 0 < Polynomial.aeval y p) ∧
        (Polynomial.aeval x p < 0 ↔ Polynomial.aeval y p < 0)) →
      (x ∈ s ↔ y ∈ s))
    (hv : ∀ p ∈ P, p ≠ 0 → (Polynomial.aeval v p : ℝ) ≠ 0) :
    ∀ᶠ x in 𝓝 v, (x ∈ s ↔ v ∈ s) := by
  have h : ∀ᶠ x in 𝓝 v, ∀ p ∈ P,
      (0 < Polynomial.aeval x p ↔ 0 < Polynomial.aeval v p) ∧
      (Polynomial.aeval x p < 0 ↔ Polynomial.aeval v p < 0) := by
    apply (Filter.eventually_all_finset P).2
    intro p hpP
    by_cases hp : p = 0
    · simp [hp]
    have hn : (Polynomial.aeval v p : ℝ) ≠ 0 := hv p hpP hp
    have hc : ContinuousAt (fun x : ℝ => Polynomial.aeval x p) v :=
      p.continuousAt_aeval
    rcases lt_or_gt_of_ne hn with hp' | hp'
    · filter_upwards [hc.eventually_lt_const hp'] with x hx
      simp [hx, hp', not_lt.mpr hx.le, not_lt.mpr hp'.le]
    · filter_upwards [hc.eventually_const_lt hp'] with x hx
      simp [hx, hp', not_lt.mpr hx.le, not_lt.mpr hp'.le]
  filter_upwards [h] with x hx
  exact hP x v hx

private theorem algebraic_endpoint {s : Set ℝ} {P : Finset ℚ[X]}
    (hP : ∀ x y : ℝ,
      (∀ p ∈ P, (0 < Polynomial.aeval x p ↔ 0 < Polynomial.aeval y p) ∧
        (Polynomial.aeval x p < 0 ↔ Polynomial.aeval y p < 0)) →
      (x ∈ s ↔ y ∈ s))
    {v : ℝ} (hsn : s.Nonempty) (hv : IsLUB s v) :
    ∃ p ∈ P, p ≠ 0 ∧ Polynomial.aeval v p = 0 := by
  by_contra ht
  have he := sign_locally_constant hP (fun p hpP hp he => ht ⟨p, hpP, hp, he⟩)
  have hne : ∀ᶠ x in 𝓝 v, x ∉ s := by
    have hnv : v ∉ s := by
      intro hvs
      have hright : ∀ᶠ x in 𝓝[Set.Ioi v] v, (x ∈ s ↔ v ∈ s) := (nhdsWithin_le_nhds : 𝓝[Set.Ioi v] v ≤ 𝓝 v) he
      have : (𝓝[Set.Ioi v] v).NeBot := nhdsWithin_Ioi_neBot le_rfl
      obtain ⟨x, hx, hx'⟩ :=
        (hright.and (self_mem_nhdsWithin (s := Set.Ioi v) (a := v))).exists
      exact (not_lt_of_ge (hv.1 (hx.mpr hvs))) hx'
    exact he.mono fun _ hx hxs => hnv (hx.mp hxs)
  have hclosed : v ∈ closure s := hv.mem_closure hsn
  exact (mem_closure_iff_nhds.1 hclosed _ hne).elim fun x hx => hx.1 hx.2

private theorem area_eval {V T : Type*} (tr : T → Fin 3 → V) (t : T)
    (x : V → Point) (z : T → ℝ) :
    MvPolynomial.aeval (assignment x z) (areaPolynomial tr t) =
      z t ^ 2 - doubleAreaSq (x (tr t 0)) (x (tr t 1)) (x (tr t 2)) := by
  simp [areaPolynomial, doubleAreaSq, areaVector, cross_apply, Fin.sum_univ_three,
    assignment, coord]

private theorem volume_eval {V T : Type*} [Fintype T] (tr : T → Fin 3 → V)
    (x : V → Point) (z : T → ℝ) :
    MvPolynomial.aeval (assignment x z) (volumePolynomial tr) =
      sixVolume (fun t => x (tr t 0)) (fun t => x (tr t 1)) (fun t => x (tr t 2)) := by
  simp [volumePolynomial, sixVolume, dotProduct, cross_apply, Fin.sum_univ_three,
    assignment, coord]

private theorem valid_areas_iff {V T : Type*} [Fintype T] (tr : T → Fin 3 → V)
    (x : V → Point) (y : ℝ) :
    (∃ z : T → ℝ, (∀ t, 0 ≤ z t ∧ MvPolynomial.aeval (assignment x z) (areaPolynomial tr t) = 0)
      ∧ 2 * y = ∑ t, z t) ↔
    y = faceArea (fun t => x (tr t 0)) (fun t => x (tr t 1)) (fun t => x (tr t 2)) := by
  simp only [area_eval, sub_eq_zero]
  constructor
  · rintro ⟨z, hz, hy⟩
    have hz' (t) : Real.sqrt (doubleAreaSq (x (tr t 0)) (x (tr t 1)) (x (tr t 2))) = z t := by
      rw [← (hz t).2, Real.sqrt_sq (hz t).1]
    simp only [faceArea, hz']
    linarith
  · intro h
    refine ⟨fun t => Real.sqrt (doubleAreaSq (x (tr t 0)) (x (tr t 1)) (x (tr t 2))), ?_, ?_⟩
    · intro t
      exact ⟨Real.sqrt_nonneg _, Real.sq_sqrt (by unfold doubleAreaSq; positivity)⟩
    · unfold faceArea at h
      linarith

private theorem cross_sum_eq {V T : Type*} (tr : T → Fin 3 → V) (x : V → Point) (t : T) :
    areaVector (x (tr t 0)) (x (tr t 1)) (x (tr t 2)) =
      ∑ k : Fin 3, edgeVector tr x (t, k) := by
  simp only [Fin.sum_univ_three, edgeVector, areaVector]
  have h0 : (0 : Fin 3) + 1 = 1 := by decide
  have h1 : (1 : Fin 3) + 1 = 2 := by decide
  have h2 : (2 : Fin 3) + 1 = 0 := by decide
  rw [h0, h1, h2]
  ext k
  fin_cases k <;> simp [cross_apply] <;> ring

private theorem balanced_boundary {V T : Type*} [Fintype T] (tr : T → Fin 3 → V)
    (x : V → Point) (pair : Equiv.Perm (T × Fin 3))
    (hr : ∀ e, tr (pair e).1 (pair e).2 = tr e.1 (e.2 + 1) ∧
      tr (pair e).1 ((pair e).2 + 1) = tr e.1 e.2) :
    (∑ t, areaVector (x (tr t 0)) (x (tr t 1)) (x (tr t 2))) = 0 := by
  have hp (e) : edgeVector tr x (pair e) = -edgeVector tr x e := by
    simp only [edgeVector, (hr e).1, (hr e).2, cross_anticomm]
  have heq : (∑ e, edgeVector tr x (pair e)) = ∑ e, edgeVector tr x e :=
    Equiv.sum_comp pair _
  simp only [hp, Finset.sum_neg_distrib] at heq
  simp_rw [cross_sum_eq]
  rw [← Fintype.sum_prod_type]
  ext k
  have hk := congrFun heq k
  simp only [Pi.neg_apply] at hk
  change ((∑ e, edgeVector tr x e) k) = 0
  linarith


theorem OMA.solution : type_of% @OMA.S_mo_149104.main := by
  refine ⟨interval_feasible, balanced_boundary, ?_, ?_⟩
  · intro V T _ tr x y
    exact ⟨valid_areas_iff tr x y, volume_eval tr x⟩
  · intro s P hP v hsn hv
    exact algebraic_endpoint hP hsn hv
