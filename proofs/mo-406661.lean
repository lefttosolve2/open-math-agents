import OMAStatements.S_mo_406661

open OMA.S_mo_406661

namespace OMA.P_mo_406661

lemma key {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v : H)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖inner ℂ u v‖ = 1 ↔ ∃ a : ℂ, a ≠ 0 ∧ v = a • u := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have h := norm_inner_eq_norm_iff (𝕜 := ℂ) hu0 hv0
  rw [hu, hv, mul_one] at h
  exact h

lemma lp_inner {ι : Type*} (g h : lp (fun _ : ι => ℂ) 2) :
    inner ℂ g h = ∑' i, star (g i) * h i := by
  rw [lp.inner_eq_tsum]
  congr 1
  ext i
  rw [RCLike.inner_apply']
  rfl

lemma lp_normsq {ι : Type*} (g : lp (fun _ : ι => ℂ) 2) :
    ‖g‖ ^ 2 = ∑' i, ‖g i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) g
  simpa using h

lemma unit_of_sq {r : ℝ} (h0 : 0 ≤ r) (h : r ^ 2 = 1) : r = 1 := by
  nlinarith

lemma inner_unit_scale {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u d : H) (hu : ‖u‖ = 1) (hd : ‖d‖ = 1) (h : ‖inner ℂ u d‖ = 1) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ d = a • u := by
  obtain ⟨a, _, rfl⟩ := (key u d hu hd).1 h
  refine ⟨a, ?_, rfl⟩
  rw [norm_smul, hu, mul_one] at hd
  exact hd

lemma rayLaws_of_represents {X : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (f : X → X → ℝ) (p : UnitVec H → X) (hp : Represents f p) :
    RayLaws f := by
  obtain ⟨hs, hf, he⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨u, rfl⟩ := hs x
    obtain ⟨v, rfl⟩ := hs y
    rw [hf]
    refine ⟨norm_nonneg _, ?_⟩
    have := norm_inner_le_norm (𝕜 := ℂ) u.val v.val
    rw [u.2, v.2, mul_one] at this
    exact this
  · intro x y
    obtain ⟨u, rfl⟩ := hs x
    obtain ⟨v, rfl⟩ := hs y
    rw [hf, hf, norm_inner_symm]
  · intro x y
    obtain ⟨u, rfl⟩ := hs x
    obtain ⟨v, rfl⟩ := hs y
    rw [hf, he, key _ _ u.2 v.2]
  · intro x y h0 a b ha hb hab
    obtain ⟨u, rfl⟩ := hs x
    obtain ⟨v, rfl⟩ := hs y
    rw [hf] at h0
    have hi : inner ℂ u.val v.val = 0 := norm_eq_zero.mp h0
    have hi' : inner ℂ v.val u.val = 0 := inner_eq_zero_symm.mp hi
    have huu : inner ℂ u.val u.val = 1 := by
      rw [inner_self_eq_norm_sq_to_K, u.2]; simp
    have hvv : inner ℂ v.val v.val = 1 := by
      rw [inner_self_eq_norm_sq_to_K, v.2]; simp
    set w : H := (a : ℂ) • u.val + (b : ℂ) • v.val with hwdef
    have hab0 : inner ℂ ((a : ℂ) • u.val) ((b : ℂ) • v.val) = 0 := by
      rw [inner_smul_left, inner_smul_right, hi]; simp
    have hna : ‖(a : ℂ) • u.val‖ = a := by
      rw [norm_smul, u.2, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1]
    have hnb : ‖(b : ℂ) • v.val‖ = b := by
      rw [norm_smul, v.2, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.1]
    have hw2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ hab0
    rw [hna, hnb] at hw2
    have hw : ‖w‖ = 1 := unit_of_sq (norm_nonneg _) (by rw [sq, hwdef, hw2]; nlinarith)
    refine ⟨p ⟨w, hw⟩, ?_, ?_⟩
    · rw [hf]
      show ‖inner ℂ u.val ((a : ℂ) • u.val + (b : ℂ) • v.val)‖ = a
      rw [inner_add_right, inner_smul_right, inner_smul_right, huu, hi]
      simp [abs_of_nonneg ha.1]
    · rw [hf]
      show ‖inner ℂ v.val ((a : ℂ) • u.val + (b : ℂ) • v.val)‖ = b
      rw [inner_add_right, inner_smul_right, inner_smul_right, hvv, hi']
      simp [abs_of_nonneg hb.1]

lemma frame_of_represents {X : Type u} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : X → X → ℝ) (p : UnitVec H → X)
    (hp : Represents f p) : Frame f := by
  obtain ⟨hs, hf, he⟩ := hp
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have hbn : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  choose r hr using hs
  have hrepr : ∀ v w' : H, inner ℂ v w' = ∑' i, star (b.repr v i) * b.repr w' i := by
    intro v w'
    rw [← lp_inner, b.repr.inner_map_map]
  have hnorm : ∀ v : H, ∑' i, ‖b.repr v i‖ ^ 2 = ‖v‖ ^ 2 := by
    intro v
    rw [← lp_normsq, b.repr.norm_map]
  refine ⟨w, fun i => p ⟨b i, hbn i⟩, fun x i => b.repr (r x).val i, ?_, ?_, ?_, ?_⟩
  · intro x i
    conv_rhs => rw [← hr x]
    rw [hf]
    exact congrArg norm (b.repr_apply_apply _ _)
  · intro x
    refine ⟨(b.repr (r x).val).2, ?_⟩
    rw [hnorm, (r x).2]
    norm_num
  · intro x y
    conv_lhs => rw [← hr x, ← hr y]
    rw [hf, hrepr]
  · intro d hd hsum
    let g : lp (fun _ : w => ℂ) 2 := ⟨d, hd⟩
    have hg : ‖g‖ = 1 := unit_of_sq (norm_nonneg _) (by rw [lp_normsq]; exact hsum)
    set v : H := b.repr.symm g with hvdef
    have hv : ‖v‖ = 1 := by rw [hvdef, LinearIsometryEquiv.norm_map, hg]
    refine ⟨p ⟨v, hv⟩, ?_⟩
    have hrv : b.repr v = g := by rw [hvdef, LinearIsometryEquiv.apply_symm_apply]
    have e1 : ∑' i, star (b.repr (r (p ⟨v, hv⟩)).val i) * d i
        = inner ℂ (r (p ⟨v, hv⟩)).val v := by
      rw [hrepr, hrv]
    rw [e1]
    have hpe : p (r (p ⟨v, hv⟩)) = p ⟨v, hv⟩ := hr _
    obtain ⟨a, ha0, ha⟩ := (he _ _).1 hpe
    exact (key _ _ (r (p ⟨v, hv⟩)).2 hv).2 ⟨a, ha0, ha⟩

end OMA.P_mo_406661

open OMA.P_mo_406661 in
theorem OMA.solution : type_of% @OMA.S_mo_406661.main := by
  intro X f
  constructor
  · rintro ⟨hd, I, basis, c, h1, h2, h3, h4⟩
    let E := lp (fun _ : I => ℂ) 2
    let C : X → E := fun x => ⟨c x, (h2 x).1⟩
    have hC : ∀ x, ‖C x‖ = 1 := by
      intro x
      refine unit_of_sq (norm_nonneg _) ?_
      rw [lp_normsq]
      exact (h2 x).2
    have hCi : ∀ x y, f x y = ‖inner ℂ (C x) (C y)‖ := by
      intro x y
      rw [h3, lp_inner]
    have hdsum : ∀ d : UnitVec E, ∑' i, ‖d.val i‖ ^ 2 = 1 := by
      intro d
      rw [← lp_normsq, d.2]
      norm_num
    choose q hq using fun (d : UnitVec E) => h4 d.val d.val.2 (hdsum d)
    have hq' : ∀ d : UnitVec E, ‖inner ℂ (C (q d)) d.val‖ = 1 := by
      intro d
      rw [lp_inner]
      exact hq d
    have K : ∀ d e : UnitVec E, f (q d) (q e) = ‖inner ℂ d.val e.val‖ := by
      intro d e
      obtain ⟨α, hα, hdα⟩ := inner_unit_scale _ _ (hC (q d)) d.2 (hq' d)
      obtain ⟨β, hβ, heβ⟩ := inner_unit_scale _ _ (hC (q e)) e.2 (hq' e)
      rw [hdα, heβ, inner_smul_left, inner_smul_right, hCi]
      simp [hα, hβ]
    have hsurj : Function.Surjective q := by
      intro x
      refine ⟨⟨C x, hC x⟩, ?_⟩
      rw [← hd, hCi]
      exact hq' ⟨C x, hC x⟩
    have hrep : Represents f q := by
      refine ⟨hsurj, K, ?_⟩
      intro d e
      rw [← hd, K, key _ _ d.2 e.2]
    exact ⟨E, inferInstance, inferInstance, inferInstance, q, hrep,
      rayLaws_of_represents f q hrep⟩
  · rintro ⟨H, _, _, _, p, hrep, hray⟩
    exact ⟨hray.2.2.1, frame_of_represents f p hrep⟩
