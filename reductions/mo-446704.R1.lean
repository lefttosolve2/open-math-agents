import OMAStatements.S_mo_446704

-- Reduction mo-446704.R1 of Areas of triangles induced by $n$ points on $\mathbb{S}^1$
-- Credit: @para1lel
-- Original unit-circle formalization: @mradon1337.

namespace OMA.R_mo_446704_R1

open Set OMA.S_mo_446704

private theorem chart_circle :
    let f := fun t : ℝ => ((t ^ 2 - 1) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))
    ∀ t, (f t).1 ^ 2 + (f t).2 ^ 2 = 1 := by
  intro f t
  change ((t ^ 2 - 1) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1
  have hd : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp [hd]
  ring

private theorem chart_left_inverse :
    let f := fun t : ℝ => ((t ^ 2 - 1) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))
    Function.LeftInverse (fun p : ℝ × ℝ => p.2 / (1 - p.1)) f := by
  intro f t
  change (2 * t / (1 + t ^ 2)) / (1 - (t ^ 2 - 1) / (1 + t ^ 2)) = t
  have hd : 1 + t ^ 2 ≠ 0 := by positivity
  have h : 1 - (t ^ 2 - 1) / (1 + t ^ 2) = 2 / (1 + t ^ 2) := by
    field_simp [hd]
    ring
  rw [h]
  field_simp [hd]

private theorem chart_right_inverse :
    let f := fun t : ℝ => ((t ^ 2 - 1) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))
    ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 → p ≠ (1, 0) → f (p.2 / (1 - p.1)) = p := by
  intro f p hp hpole
  have hp₁ : p.1 ≠ 1 := by
    intro h
    apply hpole
    exact Prod.ext h (by nlinarith [sq_nonneg p.2])
  have hd : 1 - p.1 ≠ 0 := sub_ne_zero.mpr hp₁.symm
  let t := p.2 / (1 - p.1)
  have ht : 1 + t ^ 2 = 2 / (1 - p.1) := by
    dsimp [t]
    field_simp [hd]
    nlinarith only [hp]
  change ((t ^ 2 - 1) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)) = p
  rw [ht]
  apply Prod.ext
  · change (t ^ 2 - 1) / (2 / (1 - p.1)) = p.1
    dsimp [t]
    field_simp [hd]
    nlinarith only [hp]
  · change 2 * t / (2 / (1 - p.1)) = p.2
    dsimp [t]
    field_simp [hd]

private theorem chart_area :
    let f := fun t : ℝ => ((t ^ 2 - 1) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))
    ∀ x y z, area (f x) (f y) (f z) =
      2 * |(y - x) * (z - x) * (y - z)| / ((1 + x ^ 2) * (1 + y ^ 2) * (1 + z ^ 2)) := by
  intro f x y z
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hy : 0 < 1 + y ^ 2 := by positivity
  have hz : 0 < 1 + z ^ 2 := by positivity
  have hdet : ((f y).1 - (f x).1) * ((f z).2 - (f x).2) -
      ((f z).1 - (f x).1) * ((f y).2 - (f x).2) =
        4 * ((y - x) * (z - x) * (y - z)) / ((1 + x ^ 2) * (1 + y ^ 2) * (1 + z ^ 2)) := by
    dsimp [f]
    field_simp [hx.ne', hy.ne', hz.ne']
    ring
  rw [area, hdet, abs_div, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ)),
    abs_of_pos (mul_pos (mul_pos hx hy) hz)]
  ring

private theorem areas_image {α : Type*} {P : Finset α} {f : α → ℝ × ℝ} {s : α → α → α → ℝ}
    (hf : Function.Injective f) (hs : ∀ x y z, area (f x) (f y) (f z) = s x y z) :
    areas (P.image f) = {A : ℝ | ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ A = s x y z} := by
  classical
  ext A
  constructor
  · rintro ⟨_, ha, _, hb, _, hc, hab, hac, hbc, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨x, hx, y, hy, z, hz, fun h => hab (congrArg f h),
      fun h => hac (congrArg f h), fun h => hbc (congrArg f h), hs x y z⟩
  · rintro ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, rfl⟩
    exact ⟨f x, Finset.mem_image_of_mem _ hx, f y, Finset.mem_image_of_mem _ hy,
      f z, Finset.mem_image_of_mem _ hz, fun h => hxy (hf h), fun h => hxz (hf h),
      fun h => hyz (hf h), (hs x y z).symm⟩

private theorem chart_areas (T : Finset ℝ) :
    let f := fun t : ℝ => ((t ^ 2 - 1) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))
    areas (T.image f) = {A : ℝ | ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      A = 2 * |(y - x) * (z - x) * (y - z)| / ((1 + x ^ 2) * (1 + y ^ 2) * (1 + z ^ 2))} := by
  intro f
  exact areas_image (show Function.Injective f from chart_left_inverse.injective) chart_area

/-- The quadratic lower bound for values of a rational function of distinct real parameters. -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ T : Finset ℝ, 3 ≤ T.card →
  c * (T.card : ℝ) ^ 2 ≤ {A : ℝ | ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T,
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    A = 2 * |(y - x) * (z - x) * (y - z)| / ((1 + x ^ 2) * (1 + y ^ 2) * (1 + z ^ 2))}.ncard

/-- Every finite circle configuration has an area-preserving stereographic representative. -/
def H2 : Prop := ∀ P : Finset (ℝ × ℝ), (∀ p ∈ P, p.1 ^ 2 + p.2 ^ 2 = 1) →
  ∃ T : Finset ℝ, T.card = P.card ∧
    areas (T.image (fun t => ((t ^ 2 - 1) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)))) = areas P

theorem stereographic_representative : H2 := by
  classical
  intro P hP
  let f := fun t : ℝ => ((t ^ 2 - 1) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))
  let g := fun p : ℝ × ℝ => p.2 / (1 - p.1)
  have hgf : Function.LeftInverse g f := chart_left_inverse
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (P.image g)
  let q := f t
  have hqP : q ∉ P := fun h => ht (hgf t ▸ Finset.mem_image_of_mem g h)
  have hq : q.1 ^ 2 + q.2 ^ 2 = 1 := chart_circle t
  let r := fun p : ℝ × ℝ => (q.1 * p.1 + q.2 * p.2, q.1 * p.2 - q.2 * p.1)
  have hr : Function.Injective r := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp [r] at h₁ h₂
    apply Prod.ext
    · linear_combination q.1 * h₁ - q.2 * h₂ - (a.1 - b.1) * hq
    · linear_combination q.2 * h₁ + q.1 * h₂ - (a.2 - b.2) * hq
  have hrq : r q = (1, 0) := by
    apply Prod.ext
    · change q.1 * q.1 + q.2 * q.2 = 1
      nlinarith only [hq]
    · change q.1 * q.2 - q.2 * q.1 = 0
      ring
  let Q := P.image r
  have hQ (p : ℝ × ℝ) (hp : p ∈ Q) : p.1 ^ 2 + p.2 ^ 2 = 1 ∧ p ≠ (1, 0) := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨?_, fun h => hqP ((hr (h.trans hrq.symm)) ▸ ha)⟩
    calc
      (r a).1 ^ 2 + (r a).2 ^ 2 = (q.1 ^ 2 + q.2 ^ 2) * (a.1 ^ 2 + a.2 ^ 2) := by
        dsimp [r]
        ring
      _ = 1 := by rw [hq, hP a ha, one_mul]
  have hfg : ∀ a ∈ Q, f (g a) = a := fun a ha =>
    chart_right_inverse a (hQ a ha).1 (hQ a ha).2
  have hT : (Q.image g).image f = Q := by
    rw [Finset.image_image]
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      simpa only [Function.comp_apply, hfg b hb] using hb
    · intro ha
      exact Finset.mem_image.mpr ⟨a, ha, hfg a ha⟩
  refine ⟨Q.image g, ?_, ?_⟩
  · rw [Finset.card_image_iff.mpr (show Set.InjOn g (Q : Set (ℝ × ℝ)) from
      fun a ha b hb h => (hfg a ha).symm.trans ((congrArg f h).trans (hfg b hb))),
      Finset.card_image_of_injective P hr]
  · rw [show (Q.image g).image _ = Q from hT]
    apply areas_image hr
    intro x y z
    have hdet : ((r y).1 - (r x).1) * ((r z).2 - (r x).2) -
        ((r z).1 - (r x).1) * ((r y).2 - (r x).2) = (q.1 ^ 2 + q.2 ^ 2) *
          ((y.1 - x.1) * (z.2 - x.2) - (z.1 - x.1) * (y.2 - x.2)) := by
      dsimp [r]
      ring
    rw [area, area, hdet, hq, one_mul]

theorem main : H1 → H2 → type_of% @OMA.S_mo_446704.main := by
  rintro ⟨c, hc, h⟩ hp
  refine ⟨c, hc, fun P hn hP => ?_⟩
  obtain ⟨T, hT, ha⟩ := hp P hP
  rw [← hT, ← ha, chart_areas]
  exact h T (hT.symm ▸ hn)

theorem stereographic_criterion : (type_of% @OMA.S_mo_446704.main) ↔ H1 := by
  classical
  refine ⟨?_, fun h => main h stereographic_representative⟩
  rintro ⟨c, hc, h⟩
  refine ⟨c, hc, fun T hn => ?_⟩
  let f := fun t : ℝ => ((t ^ 2 - 1) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))
  have hf : Function.Injective f := chart_left_inverse.injective
  have hcard := Finset.card_image_of_injective T hf
  have hP := h (T.image f) (hcard.symm ▸ hn) (fun p hp => by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    exact chart_circle t)
  rwa [hcard, chart_areas] at hP

end OMA.R_mo_446704_R1
