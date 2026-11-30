import OMAStatements.S_mo_393600

namespace OMA.S_mo_393600.Aux

open OMA.S_mo_393600

section SecondConjunct

lemma line_ne_spiral_aux (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    {z : Point | a * z.1 + b * z.2 = c} ≠ spiral := by
  intro h
  have h0 : (0, 0) ∈ spiral := ⟨0, le_refl 0, by simp [spiralPoint]⟩
  have hpi : (-Real.pi, 0) ∈ spiral := ⟨Real.pi, Real.pi_pos.le, by simp [spiralPoint]⟩
  have hpi2 : (0, Real.pi / 2) ∈ spiral :=
    ⟨Real.pi / 2, by positivity, by simp [spiralPoint]⟩
  rw [← h] at h0 hpi hpi2
  simp only [Set.mem_ofPred_eq] at h0 hpi hpi2
  have hc0 : c = 0 := by linarith
  have ha0 : a = 0 := by
    have : a * -Real.pi = 0 := by linarith
    rcases mul_eq_zero.mp this with ha | hpi0
    · exact ha
    · exfalso; exact Real.pi_ne_zero (neg_eq_zero.mp hpi0)
  have hb0 : b = 0 := by
    have : b * (Real.pi / 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with hb | hpi0
    · exact hb
    · exfalso; linarith [Real.pi_pos]
  rcases hab with ha | hb
  · exact ha ha0
  · exact hb hb0

lemma Xaxis_eq : lineThrough (0, 0) (1, 0) = {z : Point | z.2 = 0} := by
  ext z
  simp only [lineThrough, Set.mem_ofPred_eq, sub_zero, zero_add, mul_one, mul_zero]
  constructor
  · rintro ⟨_, _, hz2⟩; exact hz2
  · intro hz2; exact ⟨z.1, rfl, hz2⟩

lemma Xaxis_known : KnownCurve (lineThrough (0, 0) (1, 0)) :=
  KnownCurve.line KnownPoint.origin KnownPoint.unit (by intro h; have := congr_arg Prod.fst h; norm_num at this)

lemma Xaxis_ne_spiral : lineThrough (0, 0) (1, 0) ≠ spiral := by
  rw [Xaxis_eq]
  have h : {z : Point | z.2 = 0} = {z : Point | (0 : ℝ) * z.1 + 1 * z.2 = 0} := by
    ext z; simp
  rw [h]
  exact line_ne_spiral_aux 0 1 0 (Or.inr one_ne_zero)

lemma pi_constructible : IsConstructibleLength Real.pi := by
  have hmem_line : (-Real.pi, 0) ∈ lineThrough (0, 0) (1, 0) := by
    rw [Xaxis_eq]; rfl
  have hmem_spiral : (-Real.pi, 0) ∈ spiral :=
    ⟨Real.pi, Real.pi_pos.le, by simp [spiralPoint]⟩
  have hkp : KnownPoint (-Real.pi, 0) :=
    KnownPoint.intersection Xaxis_known KnownCurve.archimedean Xaxis_ne_spiral hmem_line hmem_spiral
  refine ⟨(0, 0), (-Real.pi, 0), KnownPoint.origin, hkp, ?_⟩
  simp [squaredDistance]

end SecondConjunct

section Forward

def PointIn (K : Subfield ℝ) (x : Point) : Prop :=
  x.1 ∈ K ∧ x.2 ∈ K

def CurveIn (K : Subfield ℝ) (C : Set Point) : Prop :=
  (∃ a b c : ℝ, a ∈ K ∧ b ∈ K ∧ c ∈ K ∧ (a ≠ 0 ∨ b ≠ 0) ∧ C = {z : Point | a * z.1 + b * z.2 = c}) ∨
  (∃ a b r₂ : ℝ, a ∈ K ∧ b ∈ K ∧ r₂ ∈ K ∧ 0 ≤ r₂ ∧ C = circle (a, b) r₂) ∨
  C = spiral

lemma two_mem (K : Subfield ℝ) : (2 : ℝ) ∈ K := by
  rw [← one_add_one_eq_two]
  exact K.add_mem K.one_mem K.one_mem

lemma four_mem (K : Subfield ℝ) : (4 : ℝ) ∈ K := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num]
  exact K.mul_mem (two_mem K) (two_mem K)

lemma sq_mem_of_closed {K : Subfield ℝ} (hK : IsClosedUnderSpiral K) {u : ℝ}
    (hu : u ^ 2 ∈ K) : u ∈ K := by
  have hsqrt : Real.sqrt (u ^ 2) ∈ K := hK.1 (u ^ 2) hu (sq_nonneg u)
  rw [Real.sqrt_sq_eq_abs] at hsqrt
  rcases abs_choice u with h | h
  · rwa [← h]
  · rw [show u = -|u| by linarith]
    exact K.neg_mem hsqrt

lemma quad_mem_of_closed {K : Subfield ℝ} (hK : IsClosedUnderSpiral K) {α β γ u : ℝ}
    (hα : α ∈ K) (hβ : β ∈ K) (hγ : γ ∈ K) (hα0 : α ≠ 0)
    (heq : α * u ^ 2 + β * u + γ = 0) : u ∈ K := by
  have hsq : (2 * α * u + β) ^ 2 = β ^ 2 - 4 * α * γ := by
    linear_combination 4 * α * heq
  have hmem : (2 * α * u + β) ^ 2 ∈ K := by
    rw [hsq]
    exact K.sub_mem (K.pow_mem hβ 2) (K.mul_mem (K.mul_mem (four_mem K) hα) hγ)
  have hlin : 2 * α * u + β ∈ K := sq_mem_of_closed hK hmem
  have h2α : 2 * α ∈ K := K.mul_mem (two_mem K) hα
  have h2α0 : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα0
  have hu : u = (2 * α * u + β - β) / (2 * α) := by
    field_simp [h2α0]
    ring
  rw [hu]
  exact K.div_mem (K.sub_mem hlin hβ) h2α

lemma line_circle_in {K : Subfield ℝ} (hK : IsClosedUnderSpiral K)
    {a b c p q r₂ : ℝ} {x : Point}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hqK : q ∈ K) (hr₂ : r₂ ∈ K)
    (hab : a ≠ 0 ∨ b ≠ 0)
    (hxL : a * x.1 + b * x.2 = c)
    (hxC : (p - x.1) ^ 2 + (q - x.2) ^ 2 = r₂) : PointIn K x := by
  rcases hab with ha0 | hb0
  · have hx1 : x.1 = (c - b * x.2) / a := by
      rw [eq_div_iff ha0]
      linear_combination hxL
    have hq_eq : (a ^ 2 + b ^ 2) * x.2 ^ 2 +
        (2 * a * p * b - 2 * b * c - 2 * a ^ 2 * q) * x.2 +
        ((a * p - c) ^ 2 + a ^ 2 * (q ^ 2 - r₂)) = 0 := by
      have h1 : a * x.1 = c - b * x.2 := by linear_combination hxL
      have h2 : (a * p - a * x.1) ^ 2 + a ^ 2 * (q - x.2) ^ 2 = a ^ 2 * r₂ := by
        calc (a * p - a * x.1) ^ 2 + a ^ 2 * (q - x.2) ^ 2
            = a ^ 2 * ((p - x.1) ^ 2 + (q - x.2) ^ 2) := by ring
          _ = a ^ 2 * r₂ := by rw [hxC]
      rw [h1] at h2
      linear_combination h2
    have hcoeff_ne : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    have hx2K : x.2 ∈ K := quad_mem_of_closed hK
      (K.add_mem (K.pow_mem ha 2) (K.pow_mem hb 2))
      (K.sub_mem (K.sub_mem (K.mul_mem (K.mul_mem (K.mul_mem (two_mem K) ha) hp) hb)
        (K.mul_mem (K.mul_mem (two_mem K) hb) hc))
        (K.mul_mem (K.mul_mem (two_mem K) (K.pow_mem ha 2)) hqK))
      (K.add_mem (K.pow_mem (K.sub_mem (K.mul_mem ha hp) hc) 2)
        (K.mul_mem (K.pow_mem ha 2) (K.sub_mem (K.pow_mem hqK 2) hr₂)))
      hcoeff_ne hq_eq
    refine ⟨?_, hx2K⟩
    rw [hx1]
    exact K.div_mem (K.sub_mem hc (K.mul_mem hb hx2K)) ha
  · have hx2 : x.2 = (c - a * x.1) / b := by
      rw [eq_div_iff hb0]
      linear_combination hxL
    have hq_eq : (a ^ 2 + b ^ 2) * x.1 ^ 2 +
        (2 * a * b * q - 2 * a * c - 2 * b ^ 2 * p) * x.1 +
        ((b * q - c) ^ 2 + b ^ 2 * (p ^ 2 - r₂)) = 0 := by
      have h1 : b * x.2 = c - a * x.1 := by linear_combination hxL
      have h2 : b ^ 2 * (p - x.1) ^ 2 + (b * q - b * x.2) ^ 2 = b ^ 2 * r₂ := by
        calc b ^ 2 * (p - x.1) ^ 2 + (b * q - b * x.2) ^ 2
            = b ^ 2 * ((p - x.1) ^ 2 + (q - x.2) ^ 2) := by ring
          _ = b ^ 2 * r₂ := by rw [hxC]
      rw [h1] at h2
      linear_combination h2
    have hcoeff_ne : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    have hx1K : x.1 ∈ K := quad_mem_of_closed hK
      (K.add_mem (K.pow_mem ha 2) (K.pow_mem hb 2))
      (K.sub_mem (K.sub_mem (K.mul_mem (K.mul_mem (K.mul_mem (two_mem K) ha) hb) hqK)
        (K.mul_mem (K.mul_mem (two_mem K) ha) hc))
        (K.mul_mem (K.mul_mem (two_mem K) (K.pow_mem hb 2)) hp))
      (K.add_mem (K.pow_mem (K.sub_mem (K.mul_mem hb hqK) hc) 2)
        (K.mul_mem (K.pow_mem hb 2) (K.sub_mem (K.pow_mem hp 2) hr₂)))
      hcoeff_ne hq_eq
    refine ⟨hx1K, ?_⟩
    rw [hx2]
    exact K.div_mem (K.sub_mem hc (K.mul_mem ha hx1K)) hb

lemma lineThrough_eq_set {x y : Point} (hxy : x ≠ y) :
    let a := -(y.2 - x.2)
    let b := y.1 - x.1
    let c := a * x.1 + b * x.2
    (a ≠ 0 ∨ b ≠ 0) ∧ lineThrough x y = {z : Point | a * z.1 + b * z.2 = c} := by
  intro a b c
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hxy
    ext <;> linarith [h.1, h.2]
  refine ⟨hab, ?_⟩
  ext z
  simp only [lineThrough, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, hz1, hz2⟩
    dsimp only [a, b, c]
    rw [hz1, hz2]
    ring
  · intro hz
    rcases hab with ha | hb
    · refine ⟨(z.2 - x.2) / (y.2 - x.2), ?_, ?_⟩
      · have hyx : y.2 - x.2 ≠ 0 := by intro h0; apply ha; dsimp only [a]; linarith
        dsimp only [a, b, c] at hz
        field_simp [hyx]
        linear_combination -hz
      · have hyx : y.2 - x.2 ≠ 0 := by intro h0; apply ha; dsimp only [a]; linarith
        field_simp [hyx]
        ring
    · refine ⟨(z.1 - x.1) / (y.1 - x.1), ?_, ?_⟩
      · have hyx : y.1 - x.1 ≠ 0 := hb
        field_simp [hyx]
        ring
      · have hyx : y.1 - x.1 ≠ 0 := hb
        dsimp only [a, b, c] at hz
        field_simp [hyx]
        linear_combination hz

lemma intersection_in {K : Subfield ℝ} (hK : IsClosedUnderSpiral K)
    {A B : Set Point} {x : Point} (hA : CurveIn K A) (hB : CurveIn K B)
    (hAB : A ≠ B) (hxA : x ∈ A) (hxB : x ∈ B) : PointIn K x := by
  rcases hA with ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hab₁, rfl⟩ |
      ⟨a₁, b₁, r₁, ha₁, hb₁, hr₁, hr₁0, rfl⟩ | rfl
  · rcases hB with ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hab₂, rfl⟩ |
        ⟨a₂, b₂, r₂, ha₂, hb₂, hr₂, _, rfl⟩ | rfl
    · -- Line ∩ Line
      simp only [Set.mem_ofPred_eq] at hxA hxB
      have hdet : a₁ * b₂ - a₂ * b₁ ≠ 0 := by
        intro hdet0
        apply hAB
        ext z
        simp only [Set.mem_ofPred_eq]
        have h_prop : ∀ (p q r p' q' r' : ℝ), p * q' - p' * q = 0 →
            (p ≠ 0 ∨ q ≠ 0) → p * x.1 + q * x.2 = r → p' * x.1 + q' * x.2 = r' →
            ∀ u v, p * u + q * v = r → p' * u + q' * v = r' := by
          intro p q r p' q' r' hd hpq hpx hp'x u v hpu
          rcases hpq with hp | hq
          · have h1 : p * (p' * u + q' * v - r') = 0 := by
              linear_combination p' * hpu - p' * hpx + p * hp'x + (v - x.2) * hd
            rcases mul_eq_zero.mp h1 with h | h
            · exfalso; exact hp h
            · linarith
          · have h1 : q * (p' * u + q' * v - r') = 0 := by
              linear_combination q' * hpu - q' * hpx + q * hp'x - (u - x.1) * hd
            rcases mul_eq_zero.mp h1 with h | h
            · exfalso; exact hq h
            · linarith
        constructor
        · exact h_prop a₁ b₁ c₁ a₂ b₂ c₂ hdet0 hab₁ hxA hxB z.1 z.2
        · exact h_prop a₂ b₂ c₂ a₁ b₁ c₁ (by linarith) hab₂ hxB hxA z.1 z.2
      have hx1 : x.1 = (c₁ * b₂ - c₂ * b₁) / (a₁ * b₂ - a₂ * b₁) := by
        rw [eq_div_iff hdet]
        linear_combination b₂ * hxA - b₁ * hxB
      have hx2 : x.2 = (a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁) := by
        rw [eq_div_iff hdet]
        linear_combination -a₂ * hxA + a₁ * hxB
      refine ⟨?_, ?_⟩
      · rw [hx1]
        exact K.div_mem (K.sub_mem (K.mul_mem hc₁ hb₂) (K.mul_mem hc₂ hb₁))
          (K.sub_mem (K.mul_mem ha₁ hb₂) (K.mul_mem ha₂ hb₁))
      · rw [hx2]
        exact K.div_mem (K.sub_mem (K.mul_mem ha₁ hc₂) (K.mul_mem ha₂ hc₁))
          (K.sub_mem (K.mul_mem ha₁ hb₂) (K.mul_mem ha₂ hb₁))
    · -- Line ∩ Circle
      simp only [Set.mem_ofPred_eq, circle, squaredDistance] at hxA hxB
      exact line_circle_in hK ha₁ hb₁ hc₁ ha₂ hb₂ hr₂ hab₁ hxA hxB
    · -- Line ∩ Spiral
      rcases hxB with ⟨t, ht0, rfl⟩
      simp only [Set.mem_ofPred_eq, spiralPoint] at hxA
      have htK : t ∈ K := hK.2.2.1 a₁ b₁ c₁ t ha₁ hb₁ hc₁ hab₁ ht0 hxA
      have htrig := hK.2.1 t htK
      exact ⟨K.mul_mem htK htrig.1, K.mul_mem htK htrig.2⟩
  · rcases hB with ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hab₂, rfl⟩ |
        ⟨a₂, b₂, r₂, ha₂, hb₂, hr₂, _, rfl⟩ | rfl
    · -- Circle ∩ Line
      simp only [Set.mem_ofPred_eq, circle, squaredDistance] at hxA hxB
      exact line_circle_in hK ha₂ hb₂ hc₂ ha₁ hb₁ hr₁ hab₂ hxB hxA
    · -- Circle ∩ Circle
      simp only [circle, squaredDistance, Set.mem_ofPred_eq] at hxA hxB
      have hcenter : 2 * (a₂ - a₁) ≠ 0 ∨ 2 * (b₂ - b₁) ≠ 0 := by
        by_contra h
        push Not at h
        have ha : a₁ = a₂ := by linarith [h.1]
        have hb : b₁ = b₂ := by linarith [h.2]
        subst ha; subst hb
        have hr : r₁ = r₂ := by linarith
        subst hr
        exact hAB rfl
      let α := 2 * (a₂ - a₁)
      let β := 2 * (b₂ - b₁)
      let γ := (a₂ ^ 2 + b₂ ^ 2 - r₂) - (a₁ ^ 2 + b₁ ^ 2 - r₁)
      have hαK : α ∈ K := K.mul_mem (two_mem K) (K.sub_mem ha₂ ha₁)
      have hβK : β ∈ K := K.mul_mem (two_mem K) (K.sub_mem hb₂ hb₁)
      have hγK : γ ∈ K := K.sub_mem
        (K.sub_mem (K.add_mem (K.pow_mem ha₂ 2) (K.pow_mem hb₂ 2)) hr₂)
        (K.sub_mem (K.add_mem (K.pow_mem ha₁ 2) (K.pow_mem hb₁ 2)) hr₁)
      have hline : α * x.1 + β * x.2 = γ := by
        dsimp only [α, β, γ]
        linear_combination hxA - hxB
      exact line_circle_in hK hαK hβK hγK ha₁ hb₁ hr₁ hcenter hline hxA
    · -- Circle ∩ Spiral
      rcases hxB with ⟨t, ht0, rfl⟩
      simp only [circle, squaredDistance, Set.mem_ofPred_eq, spiralPoint] at hxA
      let r := Real.sqrt r₁
      have hrK : r ∈ K := hK.1 r₁ hr₁ hr₁0
      have hr0 : 0 ≤ r := Real.sqrt_nonneg r₁
      have hceq : (t * Real.cos t - a₁) ^ 2 + (t * Real.sin t - b₁) ^ 2 = r ^ 2 := by
        rw [Real.sq_sqrt hr₁0]
        linear_combination hxA
      have htK : t ∈ K := hK.2.2.2 a₁ b₁ r t ha₁ hb₁ hrK hr0 ht0 hceq
      have htrig := hK.2.1 t htK
      exact ⟨K.mul_mem htK htrig.1, K.mul_mem htK htrig.2⟩
  · rcases hB with ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hab₂, rfl⟩ |
        ⟨a₂, b₂, r₂, ha₂, hb₂, hr₂, hr₂0, rfl⟩ | rfl
    · -- Spiral ∩ Line
      rcases hxA with ⟨t, ht0, rfl⟩
      simp only [Set.mem_ofPred_eq, spiralPoint] at hxB
      have htK : t ∈ K := hK.2.2.1 a₂ b₂ c₂ t ha₂ hb₂ hc₂ hab₂ ht0 hxB
      have htrig := hK.2.1 t htK
      exact ⟨K.mul_mem htK htrig.1, K.mul_mem htK htrig.2⟩
    · -- Spiral ∩ Circle
      rcases hxA with ⟨t, ht0, rfl⟩
      simp only [circle, squaredDistance, Set.mem_ofPred_eq, spiralPoint] at hxB
      let r := Real.sqrt r₂
      have hrK : r ∈ K := hK.1 r₂ hr₂ hr₂0
      have hr0 : 0 ≤ r := Real.sqrt_nonneg r₂
      have hceq : (t * Real.cos t - a₂) ^ 2 + (t * Real.sin t - b₂) ^ 2 = r ^ 2 := by
        rw [Real.sq_sqrt hr₂0]
        linear_combination hxB
      have htK : t ∈ K := hK.2.2.2 a₂ b₂ r t ha₂ hb₂ hrK hr0 ht0 hceq
      have htrig := hK.2.1 t htK
      exact ⟨K.mul_mem htK htrig.1, K.mul_mem htK htrig.2⟩
    · -- Spiral ∩ Spiral
      exfalso; exact hAB rfl

lemma knownPoint_in {K : Subfield ℝ} (hK : IsClosedUnderSpiral K) :
    ∀ {x : Point}, KnownPoint x → PointIn K x := by
  intro x hx
  refine KnownPoint.rec
    (motive_1 := fun x _ => PointIn K x)
    (motive_2 := fun C _ => CurveIn K C)
    (origin := ⟨K.zero_mem, K.zero_mem⟩)
    (unit := ⟨K.one_mem, K.zero_mem⟩)
    (intersection := fun _ _ hAB hxA hxB ihA ihB => intersection_in hK ihA ihB hAB hxA hxB)
    (line := fun _ _ hxy ihx ihy => by
      obtain ⟨hab, hline⟩ := lineThrough_eq_set hxy
      left
      refine ⟨-(_ - _), _ - _, _, K.neg_mem (K.sub_mem ihy.2 ihx.2), K.sub_mem ihy.1 ihx.1, ?_,
        hab, hline⟩
      exact K.add_mem (K.mul_mem (K.neg_mem (K.sub_mem ihy.2 ihx.2)) ihx.1)
        (K.mul_mem (K.sub_mem ihy.1 ihx.1) ihx.2))
    (compass := fun _ _ _ ihx ihu ihv => by
      right; left
      refine ⟨_, _, squaredDistance _ _, ihx.1, ihx.2, ?_,
        add_nonneg (sq_nonneg _) (sq_nonneg _), rfl⟩
      exact K.add_mem (K.pow_mem (K.sub_mem ihu.1 ihv.1) 2)
        (K.pow_mem (K.sub_mem ihu.2 ihv.2) 2))
    (archimedean := Or.inr (Or.inr rfl))
    (tangent := fun {t} ht _ ihsp => by
      have ht2 : t ^ 2 ∈ K := by
        have hsq : t ^ 2 = (spiralPoint t).1 ^ 2 + (spiralPoint t).2 ^ 2 := by
          simp only [spiralPoint]
          calc t ^ 2 = t ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by
                rw [Real.cos_sq_add_sin_sq, mul_one]
            _ = (t * Real.cos t) ^ 2 + (t * Real.sin t) ^ 2 := by ring
        rw [hsq]
        exact K.add_mem (K.pow_mem ihsp.1 2) (K.pow_mem ihsp.2 2)
      have htK : t ∈ K := by
        have hs := hK.1 (t ^ 2) ht2 (sq_nonneg t)
        rwa [Real.sqrt_sq ht] at hs
      have htrig := hK.2.1 t htK
      have hvel : PointIn K (spiralPoint t + spiralVelocity t) := by
        refine ⟨?_, ?_⟩
        · exact K.add_mem ihsp.1 (K.sub_mem htrig.1 (K.mul_mem htK htrig.2))
        · exact K.add_mem ihsp.2 (K.add_mem htrig.2 (K.mul_mem htK htrig.1))
      have hne : spiralPoint t ≠ spiralPoint t + spiralVelocity t := by
        intro heq
        have hv0 : spiralVelocity t = 0 := by
          have := congr_arg (fun p => p - spiralPoint t) heq
          simpa using this.symm
        have hlen : (spiralVelocity t).1 ^ 2 + (spiralVelocity t).2 ^ 2 = 1 + t ^ 2 := by
          simp only [spiralVelocity]
          calc (Real.cos t - t * Real.sin t) ^ 2 + (Real.sin t + t * Real.cos t) ^ 2
              = (Real.cos t ^ 2 + Real.sin t ^ 2) + t ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
            _ = 1 + t ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring
        rw [hv0] at hlen
        simp only [Prod.fst_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Prod.snd_zero, add_zero] at hlen
        nlinarith [sq_nonneg t]
      obtain ⟨hab, hline⟩ := lineThrough_eq_set hne
      left
      refine ⟨-(_ - _), _ - _, _, K.neg_mem (K.sub_mem hvel.2 ihsp.2), K.sub_mem hvel.1 ihsp.1, ?_,
        hab, hline⟩
      exact K.add_mem (K.mul_mem (K.neg_mem (K.sub_mem hvel.2 ihsp.2)) ihsp.1)
        (K.mul_mem (K.sub_mem hvel.1 ihsp.1) ihsp.2))
    hx

lemma forward_dir {r : ℝ} (hr : IsConstructibleLength r) :
    ∀ K : Subfield ℝ, IsClosedUnderSpiral K → r ∈ K := by
  intro K hK
  rcases hr with ⟨x, y, hx, hy, hdist⟩
  have hxK := knownPoint_in hK hx
  have hyK := knownPoint_in hK hy
  have hdK : r ^ 2 ∈ K := by
    rw [← hdist]
    exact K.add_mem (K.pow_mem (K.sub_mem hxK.1 hyK.1) 2)
      (K.pow_mem (K.sub_mem hxK.2 hyK.2) 2)
  exact sq_mem_of_closed hK hdK

end Forward

section Backward

lemma line_ne_circle {u v c : Point} (huv : u ≠ v) (r₂ : ℝ) :
    lineThrough u v ≠ circle c r₂ := by
  intro h
  have h0 : u ∈ lineThrough u v := ⟨0, by simp⟩
  have h1 : v ∈ lineThrough u v := ⟨1, by simp⟩
  let w : Point := (u.1 + 2 * (v.1 - u.1), u.2 + 2 * (v.2 - u.2))
  have h2 : w ∈ lineThrough u v := ⟨2, rfl, rfl⟩
  rw [h] at h0 h1 h2
  simp only [circle, squaredDistance, Set.mem_ofPred_eq, w] at h0 h1 h2
  have hsq : squaredDistance u v = 0 := by
    unfold squaredDistance
    linear_combination (h0 - 2 * h1 + h2) / 2
  unfold squaredDistance at hsq
  have h10 : u.1 - v.1 = 0 := by nlinarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2 - v.2)]
  have h20 : u.2 - v.2 = 0 := by nlinarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2 - v.2)]
  apply huv
  ext <;> linarith

lemma circle_ne_of_center_ne {p q : Point} (hpq : p ≠ q) {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (r₂ : ℝ) :
    circle p r₁ ≠ circle q r₂ := by
  intro h
  by_cases hr10 : r₁ = 0
  · subst hr10
    have hp : p ∈ circle p 0 := by simp [circle, squaredDistance]
    rw [h] at hp
    simp only [circle, squaredDistance, Set.mem_ofPred_eq] at hp
    have hr2_pos : 0 < r₂ := by
      rw [← hp]
      by_contra hle
      push Not at hle
      have h1 : q.1 - p.1 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
      have h2 : q.2 - p.2 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
      exact hpq (Prod.ext (by linarith) (by linarith))
    let z₁ : Point := (q.1 + Real.sqrt r₂, q.2)
    let z₂ : Point := (q.1 - Real.sqrt r₂, q.2)
    have hz₁ : z₁ ∈ circle q r₂ := by
      simp [z₁, circle, squaredDistance, Real.sq_sqrt hr2_pos.le]
    have hz₂ : z₂ ∈ circle q r₂ := by
      simp [z₂, circle, squaredDistance, Real.sq_sqrt hr2_pos.le]
    rw [← h] at hz₁ hz₂
    simp only [circle, squaredDistance, Set.mem_ofPred_eq, z₁, z₂] at hz₁ hz₂
    have hs1 : p.1 - (q.1 + Real.sqrt r₂) = 0 := by
      nlinarith [sq_nonneg (p.1 - (q.1 + Real.sqrt r₂)), sq_nonneg (p.2 - q.2)]
    have hs2 : p.1 - (q.1 - Real.sqrt r₂) = 0 := by
      nlinarith [sq_nonneg (p.1 - (q.1 - Real.sqrt r₂)), sq_nonneg (p.2 - q.2)]
    have hs0 : Real.sqrt r₂ = 0 := by linarith
    have : Real.sqrt r₂ > 0 := Real.sqrt_pos.mpr hr2_pos
    linarith
  · have hr1_pos : 0 < r₁ := lt_of_le_of_ne hr₁ (Ne.symm hr10)
    let s := Real.sqrt r₁
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hr1_pos
    have hs2 : s ^ 2 = r₁ := Real.sq_sqrt hr₁
    have hx1 : (p.1 + s, p.2) ∈ circle p r₁ := by simp [circle, squaredDistance, hs2]
    have hx2 : (p.1 - s, p.2) ∈ circle p r₁ := by simp [circle, squaredDistance, hs2]
    have hy1 : (p.1, p.2 + s) ∈ circle p r₁ := by simp [circle, squaredDistance, hs2]
    have hy2 : (p.1, p.2 - s) ∈ circle p r₁ := by simp [circle, squaredDistance, hs2]
    rw [h] at hx1 hx2 hy1 hy2
    simp only [circle, squaredDistance, Set.mem_ofPred_eq] at hx1 hx2 hy1 hy2
    have hpx : 4 * s * (p.1 - q.1) = 0 := by linear_combination hx1 - hx2
    have hpy : 4 * s * (p.2 - q.2) = 0 := by linear_combination hy1 - hy2
    have hx_eq : p.1 = q.1 := by
      rcases mul_eq_zero.mp hpx with h4s | hdx
      · exfalso; linarith
      · linarith
    have hy_eq : p.2 = q.2 := by
      rcases mul_eq_zero.mp hpy with h4s | hdy
      · exfalso; linarith
      · linarith
    exact hpq (Prod.ext hx_eq hy_eq)

lemma circle_ne_spiral (a b r₂ : ℝ) : circle (a, b) r₂ ≠ spiral := by
  intro h
  let M := |a| + Real.sqrt (max r₂ 0) + 1
  let k : ℕ := Nat.ceil M + 1
  let T : ℝ := (k : ℝ) * (2 * Real.pi)
  have hT_nonneg : 0 ≤ T := by positivity
  have hcos : Real.cos T = 1 := by
    dsimp only [T]
    exact Real.cos_nat_mul_two_pi k
  have hsin : Real.sin T = 0 := by
    have hsc := Real.sin_sq_add_cos_sq T
    rw [hcos, one_pow] at hsc
    nlinarith
  have hmem : (T, 0) ∈ spiral := by
    refine ⟨T, hT_nonneg, ?_⟩
    simp [spiralPoint, hcos, hsin]
  rw [← h] at hmem
  simp only [circle, squaredDistance, Set.mem_ofPred_eq] at hmem
  have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hk_ge : M ≤ (k : ℝ) := by
    have : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have : (Nat.ceil M : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.le_succ (Nat.ceil M)
    linarith
  have hM_pos : 0 ≤ M := by positivity
  have hT_ge : M ≤ T := by
    dsimp only [T]
    nlinarith
  have hTa : Real.sqrt (max r₂ 0) + 1 ≤ T - a := by
    have ha : a ≤ |a| := le_abs_self a
    dsimp only [M] at hT_ge
    linarith
  have hsq_gt : max r₂ 0 < (T - a) ^ 2 := by
    have h1 : 0 ≤ Real.sqrt (max r₂ 0) := Real.sqrt_nonneg _
    have h2 : (Real.sqrt (max r₂ 0) + 1) ^ 2 ≤ (T - a) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hTa 2
    have h3 : max r₂ 0 < (Real.sqrt (max r₂ 0) + 1) ^ 2 := by
      have : Real.sqrt (max r₂ 0) ^ 2 = max r₂ 0 := Real.sq_sqrt (le_max_right r₂ 0)
      nlinarith
    linarith
  have hle : (T - a) ^ 2 ≤ r₂ := by
    have : 0 ≤ (b - 0) ^ 2 := sq_nonneg _
    linarith [hmem]
  have : r₂ ≤ max r₂ 0 := le_max_left r₂ 0
  linarith

lemma constructible_iff_known (r : ℝ) :
    IsConstructibleLength r ↔ KnownPoint (r, 0) := by
  constructor
  · rintro ⟨x, y, hx, hy, hdist⟩
    have hc : KnownCurve (circle (0, 0) (squaredDistance x y)) :=
      KnownCurve.compass KnownPoint.origin hx hy
    have hmem_c : (r, 0) ∈ circle (0, 0) (squaredDistance x y) := by
      simp [circle, squaredDistance]
      exact hdist.symm
    have hmem_l : (r, 0) ∈ lineThrough (0, 0) (1, 0) := by
      rw [Xaxis_eq]; rfl
    exact KnownPoint.intersection Xaxis_known hc
      (line_ne_circle (by intro h; have := congr_arg Prod.fst h; norm_num at this) _) hmem_l hmem_c
  · intro hr
    refine ⟨(0, 0), (r, 0), KnownPoint.origin, hr, ?_⟩
    simp [squaredDistance]

lemma known_add {a b : ℝ} (ha : KnownPoint (a, 0)) (hb : KnownPoint (b, 0)) :
    KnownPoint (a + b, 0) := by
  have hc : KnownCurve (circle (a, 0) (squaredDistance (0, 0) (b, 0))) :=
    KnownCurve.compass ha KnownPoint.origin hb
  have hmem_c : (a + b, 0) ∈ circle (a, 0) (squaredDistance (0, 0) (b, 0)) := by
    simp [circle, squaredDistance]
  have hmem_l : (a + b, 0) ∈ lineThrough (0, 0) (1, 0) := by
    rw [Xaxis_eq]; rfl
  exact KnownPoint.intersection Xaxis_known hc
    (line_ne_circle (by intro h; have := congr_arg Prod.fst h; norm_num at this) _) hmem_l hmem_c

lemma known_sub {a b : ℝ} (ha : KnownPoint (a, 0)) (hb : KnownPoint (b, 0)) :
    KnownPoint (a - b, 0) := by
  have hc : KnownCurve (circle (a, 0) (squaredDistance (0, 0) (b, 0))) :=
    KnownCurve.compass ha KnownPoint.origin hb
  have hmem_c : (a - b, 0) ∈ circle (a, 0) (squaredDistance (0, 0) (b, 0)) := by
    simp [circle, squaredDistance]
  have hmem_l : (a - b, 0) ∈ lineThrough (0, 0) (1, 0) := by
    rw [Xaxis_eq]; rfl
  exact KnownPoint.intersection Xaxis_known hc
    (line_ne_circle (by intro h; have := congr_arg Prod.fst h; norm_num at this) _) hmem_l hmem_c

lemma known_neg {a : ℝ} (ha : KnownPoint (a, 0)) : KnownPoint (-a, 0) := by
  simpa using known_sub KnownPoint.origin ha

lemma known_neg_one : KnownPoint (-1, 0) := by
  simpa using known_neg KnownPoint.unit

lemma known_sqrt3 : KnownPoint (0, Real.sqrt 3) ∧ KnownPoint (0, -Real.sqrt 3) := by
  have hc1 : KnownCurve (circle (-1, 0) (squaredDistance (-1, 0) (1, 0))) :=
    KnownCurve.compass known_neg_one known_neg_one KnownPoint.unit
  have hc2 : KnownCurve (circle (1, 0) (squaredDistance (-1, 0) (1, 0))) :=
    KnownCurve.compass KnownPoint.unit known_neg_one KnownPoint.unit
  have hne : circle (-1, 0) (squaredDistance (-1, 0) (1, 0)) ≠
      circle (1, 0) (squaredDistance (-1, 0) (1, 0)) :=
    circle_ne_of_center_ne (by intro h; have := congr_arg Prod.fst h; norm_num at this)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) _
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · refine KnownPoint.intersection hc1 hc2 hne ?_ ?_ <;>
      · simp [circle, squaredDistance]; linarith
  · refine KnownPoint.intersection hc1 hc2 hne ?_ ?_ <;>
      · simp [circle, squaredDistance]; linarith

lemma Yaxis_eq : lineThrough (0, Real.sqrt 3) (0, -Real.sqrt 3) = {z : Point | z.1 = 0} := by
  ext z
  simp only [lineThrough, Set.mem_ofPred_eq, sub_zero, mul_zero, zero_add]
  constructor
  · rintro ⟨_, hz1, _⟩; exact hz1
  · intro hz1
    refine ⟨(z.2 - Real.sqrt 3) / (-Real.sqrt 3 - Real.sqrt 3), hz1, ?_⟩
    have h2 : -Real.sqrt 3 - Real.sqrt 3 ≠ 0 := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    field_simp [h2]
    ring

lemma Yaxis_known : KnownCurve (lineThrough (0, Real.sqrt 3) (0, -Real.sqrt 3)) := by
  have hne : ((0, Real.sqrt 3) : Point) ≠ (0, -Real.sqrt 3) := by
    intro h
    have h2 := congr_arg Prod.snd h
    dsimp at h2
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact KnownCurve.line known_sqrt3.1 known_sqrt3.2 hne

lemma known_zero_one : KnownPoint (0, 1) := by
  have hc : KnownCurve (circle (0, 0) (squaredDistance (0, 0) (1, 0))) :=
    KnownCurve.compass KnownPoint.origin KnownPoint.origin KnownPoint.unit
  have hne : lineThrough (0, Real.sqrt 3) (0, -Real.sqrt 3) ≠
      circle (0, 0) (squaredDistance (0, 0) (1, 0)) := by
    apply line_ne_circle
    intro h
    have h2 := congr_arg Prod.snd h
    dsimp at h2
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hmem_l : (0, 1) ∈ lineThrough (0, Real.sqrt 3) (0, -Real.sqrt 3) := by
    rw [Yaxis_eq]; rfl
  have hmem_c : (0, 1) ∈ circle (0, 0) (squaredDistance (0, 0) (1, 0)) := by
    simp [circle, squaredDistance]
  exact KnownPoint.intersection Yaxis_known hc hne hmem_l hmem_c

lemma known_point_iff {a b : ℝ} :
    KnownPoint (a, b) ↔ KnownPoint (a, 0) ∧ KnownPoint (b, 0) := by
  constructor
  · intro hab
    have h0 : KnownCurve (circle (0, 0) (squaredDistance (0, 0) (a, b))) :=
      KnownCurve.compass KnownPoint.origin KnownPoint.origin hab
    have h1 : KnownCurve (circle (1, 0) (squaredDistance (1, 0) (a, b))) :=
      KnownCurve.compass KnownPoint.unit KnownPoint.unit hab
    have hrefl_x : KnownPoint (a, -b) := by
      refine KnownPoint.intersection h0 h1
        (circle_ne_of_center_ne (by intro h; have := congr_arg Prod.fst h; norm_num at this)
          (add_nonneg (sq_nonneg _) (sq_nonneg _)) _) ?_ ?_
      · simp [circle, squaredDistance]
      · simp [circle, squaredDistance]
    have ha : KnownPoint (a, 0) := by
      by_cases hb0 : b = 0
      · subst hb0; exact hab
      · have hne : (a, b) ≠ (a, -b) := by
          intro h
          have h2 := congr_arg Prod.snd h
          dsimp at h2
          exact hb0 (by linarith)
        have hl : KnownCurve (lineThrough (a, b) (a, -b)) := KnownCurve.line hab hrefl_x hne
        have hneq : lineThrough (a, b) (a, -b) ≠ lineThrough (0, 0) (1, 0) := by
          intro h
          have hmem : (a, b) ∈ lineThrough (a, b) (a, -b) := ⟨0, by simp⟩
          rw [h, Xaxis_eq] at hmem
          exact hb0 hmem
        have hmem1 : (a, 0) ∈ lineThrough (a, b) (a, -b) := by
          refine ⟨1 / 2, by simp, by ring⟩
        have hmem2 : (a, 0) ∈ lineThrough (0, 0) (1, 0) := by
          rw [Xaxis_eq]; rfl
        exact KnownPoint.intersection hl Xaxis_known hneq hmem1 hmem2
    have h0' : KnownCurve (circle (0, 0) (squaredDistance (0, 0) (a, b))) := h0
    have h1' : KnownCurve (circle (0, 1) (squaredDistance (0, 1) (a, b))) :=
      KnownCurve.compass known_zero_one known_zero_one hab
    have hrefl_y : KnownPoint (-a, b) := by
      refine KnownPoint.intersection h0' h1'
        (circle_ne_of_center_ne (by intro h; have := congr_arg Prod.snd h; norm_num at this)
          (add_nonneg (sq_nonneg _) (sq_nonneg _)) _) ?_ ?_
      · simp [circle, squaredDistance]
      · simp [circle, squaredDistance]
    have h0b : KnownPoint (0, b) := by
      by_cases ha0 : a = 0
      · subst ha0; exact hab
      · have hne : (a, b) ≠ (-a, b) := by
          intro h
          have h1 := congr_arg Prod.fst h
          dsimp at h1
          exact ha0 (by linarith)
        have hl : KnownCurve (lineThrough (a, b) (-a, b)) := KnownCurve.line hab hrefl_y hne
        have hneq : lineThrough (a, b) (-a, b) ≠ lineThrough (0, Real.sqrt 3) (0, -Real.sqrt 3) := by
          intro h
          have hmem : (a, b) ∈ lineThrough (a, b) (-a, b) := ⟨0, by simp⟩
          rw [h, Yaxis_eq] at hmem
          exact ha0 hmem
        have hmem1 : (0, b) ∈ lineThrough (a, b) (-a, b) := by
          refine ⟨1 / 2, by ring, by simp⟩
        have hmem2 : (0, b) ∈ lineThrough (0, Real.sqrt 3) (0, -Real.sqrt 3) := by
          rw [Yaxis_eq]; rfl
        exact KnownPoint.intersection hl Yaxis_known hneq hmem1 hmem2
    have hb : KnownPoint (b, 0) := by
      have hc : KnownCurve (circle (0, 0) (squaredDistance (0, 0) (0, b))) :=
        KnownCurve.compass KnownPoint.origin KnownPoint.origin h0b
      have hmem1 : (b, 0) ∈ lineThrough (0, 0) (1, 0) := by
        rw [Xaxis_eq]; rfl
      have hmem2 : (b, 0) ∈ circle (0, 0) (squaredDistance (0, 0) (0, b)) := by
        simp [circle, squaredDistance]
      exact KnownPoint.intersection Xaxis_known hc
        (line_ne_circle (by intro h; have := congr_arg Prod.fst h; norm_num at this) _) hmem1 hmem2
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    have ha_m : KnownPoint (a - 1, 0) := known_sub ha KnownPoint.unit
    have ha_p : KnownPoint (a + 1, 0) := known_add ha KnownPoint.unit
    have hc1 : KnownCurve (circle (a - 1, 0) (squaredDistance (-1, 0) (1, 0))) :=
      KnownCurve.compass ha_m known_neg_one KnownPoint.unit
    have hc2 : KnownCurve (circle (a + 1, 0) (squaredDistance (-1, 0) (1, 0))) :=
      KnownCurve.compass ha_p known_neg_one KnownPoint.unit
    have hne_c : circle (a - 1, 0) (squaredDistance (-1, 0) (1, 0)) ≠
        circle (a + 1, 0) (squaredDistance (-1, 0) (1, 0)) := by
      apply circle_ne_of_center_ne
      · intro h; have h1 := congr_arg Prod.fst h; dsimp at h1; linarith
      · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h_a_s3 : KnownPoint (a, Real.sqrt 3) := by
      refine KnownPoint.intersection hc1 hc2 hne_c ?_ ?_ <;>
        · simp [circle, squaredDistance]; linarith
    have h_a_ns3 : KnownPoint (a, -Real.sqrt 3) := by
      refine KnownPoint.intersection hc1 hc2 hne_c ?_ ?_ <;>
        · simp [circle, squaredDistance]; linarith
    have hne_v : (a, Real.sqrt 3) ≠ (a, -Real.sqrt 3) := by
      intro h; have h2 := congr_arg Prod.snd h; dsimp at h2
      have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hvert : KnownCurve (lineThrough (a, Real.sqrt 3) (a, -Real.sqrt 3)) :=
      KnownCurve.line h_a_s3 h_a_ns3 hne_v
    have hvert_eq : lineThrough (a, Real.sqrt 3) (a, -Real.sqrt 3) = {z : Point | z.1 = a} := by
      ext z
      simp only [lineThrough, Set.mem_ofPred_eq, sub_self, mul_zero, add_zero]
      constructor
      · rintro ⟨_, hz1, _⟩; exact hz1
      · intro hz1
        refine ⟨(z.2 - Real.sqrt 3) / (-Real.sqrt 3 - Real.sqrt 3), hz1, ?_⟩
        have h2 : -Real.sqrt 3 - Real.sqrt 3 ≠ 0 := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
        field_simp [h2]; ring
    have h0b : KnownPoint (0, b) := by
      have hcb : KnownCurve (circle (0, 0) (squaredDistance (0, 0) (b, 0))) :=
        KnownCurve.compass KnownPoint.origin KnownPoint.origin hb
      have hne_y : lineThrough (0, Real.sqrt 3) (0, -Real.sqrt 3) ≠
          circle (0, 0) (squaredDistance (0, 0) (b, 0)) := by
        apply line_ne_circle
        intro h; have h2 := congr_arg Prod.snd h; dsimp at h2
        have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        linarith
      refine KnownPoint.intersection Yaxis_known hcb hne_y ?_ ?_
      · rw [Yaxis_eq]; rfl
      · simp [circle, squaredDistance]
    have hcb1 : KnownCurve (circle (0, b) (squaredDistance (0, 0) (1, 0))) :=
      KnownCurve.compass h0b KnownPoint.origin KnownPoint.unit
    have hne_y1 : lineThrough (0, Real.sqrt 3) (0, -Real.sqrt 3) ≠
        circle (0, b) (squaredDistance (0, 0) (1, 0)) := by
      apply line_ne_circle
      intro h; have h2 := congr_arg Prod.snd h; dsimp at h2
      have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hb_p : KnownPoint (0, b + 1) := by
      refine KnownPoint.intersection Yaxis_known hcb1 hne_y1 ?_ ?_
      · rw [Yaxis_eq]; rfl
      · simp [circle, squaredDistance]
    have hb_m : KnownPoint (0, b - 1) := by
      refine KnownPoint.intersection Yaxis_known hcb1 hne_y1 ?_ ?_
      · rw [Yaxis_eq]; rfl
      · simp [circle, squaredDistance]
    have hc3 : KnownCurve (circle (0, b - 1) (squaredDistance (-1, 0) (1, 0))) :=
      KnownCurve.compass hb_m known_neg_one KnownPoint.unit
    have hc4 : KnownCurve (circle (0, b + 1) (squaredDistance (-1, 0) (1, 0))) :=
      KnownCurve.compass hb_p known_neg_one KnownPoint.unit
    have hne_c2 : circle (0, b - 1) (squaredDistance (-1, 0) (1, 0)) ≠
        circle (0, b + 1) (squaredDistance (-1, 0) (1, 0)) := by
      apply circle_ne_of_center_ne
      · intro h; have h2 := congr_arg Prod.snd h; dsimp at h2; linarith
      · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    have h_s3_b : KnownPoint (Real.sqrt 3, b) := by
      refine KnownPoint.intersection hc3 hc4 hne_c2 ?_ ?_ <;>
        · simp [circle, squaredDistance]; linarith
    have h_ns3_b : KnownPoint (-Real.sqrt 3, b) := by
      refine KnownPoint.intersection hc3 hc4 hne_c2 ?_ ?_ <;>
        · simp [circle, squaredDistance]; linarith
    have hne_h : (Real.sqrt 3, b) ≠ (-Real.sqrt 3, b) := by
      intro h; have h1 := congr_arg Prod.fst h; dsimp at h1
      have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hhoriz : KnownCurve (lineThrough (Real.sqrt 3, b) (-Real.sqrt 3, b)) :=
      KnownCurve.line h_s3_b h_ns3_b hne_h
    have hhoriz_eq : lineThrough (Real.sqrt 3, b) (-Real.sqrt 3, b) = {z : Point | z.2 = b} := by
      ext z
      simp only [lineThrough, Set.mem_ofPred_eq, sub_self, mul_zero, add_zero]
      constructor
      · rintro ⟨_, _, hz2⟩; exact hz2
      · intro hz2
        refine ⟨(z.1 - Real.sqrt 3) / (-Real.sqrt 3 - Real.sqrt 3), ?_, hz2⟩
        have h2 : -Real.sqrt 3 - Real.sqrt 3 ≠ 0 := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
        field_simp [h2]; ring
    have hneq_vh : lineThrough (a, Real.sqrt 3) (a, -Real.sqrt 3) ≠
        lineThrough (Real.sqrt 3, b) (-Real.sqrt 3, b) := by
      intro h
      have hmem : (a, b + 1) ∈ lineThrough (a, Real.sqrt 3) (a, -Real.sqrt 3) := by
        rw [hvert_eq]; rfl
      rw [h, hhoriz_eq] at hmem
      simp only [Set.mem_ofPred_eq] at hmem
      linarith
    refine KnownPoint.intersection hvert hhoriz hneq_vh ?_ ?_
    · rw [hvert_eq]; rfl
    · rw [hhoriz_eq]; rfl

lemma known_mul {a b : ℝ} (ha : KnownPoint (a, 0)) (hb : KnownPoint (b, 0)) :
    KnownPoint (a * b, 0) := by
  by_cases hb0 : b = 0
  · subst hb0; simpa using KnownPoint.origin
  · have h1a : KnownPoint (1, a) := known_point_iff.mpr ⟨KnownPoint.unit, ha⟩
    have hb0p : KnownPoint (b, 0) := hb
    have hb1 : KnownPoint (b, 1) := known_point_iff.mpr ⟨hb, KnownPoint.unit⟩
    have hl1 : KnownCurve (lineThrough (0, 0) (1, a)) :=
      KnownCurve.line KnownPoint.origin h1a (by intro h; have := congr_arg Prod.fst h; norm_num at this)
    have hl2 : KnownCurve (lineThrough (b, 0) (b, 1)) :=
      KnownCurve.line hb0p hb1 (by intro h; have := congr_arg Prod.snd h; norm_num at this)
    have hneq : lineThrough (0, 0) (1, a) ≠ lineThrough (b, 0) (b, 1) := by
      intro h
      have hmem : (0, 0) ∈ lineThrough (0, 0) (1, a) := ⟨0, by simp⟩
      rw [h] at hmem
      rcases hmem with ⟨_, ht1, _⟩
      simp at ht1
      exact hb0 ht1.symm
    have hmem1 : (b, a * b) ∈ lineThrough (0, 0) (1, a) := by
      refine ⟨b, by simp, by simp [mul_comm]⟩
    have hmem2 : (b, a * b) ∈ lineThrough (b, 0) (b, 1) := by
      refine ⟨a * b, by simp, by simp⟩
    have hpt : KnownPoint (b, a * b) := KnownPoint.intersection hl1 hl2 hneq hmem1 hmem2
    exact (known_point_iff.mp hpt).2

lemma known_inv {a : ℝ} (ha : KnownPoint (a, 0)) : KnownPoint (a⁻¹, 0) := by
  by_cases ha0 : a = 0
  · subst ha0; simpa using KnownPoint.origin
  · have ha1 : KnownPoint (a, 1) := known_point_iff.mpr ⟨ha, KnownPoint.unit⟩
    have h11 : KnownPoint (1, 1) := known_point_iff.mpr ⟨KnownPoint.unit, KnownPoint.unit⟩
    have hl1 : KnownCurve (lineThrough (0, 0) (a, 1)) :=
      KnownCurve.line KnownPoint.origin ha1 (by intro h; have := congr_arg Prod.snd h; norm_num at this)
    have hl2 : KnownCurve (lineThrough (1, 0) (1, 1)) :=
      KnownCurve.line KnownPoint.unit h11 (by intro h; have := congr_arg Prod.snd h; norm_num at this)
    have hneq : lineThrough (0, 0) (a, 1) ≠ lineThrough (1, 0) (1, 1) := by
      intro h
      have hmem : (0, 0) ∈ lineThrough (0, 0) (a, 1) := ⟨0, by simp⟩
      rw [h] at hmem
      rcases hmem with ⟨_, ht1, _⟩
      simp at ht1
    have hmem1 : (1, a⁻¹) ∈ lineThrough (0, 0) (a, 1) := by
      refine ⟨a⁻¹, ?_, by simp⟩
      simp [inv_mul_cancel₀ ha0]
    have hmem2 : (1, a⁻¹) ∈ lineThrough (1, 0) (1, 1) := by
      refine ⟨a⁻¹, by simp, by simp⟩
    have hpt : KnownPoint (1, a⁻¹) := KnownPoint.intersection hl1 hl2 hneq hmem1 hmem2
    exact (known_point_iff.mp hpt).2

noncomputable def K₀ : Subfield ℝ where
  carrier := {x : ℝ | KnownPoint (x, 0)}
  zero_mem' := KnownPoint.origin
  one_mem' := KnownPoint.unit
  add_mem' := fun ha hb => known_add ha hb
  neg_mem' := fun ha => known_neg ha
  mul_mem' := fun ha hb => known_mul ha hb
  inv_mem' := fun {_} ha => known_inv ha

lemma K₀_sqrt {r : ℝ} (hr : r ∈ K₀) (hr0 : 0 ≤ r) : Real.sqrt r ∈ K₀ := by
  change KnownPoint (r, 0) at hr
  have h2 : KnownPoint (2, 0) := by
    simpa [one_add_one_eq_two] using known_add KnownPoint.unit KnownPoint.unit
  have h2inv : KnownPoint ((2 : ℝ)⁻¹, 0) := known_inv h2
  have hc_x : KnownPoint ((r - 1) / 2, 0) := by
    rw [div_eq_mul_inv]
    exact known_mul (known_sub hr KnownPoint.unit) h2inv
  have hr_p : KnownPoint ((r + 1) / 2, 0) := by
    rw [div_eq_mul_inv]
    exact known_mul (known_add hr KnownPoint.unit) h2inv
  have hcirc : KnownCurve (circle ((r - 1) / 2, 0) (squaredDistance (0, 0) ((r + 1) / 2, 0))) :=
    KnownCurve.compass hc_x KnownPoint.origin hr_p
  have hne : lineThrough (0, Real.sqrt 3) (0, -Real.sqrt 3) ≠
      circle ((r - 1) / 2, 0) (squaredDistance (0, 0) ((r + 1) / 2, 0)) := by
    apply line_ne_circle
    intro h; have h2 := congr_arg Prod.snd h; dsimp at h2
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hmem_c : (0, Real.sqrt r) ∈
      circle ((r - 1) / 2, 0) (squaredDistance (0, 0) ((r + 1) / 2, 0)) := by
    simp only [circle, squaredDistance, Set.mem_ofPred_eq, zero_sub, neg_sq]
    rw [Real.sq_sqrt hr0]
    ring
  have hmem_l : (0, Real.sqrt r) ∈ lineThrough (0, Real.sqrt 3) (0, -Real.sqrt 3) := by
    rw [Yaxis_eq]; rfl
  have hpt : KnownPoint (0, Real.sqrt r) :=
    KnownPoint.intersection Yaxis_known hcirc hne hmem_l hmem_c
  exact (known_point_iff.mp hpt).2

lemma K₀_trig {t : ℝ} (ht : t ∈ K₀) : Real.cos t ∈ K₀ ∧ Real.sin t ∈ K₀ := by
  have hpos : ∀ s : ℝ, 0 < s → s ∈ K₀ → Real.cos s ∈ K₀ ∧ Real.sin s ∈ K₀ := by
    intro s hspos hsK
    change KnownPoint (s, 0) at hsK
    have hcirc : KnownCurve (circle (0, 0) (squaredDistance (0, 0) (s, 0))) :=
      KnownCurve.compass KnownPoint.origin KnownPoint.origin hsK
    have hmem_c : spiralPoint s ∈ circle (0, 0) (squaredDistance (0, 0) (s, 0)) := by
      simp only [circle, squaredDistance, spiralPoint, Set.mem_ofPred_eq]
      calc (0 - s * Real.cos s) ^ 2 + (0 - s * Real.sin s) ^ 2
          = s ^ 2 * (Real.cos s ^ 2 + Real.sin s ^ 2) := by ring
        _ = (0 - s) ^ 2 + (0 - 0) ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring
    have hmem_s : spiralPoint s ∈ spiral := ⟨s, hspos.le, rfl⟩
    have hpt : KnownPoint (spiralPoint s) :=
      KnownPoint.intersection hcirc KnownCurve.archimedean (circle_ne_spiral 0 0 _) hmem_c hmem_s
    have hcoords := known_point_iff.mp hpt
    have hcos : Real.cos s = (s * Real.cos s) / s := by field_simp [hspos.ne']
    have hsin : Real.sin s = (s * Real.sin s) / s := by field_simp [hspos.ne']
    refine ⟨?_, ?_⟩
    · rw [hcos]; exact K₀.div_mem hcoords.1 hsK
    · rw [hsin]; exact K₀.div_mem hcoords.2 hsK
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have h1 := hpos (-t) (by linarith) (K₀.neg_mem ht)
    rw [Real.cos_neg, Real.sin_neg] at h1
    exact ⟨h1.1, by simpa using K₀.neg_mem h1.2⟩
  · simp [K₀.one_mem, K₀.zero_mem]
  · exact hpos t hgt ht

lemma K₀_closed : IsClosedUnderSpiral K₀ := by
  refine ⟨fun r hr hr0 => K₀_sqrt hr hr0, fun t ht => K₀_trig ht, ?_, ?_⟩
  · intro a b c t ha hb hc hab ht0 heq
    let d := a ^ 2 + b ^ 2
    have hd_pos : 0 < d := by
      rcases hab with ha0 | hb0
      · positivity
      · positivity
    have hdK : d ∈ K₀ := K₀.add_mem (K₀.pow_mem ha 2) (K₀.pow_mem hb 2)
    let p : Point := (a * c / d, b * c / d)
    let q : Point := (a * c / d - b, b * c / d + a)
    have hpK : KnownPoint p := known_point_iff.mpr
      ⟨K₀.div_mem (K₀.mul_mem ha hc) hdK, K₀.div_mem (K₀.mul_mem hb hc) hdK⟩
    have hqK : KnownPoint q := known_point_iff.mpr
      ⟨K₀.sub_mem (K₀.div_mem (K₀.mul_mem ha hc) hdK) hb,
       K₀.add_mem (K₀.div_mem (K₀.mul_mem hb hc) hdK) ha⟩
    have hpq : p ≠ q := by
      intro h
      rcases hab with ha0 | hb0
      · have h2 := congr_arg Prod.snd h; simp only [p, q] at h2; exact ha0 (by linarith)
      · have h1 := congr_arg Prod.fst h; simp only [p, q] at h1; exact hb0 (by linarith)
    have hl : KnownCurve (lineThrough p q) := KnownCurve.line hpK hqK hpq
    have hl_eq : lineThrough p q = {z : Point | a * z.1 + b * z.2 = c} := by
      ext z
      simp only [lineThrough, Set.mem_ofPred_eq, p, q]
      constructor
      · rintro ⟨s, hz1, hz2⟩
        rw [hz1, hz2]
        have h1 : a * (a * c / d + s * (a * c / d - b - a * c / d)) +
            b * (b * c / d + s * (b * c / d + a - b * c / d)) = c := by
          rw [sub_sub_cancel_left, add_sub_cancel_left]
          calc a * (a * c / d + s * -b) + b * (b * c / d + s * a)
              = (a ^ 2 + b ^ 2) * c / d := by ring
            _ = d * c / d := rfl
            _ = c := mul_div_cancel_left₀ c hd_pos.ne'
        exact h1
      · intro hz
        refine ⟨(a * z.2 - b * z.1) / d, ?_, ?_⟩
        · rw [sub_sub_cancel_left]
          calc z.1 = (a ^ 2 + b ^ 2) * z.1 / d := (mul_div_cancel_left₀ z.1 hd_pos.ne').symm
            _ = (a * (a * z.1 + b * z.2) - b * (a * z.2 - b * z.1)) / d := by ring_nf
            _ = (a * c - b * (a * z.2 - b * z.1)) / d := by rw [hz]
            _ = a * c / d + (a * z.2 - b * z.1) / d * -b := by ring
        · rw [add_sub_cancel_left]
          calc z.2 = (a ^ 2 + b ^ 2) * z.2 / d := (mul_div_cancel_left₀ z.2 hd_pos.ne').symm
            _ = (b * (a * z.1 + b * z.2) + a * (a * z.2 - b * z.1)) / d := by ring_nf
            _ = (b * c + a * (a * z.2 - b * z.1)) / d := by rw [hz]
            _ = b * c / d + (a * z.2 - b * z.1) / d * a := by ring
    have hneq : lineThrough p q ≠ spiral := by
      rw [hl_eq]
      exact line_ne_spiral_aux a b c hab
    have hmem_l : spiralPoint t ∈ lineThrough p q := by
      rw [hl_eq]
      exact heq
    have hmem_s : spiralPoint t ∈ spiral := ⟨t, ht0, rfl⟩
    have hpt : KnownPoint (spiralPoint t) :=
      KnownPoint.intersection hl KnownCurve.archimedean hneq hmem_l hmem_s
    have hcoords := known_point_iff.mp hpt
    have ht2 : t ^ 2 ∈ K₀ := by
      have hsq : t ^ 2 = (t * Real.cos t) ^ 2 + (t * Real.sin t) ^ 2 := by
        calc t ^ 2 = t ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = (t * Real.cos t) ^ 2 + (t * Real.sin t) ^ 2 := by ring
      rw [hsq]
      exact K₀.add_mem (K₀.pow_mem hcoords.1 2) (K₀.pow_mem hcoords.2 2)
    have hsqrt := K₀_sqrt ht2 (sq_nonneg t)
    rwa [Real.sqrt_sq ht0] at hsqrt
  · intro a b r t ha hb hr hr0 ht0 heq
    have hc_pt : KnownPoint (a, b) := known_point_iff.mpr ⟨ha, hb⟩
    change KnownPoint (r, 0) at hr
    have hcirc : KnownCurve (circle (a, b) (squaredDistance (0, 0) (r, 0))) :=
      KnownCurve.compass hc_pt KnownPoint.origin hr
    have hmem_c : spiralPoint t ∈ circle (a, b) (squaredDistance (0, 0) (r, 0)) := by
      simp only [circle, squaredDistance, spiralPoint, Set.mem_ofPred_eq]
      linear_combination heq
    have hmem_s : spiralPoint t ∈ spiral := ⟨t, ht0, rfl⟩
    have hpt : KnownPoint (spiralPoint t) :=
      KnownPoint.intersection hcirc KnownCurve.archimedean (circle_ne_spiral a b _) hmem_c hmem_s
    have hcoords := known_point_iff.mp hpt
    have ht2 : t ^ 2 ∈ K₀ := by
      have hsq : t ^ 2 = (t * Real.cos t) ^ 2 + (t * Real.sin t) ^ 2 := by
        calc t ^ 2 = t ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = (t * Real.cos t) ^ 2 + (t * Real.sin t) ^ 2 := by ring
      rw [hsq]
      exact K₀.add_mem (K₀.pow_mem hcoords.1 2) (K₀.pow_mem hcoords.2 2)
    have hsqrt := K₀_sqrt ht2 (sq_nonneg t)
    rwa [Real.sqrt_sq ht0] at hsqrt

lemma backward_dir {r : ℝ} (h : ∀ K : Subfield ℝ, IsClosedUnderSpiral K → r ∈ K) :
    IsConstructibleLength r :=
  (constructible_iff_known r).mpr (h K₀ K₀_closed)

end Backward

end OMA.S_mo_393600.Aux

theorem OMA.solution : type_of% @OMA.S_mo_393600.main :=
  ⟨fun _ => ⟨OMA.S_mo_393600.Aux.forward_dir, OMA.S_mo_393600.Aux.backward_dir⟩,
   OMA.S_mo_393600.Aux.pi_constructible⟩
