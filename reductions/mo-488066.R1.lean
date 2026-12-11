import OMAStatements.S_mo_488066

namespace OMA.R_mo_488066_R1

open OMA.S_mo_488066

/-- The cubic stays irreducible after adjoining the real and imaginary coordinates
of the constructible points on the quadratrix. Ordinary intersection coordinates
are handled separately by quadratic extensions. -/
def H1 : Prop :=
  let K : Subfield ℝ := Subfield.closure
    {t | ∃ z, Constructible z ∧ z ∈ quadratrix ∧ (t = z.re ∨ t = z.im)}
  Irreducible (Polynomial.X ^ 3 - Polynomial.C (2 : K) : Polynomial K)

/-- A real field over which the cubic is irreducible admits a real algebraic
extension that is closed under real quadratic roots and has no root of the cubic. -/
def H2 : Prop :=
  ∀ K : Subfield ℝ, Irreducible (Polynomial.X ^ 3 - Polynomial.C (2 : K) : Polynomial K) →
    ∃ L : Subfield ℝ, K ≤ L ∧
      (∀ A B C : ℝ, A ∈ L → B ∈ L → C ∈ L → A ≠ 0 →
        ∀ t : ℝ, A * t ^ 2 + B * t + C = 0 → t ∈ L) ∧
      ∀ t : ℝ, t ∈ L → t ^ 3 ≠ 2

theorem dist_sq_coords (z c : ℂ) :
    dist z c ^ 2 = (z.re - c.re)^2 + (z.im - c.im)^2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem line_coordinates {a b z : ℂ} (hz : z ∈ lineThrough a b) :
    ∃ t : ℝ, z.re = a.re + t * (b.re - a.re) ∧ z.im = a.im + t * (b.im - a.im) := by
  obtain ⟨t, rfl⟩ := hz
  exact ⟨t, by simp, by simp⟩

private theorem lines_of_parallel {a b c d z : ℂ} {q t u : ℝ}
    (hd : d - c = (q : ℂ) * (b - a)) (hq : q ≠ 0)
    (hz : z = a + (t : ℂ) * (b - a)) (hz' : z = c + (u : ℂ) * (d - c)) :
    lineThrough a b = lineThrough c d := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨u + (v - t) / q, ?_⟩
    have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    push_cast
    rw [hd] at hz' ⊢
    calc
      a + (v : ℂ) * (b - a) = z + ((v : ℂ) - t) * (b - a) := by rw [hz]; ring
      _ = c + ((u : ℂ) + ((v : ℂ) - t) / q) * ((q : ℂ) * (b - a)) := by
        rw [hz']; field_simp; ring
  · rintro ⟨v, rfl⟩
    refine ⟨t + (v - u) * q, ?_⟩
    push_cast
    rw [hd] at hz' ⊢
    calc
      c + (v : ℂ) * ((q : ℂ) * (b - a)) = z + ((v : ℂ) - u) * ((q : ℂ) * (b - a)) := by
        rw [hz']; ring
      _ = a + ((t : ℂ) + ((v : ℂ) - u) * q) * (b - a) := by rw [hz]; ring

private theorem line_line (L : Subfield ℝ) {a b c d z : ℂ}
    (ha : a.re ∈ L ∧ a.im ∈ L) (hb : b.re ∈ L ∧ b.im ∈ L)
    (hc : c.re ∈ L ∧ c.im ∈ L) (hd : d.re ∈ L ∧ d.im ∈ L)
    (hab : a ≠ b) (hcd : c ≠ d) (hne : lineThrough a b ≠ lineThrough c d)
    (hz : z ∈ lineThrough a b) (hz' : z ∈ lineThrough c d) : z.re ∈ L ∧ z.im ∈ L := by
  let A := b.re - a.re
  let B := b.im - a.im
  let C := d.re - c.re
  let D := d.im - c.im
  have hA := L.sub_mem hb.1 ha.1
  have hB := L.sub_mem hb.2 ha.2
  have hC := L.sub_mem hd.1 hc.1
  have hD := L.sub_mem hd.2 hc.2
  have hdet : A * D - B * C ≠ 0 := by
    intro hzero
    obtain ⟨t, ht⟩ := hz
    obtain ⟨u, hu⟩ := hz'
    have parallel (q : ℝ) (h : d - c = (q : ℂ) * (b - a)) : False := by
      have hq : q ≠ 0 := by
        intro hq
        apply hcd
        have hdc : d - c = 0 := by simpa [hq] using h
        exact (sub_eq_zero.mp hdc).symm
      exact hne (lines_of_parallel h hq ht hu)
    by_cases h₀ : A = 0
    · have h₁ : B ≠ 0 := by
        intro h₁
        apply hab
        exact Complex.ext (by dsimp [A] at h₀; linarith) (by dsimp [B] at h₁; linarith)
      have h₂ : C = 0 := by
        have hzBC : B * C = 0 := by rw [h₀, zero_mul] at hzero; linarith
        exact (mul_eq_zero.mp hzBC).resolve_left h₁
      apply parallel (D / B)
      apply Complex.ext
      · change C = (((D / B : ℝ) : ℂ) * (b - a)).re
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.sub_re]
        change C = D / B * A
        simp [h₀, h₂]
      · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        change D = D / B * B
        rw [div_mul_cancel₀ _ h₁]
    · apply parallel (C / A)
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        change C = C / A * A
        rw [div_mul_cancel₀ _ h₀]
      · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        change D = C / A * B
        field_simp
        nlinarith only [hzero]
  obtain ⟨t, ht₁, ht₂⟩ := line_coordinates hz
  obtain ⟨u, hu₁, hu₂⟩ := line_coordinates hz'
  change z.re = a.re + t * A at ht₁
  change z.im = a.im + t * B at ht₂
  change z.re = c.re + u * C at hu₁
  change z.im = c.im + u * D at hu₂
  have ht : t ∈ L := by
    have he : t = ((c.re - a.re) * D - (c.im - a.im) * C) / (A * D - B * C) := by
      apply (eq_div_iff hdet).2
      calc
        t * (A * D - B * C) = (t * A - u * C) * D - (t * B - u * D) * C := by ring
        _ = _ := by
          rw [show t * A - u * C = c.re - a.re by linarith only [ht₁, hu₁],
            show t * B - u * D = c.im - a.im by linarith only [ht₂, hu₂]]
    rw [he]
    exact L.div_mem (L.sub_mem (L.mul_mem (L.sub_mem hc.1 ha.1) hD)
      (L.mul_mem (L.sub_mem hc.2 ha.2) hC)) (L.sub_mem (L.mul_mem hA hD) (L.mul_mem hB hC))
  rw [ht₁, ht₂]
  exact ⟨L.add_mem ha.1 (L.mul_mem ht hA), L.add_mem ha.2 (L.mul_mem ht hB)⟩

private theorem circle_affine (L : Subfield ℝ)
    (hquad : ∀ A B C : ℝ, A ∈ L → B ∈ L → C ∈ L → A ≠ 0 →
      ∀ t : ℝ, A * t ^ 2 + B * t + C = 0 → t ∈ L)
    {c r z : ℂ} (hc : c.re ∈ L ∧ c.im ∈ L) (hr : r.re ∈ L ∧ r.im ∈ L)
    (hz : z ∈ circleThrough c r) {p q a b t : ℝ}
    (hp : p ∈ L) (hq : q ∈ L) (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ 0 ∨ b ≠ 0)
    (hx : z.re = p + t * a) (hy : z.im = q + t * b) : z.re ∈ L ∧ z.im ∈ L := by
  let A := a ^ 2 + b ^ 2
  let B := 2 * ((p - c.re) * a + (q - c.im) * b)
  let C := (p - c.re)^2 + (q - c.im)^2 - ((r.re - c.re)^2 + (r.im - c.im)^2)
  have h₂ : (2 : ℝ) ∈ L := by simpa only [one_add_one_eq_two] using L.add_mem L.one_mem L.one_mem
  have hA : A ∈ L := L.add_mem (L.pow_mem ha 2) (L.pow_mem hb 2)
  have hB : B ∈ L := L.mul_mem h₂ (L.add_mem (L.mul_mem (L.sub_mem hp hc.1) ha)
    (L.mul_mem (L.sub_mem hq hc.2) hb))
  have hC : C ∈ L := L.sub_mem
    (L.add_mem (L.pow_mem (L.sub_mem hp hc.1) 2) (L.pow_mem (L.sub_mem hq hc.2) 2))
    (L.add_mem (L.pow_mem (L.sub_mem hr.1 hc.1) 2) (L.pow_mem (L.sub_mem hr.2 hc.2) 2))
  have hpos : 0 < A := by
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero h)
  have hsq : dist z c ^ 2 = dist r c ^ 2 := congrArg (fun d : ℝ => d ^ 2) hz
  rw [dist_sq_coords, dist_sq_coords, hx, hy] at hsq
  have ht := hquad A B C hA hB hC hpos.ne' t (by dsimp [A, B, C]; nlinarith only [hsq])
  rw [hx, hy]
  exact ⟨L.add_mem hp (L.mul_mem ht ha), L.add_mem hq (L.mul_mem ht hb)⟩

private theorem line_circle (L : Subfield ℝ)
    (hquad : ∀ A B C : ℝ, A ∈ L → B ∈ L → C ∈ L → A ≠ 0 →
      ∀ t : ℝ, A * t ^ 2 + B * t + C = 0 → t ∈ L)
    {a b c d z : ℂ} (ha : a.re ∈ L ∧ a.im ∈ L) (hb : b.re ∈ L ∧ b.im ∈ L)
    (hc : c.re ∈ L ∧ c.im ∈ L) (hd : d.re ∈ L ∧ d.im ∈ L)
    (hab : a ≠ b) (hz : z ∈ lineThrough a b) (hz' : z ∈ circleThrough c d) :
    z.re ∈ L ∧ z.im ∈ L := by
  obtain ⟨t, ht₁, ht₂⟩ := line_coordinates hz
  refine circle_affine L hquad hc hd hz' ha.1 ha.2 (L.sub_mem hb.1 ha.1)
    (L.sub_mem hb.2 ha.2) ?_ ht₁ ht₂
  contrapose! hab
  exact Complex.ext (by linarith only [hab.1]) (by linarith only [hab.2])

private theorem circle_circle (L : Subfield ℝ)
    (hquad : ∀ A B C : ℝ, A ∈ L → B ∈ L → C ∈ L → A ≠ 0 →
      ∀ t : ℝ, A * t ^ 2 + B * t + C = 0 → t ∈ L)
    {a b c d z : ℂ} (ha : a.re ∈ L ∧ a.im ∈ L) (hb : b.re ∈ L ∧ b.im ∈ L)
    (hc : c.re ∈ L ∧ c.im ∈ L) (hd : d.re ∈ L ∧ d.im ∈ L)
    (hne : circleThrough a b ≠ circleThrough c d)
    (hz : z ∈ circleThrough a b) (hz' : z ∈ circleThrough c d) : z.re ∈ L ∧ z.im ∈ L := by
  let A := 2 * (c.re - a.re)
  let B := 2 * (c.im - a.im)
  let C := (b.re - a.re)^2 + (b.im - a.im)^2 - ((d.re - c.re)^2 + (d.im - c.im)^2) -
    (a.re^2 + a.im^2 - (c.re^2 + c.im^2))
  have htwo : (2 : ℝ) ∈ L := by simpa only [one_add_one_eq_two] using L.add_mem L.one_mem L.one_mem
  have hA : A ∈ L := L.mul_mem htwo (L.sub_mem hc.1 ha.1)
  have hB : B ∈ L := L.mul_mem htwo (L.sub_mem hc.2 ha.2)
  have hC : C ∈ L := L.sub_mem
    (L.sub_mem
      (L.add_mem (L.pow_mem (L.sub_mem hb.1 ha.1) 2) (L.pow_mem (L.sub_mem hb.2 ha.2) 2))
      (L.add_mem (L.pow_mem (L.sub_mem hd.1 hc.1) 2) (L.pow_mem (L.sub_mem hd.2 hc.2) 2)))
    (L.sub_mem (L.add_mem (L.pow_mem ha.1 2) (L.pow_mem ha.2 2))
      (L.add_mem (L.pow_mem hc.1 2) (L.pow_mem hc.2 2)))
  have hsq : dist z a ^ 2 = dist b a ^ 2 := congrArg (fun v : ℝ => v ^ 2) hz
  have hsq' : dist z c ^ 2 = dist d c ^ 2 := congrArg (fun v : ℝ => v ^ 2) hz'
  rw [dist_sq_coords, dist_sq_coords] at hsq hsq'
  have hlin : A * z.re + B * z.im = C := by dsimp [A, B, C]; nlinarith only [hsq, hsq']
  by_cases h₀ : A = 0
  · have h₁ : B ≠ 0 := by
      intro h₁
      have he : a = c := Complex.ext (by dsimp [A] at h₀; linarith)
        (by dsimp [B] at h₁; linarith)
      subst c
      have hrad : dist b a = dist d a := (show dist z a = dist b a from hz).symm.trans hz'
      apply hne
      ext x
      change (dist x a = dist b a) ↔ (dist x a = dist d a)
      rw [hrad]
    have hy : z.im = C / B := by apply (eq_div_iff h₁).2; rw [h₀, zero_mul, zero_add] at hlin; linarith
    exact circle_affine L hquad ha hb hz L.zero_mem (L.div_mem hC hB) L.one_mem L.zero_mem
      (Or.inl one_ne_zero) (t := z.re) (by ring) (by simp [hy])
  · have hx : z.re = C / A + z.im * (-B / A) := by
      field_simp [h₀]
      linarith only [hlin]
    exact circle_affine L hquad ha hb hz (L.div_mem hC hA) L.zero_mem
      (L.div_mem (L.neg_mem hB) hA) L.one_mem (Or.inr one_ne_zero) (t := z.im) hx (by ring)

private theorem coords_closed (L : Subfield ℝ)
    (hquad : ∀ A B C : ℝ, A ∈ L → B ∈ L → C ∈ L → A ≠ 0 →
      ∀ t : ℝ, A * t ^ 2 + B * t + C = 0 → t ∈ L)
    (hcurve : ∀ z, Constructible z → z ∈ quadratrix → z.re ∈ L ∧ z.im ∈ L)
    {z : ℂ} (hz : Constructible z) : z.re ∈ L ∧ z.im ∈ L := by
  induction hz with
  | zero => simp
  | one => simp
  | @inter a b c d z S T _ _ _ _ hab hcd hS hT hST hz hz' ha hb hc hd =>
    rcases hS with rfl | rfl <;> rcases hT with rfl | rfl
    · exact line_line L ha hb hc hd hab hcd hST hz hz'
    · exact line_circle L hquad ha hb hc hd hab hz hz'
    · exact line_circle L hquad hc hd ha hb hcd hz' hz
    · exact circle_circle L hquad ha hb hc hd hST hz hz'
  | @quadratrix_inter a b z S ha hb hab hS hL hQ _ _ =>
    exact hcurve z (Constructible.quadratrix_inter ha hb hab hS hL hQ) hQ

theorem main : H1 → H2 → type_of% @OMA.S_mo_488066.main := by
  intro hirr hext a b ha hb
  obtain ⟨L, hKL, hquad, hcube⟩ := hext _ hirr
  have hcurve : ∀ z, Constructible z → z ∈ quadratrix → z.re ∈ L ∧ z.im ∈ L := by
    intro z hz hq
    exact ⟨hKL (Subfield.subset_closure ⟨z, hz, hq, Or.inl rfl⟩),
      hKL (Subfield.subset_closure ⟨z, hz, hq, Or.inr rfl⟩)⟩
  have ha' := coords_closed L hquad hcurve ha
  have hb' := coords_closed L hquad hcurve hb
  have hdist : dist a b ∈ L := by
    apply hquad 1 0 (-((a.re - b.re)^2 + (a.im - b.im)^2)) L.one_mem L.zero_mem
      (L.neg_mem (L.add_mem (L.pow_mem (L.sub_mem ha'.1 hb'.1) 2)
        (L.pow_mem (L.sub_mem ha'.2 hb'.2) 2))) one_ne_zero
    rw [dist_sq_coords]
    ring
  exact hcube _ hdist

end OMA.R_mo_488066_R1
