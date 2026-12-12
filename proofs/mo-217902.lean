import OMAStatements.S_mo_217902
import Mathlib

open OMA.S_mo_217902

theorem OMA.gext {z w : GaussInt} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

@[simp] theorem OMA.g_mul_re (z w : GaussInt) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem OMA.g_mul_im (z w : GaussInt) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem OMA.g_sub_re (z w : GaussInt) : (z - w).re = z.re - w.re := rfl
@[simp] theorem OMA.g_sub_im (z w : GaussInt) : (z - w).im = z.im - w.im := rfl
@[simp] theorem OMA.g_one_re : (1 : GaussInt).re = 1 := rfl
@[simp] theorem OMA.g_one_im : (1 : GaussInt).im = 0 := rfl

theorem OMA.mk_eq_one' {R : Type} [CommRing R] (I : Ideal R) (x : R) :
    Ideal.Quotient.mk I x = 1 ↔ x - 1 ∈ I := by
  rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]

theorem OMA.isUnit_mk' {R : Type} [CommRing R] (I : Ideal R) (x : R) :
    IsUnit (Ideal.Quotient.mk I x) ↔ ∃ y, x * y - 1 ∈ I := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨y, (OMA.mk_eq_one' I _).1 (by rw [map_mul]; exact hb)⟩
  · rintro ⟨y, h⟩
    exact IsUnit.of_mul_eq_one (Ideal.Quotient.mk I y)
      (by rw [← map_mul]; exact (OMA.mk_eq_one' I _).2 h)

theorem OMA.mem_top1 {R : Type} [CommRing R] (x : R) : x ∈ principalIdeal (1 : R) :=
  ⟨x, (mul_one x).symm⟩

theorem OMA.eq_top1 {R : Type} [CommRing R] (J : Ideal R) (h : (1 : R) ∈ J) :
    J = principalIdeal (1 : R) := by
  ext x
  exact ⟨fun _ => OMA.mem_top1 x, fun _ => by simpa using J.mul_mem_left x h⟩

theorem OMA.part1a {R : Type} [CommRing R] (O : Subring R) (I : Ideal R) :
    I ≤ orderConductor O ↔ ∀ x ∈ I, x ∈ O := by
  constructor
  · intro h x hx
    simpa using h hx 1
  · intro h x hx r
    exact h _ (I.mul_mem_right r hx)

theorem OMA.part1b {R : Type} [CommRing R] (O : Subring R) :
    orderConductor O = principalIdeal (1 : R) ↔ ∀ r : R, r ∈ O := by
  constructor
  · intro h r
    have h1 : (1 : R) ∈ orderConductor O := h ▸ OMA.mem_top1 1
    simpa using h1 r
  · intro h
    ext x
    exact ⟨fun _ => OMA.mem_top1 x, fun _ r => h _⟩

theorem OMA.part1c {R : Type} [CommRing R] (O : Subring R) (x y : R)
    (hxy : Ideal.Quotient.mk (orderConductor O) x = Ideal.Quotient.mk (orderConductor O) y) :
    ((∃ u : Rˣ, (u : R) * x ∈ O) ↔ (∃ u : Rˣ, (u : R) * y ∈ O)) := by
  rw [Ideal.Quotient.eq] at hxy
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    have h2 := hxy (u : R)
    have : (u : R) * y = (u : R) * x - (x - y) * u := by ring
    rw [this]; exact O.sub_mem hu h2
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    have h2 := hxy (u : R)
    have : (u : R) * x = (u : R) * y + (x - y) * u := by ring
    rw [this]; exact O.add_mem hu h2

theorem OMA.part2a {R : Type} [CommRing R] (O : Subring R) :
    IsDefiningModulus O (orderConductor O) := by
  intro x _ hx
  rw [OMA.mk_eq_one'] at hx
  refine ⟨1, ?_⟩
  have h := hx 1
  rw [mul_one] at h
  have : (x - 1) + 1 ∈ O := O.add_mem h O.one_mem
  simpa using this

theorem OMA.part2b {R : Type} [CommRing R] (O : Subring R) (M₁ M₂ : Ideal R) (h : M₂ ≤ M₁)
    (h1 : IsDefiningModulus O M₁) : IsDefiningModulus O M₂ := by
  intro x hu hx
  rw [OMA.mk_eq_one'] at hx
  exact h1 x hu ((OMA.mk_eq_one' _ _).2 (h hx))

theorem OMA.part2c {R : Type} [CommRing R] (O : Subring R) :
    (IsDefiningModulus O (principalIdeal (1 : R)) ↔
        ∀ x : R, IsUnit (Ideal.Quotient.mk (orderConductor O) x) →
          ∃ u : Rˣ, (u : R) * x ∈ O) := by
  constructor
  · intro h x hx
    exact h x hx ((OMA.mk_eq_one' _ _).2 (OMA.mem_top1 _))
  · intro h x hx _
    exact h x hx

theorem OMA.cond_gauss (f : Nat) :
    orderConductor (gaussOrder f) = principalIdeal (⟨(f : Int), 0⟩ : GaussInt) := by
  ext x
  constructor
  · intro h
    have h1 : (f : Int) ∣ (x * ⟨0, 1⟩).im := h ⟨0, 1⟩
    have h2 : (f : Int) ∣ (x * ⟨1, 0⟩).im := h ⟨1, 0⟩
    simp only [OMA.g_mul_im] at h1 h2
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    refine ⟨⟨a, b⟩, OMA.gext ?_ ?_⟩
    · simp only [OMA.g_mul_re]; linarith
    · simp only [OMA.g_mul_im]; linarith
  · rintro ⟨r, rfl⟩ s
    show (f : Int) ∣ (r * ⟨(f : Int), 0⟩ * s).im
    simp only [OMA.g_mul_re, OMA.g_mul_im]
    exact ⟨r.re * s.im + r.im * s.re, by ring⟩

theorem OMA.unit_cases (u : GaussIntˣ) :
    ((u : GaussInt).re = 1 ∧ (u : GaussInt).im = 0) ∨ ((u : GaussInt).re = -1 ∧ (u : GaussInt).im = 0) ∨
    ((u : GaussInt).re = 0 ∧ (u : GaussInt).im = 1) ∨ ((u : GaussInt).re = 0 ∧ (u : GaussInt).im = -1) := by
  have h := u.mul_inv
  have e1 := congrArg GaussInt.re h
  have e2 := congrArg GaussInt.im h
  simp only [OMA.g_mul_re, OMA.g_mul_im, OMA.g_one_re, OMA.g_one_im] at e1 e2
  generalize (u : GaussInt).re = a at *
  generalize (u : GaussInt).im = b at *
  generalize ((u⁻¹ : GaussIntˣ) : GaussInt).re = c at *
  generalize ((u⁻¹ : GaussIntˣ) : GaussInt).im = d at *
  have hn : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = 1 := by
    have : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by ring
    rw [this, e1, e2]; norm_num
  have hab : a ^ 2 + b ^ 2 = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) hn
  have ha1 : a ≤ 1 := by nlinarith
  have ha2 : -1 ≤ a := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hb2 : -1 ≤ b := by nlinarith
  interval_cases a <;> interval_cases b <;> simp_all

theorem OMA.unit_mul (f : Nat) (z : GaussInt) :
    (∃ u : GaussIntˣ, (u : GaussInt) * z ∈ gaussOrder f) ↔
      ((f : Int) ∣ z.re ∨ (f : Int) ∣ z.im) := by
  constructor
  · rintro ⟨u, hu⟩
    have hu' : (f : Int) ∣ ((u : GaussInt) * z).im := hu
    simp only [OMA.g_mul_im] at hu'
    rcases OMA.unit_cases u with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] at hu' <;> simp at hu'
    · exact Or.inr hu'
    · exact Or.inr hu'
    · exact Or.inl hu'
    · exact Or.inl hu'
  · rintro (h | h)
    · refine ⟨⟨⟨0, 1⟩, ⟨0, -1⟩, OMA.gext (by simp) (by simp), OMA.gext (by simp) (by simp)⟩, ?_⟩
      show (f : Int) ∣ ((⟨0, 1⟩ : GaussInt) * z).im
      simpa using h
    · refine ⟨1, ?_⟩
      show (f : Int) ∣ (((1 : GaussIntˣ) : GaussInt) * z).im
      simpa using h

theorem OMA.gauss_defmod (f : Nat) (hf : 1 ≤ f) :
    (IsDefiningModulus (gaussOrder f) (principalIdeal (1 : GaussInt)) ↔ (f = 1 ∨ f = 2)) := by
  rw [OMA.part2c, OMA.cond_gauss]
  constructor
  · intro h
    by_contra hne
    have hf3 : 3 ≤ f := by omega
    rcases Nat.even_or_odd' f with ⟨m, hm | hm⟩
    · have hf' : (f : Int) = 2 * (m : Int) := by rw [hm]; push_cast; ring
      have hu : IsUnit (Ideal.Quotient.mk (principalIdeal (⟨(f : Int), 0⟩ : GaussInt))
          (⟨(m : Int) + 1, (m : Int)⟩ : GaussInt)) := by
        rw [OMA.isUnit_mk']
        refine ⟨⟨(m : Int) + 1, -(m : Int)⟩, ⟨⟨(m : Int) + 1, 0⟩, OMA.gext ?_ ?_⟩⟩
        · simp only [OMA.g_mul_re, OMA.g_sub_re, OMA.g_mul_im, OMA.g_one_re]; rw [hf']; ring
        · simp only [OMA.g_mul_im, OMA.g_sub_im, OMA.g_one_im]; ring
      have := (OMA.unit_mul f _).1 (h _ hu)
      dsimp only at this
      rcases this with h1 | h1
      · have := Int.le_of_dvd (by positivity) h1
        omega
      · have := Int.le_of_dvd (by omega) h1
        omega
    · have hf' : (f : Int) = 2 * (m : Int) + 1 := by rw [hm]; push_cast; ring
      have hu : IsUnit (Ideal.Quotient.mk (principalIdeal (⟨(f : Int), 0⟩ : GaussInt))
          (⟨1, 1⟩ : GaussInt)) := by
        rw [OMA.isUnit_mk']
        refine ⟨⟨(m : Int) + 1, -((m : Int) + 1)⟩, ⟨⟨1, 0⟩, OMA.gext ?_ ?_⟩⟩
        · simp only [OMA.g_mul_re, OMA.g_sub_re, OMA.g_mul_im, OMA.g_one_re]; rw [hf']; ring
        · simp only [OMA.g_mul_im, OMA.g_sub_im, OMA.g_one_im]; ring
      have := (OMA.unit_mul f _).1 (h _ hu)
      dsimp only at this
      rcases this with h1 | h1 <;>
      · have := Int.le_of_dvd (by norm_num) h1
        omega
  · rintro (rfl | rfl) x hx
    · exact (OMA.unit_mul 1 x).2 (Or.inl (by simp))
    · apply (OMA.unit_mul 2 x).2
      obtain ⟨y, r, hr⟩ := (OMA.isUnit_mk' _ _).1 hx
      have e1 := congrArg GaussInt.re hr
      have e2 := congrArg GaussInt.im hr
      simp only [OMA.g_mul_re, OMA.g_sub_re, OMA.g_mul_im, OMA.g_sub_im, OMA.g_one_re,
        OMA.g_one_im] at e1 e2
      by_contra hn
      push_neg at hn
      obtain ⟨p, hp⟩ : ∃ p, x.re = 2 * p + 1 := ⟨x.re / 2, by push_cast at hn; omega⟩
      obtain ⟨q, hq⟩ : ∃ q, x.im = 2 * q + 1 := ⟨x.im / 2, by push_cast at hn; omega⟩
      rw [hp, hq] at e1 e2
      push_cast at e1 e2
      have key : 2 * y.re - 1 = 2 * (r.re + r.im - p * (y.re + y.im) - q * (y.re - y.im)) := by
        linear_combination e1 + e2
      obtain ⟨t, ht⟩ : ∃ t, 2 * y.re - 1 = 2 * t := ⟨_, key⟩
      omega

theorem OMA.mod3 (a b : Int) (h : ¬ ((3 : Int) ∣ a ∧ (3 : Int) ∣ b)) :
    (3 : Int) ∣ (a ^ 2 + b ^ 2) ^ 2 - 1 := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  apply Int.dvd_of_emod_eq_zero
  rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 <;>
    first
    | (exfalso; omega)
    | simp [pow_succ, Int.sub_emod, Int.add_emod, Int.mul_emod, h1, h2]

theorem OMA.mem_P3 (z : GaussInt) :
    z ∈ principalIdeal (⟨3, 0⟩ : GaussInt) ↔ (3 : Int) ∣ z.re ∧ (3 : Int) ∣ z.im := by
  constructor
  · rintro ⟨r, rfl⟩
    simp only [OMA.g_mul_re, OMA.g_mul_im]
    exact ⟨⟨r.re, by ring⟩, ⟨r.im, by ring⟩⟩
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    exact ⟨⟨p, q⟩, OMA.gext (by simp only [OMA.g_mul_re]; rw [hp]; ring)
      (by simp only [OMA.g_mul_im]; rw [hq]; ring)⟩

theorem OMA.max3 : IsMaximalIdeal (principalIdeal (⟨3, 0⟩ : GaussInt)) := by
  refine ⟨fun h => ?_, fun J hJ => ?_⟩
  · have h1 : (1 : GaussInt) ∈ principalIdeal (⟨3, 0⟩ : GaussInt) := h ▸ OMA.mem_top1 1
    rw [OMA.mem_P3] at h1
    simp only [OMA.g_one_re] at h1
    omega
  · by_cases hc : ∀ z ∈ J, z ∈ principalIdeal (⟨3, 0⟩ : GaussInt)
    · left; exact le_antisymm (fun z hz => hc z hz) hJ
    · right
      push_neg at hc
      obtain ⟨z, hzJ, hzP⟩ := hc
      rw [OMA.mem_P3] at hzP
      obtain ⟨k, hk⟩ := OMA.mod3 z.re z.im hzP
      apply OMA.eq_top1
      have h1 : z * ⟨z.re * (z.re ^ 2 + z.im ^ 2), -z.im * (z.re ^ 2 + z.im ^ 2)⟩ ∈ J :=
        J.mul_mem_right _ hzJ
      have h2 : (⟨k, 0⟩ : GaussInt) * ⟨3, 0⟩ ∈ J := hJ ⟨⟨k, 0⟩, rfl⟩
      have e : (1 : GaussInt) = z * ⟨z.re * (z.re ^ 2 + z.im ^ 2), -z.im * (z.re ^ 2 + z.im ^ 2)⟩
          - (⟨k, 0⟩ : GaussInt) * ⟨3, 0⟩ := by
        apply OMA.gext
        · simp only [OMA.g_mul_re, OMA.g_sub_re, OMA.g_one_re]
          linear_combination -1 * hk
        · simp only [OMA.g_mul_im, OMA.g_sub_im, OMA.g_one_im]
          ring
      rw [e]
      exact J.sub_mem h1 h2

theorem OMA.cond3 : orderConductor (gaussOrder 3) = principalIdeal (⟨3, 0⟩ : GaussInt) :=
  OMA.cond_gauss 3

theorem OMA.solution : type_of% @OMA.S_mo_217902.main := by
  refine ⟨fun R _ O => ⟨OMA.part1a O, OMA.part1b O, OMA.part1c O⟩,
    fun R _ O => ⟨OMA.part2a O, fun M₁ M₂ h h1 => OMA.part2b O M₁ M₂ h h1, OMA.part2c O⟩,
    fun f hf => ⟨OMA.cond_gauss f, OMA.unit_mul f, OMA.gauss_defmod f hf⟩, ⟨?_, ?_⟩,
    ⟨OMA.max3, ?_⟩⟩
  · intro h
    have h1 := (OMA.part1b (gaussOrder 2)).1 h ⟨0, 1⟩
    have h2 : ((2 : Nat) : Int) ∣ (⟨0, 1⟩ : GaussInt).im := h1
    norm_num at h2
  · exact (OMA.gauss_defmod 2 (by norm_num)).2 (Or.inr rfl)
  · intro M hM
    rw [OMA.cond3] at hM ⊢
    rcases OMA.max3.2 M hM with rfl | rfl
    · refine ⟨fun _ => rfl, fun _ => ?_⟩
      rw [← OMA.cond3]
      exact OMA.part2a _
    · constructor
      · intro h
        have := (OMA.gauss_defmod 3 (by norm_num)).1 h
        omega
      · intro h
        exact absurd h.symm OMA.max3.1
