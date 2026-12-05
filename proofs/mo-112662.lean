import OMAStatements.S_mo_112662
import Mathlib

namespace OMA112662

open MvPolynomial UniqueFactorizationMonoid

abbrev Poly := MvPolynomial (Fin 2) ℤ

/-- The cofactor of the radical divides the image under any derivation. -/
theorem cofactor_dvd {R A : Type*} [CommSemiring R] [CommRing A] [IsDomain A] [Algebra R A]
    [NormalizationMonoid A] [UniqueFactorizationMonoid A] (D : Derivation R A A) (a : A) :
    ∀ g : A, g * radical a = a → g ∣ D a := by
  induction a using induction_on_coprime
  · case h0 => intro g _; simp
  · case h1 x hx =>
    intro g hg
    rw [radical_of_isUnit hx, mul_one] at hg
    subst hg
    exact hx.dvd
  · case hpr p i hp =>
    intro g hg
    rcases i with _ | i
    · simp
    · rw [radical_pow_of_prime hp i.succ_ne_zero] at hg
      have h1 : g ∣ p ^ i := by
        have h2 : g * normalize p ∣ p ^ i * normalize p := by
          rw [hg, pow_succ]
          exact mul_dvd_mul_left _ (dvd_normalize_iff.mpr dvd_rfl)
        exact (mul_dvd_mul_iff_right (mt normalize_eq_zero.mp hp.ne_zero)).mp h2
      rw [Derivation.leibniz_pow, add_tsub_cancel_right, nsmul_eq_mul, smul_eq_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h1 _) _
  · case hcp x y hxy hx hy =>
    intro g hg
    obtain ⟨gx, hgx⟩ := radical_dvd_self (a := x)
    obtain ⟨gy, hgy⟩ := radical_dvd_self (a := y)
    have hx' := hx gx (by rw [mul_comm]; exact hgx.symm)
    have hy' := hy gy (by rw [mul_comm]; exact hgy.symm)
    have hg' : g = gx * gy := by
      have hne : radical x * radical y ≠ 0 := mul_ne_zero radical_ne_zero radical_ne_zero
      apply mul_right_cancel₀ hne
      calc g * (radical x * radical y) = g * radical (x * y) := by rw [radical_mul hxy]
        _ = x * y := hg
        _ = (radical x * gx) * (radical y * gy) := by rw [← hgx, ← hgy]
        _ = gx * gy * (radical x * radical y) := by ring
    rw [hg', Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply dvd_add
    · exact mul_dvd_mul (Dvd.intro_left _ hgx.symm) hy'
    · rw [mul_comm gx gy]; exact mul_dvd_mul (Dvd.intro_left _ hgy.symm) hx'

theorem prime_dvd_deriv (D : Derivation ℤ Poly Poly) {P p : Poly} (hP : P ≠ 0) (hPD : P ∣ D P)
    (hp : Prime p) (hpP : p ∣ P) : p ∣ D p := by
  obtain ⟨n, r, hr, hPr⟩ := WfDvdMonoid.max_power_factor hP hp.irreducible
  rcases n with _ | n
  · exfalso; apply hr; rw [hPr, pow_zero, one_mul] at hpP; exact hpP
  · have h1 : p ^ (n + 1) ∣ D P := (Dvd.intro _ hPr.symm).trans hPD
    have e : D P = p ^ (n + 1) * D r + p ^ n * (r * (((n + 1 : ℕ) : Poly) * D p)) := by
      rw [hPr, Derivation.leibniz, Derivation.leibniz_pow, add_tsub_cancel_right, nsmul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e] at h1
    have h2 : p ^ (n + 1) ∣ p ^ n * (r * (((n + 1 : ℕ) : Poly) * D p)) :=
      (dvd_add_right (dvd_mul_right _ _)).mp h1
    rw [pow_succ] at h2
    have h4 : p ∣ r * (((n + 1 : ℕ) : Poly) * D p) :=
      (mul_dvd_mul_iff_left (pow_ne_zero n hp.ne_zero)).mp h2
    rcases hp.dvd_or_dvd h4 with h5 | h5
    · exact absurd h5 hr
    rcases hp.dvd_or_dvd h5 with h6 | h6
    · obtain ⟨s, hs⟩ := h6
      have hcast : ((n + 1 : ℕ) : Poly) = C ((n + 1 : ℕ) : ℤ) := (C_eq_coe_nat (n + 1)).symm
      have hne : ((n + 1 : ℕ) : Poly) ≠ 0 := by
        rw [hcast]
        intro h
        have := C_injective (Fin 2) ℤ (h.trans C_0.symm)
        omega
      have hs0 : s ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hs
        exact hne hs
      have hdeg : p.totalDegree = 0 := by
        have h7 := totalDegree_mul_of_isDomain hp.ne_zero hs0
        rw [← hs, hcast, totalDegree_C] at h7
        omega
      have hpc : p = C (coeff 0 p) := totalDegree_eq_zero_iff_eq_C.mp hdeg
      have hD : D p = 0 := by rw [hpc]; exact D.map_algebraMap (coeff 0 p)
      rw [hD]; exact dvd_zero _
    · exact h6

theorem dvd_deriv_of_dvd (D : Derivation ℤ Poly Poly) {P : Poly} (hP : P ≠ 0) (hPD : P ∣ D P) :
    ∀ q : Poly, q ∣ P → q ∣ D q := by
  intro q
  induction q using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd (zero_dvd_iff.mp h) hP
  | h₂ x hx => intro _; exact hx.dvd
  | h₃ a p ha hp ih =>
    intro h
    have h1 := prime_dvd_deriv D hP hPD hp ((dvd_mul_right p a).trans h)
    have h2 := ih ((dvd_mul_left a p).trans h)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact dvd_add (mul_dvd_mul_left p h2) (by rw [mul_comm p a]; exact mul_dvd_mul_left a h1)

theorem abc_dvd_deriv (D : Derivation ℤ Poly Poly) {a b : Poly} (hP : a * b * (a + b) ≠ 0)
    (hab : IsRelPrime a b) (hW : a * D b = b * D a) :
    a * b * (a + b) ∣ D (a * b * (a + b)) := by
  have ha : a ∣ D a := hab.dvd_of_dvd_mul_left (Dvd.intro _ hW)
  have hb : b ∣ D b := hab.symm.dvd_of_dvd_mul_left (Dvd.intro _ hW.symm)
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  have hab0 : a * b ≠ 0 := left_ne_zero_of_mul hP
  have huv : u = v := by
    have h1 : a * b * u = a * b * v := by
      calc a * b * u = b * (a * u) := by ring
        _ = b * D a := by rw [hu]
        _ = a * D b := hW.symm
        _ = a * (b * v) := by rw [hv]
        _ = a * b * v := by ring
    exact mul_left_cancel₀ hab0 h1
  subst huv
  refine ⟨3 * u, ?_⟩
  have e : D (a * b * (a + b)) = (a * b) * (D a + D b) + (a + b) * (a * D b + b * D a) := by
    simp only [Derivation.leibniz, map_add, smul_eq_mul]
  rw [e, hu, hv]; ring

theorem key (D : Derivation ℤ Poly Poly) {a b : Poly} (hP : a * b * (a + b) ≠ 0)
    (hab : IsRelPrime a b) (hW : a * D b = b * D a) (q : Poly) (hq : q ∣ a * b * (a + b)) :
    q ∣ D q :=
  dvd_deriv_of_dvd D hP (abc_dvd_deriv D hP hab hW) q hq


theorem pderiv_support_deg (i : Fin 2) (f : Poly) (m : Fin 2 →₀ ℕ)
    (hm : m ∈ (pderiv i f).support) : (m.sum fun _ e => e) + 1 ≤ f.totalDegree := by
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff]; exact left_ne_zero_of_mul hm
  have h2 := le_totalDegree h1
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h2
  exact h2

theorem totalDegree_pderiv_lt (i : Fin 2) (f : Poly) (h : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree + 1 ≤ f.totalDegree := by
  obtain ⟨m, hm⟩ := ne_zero_iff.mp h
  have h1 := pderiv_support_deg i f m (mem_support_iff.mpr hm)
  have h2 : (pderiv i f).totalDegree ≤ f.totalDegree - 1 :=
    Finset.sup_le (fun s hs => Nat.le_sub_one_of_lt (pderiv_support_deg i f s hs))
  omega

theorem totalDegree_mul_pderiv (i : Fin 2) (f g : Poly) (hfg : 1 ≤ f.totalDegree + g.totalDegree) :
    (f * pderiv i g).totalDegree + 1 ≤ f.totalDegree + g.totalDegree := by
  by_cases h : pderiv i g = 0
  · rw [h, mul_zero, totalDegree_zero]; omega
  · have h1 := totalDegree_pderiv_lt i g h
    have h2 := totalDegree_mul f (pderiv i g)
    omega

theorem totalDegree_wronskian (i : Fin 2) (a b : Poly) (h : a * pderiv i b - b * pderiv i a ≠ 0) :
    (a * pderiv i b - b * pderiv i a).totalDegree + 1 ≤ a.totalDegree + b.totalDegree := by
  have h0 : 1 ≤ a.totalDegree + b.totalDegree := by
    by_contra hc
    have ha : pderiv i a = 0 := by
      rw [totalDegree_eq_zero_iff_eq_C.mp (show a.totalDegree = 0 by omega)]; exact pderiv_C
    have hb : pderiv i b = 0 := by
      rw [totalDegree_eq_zero_iff_eq_C.mp (show b.totalDegree = 0 by omega)]; exact pderiv_C
    apply h
    rw [ha, hb, mul_zero, mul_zero, sub_zero]
  have h1 := totalDegree_mul_pderiv i a b h0
  have h2 := totalDegree_mul_pderiv i b a (by omega)
  have h3 := totalDegree_sub (a * pderiv i b) (b * pderiv i a)
  omega

theorem exists_cofactor [NormalizationMonoid Poly] {a b : Poly} (hab : IsRelPrime a b) :
    ∃ G : Poly, a * b * (a + b) = G * radical (a * b * (a + b)) ∧
      ∀ D : Derivation ℤ Poly Poly, G ∣ a * D b - b * D a := by
  have hac : IsRelPrime a (a + b) := fun d hda hdc => hab hda ((dvd_add_right hda).mp hdc)
  have hbc : IsRelPrime b (a + b) := fun d hdb hdc => hab ((dvd_add_left hdb).mp hdc) hdb
  obtain ⟨ga, hga⟩ := radical_dvd_self (a := a)
  obtain ⟨gb, hgb⟩ := radical_dvd_self (a := b)
  obtain ⟨gc, hgc⟩ := radical_dvd_self (a := a + b)
  have hda : ga ∣ a := Dvd.intro_left _ hga.symm
  have hdb : gb ∣ b := Dvd.intro_left _ hgb.symm
  have hdc : gc ∣ a + b := Dvd.intro_left _ hgc.symm
  refine ⟨ga * gb * gc, ?_, ?_⟩
  · rw [radical_mul (hac.mul_left hbc), radical_mul hab]
    calc a * b * (a + b)
        = (radical a * ga) * (radical b * gb) * (radical (a + b) * gc) := by
          rw [← hga, ← hgb, ← hgc]
      _ = ga * gb * gc * (radical a * radical b * radical (a + b)) := by ring
  · intro D
    have h1 : ga ∣ a * D b - b * D a :=
      dvd_sub (dvd_mul_of_dvd_left hda _)
        (dvd_mul_of_dvd_right (cofactor_dvd D a ga (by rw [mul_comm]; exact hga.symm)) _)
    have h2 : gb ∣ a * D b - b * D a :=
      dvd_sub (dvd_mul_of_dvd_right (cofactor_dvd D b gb (by rw [mul_comm]; exact hgb.symm)) _)
        (dvd_mul_of_dvd_left hdb _)
    have h3 : gc ∣ a * D b - b * D a := by
      have e : a * D b - b * D a = a * D (a + b) - (a + b) * D a := by rw [map_add]; ring
      rw [e]
      exact dvd_sub
        (dvd_mul_of_dvd_right (cofactor_dvd D (a + b) gc (by rw [mul_comm]; exact hgc.symm)) _)
        (dvd_mul_of_dvd_left hdc _)
    have r1 : IsRelPrime ga gb := (hab.of_dvd_left hda).of_dvd_right hdb
    have r2 : IsRelPrime ga gc := (hac.of_dvd_left hda).of_dvd_right hdc
    have r3 : IsRelPrime gb gc := (hbc.of_dvd_left hdb).of_dvd_right hdc
    exact (r2.mul_left r3).mul_dvd (r1.mul_dvd h1 h2) h3

theorem exists_L {a b G R : Poly} (hP : a * b * (a + b) ≠ 0) (hGR : a * b * (a + b) = G * R)
    (i : Fin 2) (hG : G ∣ a * pderiv i b - b * pderiv i a) :
    ∃ L : Poly, a * pderiv i b - b * pderiv i a = L * G ∧
      (L = 0 ∨ L.totalDegree + (a + b).totalDegree + 1 ≤ R.totalDegree) := by
  obtain ⟨L, hL⟩ := hG
  refine ⟨L, by rw [hL, mul_comm], ?_⟩
  by_cases hL0 : L = 0
  · exact Or.inl hL0
  · right
    have hG0 : G ≠ 0 := by rintro rfl; rw [zero_mul] at hGR; exact hP hGR
    have hR0 : R ≠ 0 := by rintro rfl; rw [mul_zero] at hGR; exact hP hGR
    have hab0 : a * b ≠ 0 := left_ne_zero_of_mul hP
    have hc0 : a + b ≠ 0 := right_ne_zero_of_mul hP
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    have d1 : (a * b * (a + b)).totalDegree
        = a.totalDegree + b.totalDegree + (a + b).totalDegree := by
      rw [totalDegree_mul_of_isDomain hab0 hc0, totalDegree_mul_of_isDomain ha0 hb0]
    have d2 : (a * b * (a + b)).totalDegree = G.totalDegree + R.totalDegree := by
      rw [hGR, totalDegree_mul_of_isDomain hG0 hR0]
    have hW0 : a * pderiv i b - b * pderiv i a ≠ 0 := by rw [hL]; exact mul_ne_zero hG0 hL0
    have d3 := totalDegree_wronskian i a b hW0
    rw [hL, totalDegree_mul_of_isDomain hG0 hL0] at d3
    omega

theorem setup [NormalizationMonoid Poly] (a b : Poly) (hP : a * b * (a + b) ≠ 0)
    (hab : IsRelPrime a b) :
    ∃ L₁ L₂ : Poly,
      (L₁ = 0 ∨ L₁.totalDegree + (a + b).totalDegree + 1
        ≤ (radical (a * b * (a + b))).totalDegree) ∧
      (L₂ = 0 ∨ L₂.totalDegree + (a + b).totalDegree + 1
        ≤ (radical (a * b * (a + b))).totalDegree) ∧
      (∀ q : Poly, q ∣ a * b * (a + b) → q ∣ L₂ * pderiv 0 q - L₁ * pderiv 1 q) ∧
      (L₁ = 0 → ∀ q : Poly, q ∣ a * b * (a + b) → q ∣ pderiv 0 q) := by
  obtain ⟨G, hGR, hG⟩ := exists_cofactor hab
  obtain ⟨L₁, hL₁, hd₁⟩ := exists_L hP hGR 0 (hG (pderiv 0))
  obtain ⟨L₂, hL₂, hd₂⟩ := exists_L hP hGR 1 (hG (pderiv 1))
  refine ⟨L₁, L₂, hd₁, hd₂, ?_, ?_⟩
  · intro q hq
    have hW : a * (L₂ • pderiv 0 - L₁ • pderiv 1 : Derivation ℤ Poly Poly) b
        = b * (L₂ • pderiv 0 - L₁ • pderiv 1 : Derivation ℤ Poly Poly) a := by
      simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      linear_combination L₂ * hL₁ - L₁ * hL₂
    have h := key (L₂ • pderiv 0 - L₁ • pderiv 1) hP hab hW q hq
    simpa only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul] using h
  · intro h0 q hq
    refine key (pderiv 0) hP hab ?_ q hq
    have h1 : a * pderiv 0 b - b * pderiv 0 a = 0 := by rw [hL₁, h0, zero_mul]
    exact sub_eq_zero.mp h1

theorem X_dvd_C (i : Fin 2) (l : ℤ) (h : (X i : Poly) ∣ C l) : l = 0 := by
  obtain ⟨s, hs⟩ := h
  have h1 := congrArg (eval (fun _ => (0 : ℤ))) hs
  simpa using h1

theorem eq_C_of_deg {L : Poly} {n m : ℕ} (h : L = 0 ∨ L.totalDegree + n + 1 ≤ m)
    (hm : m = n + 1) : ∃ l : ℤ, L = C l := by
  rcases h with rfl | h
  · exact ⟨0, C_0.symm⟩
  · exact ⟨coeff 0 L, totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩

theorem eq_C_mul_X {L : Poly} (i : Fin 2) {n m : ℕ} (h : L = 0 ∨ L.totalDegree + n + 1 ≤ m)
    (hm : m = n + 2) (hd : (X i : Poly) ∣ L) : ∃ l : ℤ, L = C l * X i := by
  obtain ⟨s, rfl⟩ := hd
  by_cases hs : s = 0
  · exact ⟨0, by rw [hs, C_0, mul_zero, zero_mul]⟩
  · have hX : (X i : Poly) ≠ 0 := X_ne_zero i
    rcases h with h | h
    · exact absurd h (mul_ne_zero hX hs)
    · rw [totalDegree_mul_of_isDomain hX hs, totalDegree_X] at h
      have h1 : s = C (coeff 0 s) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
      exact ⟨coeff 0 s, by rw [mul_comm, ← h1]⟩

theorem part1 [NormalizationMonoid Poly] (a b : Poly) (hP : a * b * (a + b) ≠ 0)
    (hab : IsRelPrime a b) (hx : (X 0 : Poly) ∣ a * b * (a + b))
    (hy : (X 1 : Poly) ∣ a * b * (a + b))
    (hdeg : (radical (a * b * (a + b))).totalDegree = (a + b).totalDegree + 1) : False := by
  obtain ⟨L₁, L₂, hd₁, hd₂, hV, h0⟩ := setup a b hP hab
  obtain ⟨l₁, rfl⟩ := eq_C_of_deg hd₁ hdeg
  have e01 : pderiv (0 : Fin 2) (X 1 : Poly) = 0 := pderiv_X_of_ne (by decide)
  have h2 := hV (X 1) hy
  rw [pderiv_X_self, e01, mul_zero, mul_one, zero_sub, dvd_neg] at h2
  have hl₁ := X_dvd_C 1 l₁ h2
  have h3 := h0 (by rw [hl₁, C_0]) (X 0) hx
  rw [pderiv_X_self] at h3
  have h4 := X_dvd_C 0 1 (by rw [C_1]; exact h3)
  exact absurd h4 one_ne_zero


theorem part2 [NormalizationMonoid Poly] (a b : Poly) (hP : a * b * (a + b) ≠ 0)
    (hab : IsRelPrime a b) (hx : (X 0 : Poly) ∣ a * b * (a + b))
    (hy : (X 1 : Poly) ∣ a * b * (a + b))
    (hc : (X 0 ^ 2 - X 1 ^ 2 - 1 : Poly) ∣ a * b * (a + b))
    (hdeg : (radical (a * b * (a + b))).totalDegree = (a + b).totalDegree + 2) : False := by
  obtain ⟨L₁, L₂, hd₁, hd₂, hV, h0⟩ := setup a b hP hab
  have e01 : pderiv (0 : Fin 2) (X 1 : Poly) = 0 := pderiv_X_of_ne (by decide)
  have e10 : pderiv (1 : Fin 2) (X 0 : Poly) = 0 := pderiv_X_of_ne (by decide)
  have h1 := hV (X 0) hx
  rw [pderiv_X_self, e10, mul_one, mul_zero, sub_zero] at h1
  have h2 := hV (X 1) hy
  rw [pderiv_X_self, e01, mul_zero, mul_one, zero_sub, dvd_neg] at h2
  obtain ⟨α, rfl⟩ := eq_C_mul_X 0 hd₂ hdeg h1
  obtain ⟨β, rfl⟩ := eq_C_mul_X 1 hd₁ hdeg h2
  have p0 : pderiv 0 (X 0 ^ 2 - X 1 ^ 2 - 1 : Poly) = 2 * X 0 := by
    simp [e01]
  have p1 : pderiv 1 (X 0 ^ 2 - X 1 ^ 2 - 1 : Poly) = -(2 * X 1) := by
    simp [e10]
  obtain ⟨s, hs⟩ := hV _ hc
  rw [p0, p1] at hs
  have hs' : 2 * C α * X 0 ^ 2 + 2 * C β * X 1 ^ 2 = (X 0 ^ 2 - X 1 ^ 2 - 1) * s := by
    linear_combination hs
  have hα : α = 0 := by
    have h3 := congrArg (eval (![1, 0] : Fin 2 → ℤ)) hs'
    simpa using h3
  have hβ : β = 0 := by
    have h3 := congrArg (aeval (![5 / 3, 4 / 3] : Fin 2 → ℚ)) hs'
    simp [hα] at h3
    norm_num at h3
    exact h3
  have h3 := h0 (by rw [hβ, C_0, zero_mul]) (X 0) hx
  rw [pderiv_X_self] at h3
  have h4 := X_dvd_C 0 1 (by rw [C_1]; exact h3)
  exact absurd h4 one_ne_zero

theorem part3 [NormalizationMonoid Poly] (a b : Poly) (hP : a * b * (a + b) ≠ 0)
    (hab : IsRelPrime a b) (k : ℤ) (hk : k ≠ 0)
    (hq : (X 0 ^ 4 + C k * X 1 ^ 4 : Poly) ∣ a * b * (a + b))
    (hdeg : (radical (a * b * (a + b))).totalDegree = (a + b).totalDegree + 1) : False := by
  obtain ⟨L₁, L₂, hd₁, hd₂, hV, h0⟩ := setup a b hP hab
  obtain ⟨l₁, rfl⟩ := eq_C_of_deg hd₁ hdeg
  have e01 : pderiv (0 : Fin 2) (X 1 : Poly) = 0 := pderiv_X_of_ne (by decide)
  have e10 : pderiv (1 : Fin 2) (X 0 : Poly) = 0 := pderiv_X_of_ne (by decide)
  have p0 : pderiv 0 (X 0 ^ 4 + C k * X 1 ^ 4 : Poly) = 4 * X 0 ^ 3 := by
    simp [e01]
  have p1 : pderiv 1 (X 0 ^ 4 + C k * X 1 ^ 4 : Poly) = 4 * C k * X 1 ^ 3 := by
    simp [e10]
    ring
  have hl₁ : l₁ = 0 := by
    obtain ⟨s, hs⟩ := hV _ hq
    rw [p0, p1] at hs
    have hs' : L₂ * (4 * X 0 ^ 3) - C k * (C l₁ * (4 * X 1 ^ 3))
        = X 0 ^ 4 * s + C k * (X 1 ^ 4 * s) := by
      linear_combination hs
    have h3 := congrArg
      (fun p => (aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℤ) p).coeff 3) hs'
    simp [Polynomial.coeff_X_pow_mul'] at h3
    rcases h3 with h | h
    · exact absurd h hk
    · exact h
  obtain ⟨s, hs⟩ := h0 (by rw [hl₁, C_0]) _ hq
  rw [p0] at hs
  have hs' : (4 * X 0 ^ 3 : Poly) = X 0 ^ 4 * s + C k * (X 1 ^ 4 * s) := by
    linear_combination hs
  have h3 := congrArg
    (fun p => (aeval (![Polynomial.X, 0] : Fin 2 → Polynomial ℤ) p).coeff 3) hs'
  simp [Polynomial.coeff_X_pow_mul'] at h3

theorem main_aux [NormalizationMonoid Poly] (a b : Poly) (hP : a * b * (a + b) ≠ 0)
    (hab : IsRelPrime a b) :
    ((X 0 * X 1 : Poly) ∣ radical (a * b * (a + b)) →
        (radical (a * b * (a + b))).totalDegree ≠ (a + b).totalDegree + 1) ∧
    ((X 0 * X 1 * (X 0 ^ 2 - X 1 ^ 2 - 1) : Poly) ∣ radical (a * b * (a + b)) →
      ¬ ((X 0 ^ 2 - X 1 ^ 2 - 1 : Poly) ∣ a + b) →
        (radical (a * b * (a + b))).totalDegree ≠ (a + b).totalDegree + 2) ∧
    (∀ k : ℤ, OMA.S_mo_112662.positiveRankQuartic k →
      (X 0 ^ 4 + C k * X 1 ^ 4 : Poly) ∣ a * b * (a + b) →
        (radical (a * b * (a + b))).totalDegree ≠ (a + b).totalDegree + 1) := by
  have hR : radical (a * b * (a + b)) ∣ a * b * (a + b) := radical_dvd_self
  refine ⟨fun h hdeg => ?_, fun h _ hdeg => ?_, fun k hk hq hdeg => ?_⟩
  · have hxy : (X 0 * X 1 : Poly) ∣ a * b * (a + b) := h.trans hR
    exact part1 a b hP hab ((dvd_mul_right _ _).trans hxy) ((dvd_mul_left _ _).trans hxy) hdeg
  · have hxy : (X 0 * X 1 : Poly) ∣ a * b * (a + b) := (dvd_mul_right _ _).trans (h.trans hR)
    exact part2 a b hP hab ((dvd_mul_right _ _).trans hxy) ((dvd_mul_left _ _).trans hxy)
      ((dvd_mul_left _ _).trans (h.trans hR)) hdeg
  · exact part3 a b hP hab k hk.1 hq hdeg

end OMA112662

theorem OMA.solution : type_of% @OMA.S_mo_112662.main := by
  intro a b c hP hab habc
  subst habc
  let inst : StrongNormalizationMonoid (MvPolynomial (Fin 2) ℤ) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  exact OMA112662.main_aux a b hP hab
