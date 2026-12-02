import OMAStatements.S_mo_259202

namespace OMA.P259202

open OMA.S_mo_259202 MvPolynomial

private abbrev R := MvPolynomial (Fin 2) ℤ
private abbrev Aut := R ≃ₐ[ℤ] R

private lemma map_C (φ : Aut) (r : ℤ) : φ (C r) = C r := φ.commutes r

private lemma map_aeval (φ : Aut) (p : Polynomial ℤ) (x : R) :
    φ (Polynomial.aeval x p) = Polynomial.aeval (φ x) p :=
  (Polynomial.aeval_algHom_apply φ.toAlgHom x p).symm

private def isAff (φ : Aut) : Prop :=
  ∃ a b c d e f : ℤ, IsUnit (a * e - b * d) ∧
    φ (X 0) = C a * X 0 + C b * X 1 + C c ∧ φ (X 1) = C d * X 0 + C e * X 1 + C f

private def isTri (φ : Aut) : Prop :=
  ∃ (a b : ℤˣ) (c : ℤ) (p : Polynomial ℤ),
    φ (X 0) = C (a : ℤ) * X 0 + Polynomial.aeval (X 1) p ∧ φ (X 1) = C (b : ℤ) * X 1 + C c

private lemma isAff_mul {φ ψ : Aut} (hφ : isAff φ) (hψ : isAff ψ) : isAff (φ * ψ) := by
  rcases hφ with ⟨a₁, b₁, c₁, d₁, e₁, f₁, hu₁, h₁0, h₁1⟩
  rcases hψ with ⟨a₂, b₂, c₂, d₂, e₂, f₂, hu₂, h₂0, h₂1⟩
  refine ⟨a₂ * a₁ + b₂ * d₁, a₂ * b₁ + b₂ * e₁, a₂ * c₁ + b₂ * f₁ + c₂,
    d₂ * a₁ + e₂ * d₁, d₂ * b₁ + e₂ * e₁, d₂ * c₁ + e₂ * f₁ + f₂, ?_, ?_, ?_⟩
  · have : (a₂ * a₁ + b₂ * d₁) * (d₂ * b₁ + e₂ * e₁) -
        (a₂ * b₁ + b₂ * e₁) * (d₂ * a₁ + e₂ * d₁) =
        (a₁ * e₁ - b₁ * d₁) * (a₂ * e₂ - b₂ * d₂) := by ring
    rw [this]; exact hu₁.mul hu₂
  · change φ (ψ (X 0)) = _; rw [h₂0]; simp only [map_add, map_mul, map_C, h₁0, h₁1]; ring
  · change φ (ψ (X 1)) = _; rw [h₂1]; simp only [map_add, map_mul, map_C, h₁0, h₁1]; ring

private lemma isAff_inv {φ : Aut} (hφ : isAff φ) : isAff φ⁻¹ := by
  rcases hφ with ⟨a, b, c, d, e, f, hu, h0, h1⟩
  rcases Int.isUnit_iff.1 hu with hdet | hdet
  all_goals
    let u := a * e - b * d
    refine ⟨u * e, -(u * b), u * (b * f - e * c),
      -(u * d), u * a, u * (d * c - a * f), ?_, ?_, ?_⟩
    · have : (u * e) * (u * a) - (-(u * b)) * (-(u * d)) = u ^ 3 := by dsimp [u]; ring
      rw [this, show u = a * e - b * d from rfl, hdet]; norm_num
    · apply φ.injective; change φ (φ.symm (X 0)) = _
      rw [φ.apply_symm_apply]; simp only [map_add, map_mul, map_C, h0, h1]
      have hid : C (u ^ 2) * (X 0 : R) = X 0 := by rw [show u = a * e - b * d from rfl, hdet]; simp
      calc (X 0 : R) = C (u ^ 2) * X 0 := hid.symm
        _ = _ := by dsimp [u]; simp only [C_pow, map_sub, map_mul, map_neg]; ring
    · apply φ.injective; change φ (φ.symm (X 1)) = _
      rw [φ.apply_symm_apply]; simp only [map_add, map_mul, map_C, h0, h1]
      have hid : C (u ^ 2) * (X 1 : R) = X 1 := by rw [show u = a * e - b * d from rfl, hdet]; simp
      calc (X 1 : R) = C (u ^ 2) * X 1 := hid.symm
        _ = _ := by dsimp [u]; simp only [C_pow, map_sub, map_mul, map_neg]; ring

private lemma aeval_comp_eq {D : Type*} [CommRing D] (p q : Polynomial D)
    (x : MvPolynomial (Fin 2) D) :
    Polynomial.aeval (Polynomial.aeval x q) p = Polynomial.aeval x (p.comp q) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp [Polynomial.add_comp, map_add, h₁, h₂]
  | monomial n a => simp [Polynomial.monomial_comp, Polynomial.aeval_monomial]

private lemma isTri_mul {φ ψ : Aut} (hφ : isTri φ) (hψ : isTri ψ) : isTri (φ * ψ) := by
  rcases hφ with ⟨a₁, b₁, c₁, p₁, h₁0, h₁1⟩
  rcases hψ with ⟨a₂, b₂, c₂, p₂, h₂0, h₂1⟩
  refine ⟨a₁ * a₂, b₁ * b₂, (b₂ : ℤ) * c₁ + c₂,
    (a₂ : ℤ) • p₁ + p₂.comp (Polynomial.C (b₁ : ℤ) * Polynomial.X + Polynomial.C c₁), ?_, ?_⟩
  · change φ (ψ (X 0)) = _; rw [h₂0, map_add, map_mul, map_C, h₁0, map_aeval]
    simp only [h₁1, map_add, Units.val_mul, map_mul, zsmul_eq_mul]
    rw [← aeval_comp_eq]; simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
    ring
  · change φ (ψ (X 1)) = _; rw [h₂1]; simp only [map_add, map_mul, map_C, h₁1, Units.val_mul]; ring

private lemma isTri_inv {φ : Aut} (hφ : isTri φ) : isTri φ⁻¹ := by
  rcases hφ with ⟨a, b, c, p, h0, h1⟩
  let q : Polynomial ℤ :=
    Polynomial.C ((b⁻¹ : ℤˣ) : ℤ) * Polynomial.X + Polynomial.C (-((b⁻¹ : ℤˣ) : ℤ) * c)
  have hb : ((b : ℤ) * ((b⁻¹ : ℤˣ) : ℤ)) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have ha : ((a : ℤ) * ((a⁻¹ : ℤˣ) : ℤ)) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine ⟨a⁻¹, b⁻¹, -((b⁻¹ : ℤˣ) : ℤ) * c, -((a⁻¹ : ℤˣ) : ℤ) • p.comp q, ?_, ?_⟩
  · apply φ.injective; change φ (φ.symm (X 0)) = _
    rw [φ.apply_symm_apply, map_add, map_mul, map_C, h0, map_aeval, map_smul,
      ← aeval_comp_eq, h1]
    have hbC : C (b : ℤ) * C ((b⁻¹ : ℤˣ) : ℤ) = (1 : R) := by rw [← C_mul, hb, C_1]
    have haC : C (a : ℤ) * C ((a⁻¹ : ℤˣ) : ℤ) = (1 : R) := by rw [← C_mul, ha, C_1]
    have hq : Polynomial.aeval (C (b : ℤ) * X 1 + C c : R) q = X 1 := by
      simp only [q, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, C_neg]
      calc (C ((b⁻¹ : ℤˣ) : ℤ) * (C (b : ℤ) * X 1 + C c) + -C ((b⁻¹ : ℤˣ) : ℤ) * C c : R)
          = (C (b : ℤ) * C ((b⁻¹ : ℤˣ) : ℤ)) * X 1 := by ring
        _ = X 1 := by rw [hbC, one_mul]
    rw [hq, zsmul_eq_mul]
    rw [show ((-((a⁻¹ : ℤˣ) : ℤ) : ℤ) : R) = -C ((a⁻¹ : ℤˣ) : ℤ) by
      rw [← C_neg, ← MvPolynomial.algebraMap_eq]; rfl]
    calc (X 0 : R) = (C (a : ℤ) * C ((a⁻¹ : ℤˣ) : ℤ)) * X 0 := by rw [haC, one_mul]
      _ = _ := by ring
  · apply φ.injective; change φ (φ.symm (X 1)) = _
    rw [φ.apply_symm_apply]; simp only [map_add, map_mul, map_C, h1]
    have hbC : C (b : ℤ) * C ((b⁻¹ : ℤˣ) : ℤ) = (1 : R) := by rw [← C_mul, hb, C_1]
    calc (X 1 : R) = (C (b : ℤ) * C ((b⁻¹ : ℤˣ) : ℤ)) * X 1 := by rw [hbC, one_mul]
      _ = _ := by simp only [C_neg]; ring

private lemma homogeneousComponent_mul_top {p q : R} {m n : ℕ}
    (hp : p.totalDegree ≤ m) (hq : q.totalDegree ≤ n) :
    homogeneousComponent (m + n) (p * q) =
      homogeneousComponent m p * homogeneousComponent n q := by
  ext d; rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have hdeg : x.1.degree + x.2.degree = m + n := by rw [← map_add, hx', hd]
    by_cases h1 : coeff x.1 p = 0
    · rw [coeff_homogeneousComponent, h1]; simp only [ite_self, zero_mul]
    · by_cases h2 : coeff x.2 q = 0
      · rw [coeff_homogeneousComponent, coeff_homogeneousComponent, h2]; simp only [ite_self, mul_zero]
      · have hx1 : x.1.degree ≤ m := (le_totalDegree (mem_support_iff.2 h1)).trans hp
        have hx2 : x.2.degree ≤ n := (le_totalDegree (mem_support_iff.2 h2)).trans hq
        rw [coeff_homogeneousComponent, coeff_homogeneousComponent,
          if_pos (show x.1.degree = m by omega), if_pos (show x.2.degree = n by omega)]
  · symm; refine Finset.sum_eq_zero fun x hx => ?_
    have hx' : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exact absurd (by rw [← hx', map_add, h1, h2]) hd
    all_goals simp

private lemma homogeneousComponent_pow_top (p : R) :
    ∀ k : ℕ, homogeneousComponent (k * p.totalDegree) (p ^ k) =
      (homogeneousComponent p.totalDegree p) ^ k
  | 0 => by simp [homogeneousComponent_zero]
  | k + 1 => by
    rw [pow_succ, pow_succ, show (k + 1) * p.totalDegree = k * p.totalDegree + p.totalDegree by ring,
      homogeneousComponent_mul_top (totalDegree_pow p k |>.trans (Nat.le_refl _)) (le_refl _),
      homogeneousComponent_pow_top p k]

private lemma homogeneousComponent_totalDegree_ne_zero {p : R} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  have hsup : p.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hp)
  obtain ⟨d, hd, hdeg⟩ := Finset.exists_mem_eq_sup p.support hsup Finsupp.degree
  intro h0; have hc := congr_arg (coeff d) h0
  rw [coeff_homogeneousComponent, coeff_zero, if_pos] at hc
  · exact (mem_support_iff.1 hd) hc
  · rw [totalDegree]; exact hdeg.symm

private lemma totalDegree_C_mul_le (c : ℤ) (p : R) : (C c * p).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add]

private lemma totalDegree_C_mul_eq {c : ℤ} (hc : c ≠ 0) (p : R) :
    (C c * p).totalDegree = p.totalDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · refine le_antisymm (totalDegree_C_mul_le c p) ?_
    have hne : C c * homogeneousComponent p.totalDegree p ≠ 0 :=
      mul_ne_zero (mt C_eq_zero.1 hc) (homogeneousComponent_totalDegree_ne_zero hp)
    rw [← homogeneousComponent_C_mul] at hne
    by_contra hlt; push Not at hlt
    exact hne (homogeneousComponent_eq_zero p.totalDegree (C c * p) hlt)

private lemma totalDegree_C_mul_add_C {c d : ℤ} (hc : c ≠ 0) {p : R} (hp : 1 ≤ p.totalDegree) :
    (C c * p + C d).totalDegree = p.totalDegree := by
  have h1 : (C d : R).totalDegree < (C c * p).totalDegree := by
    rw [totalDegree_C, totalDegree_C_mul_eq hc]; omega
  rw [totalDegree_add_eq_left_of_totalDegree_lt h1, totalDegree_C_mul_eq hc]

private def CaseA (φ : Aut) : Prop :=
  1 ≤ (φ (X 0)).totalDegree ∧ (φ (X 0)).totalDegree ≤ (φ (X 1)).totalDegree

private def CaseJ (φ : Aut) : Prop :=
  1 ≤ (φ (X 1)).totalDegree ∧ (φ (X 1)).totalDegree < (φ (X 0)).totalDegree ∧
  ∃ (k : ℕ) (c : ℤ), 2 ≤ k ∧
    homogeneousComponent (φ (X 0)).totalDegree (φ (X 0)) =
      C c * (homogeneousComponent (φ (X 1)).totalDegree (φ (X 1))) ^ k

private lemma totalDegree_linear {a b c : ℤ} (ha : a ≠ 0 ∨ b ≠ 0) :
    (C a * X 0 + C b * X 1 + C c : R).totalDegree = 1 := by
  refine le_antisymm ((totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
    (max_le ((totalDegree_C_mul_le a _).trans (by simp [totalDegree_X]))
      ((totalDegree_C_mul_le b _).trans (by simp [totalDegree_X]))))
    (by rw [totalDegree_C]; omega))) ?_
  by_contra hlt
  have hr := totalDegree_eq_zero_iff_eq_C.1 (by omega : (C a * X 0 + C b * X 1 + C c : R).totalDegree = 0)
  have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
    intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
  have hz0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
  have hz1 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
  rcases ha with ha | hb
  · have := congr_arg (coeff (Finsupp.single 0 1)) hr
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C, h01.symm, hz0, ↓reduceIte,
      mul_one, mul_zero, add_zero] at this
    exact ha this
  · have := congr_arg (coeff (Finsupp.single 1 1)) hr
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C, h01, hz1, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at this
    exact hb this

private lemma caseA_of_isAff {g : Aut} (hg : isAff g) : CaseA g := by
  rcases hg with ⟨a, b, c, d, e, f, hu, hg0, hg1⟩
  have hab : a ≠ 0 ∨ b ≠ 0 := by by_contra h; push Not at h; simp [h.1, h.2] at hu
  have hde : d ≠ 0 ∨ e ≠ 0 := by by_contra h; push Not at h; simp [h.1, h.2] at hu
  rw [CaseA, hg0, hg1, totalDegree_linear hab, totalDegree_linear hde]; exact ⟨le_rfl, le_rfl⟩

private lemma step_aff {φ g : Aut} (hφ : CaseJ φ) (hg : isAff g) (hnt : ¬ isTri g) :
    CaseA (φ * g) := by
  rcases hφ with ⟨h1, hlt, _⟩
  rcases hg with ⟨a, b, c, d, e, f, hu, hg0, hg1⟩
  have hd : d ≠ 0 := by
    intro hd0; subst hd0
    have hua : IsUnit a := isUnit_of_mul_isUnit_left (by simpa using hu)
    have hue : IsUnit e := isUnit_of_mul_isUnit_right (by simpa using hu)
    exact hnt ⟨hua.unit, hue.unit, f, Polynomial.C c + Polynomial.C b * Polynomial.X,
      by simp [hg0]; ring, by simp [hg1]⟩
  have hF1_deg : ((φ * g) (X 1)).totalDegree = (φ (X 0)).totalDegree := by
    change (φ (g (X 1))).totalDegree = _; rw [hg1]; simp only [map_add, map_mul, map_C]
    have hlt' : (C e * φ (X 1) + C f).totalDegree < (C d * φ (X 0)).totalDegree := by
      rw [totalDegree_C_mul_eq hd]
      exact (totalDegree_add _ _).trans_lt (max_lt ((totalDegree_C_mul_le e _).trans_lt hlt)
        (by rw [totalDegree_C]; omega))
    rw [add_assoc, totalDegree_add_eq_left_of_totalDegree_lt hlt', totalDegree_C_mul_eq hd]
  have hF0_le : ((φ * g) (X 0)).totalDegree ≤ (φ (X 0)).totalDegree := by
    change (φ (g (X 0))).totalDegree ≤ _; rw [hg0]; simp only [map_add, map_mul, map_C]
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
      (totalDegree_C_mul_le a _) ((totalDegree_C_mul_le b _).trans (by omega)))) ?_)
    rw [totalDegree_C]; omega
  have hF0_pos : 1 ≤ ((φ * g) (X 0)).totalDegree := by
    change 1 ≤ (φ (g (X 0))).totalDegree; rw [hg0]; simp only [map_add, map_mul, map_C]
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun hb0 => by subst hb0; simp at hu
      rw [map_zero, zero_mul, zero_add, totalDegree_C_mul_add_C hb h1]; exact h1
    · have hlt' : (C b * φ (X 1) + C c).totalDegree < (C a * φ (X 0)).totalDegree := by
        rw [totalDegree_C_mul_eq ha]
        exact (totalDegree_add _ _).trans_lt (max_lt ((totalDegree_C_mul_le b _).trans_lt hlt)
          (by rw [totalDegree_C]; omega))
      rw [add_assoc, totalDegree_add_eq_left_of_totalDegree_lt hlt', totalDegree_C_mul_eq ha]; omega
  exact ⟨hF0_pos, hF0_le.trans_eq hF1_deg.symm⟩

private lemma step_tri {φ g : Aut} (hφ : CaseA φ) (hg : isTri g) (hna : ¬ isAff g) :
    CaseJ (φ * g) := by
  rcases hφ with ⟨h0, hle⟩
  rcases hg with ⟨a, b, c, p, hg0, hg1⟩
  have hpdeg : 2 ≤ p.natDegree := by
    by_contra hp
    have hpeq : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
      ext i
      rcases i with _ | _ | i
      · simp
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Nat.one_ne_zero, ↓reduceIte, mul_one, zero_add]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_add,
          Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          if_neg (by omega), if_neg (by omega)]; ring
    refine hna ⟨(a : ℤ), p.coeff 1, p.coeff 0, 0, (b : ℤ), c, ?_, ?_, ?_⟩
    · simp only [mul_zero, sub_zero]; exact a.isUnit.mul b.isUnit
    · rw [hg0]; conv_lhs => rw [hpeq]
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq]; ring
    · rw [hg1]; simp
  set F₀ := φ (X 0); set F₁ := φ (X 1)
  have hF₁_pos : 1 ≤ F₁.totalDegree := h0.trans hle
  have hF₁_ne : F₁ ≠ 0 := fun h => by simp [h] at hF₁_pos
  have hb0 : (b : ℤ) ≠ 0 := b.ne_zero
  have hG1 : (φ (g (X 1))).totalDegree = F₁.totalDegree := by
    rw [hg1]; simp only [map_add, map_mul, map_C]; exact totalDegree_C_mul_add_C hb0 hF₁_pos
  have hG1_hom : homogeneousComponent F₁.totalDegree (φ (g (X 1))) =
      C (b : ℤ) * homogeneousComponent F₁.totalDegree F₁ := by
    rw [hg1]; simp only [map_add, map_mul, map_C, homogeneousComponent_C_mul]
    rw [homogeneousComponent_eq_zero F₁.totalDegree (C c) (by rw [totalDegree_C]; omega), add_zero]
  have hlc : p.leadingCoeff ≠ 0 := by
    intro hlc0; rw [Polynomial.leadingCoeff_eq_zero.1 hlc0] at hpdeg; simp at hpdeg
  set k := p.natDegree
  have hk2 : 2 ≤ k := hpdeg
  have hlead_deg : (C p.leadingCoeff * F₁ ^ k).totalDegree = k * F₁.totalDegree := by
    refine le_antisymm ((totalDegree_C_mul_le _ _).trans
      ((totalDegree_pow F₁ k).trans (Nat.mul_le_mul_right _ (le_refl _)))) ?_
    have hne : C p.leadingCoeff * (homogeneousComponent F₁.totalDegree F₁) ^ k ≠ 0 :=
      mul_ne_zero (mt C_eq_zero.1 hlc) (pow_ne_zero _ (homogeneousComponent_totalDegree_ne_zero hF₁_ne))
    rw [← homogeneousComponent_pow_top, ← homogeneousComponent_C_mul] at hne
    by_contra hlt; push Not at hlt
    exact hne (homogeneousComponent_eq_zero (k * F₁.totalDegree) (C p.leadingCoeff * F₁ ^ k) hlt)
  have hsum_split : Polynomial.aeval F₁ p =
      (∑ i ∈ Finset.range k, C (p.coeff i) * F₁ ^ i) + C p.leadingCoeff * F₁ ^ k := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, Polynomial.leadingCoeff]
    simp only [k, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have hrem : (∑ i ∈ Finset.range k, C (p.coeff i) * F₁ ^ i).totalDegree < k * F₁.totalDegree := by
    have hle_sum : (∑ i ∈ Finset.range k, C (p.coeff i) * F₁ ^ i).totalDegree ≤
        (k - 1) * F₁.totalDegree := totalDegree_finsetSum_le fun i hi => by
      have hi' : i ≤ k - 1 := by have := Finset.mem_range.1 hi; omega
      exact (totalDegree_C_mul_le _ _).trans ((totalDegree_pow F₁ i).trans (Nat.mul_le_mul_right _ hi'))
    have hlt_mul : (k - 1) * F₁.totalDegree < k * F₁.totalDegree := by
      have : (k - 1) * F₁.totalDegree + F₁.totalDegree = k * F₁.totalDegree := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
    omega
  have hrest_lt : (C (a : ℤ) * F₀ + ∑ i ∈ Finset.range k, C (p.coeff i) * F₁ ^ i).totalDegree <
      (C p.leadingCoeff * F₁ ^ k).totalDegree := by
    rw [hlead_deg]; refine (totalDegree_add _ _).trans_lt (max_lt ?_ hrem)
    exact (totalDegree_C_mul_le _ _).trans_lt (by nlinarith)
  have hG0_eq : (φ * g) (X 0) =
      (C (a : ℤ) * F₀ + ∑ i ∈ Finset.range k, C (p.coeff i) * F₁ ^ i) +
      C p.leadingCoeff * F₁ ^ k := by
    change φ (g (X 0)) = _; rw [hg0, map_add, map_mul, map_C, map_aeval, hsum_split, add_assoc]
  have hG0_deg : ((φ * g) (X 0)).totalDegree = k * F₁.totalDegree := by
    rw [hG0_eq, totalDegree_add_eq_right_of_totalDegree_lt hrest_lt, hlead_deg]
  refine ⟨by rw [show (φ * g) (X 1) = φ (g (X 1)) from rfl, hG1]; exact hF₁_pos,
    by rw [show (φ * g) (X 1) = φ (g (X 1)) from rfl, hG1, hG0_deg]; nlinarith,
    k, p.leadingCoeff * (b : ℤ) ^ k, hk2, ?_⟩
  rw [hG0_deg, hG0_eq, map_add,
    homogeneousComponent_eq_zero (k * F₁.totalDegree) _ (hrest_lt.trans_eq hlead_deg),
    zero_add, homogeneousComponent_C_mul, homogeneousComponent_pow_top,
    show (φ * g) (X 1) = φ (g (X 1)) from rfl, hG1, hG1_hom, mul_pow, ← C_pow]
  have hbk : (b : ℤ) ^ k * (b : ℤ) ^ k = 1 := by
    rw [← mul_pow, ← Units.val_mul]; rcases Int.units_eq_one_or b with rfl | rfl <;> simp
  calc C p.leadingCoeff * (homogeneousComponent F₁.totalDegree F₁) ^ k
      = C (p.leadingCoeff * ((b : ℤ) ^ k * (b : ℤ) ^ k)) *
          (homogeneousComponent F₁.totalDegree F₁) ^ k := by rw [hbk, mul_one]
    _ = C (p.leadingCoeff * (b : ℤ) ^ k) *
          (C (b : ℤ) ^ k * (homogeneousComponent F₁.totalDegree F₁) ^ k) := by
          simp only [C_mul, C_pow]; ring
    _ = C (p.leadingCoeff * (b : ℤ) ^ k) *
          (C ((b : ℤ) ^ k) * (homogeneousComponent F₁.totalDegree F₁) ^ k) := by rw [C_pow]

private lemma gen_invariant :
    ∀ (L : List Aut), (∀ g ∈ L, isAff g ∨ isTri g) →
      (∀ M : List Aut, (∀ g ∈ M, isAff g ∨ isTri g) → M.prod = L.prod → L.length ≤ M.length) →
      match L.getLast? with
      | none => CaseA L.prod
      | some h => (isAff h → CaseA L.prod) ∧ (isTri h ∧ ¬ isAff h → CaseJ L.prod) := by
  intro L hL hmin
  induction L using List.reverseRecOn with
  | nil => simp [CaseA, totalDegree_X]
  | append_singleton L g ih =>
    have hL' : ∀ x ∈ L, isAff x ∨ isTri x := fun x hx => hL x (List.mem_append_left _ hx)
    have hg : isAff g ∨ isTri g := hL g (List.mem_append_right _ (List.mem_singleton.2 rfl))
    have hmin' : ∀ M : List Aut, (∀ x ∈ M, isAff x ∨ isTri x) → M.prod = L.prod → L.length ≤ M.length := by
      intro M hM hMp
      have hlen := hmin (M ++ [g]) (fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact hM x hx
        · simp at hx; subst hx; exact hg) (by simp [hMp])
      simp only [List.length_append, List.length_singleton] at hlen; omega
    specialize ih hL' hmin'
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil g [])]
    simp only [List.getLast?_singleton, List.prod_append, List.prod_singleton]
    cases L using List.reverseRecOn with
    | nil =>
      simp only [List.prod_nil, one_mul]
      have hA1 : CaseA (1 : Aut) := by simp [CaseA, totalDegree_X]
      exact ⟨fun hga => caseA_of_isAff hga, fun ⟨hgt, hna⟩ => by simpa using step_tri hA1 hgt hna⟩
    | append_singleton L₀ h =>
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil h [])] at ih
      simp only [List.getLast?_singleton] at ih
      have hh : isAff h ∨ isTri h := hL' h (List.mem_append_right _ (List.mem_singleton.2 rfl))
      have hnot_aff : ¬ (isAff h ∧ isAff g) := by
        rintro ⟨hha, hga⟩
        have hlen := hmin (L₀ ++ [h * g]) (fun x hx => by
          rcases List.mem_append.1 hx with hx | hx
          · exact hL' x (List.mem_append_left _ hx)
          · simp at hx; subst hx; exact Or.inl (isAff_mul hha hga)) (by simp)
        simp only [List.length_append, List.length_singleton] at hlen; omega
      have hnot_tri : ¬ (isTri h ∧ isTri g) := by
        rintro ⟨hht, hgt⟩
        have hlen := hmin (L₀ ++ [h * g]) (fun x hx => by
          rcases List.mem_append.1 hx with hx | hx
          · exact hL' x (List.mem_append_left _ hx)
          · simp at hx; subst hx; exact Or.inr (isTri_mul hht hgt)) (by simp)
        simp only [List.length_append, List.length_singleton] at hlen; omega
      refine ⟨fun hga => ?_, fun ⟨hgt, hna⟩ => ?_⟩
      · have hht : isTri h ∧ ¬ isAff h := ⟨hh.resolve_left (fun hha => hnot_aff ⟨hha, hga⟩),
          fun hha => hnot_aff ⟨hha, hga⟩⟩
        exact step_aff (ih.2 hht) hga (fun hgt => hnot_tri ⟨hht.1, hgt⟩)
      · exact step_tri (ih.1 (hh.resolve_right (fun hht => hnot_tri ⟨hht, hgt⟩))) hgt hna

private lemma mem_sup_implies_case (φ : Aut)
    (hφ : φ ∈ affineSubgroup ℤ ⊔ triangularSubgroup ℤ) : CaseA φ ∨ CaseJ φ := by
  let H : Subgroup Aut :=
    { carrier := {ψ | ∃ L : List Aut, (∀ g ∈ L, isAff g ∨ isTri g) ∧ L.prod = ψ}
      one_mem' := ⟨[], by simp, rfl⟩
      mul_mem' := by
        rintro x y ⟨L₁, hL₁, rfl⟩ ⟨L₂, hL₂, rfl⟩
        exact ⟨L₁ ++ L₂, fun g hg => (List.mem_append.1 hg).elim (hL₁ g) (hL₂ g), by simp⟩
      inv_mem' := by
        rintro x ⟨L, hL, rfl⟩
        refine ⟨L.reverse.map Inv.inv, fun g hg => ?_, ?_⟩
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hg
          exact (hL u (List.mem_reverse.1 hu)).elim (fun h => Or.inl (isAff_inv h))
            (fun h => Or.inr (isTri_inv h))
        · induction L with
          | nil => simp
          | cons a t ih =>
            rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
              List.prod_singleton, List.prod_cons, mul_inv_rev, ih fun g hg => hL g (List.mem_cons_of_mem _ hg)] }
  have hle : affineSubgroup ℤ ⊔ triangularSubgroup ℤ ≤ H := by
    refine sup_le ?_ ?_
    · rw [affineSubgroup, Subgroup.closure_le]
      intro g hg; exact ⟨[g], fun x hx => by simp at hx; subst hx; exact Or.inl hg, by simp⟩
    · rw [triangularSubgroup, Subgroup.closure_le]
      intro g hg; exact ⟨[g], fun x hx => by simp at hx; subst hx; exact Or.inr hg, by simp⟩
  classical
  let P (n : ℕ) : Prop := ∃ L : List Aut, L.length = n ∧ (∀ g ∈ L, isAff g ∨ isTri g) ∧ L.prod = φ
  have hex : ∃ n, P n := by obtain ⟨L, hL, hp⟩ := hle hφ; exact ⟨L.length, L, rfl, hL, hp⟩
  obtain ⟨L, hlen, hL, hp⟩ := Nat.find_spec hex
  have hmin : ∀ M : List Aut, (∀ g ∈ M, isAff g ∨ isTri g) → M.prod = L.prod → L.length ≤ M.length :=
    fun M hM hMp => hlen ▸ Nat.find_min' hex ⟨M, rfl, hM, hMp.trans hp⟩
  have hinv := gen_invariant L hL hmin; rw [hp] at hinv
  rcases hlast : L.getLast? with _ | h
  · rw [hlast] at hinv; exact Or.inl hinv
  · rw [hlast] at hinv
    rcases hL h (List.mem_of_getLast? hlast) with ha | ht
    · exact Or.inl (hinv.1 ha)
    · by_cases ha : isAff h
      · exact Or.inl (hinv.1 ha)
      · exact Or.inr (hinv.2 ⟨ht, ha⟩)

private noncomputable def gPoly : R := 2 * X 0 + X 1 ^ 2
private noncomputable def sx : R := X 0 + 2 * X 1 * gPoly - 2 * gPoly ^ 2
private noncomputable def sy : R := X 1 - 2 * gPoly
private noncomputable def ix : R := X 0 - 2 * X 1 * gPoly - 2 * gPoly ^ 2
private noncomputable def iy : R := X 1 + 2 * gPoly

private noncomputable def sigmaAut : Aut :=
  AlgEquiv.ofAlgHom (aeval ![sx, sy]) (aeval ![ix, iy])
    (MvPolynomial.algHom_ext fun i => by
      fin_cases i
      · change aeval ![sx, sy] (aeval ![ix, iy] (X 0)) = X 0
        rw [aeval_X, Matrix.cons_val_zero, ix, gPoly]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [sx, sy, gPoly]; ring
      · change aeval ![sx, sy] (aeval ![ix, iy] (X 1)) = X 1
        rw [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, iy, gPoly]
        simp only [map_add, map_mul, map_pow, map_ofNat, aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [sx, sy, gPoly]; ring)
    (MvPolynomial.algHom_ext fun i => by
      fin_cases i
      · change aeval ![ix, iy] (aeval ![sx, sy] (X 0)) = X 0
        rw [aeval_X, Matrix.cons_val_zero, sx, gPoly]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [ix, iy, gPoly]; ring
      · change aeval ![ix, iy] (aeval ![sx, sy] (X 1)) = X 1
        rw [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sy, gPoly]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [ix, iy, gPoly]; ring)

end OMA.P259202

open OMA.S_mo_259202 OMA.P259202 MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259202.main) := by
  intro hmain
  have hnz : ¬ IsField ℤ := fun hf => by
    obtain ⟨q, hq⟩ := hf.mul_inv_cancel (by norm_num : (2 : ℤ) ≠ 0); omega
  have hmem : sigmaAut ∈ affineSubgroup ℤ ⊔ triangularSubgroup ℤ := by rw [hmain ℤ hnz]; trivial
  let low0 : R := C (-8) * (X 0 * X 1 ^ 2) + C 2 * X 1 ^ 3 - C 8 * X 0 ^ 2 + C 4 * (X 0 * X 1) + X 0
  let low1 : R := C (-4) * X 0 + X 1
  have h0 : sigmaAut (X 0) = C (-2) * X 1 ^ 4 + low0 := by
    simp [sigmaAut, sx, gPoly, low0]; ring
  have h1 : sigmaAut (X 1) = C (-2) * X 1 ^ 2 + low1 := by
    simp [sigmaAut, sy, gPoly, low1]; ring
  have hlow1_deg : low1.totalDegree ≤ 1 := (totalDegree_add _ _).trans (max_le
    ((totalDegree_C_mul_le _ _).trans (by simp [totalDegree_X])) (by simp [totalDegree_X]))
  have hlow0_deg : low0.totalDegree ≤ 3 := by
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
      ((totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)) ?_))
      (by simp [totalDegree_X]))
    · exact (totalDegree_C_mul_le _ _).trans ((totalDegree_mul _ _).trans
        (by simp [totalDegree_X, totalDegree_X_pow]))
    · exact (totalDegree_C_mul_le _ _).trans (by simp [totalDegree_X_pow])
    · exact (totalDegree_C_mul_le _ _).trans (by simp [totalDegree_X_pow])
    · exact (totalDegree_C_mul_le _ _).trans ((totalDegree_mul _ _).trans (by simp [totalDegree_X]))
  have hlead2 : (C (-2) * X 1 ^ 2 : R).totalDegree = 2 := by
    rw [totalDegree_C_mul_eq (by norm_num), totalDegree_X_pow]
  have hlead4 : (C (-2) * X 1 ^ 4 : R).totalDegree = 4 := by
    rw [totalDegree_C_mul_eq (by norm_num), totalDegree_X_pow]
  have hdeg1 : (sigmaAut (X 1)).totalDegree = 2 := by
    rw [h1, totalDegree_add_eq_left_of_totalDegree_lt (by omega), hlead2]
  have hdeg0 : (sigmaAut (X 0)).totalDegree = 4 := by
    rw [h0, totalDegree_add_eq_left_of_totalDegree_lt (by omega), hlead4]
  rcases mem_sup_implies_case sigmaAut hmem with hA | hJ
  · linarith [hA.2]
  · obtain ⟨_, _, k, c, hk, hhom⟩ := hJ
    rw [hdeg0, hdeg1, h0, h1, map_add _ (C (-2) * X 1 ^ 4) low0,
      map_add _ (C (-2) * X 1 ^ 2) low1,
      homogeneousComponent_eq_zero 4 low0 (by omega),
      homogeneousComponent_eq_zero 2 low1 (by omega), add_zero, add_zero] at hhom
    have hev := congr_arg (eval ![0, 1]) hhom
    rw [homogeneousComponent_of_mem ((isHomogeneous_X_pow 1 4).C_mul (-2)),
      homogeneousComponent_of_mem ((isHomogeneous_X_pow 1 2).C_mul (-2)),
      if_pos rfl, if_pos rfl] at hev
    simp only [map_mul, map_pow, eval_X, eval_C, Matrix.cons_val_one, Matrix.cons_val_zero,
      one_pow, mul_one] at hev
    have hdvd : (4 : ℤ) ∣ (-2 : ℤ) := by
      rw [hev]
      have h2k : (4 : ℤ) ∣ (-2 : ℤ) ^ k := by
        rw [show k = 2 + (k - 2) by omega, pow_add]; exact dvd_mul_of_dvd_left (by norm_num) _
      exact dvd_mul_of_dvd_right h2k c
    omega
