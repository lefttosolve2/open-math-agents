import OMAStatements.S_mo_159371

namespace TwistedLoopOrbit

open Matrix
open scoped Matrix

def orbit {F : Type*} [CommRing F] (A B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  ∃ P : Matrix (Fin 2) (Fin 2) F, P.det = 1 ∧ P * A = B * P

def representative {F : Type*} [Field F] (q s : F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, -q / s; s, 0]

theorem determinant_invariant {F : Type*} [CommRing F] {A B : Matrix (Fin 2) (Fin 2) F}
    (h : orbit A B) : A.det = B.det := by
  obtain ⟨P, hP, h⟩ := h
  simpa [Matrix.det_mul, hP] using congrArg Matrix.det h

section Field

variable {F : Type*} [Field F]

theorem normal_orbit_iff {q s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    orbit (representative q s) (representative q t) ↔
      ∃ x y : F, s / t = x ^ 2 + q * y ^ 2 := by
  constructor
  · rintro ⟨P, hP, h⟩
    have hb : P 0 1 * s = -q / t * P 1 0 := by
      simpa [representative, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) h
    have hd : P 1 1 * s = t * P 0 0 := by
      simpa [representative, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 1 0) h
    have hb' := (eq_div_iff hs).2 hb
    have hd' := (eq_div_iff hs).2 hd
    refine ⟨P 0 0, P 1 0 / t, ?_⟩
    calc
      s / t = s / t * (P 0 0 * P 1 1 - P 0 1 * P 1 0) := by
        rw [← Matrix.det_fin_two, hP, mul_one]
      _ = P 0 0 ^ 2 + q * (P 1 0 / t) ^ 2 := by
        rw [hb', hd']
        field_simp [hs, ht]
        <;> ring
  · rintro ⟨x, y, hxy⟩
    let P : Matrix (Fin 2) (Fin 2) F := !![x, -q * y / s; t * y, t * x / s]
    refine ⟨P, ?_, ?_⟩
    · calc
        P.det = t / s * (x ^ 2 + q * y ^ 2) := by
          simp [P, Matrix.det_fin_two]
          field_simp [hs]
          <;> ring
        _ = 1 := by rw [← hxy]; field_simp [hs, ht]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, representative, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [hs, ht] <;> ring

theorem cyclic_normal_form (a b c x y : F)
    (hs : x * (c * x - a * y) - y * (a * x + b * y) ≠ 0) :
    orbit (representative (-a ^ 2 - b * c)
      (x * (c * x - a * y) - y * (a * x + b * y))) !![a, b; c, -a] := by
  let s := x * (c * x - a * y) - y * (a * x + b * y)
  change s ≠ 0 at hs
  let P : Matrix (Fin 2) (Fin 2) F := !![x, (a * x + b * y) / s; y, (c * x - a * y) / s]
  refine ⟨P, ?_, ?_⟩
  · simp [P, Matrix.det_fin_two]
    field_simp [hs]
    dsimp [s]
    ring
  · change P * representative (-a ^ 2 - b * c) s = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, representative, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hs] <;> ring

theorem admits_normal_form (two_ne_zero : (2 : F) ≠ 0) (a b c : F)
    (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ s : F, s ≠ 0 ∧ orbit (representative (-a ^ 2 - b * c) s) !![a, b; c, -a] := by
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · have ha : a ≠ 0 := by simpa [hb, hc] using h
      have hs : -a - a ≠ 0 := by
        rw [show -a - a = -(2 * a) by ring]
        exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero ha)
      refine ⟨-a - a, hs, ?_⟩
      have h' := cyclic_normal_form a b c 1 1 (by simpa [hb,hc] using hs)
      simpa [hb,hc] using h'
    · have h' := cyclic_normal_form a b c 0 1 (by simpa using hb)
      exact ⟨-b, neg_ne_zero.mpr hb, by simpa using h'⟩
  · have h' := cyclic_normal_form a b c 1 0 (by simpa using hc)
    exact ⟨c, hc, by simpa using h'⟩

end Field

end TwistedLoopOrbit


namespace TwistedLoopOrbit

open Matrix
open scoped Matrix

abbrev L := LaurentSeries ℂ

noncomputable def parameter : L := HahnSeries.single 1 1

theorem parameter_ne_zero : parameter ≠ 0 := HahnSeries.single_ne_zero one_ne_zero

def doubling : ℤ →+ ℤ where
  toFun i := 2 * i
  map_zero' := by simp
  map_add' i j := by ring

theorem doubling_inj : Function.Injective doubling := by
  intro i j h
  change 2 * i = 2 * j at h
  omega

theorem doubling_le (i j : ℤ) : doubling i ≤ doubling j ↔ i ≤ j := by
  change 2 * i ≤ 2 * j ↔ i ≤ j
  omega

noncomputable def embed : L →+* L :=
  HahnSeries.embDomainRingHom doubling doubling_inj doubling_le

@[simp] theorem embed_coeff (x : L) (n : ℤ) : (embed x).coeff (2 * n) = x.coeff n :=
  HahnSeries.embDomain_coeff

theorem embed_coeff_odd (x : L) (n : ℤ) (hn : n % 2 = 1) : (embed x).coeff n = 0 := by
  apply HahnSeries.embDomain_notin_image_support
  rintro ⟨i, hi, h⟩
  change 2 * i = n at h
  omega

theorem embed_injective : Function.Injective embed := by
  intro x y h
  ext n
  simpa only [embed_coeff] using congrArg (fun z : L => z.coeff (2 * n)) h

def evenSeries (x : L) : Prop := ∀ n : ℤ, n % 2 = 1 → x.coeff n = 0
def oddSeries (x : L) : Prop := ∀ n : ℤ, n % 2 = 0 → x.coeff n = 0

noncomputable def extractEven (x : L) : L :=
  HahnSeries.ofSuppBddBelow (fun n => x.coeff (2 * n)) (by
    refine ⟨min x.order 0, ?_⟩
    intro n hn
    have hn' : x.coeff (2 * n) ≠ 0 := hn
    have h := HahnSeries.order_le_of_coeff_ne_zero hn'
    omega)

theorem even_iff_embed (x : L) : evenSeries x ↔ ∃ y, embed y = x := by
  constructor
  · intro hx
    refine ⟨extractEven x, ?_⟩
    ext n
    by_cases hn : n % 2 = 0
    · have he : n = 2 * (n / 2) := by omega
      conv_lhs => rw [he, embed_coeff]
      exact congrArg x.coeff he.symm
    · have ho : n % 2 = 1 := by omega
      rw [embed_coeff_odd _ _ ho, hx _ ho]
  · rintro ⟨y, rfl⟩
    exact embed_coeff_odd y

theorem parameter_inv : parameter⁻¹ = (HahnSeries.single (-1) 1 : L) := by
  apply inv_eq_of_mul_eq_one_right
  change (HahnSeries.single 1 1 : L) * HahnSeries.single (-1) 1 = 1
  rw [HahnSeries.single_mul_single]
  norm_num

theorem odd_iff_embed_shift (ε : ℤ) (hε : ε % 2 = 1) (x : L) :
    oddSeries x ↔ ∃ y, (HahnSeries.single ε 1 : L) * embed y = x := by
  constructor
  · intro hx
    have he : evenSeries ((HahnSeries.single (-ε) 1 : L) * x) := by
      intro n hn
      rw [HahnSeries.coeff_single_mul, one_mul]
      exact hx _ (by omega)
    obtain ⟨y, hy⟩ := (even_iff_embed _).mp he
    refine ⟨y, ?_⟩
    rw [hy, ← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, one_mul]
    change 1 * x = x
    simp
  · rintro ⟨y, rfl⟩ n hn
    rw [HahnSeries.coeff_single_mul, one_mul]
    exact embed_coeff_odd y _ (by omega)

def twisted (A : Matrix (Fin 2) (Fin 2) L) : Prop :=
  evenSeries (A 0 0) ∧ oddSeries (A 0 1) ∧ oddSeries (A 1 0) ∧ evenSeries (A 1 1)

noncomputable def twist (A : Matrix (Fin 2) (Fin 2) L) : Matrix (Fin 2) (Fin 2) L :=
  !![embed (A 0 0), parameter * embed (A 0 1);
     parameter⁻¹ * embed (A 1 0), embed (A 1 1)]

theorem twist_range (A : Matrix (Fin 2) (Fin 2) L) : twisted A ↔ ∃ B, twist B = A := by
  constructor
  · rintro ⟨ha, hb, hc, hd⟩
    obtain ⟨a, ha⟩ := (even_iff_embed _).mp ha
    obtain ⟨b, hb⟩ := (odd_iff_embed_shift 1 (by decide) _).mp hb
    obtain ⟨c, hc⟩ := (odd_iff_embed_shift (-1) (by decide) _).mp hc
    obtain ⟨d, hd⟩ := (even_iff_embed _).mp hd
    refine ⟨!![a, b; c, d], ?_⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [twist] using ha
    · simpa [twist, parameter] using hb
    · simpa [twist, parameter_inv] using hc
    · simpa [twist] using hd
  · rintro ⟨B, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (even_iff_embed _).mpr ⟨B 0 0, rfl⟩
    · exact (odd_iff_embed_shift 1 (by decide) _).mpr ⟨B 0 1, rfl⟩
    · apply (odd_iff_embed_shift (-1) (by decide) _).mpr
      exact ⟨B 1 0, by simp [twist, parameter_inv]⟩
    · exact (even_iff_embed _).mpr ⟨B 1 1, rfl⟩

theorem twist_injective : Function.Injective twist := by
  intro A B h
  have h' (i j : Fin 2) := congrArg (fun C : Matrix (Fin 2) (Fin 2) L => C i j) h
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact embed_injective (h' 0 0)
  · exact embed_injective (mul_left_cancel₀ parameter_ne_zero (h' 0 1))
  · exact embed_injective (mul_left_cancel₀ (inv_ne_zero parameter_ne_zero) (h' 1 0))
  · exact embed_injective (h' 1 1)

theorem twist_mul (A B : Matrix (Fin 2) (Fin 2) L) :
    twist (A * B) = twist A * twist B := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [twist, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [parameter_ne_zero] <;> ring

theorem twist_det (A : Matrix (Fin 2) (Fin 2) L) : (twist A).det = embed A.det := by
  simp [twist, Matrix.det_fin_two]
  field_simp [parameter_ne_zero] <;> ring

theorem twist_trace (A : Matrix (Fin 2) (Fin 2) L) : (twist A).trace = embed A.trace := by
  simp [twist, Matrix.trace, Fin.sum_univ_two]

end TwistedLoopOrbit


namespace TwistedLoopOrbit

abbrev CoeffLaurent := LaurentSeries ℂ

theorem nat_cast_ne_zero_L (n : ℕ) (hn : n ≠ 0) : (n : CoeffLaurent) ≠ 0 := by
  intro h
  have hc : (n : ℂ) = 0 :=
    (HahnSeries.C : ℂ →+* CoeffLaurent).injective (by simpa using h)
  exact hn (by exact_mod_cast hc)

theorem power_series_square_root (f : PowerSeries ℂ) (hf : PowerSeries.constantCoeff f ≠ 0) :
    ∃ g : PowerSeries ℂ, g ^ 2 = f := by
  let c := PowerSeries.constantCoeff f
  change c ≠ 0 at hf
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  let p : PowerSeries ℂ := PowerSeries.C c⁻¹ * f - 1
  have hp : PowerSeries.constantCoeff p = 0 := by
    simp [p, ← show c = PowerSeries.constantCoeff f from rfl, hf]
  let φ : PowerSeries ℂ →ₐ[ℂ] PowerSeries ℂ :=
    PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' hp)
  have hφ : φ PowerSeries.X = p := by
    exact PowerSeries.substAlgHom_X _
  let b : PowerSeries ℂ := PowerSeries.binomialSeries ℂ (1 / 2 : ℚ)
  have hb : b ^ 2 = 1 + PowerSeries.X := by
    rw [pow_two, show b * b = PowerSeries.binomialSeries ℂ ((1 / 2 : ℚ) + 1 / 2) from
      (PowerSeries.binomialSeries_add (1 / 2 : ℚ) (1 / 2)).symm]
    rw [show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num]
    simpa using (PowerSeries.binomialSeries_nat (R := ℚ) (A := ℂ) 1)
  have hroot : (φ b) ^ 2 = PowerSeries.C c⁻¹ * f := by
    rw [← map_pow, hb, map_add, map_one, hφ]
    dsimp only [p]
    abel
  refine ⟨PowerSeries.C r * φ b, ?_⟩
  rw [mul_pow, ← map_pow, hr, hroot, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hf,
    map_one, one_mul]

noncomputable def monomial (n : ℤ) : CoeffLaurent := HahnSeries.single n 1

theorem monomial_add (m n : ℤ) : monomial (m + n) = monomial m * monomial n := by
  simp only [monomial, HahnSeries.single_mul_single, mul_one]

theorem monomial_sq (m : ℤ) : monomial m ^ 2 = monomial (2 * m) := by
  rw [pow_two, ← monomial_add]
  congr 1
  omega

theorem monomial_one_ne_zero : monomial 1 ≠ 0 := HahnSeries.single_ne_zero one_ne_zero

theorem square_classes (x : CoeffLaurent) (hx : x ≠ 0) :
    (∃ y : CoeffLaurent, x = y ^ 2) ∨ (∃ y : CoeffLaurent, x = monomial 1 * y ^ 2) := by
  have hconst : PowerSeries.constantCoeff x.powerSeriesPart ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff]
    simpa using hx
  obtain ⟨g, hg⟩ := power_series_square_root x.powerSeriesPart hconst
  let m := x.order / 2
  let y : CoeffLaurent := monomial m * (HahnSeries.ofPowerSeries ℤ ℂ) g
  have hy : y ^ 2 = monomial (2 * m) * (HahnSeries.ofPowerSeries ℤ ℂ) x.powerSeriesPart := by
    dsimp only [y]
    rw [mul_pow, monomial_sq, ← map_pow, hg]
  by_cases h : x.order % 2 = 0
  · left
    use y
    rw [hy, show 2 * m = x.order by dsimp [m]; omega]
    exact (LaurentSeries.single_order_mul_powerSeriesPart x).symm
  · right
    use y
    rw [hy, ← mul_assoc, ← monomial_add, show 1 + 2 * m = x.order by dsimp [m]; omega]
    exact (LaurentSeries.single_order_mul_powerSeriesPart x).symm

theorem monomial_one_not_square (y : CoeffLaurent) : monomial 1 ≠ y ^ 2 := by
  intro hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact monomial_one_ne_zero (by simpa using hy)
  have hv := congrArg HahnSeries.order hy
  rw [monomial, HahnSeries.order_single one_ne_zero, pow_two, HahnSeries.order_mul hy0 hy0] at hv
  omega

theorem norm_representation (q a : CoeffLaurent) (hq : q ≠ 0) (ha : a ≠ 0) :
    ∃ x y : CoeffLaurent, a = x ^ 2 + q * y ^ 2 := by
  rcases square_classes (-q) (neg_ne_zero.mpr hq) with ⟨b, hb⟩ | ⟨b, hb⟩
  · have hb0 : b ≠ 0 := by
      rintro rfl
      apply hq
      simpa using hb
    refine ⟨(a + 1) / 2, (a - 1) / (2 * b), ?_⟩
    rw [show q = -(b ^ 2) by linear_combination -hb]
    field_simp [hb0]
    <;> ring_nf
    <;> field_simp
    <;> simp [div_self, show (4 : CoeffLaurent) ≠ 0 from nat_cast_ne_zero_L 4 (by decide)]
  · rcases square_classes a ha with ⟨x, hx⟩ | ⟨r, hr⟩
    · exact ⟨x, 0, by simpa using hx⟩
    · have hb0 : b ≠ 0 := by
        rintro rfl
        apply hq
        simpa using hb
      let I : CoeffLaurent := (HahnSeries.C : ℂ →+* CoeffLaurent) Complex.I
      have hI : I ^ 2 = -1 := by
        dsimp only [I]
        rw [← map_pow, Complex.I_sq, map_neg, map_one]
      refine ⟨0, I * r / b, ?_⟩
      rw [hr, show q = -(monomial 1 * b ^ 2) by linear_combination -hb]
      rw [div_pow, mul_pow, hI]
      field_simp [hb0]
      <;> ring

end TwistedLoopOrbit

namespace TwistedLoopOrbit

open OMA.S_mo_159371 (Mat OrbitLabel twistedOrbit)

open Matrix
open scoped Matrix

private theorem twist_is_conjugation (A : Mat) :
    twist A = !![parameter, 0; 0, 1] * A.map embed * !![parameter⁻¹, 0; 0, 1] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, twist] <;>
    simp [← mul_assoc, mul_assoc, parameter_ne_zero] <;>
    field_simp [parameter_ne_zero] <;> ring

private theorem orbit_symm {A B : Mat} (h : orbit A B) : orbit B A := by
  obtain ⟨P, hP, h⟩ := h
  have hu : IsUnit P.det := by rw [hP]; exact isUnit_one
  have hi := Matrix.nonsing_inv_mul P hu
  have hj := Matrix.mul_nonsing_inv P hu
  refine ⟨P⁻¹, ?_, ?_⟩
  · simpa [hP] using Matrix.det_nonsing_inv_mul_det P hu
  · calc
      P⁻¹ * B = P⁻¹ * (B * P) * P⁻¹ := by rw [mul_assoc, mul_assoc, hj, mul_one]
      _ = A * P⁻¹ := by rw [← h, ← mul_assoc, hi, one_mul]

private theorem orbit_trans {A B C : Mat} (h : orbit A B) (k : orbit B C) : orbit A C := by
  obtain ⟨P, hP, h⟩ := h
  obtain ⟨Q, hQ, k⟩ := k
  refine ⟨Q * P, by simp [Matrix.det_mul, hP, hQ], ?_⟩
  calc
    (Q * P) * A = (Q * B) * P := by rw [mul_assoc Q P A, h, ← mul_assoc]
    _ = C * (Q * P) := by rw [k, mul_assoc]

private theorem orbit_into_zero {A : Mat} (h : orbit A 0) : A = 0 := by
  obtain ⟨P, hP, h⟩ := h
  have hu : IsUnit P.det := by rw [hP]; exact isUnit_one
  have hi := Matrix.nonsing_inv_mul P hu
  calc
    A = P⁻¹ * (P * A) := by rw [← mul_assoc, hi, one_mul]
    _ = 0 := by rw [h, zero_mul, mul_zero]

private noncomputable def baseRepresentative : OrbitLabel → Mat
  | .zero => 0
  | .nilpotent false => representative 0 1
  | .nilpotent true => representative 0 (monomial 1)
  | .regular q _ => representative q 1

private theorem embed_monomial_one : embed (monomial 1) = parameter * parameter := by
  change HahnSeries.embDomain _ (HahnSeries.single 1 1) = _
  rw [HahnSeries.embDomain_single]
  change (HahnSeries.single 2 1 : L) = HahnSeries.single 1 1 * HahnSeries.single 1 1
  rw [HahnSeries.single_mul_single, one_mul]
  rfl

private theorem twist_representative (label : OrbitLabel) :
    twist (baseRepresentative label) = OMA.S_mo_159371.representative label := by
  have hp : OMA.S_mo_159371.parameter = parameter := rfl
  have he (x : L) : OMA.S_mo_159371.embed x = embed x := rfl
  cases label with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [baseRepresentative, OMA.S_mo_159371.representative, twist]
  | nilpotent odd =>
    cases odd <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [baseRepresentative, OMA.S_mo_159371.representative, representative, twist,
        embed_monomial_one, hp, parameter_ne_zero]
  | regular q hq =>
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · simp [baseRepresentative, OMA.S_mo_159371.representative, representative, twist]
    · change parameter * embed (-q / 1) = -(OMA.S_mo_159371.parameter * OMA.S_mo_159371.embed q)
      rw [div_one, map_neg, hp, he]
      exact mul_neg parameter (embed q)
    · simp [baseRepresentative, OMA.S_mo_159371.representative, representative, twist, hp]
    · simp [baseRepresentative, OMA.S_mo_159371.representative, representative, twist]

private theorem orbit_equivalence (A B : Mat) :
    twistedOrbit (twist A) (twist B) ↔ orbit A B := by
  constructor
  · rintro ⟨P, hP, hd, h⟩
    change twisted P at hP
    obtain ⟨Q, rfl⟩ := (twist_range P).mp hP
    refine ⟨Q, embed_injective ?_, twist_injective ?_⟩
    · simpa only [← twist_det, map_one] using hd
    · simpa only [twist_mul] using h
  · rintro ⟨P, hP, h⟩
    exact ⟨twist P, (twist_range _).mpr ⟨P, rfl⟩, by simp [twist_det, hP],
      by simpa only [twist_mul] using congrArg twist h⟩

private theorem det_representative (q s : L) (hs : s ≠ 0) : (representative q s).det = q := by
  simp [representative, Matrix.det_fin_two, hs]

private theorem det_base (u : OrbitLabel) :
    (baseRepresentative u).det = match u with
    | .regular q _ => q
    | _ => 0 := by
  cases u with
  | zero => simp [baseRepresentative]
  | nilpotent b =>
    cases b
    · exact det_representative 0 1 one_ne_zero
    · exact det_representative 0 _ monomial_one_ne_zero
  | regular q hq => exact det_representative q 1 one_ne_zero

private theorem representative_ne_zero (q s : L) (hs : s ≠ 0) : representative q s ≠ 0 := by
  intro h
  apply hs
  simpa [representative] using congrArg (fun M : Mat => M 1 0) h

private theorem not_orbit_two_nilpotents :
    ¬ orbit (representative 0 (monomial 1)) (representative 0 1) := by
  intro h
  obtain ⟨x, y, hxy⟩ := (normal_orbit_iff monomial_one_ne_zero one_ne_zero).mp h
  exact monomial_one_not_square x (by simpa using hxy)

private theorem base_labels_injective {u v : OrbitLabel}
    (h : orbit (baseRepresentative u) (baseRepresentative v)) : u = v := by
  have hd := determinant_invariant h
  cases u with
  | zero =>
    cases v with
    | zero => rfl
    | nilpotent b =>
      have hz := orbit_into_zero (orbit_symm h)
      cases b
      · exact (representative_ne_zero 0 1 one_ne_zero hz).elim
      · exact (representative_ne_zero 0 _ monomial_one_ne_zero hz).elim
    | regular q hq =>
      exact (hq (by simpa only [det_base] using hd.symm)).elim
  | nilpotent a =>
    cases v with
    | zero =>
      have hz := orbit_into_zero h
      cases a
      · exact (representative_ne_zero 0 1 one_ne_zero hz).elim
      · exact (representative_ne_zero 0 _ monomial_one_ne_zero hz).elim
    | nilpotent b =>
      cases a <;> cases b
      · rfl
      · exact (not_orbit_two_nilpotents (orbit_symm h)).elim
      · exact (not_orbit_two_nilpotents h).elim
      · rfl
    | regular q hq =>
      exact (hq (by simpa only [det_base] using hd.symm)).elim
  | regular q hq =>
    cases v with
    | zero =>
      exact (hq (by simpa only [det_base] using hd)).elim
    | nilpotent b =>
      exact (hq (by simpa only [det_base] using hd)).elim
    | regular r hr =>
      have he : q = r := by
        simpa only [det_base] using hd
      subst r
      rfl

private theorem choose_base (A : Mat) (hA : A.trace = 0) :
    ∃ u : OrbitLabel, orbit (baseRepresentative u) A := by
  by_cases hz : A = 0
  · exact ⟨.zero, 1, Matrix.det_one, by simp [baseRepresentative, hz]⟩
  have h11 : A 1 1 = -(A 0 0) := by
    simp only [Matrix.trace, Fin.sum_univ_two] at hA
    exact eq_neg_of_add_eq_zero_left (by simpa [Matrix.diag, add_comm] using hA)
  have hmat : !![A 0 0, A 0 1; A 1 0, -(A 0 0)] = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11]
  obtain ⟨s, hs, h⟩ := admits_normal_form (nat_cast_ne_zero_L 2 (by decide)) (A 0 0) (A 0 1) (A 1 0) (by
    by_contra! hz'
    apply hz
    rw [← hmat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hz'.1, hz'.2.1, hz'.2.2])
  rw [hmat] at h
  let q := -(A 0 0) ^ 2 - A 0 1 * A 1 0
  change orbit (representative q s) A at h
  by_cases hq : q = 0
  · rw [hq] at h
    rcases square_classes s hs with ⟨x, hx⟩ | ⟨x, hx⟩
    · refine ⟨.nilpotent false, orbit_trans ?_ h⟩
      apply (normal_orbit_iff one_ne_zero hs).mpr
      exact ⟨x⁻¹, 0, by simp [hx, one_div, inv_pow]⟩
    · refine ⟨.nilpotent true, orbit_trans ?_ h⟩
      apply (normal_orbit_iff monomial_one_ne_zero hs).mpr
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact hs (by simpa using hx)
      refine ⟨x⁻¹, 0, ?_⟩
      rw [hx]
      simp [inv_pow, div_eq_mul_inv, monomial_one_ne_zero]
      <;> field_simp [monomial_one_ne_zero, hx0]
  · refine ⟨.regular q hq, orbit_trans ?_ h⟩
    exact (normal_orbit_iff one_ne_zero hs).mpr (norm_representation q (1 / s) hq (by simp [hs]))

theorem solve :
    (∀ label, OMA.S_mo_159371.twisted (OMA.S_mo_159371.representative label) ∧
      (OMA.S_mo_159371.representative label).trace = 0) ∧
      (∀ A : Mat, OMA.S_mo_159371.twisted A → A.trace = 0 →
        ∃! label : OrbitLabel, twistedOrbit (OMA.S_mo_159371.representative label) A) := by
  constructor
  · intro u
    rw [← twist_representative]
    refine ⟨(twist_range _).mpr ⟨baseRepresentative u, rfl⟩, ?_⟩
    rw [twist_trace]
    cases u with
    | nilpotent b =>
      cases b <;> simp [baseRepresentative, representative, Matrix.trace, Fin.sum_univ_two]
    | zero => simp [baseRepresentative]
    | regular q hq => simp [baseRepresentative, representative, Matrix.trace, Fin.sum_univ_two]
  · intro A hA ht
    obtain ⟨B, rfl⟩ := (twist_range A).mp hA
    have ht' : B.trace = 0 := embed_injective (by simpa only [← twist_trace, map_zero] using ht)
    obtain ⟨u, hu⟩ := choose_base B ht'
    refine ⟨u, ?_, ?_⟩
    · change twistedOrbit (OMA.S_mo_159371.representative u) (twist B)
      rw [← twist_representative]
      exact (orbit_equivalence _ _).mpr hu
    · intro v hv
      change twistedOrbit (OMA.S_mo_159371.representative v) (twist B) at hv
      rw [← twist_representative] at hv
      exact base_labels_injective (orbit_trans ((orbit_equivalence _ _).mp hv) (orbit_symm hu))

end TwistedLoopOrbit

theorem OMA.solution : type_of% @OMA.S_mo_159371.main := TwistedLoopOrbit.solve
