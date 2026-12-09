import OMAStatements.S_mo_272100
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.LaurentSeries

section PuiseuxSection

private noncomputable def intDivHom {e : ℕ} (_ : 0 < e) : ℤ →+ ℚ where
  toFun n := (n : ℚ) / (e : ℚ)
  map_zero' := by simp
  map_add' a b := by push_cast; exact add_div (a : ℚ) (b : ℚ) (e : ℚ)

private lemma intDivHom_injective {e : ℕ} (he : 0 < e) :
    Function.Injective (intDivHom he) := fun _ _ h =>
  Int.cast_injective ((div_left_inj' (Nat.cast_ne_zero.mpr he.ne')).mp h)

private lemma intDivHom_le_iff {e : ℕ} (he : 0 < e) (a b : ℤ) :
    intDivHom he a ≤ intDivHom he b ↔ a ≤ b := by
  change (a : ℚ) / (e : ℚ) ≤ (b : ℚ) / (e : ℚ) ↔ a ≤ b
  rw [div_le_div_iff_of_pos_right (Nat.cast_pos.mpr he), Int.cast_le]

private noncomputable def laurentEmb (L : Type*) [Field L] {e : ℕ} (he : 0 < e) :
    LaurentSeries L →+* HahnSeries ℚ L :=
  HahnSeries.embDomainRingHom (intDivHom he) (intDivHom_injective he) (intDivHom_le_iff he)

private lemma laurentEmb_coeff_apply (L : Type*) [Field L] {e : ℕ} (he : 0 < e)
    (f : LaurentSeries L) (n : ℤ) :
    (laurentEmb L he f).coeff ((n : ℚ) / (e : ℚ)) = f.coeff n :=
  HahnSeries.embDomain_coeff
    (f := ⟨⟨intDivHom he, intDivHom_injective he⟩, intDivHom_le_iff he _ _⟩)

private lemma laurentEmb_coeff_zero (L : Type*) [Field L] {e : ℕ} (he : 0 < e)
    (f : LaurentSeries L) :
    (laurentEmb L he f).coeff 0 = f.coeff 0 := by
  have h := laurentEmb_coeff_apply L he f 0
  simpa using h

private lemma laurentEmb_coeff_of_not_exists (L : Type*) [Field L] {e : ℕ} (he : 0 < e)
    (f : LaurentSeries L) {q : ℚ} (hq : ¬ ∃ n : ℤ, (n : ℚ) / (e : ℚ) = q) :
    (laurentEmb L he f).coeff q = 0 :=
  HahnSeries.embDomain_of_notMem_range (by
    rintro ⟨n, rfl⟩
    exact hq ⟨n, rfl⟩)

private lemma laurentEmb_injective (L : Type*) [Field L] {e : ℕ} (he : 0 < e) :
    Function.Injective (laurentEmb L he) := by
  intro f g h
  ext n
  rw [← laurentEmb_coeff_apply L he f n, ← laurentEmb_coeff_apply L he g n, h]

private noncomputable def intScaleHom {k : ℕ} (_ : 0 < k) : ℤ →+ ℤ where
  toFun n := (k : ℤ) * n
  map_zero' := by simp
  map_add' a b := mul_add (k : ℤ) a b

private lemma intScaleHom_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (intScaleHom hk) := fun _ _ h =>
  mul_left_cancel₀ (Int.natCast_ne_zero.mpr hk.ne') h

private noncomputable def laurentScale (L : Type*) [Field L] {k : ℕ} (hk : 0 < k) :
    LaurentSeries L →+* LaurentSeries L :=
  HahnSeries.embDomainRingHom (intScaleHom hk) (intScaleHom_injective hk)
    (fun _ _ => mul_le_mul_iff_right₀ (Int.natCast_pos.mpr hk))

private lemma laurentScale_coeff_mul (L : Type*) [Field L] {k : ℕ} (hk : 0 < k)
    (f : LaurentSeries L) (n : ℤ) :
    (laurentScale L hk f).coeff ((k : ℤ) * n) = f.coeff n :=
  HahnSeries.embDomain_coeff (f := ⟨⟨intScaleHom hk, intScaleHom_injective hk⟩,
    mul_le_mul_iff_right₀ (Int.natCast_pos.mpr hk)⟩)

private lemma laurentScale_coeff_of_not_dvd (L : Type*) [Field L] {k : ℕ} (hk : 0 < k)
    (f : LaurentSeries L) {m : ℤ} (hm : ¬ (k : ℤ) ∣ m) :
    (laurentScale L hk f).coeff m = 0 :=
  HahnSeries.embDomain_of_notMem_range (by
    rintro ⟨n, rfl⟩
    exact hm ⟨n, rfl⟩)

private lemma scale_div_eq {e k : ℕ} (he : 0 < e) (hk : 0 < k) (n : ℤ) :
    (((k : ℤ) * n : ℤ) : ℚ) / ((e * k : ℕ) : ℚ) = (n : ℚ) / (e : ℚ) := by
  have heq : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  push_cast
  field_simp [heq, hkq]

private lemma laurentEmb_scale_right (L : Type*) [Field L] {e k : ℕ} (he : 0 < e) (hk : 0 < k)
    (f : LaurentSeries L) :
    laurentEmb L (Nat.mul_pos he hk) (laurentScale L hk f) = laurentEmb L he f := by
  ext q
  by_cases h1 : ∃ n : ℤ, (n : ℚ) / (e : ℚ) = q
  · rcases h1 with ⟨n, rfl⟩
    rw [laurentEmb_coeff_apply L he f n, ← scale_div_eq he hk n,
      laurentEmb_coeff_apply L (Nat.mul_pos he hk) _ ((k : ℤ) * n),
      laurentScale_coeff_mul L hk f n]
  · rw [laurentEmb_coeff_of_not_exists L he f h1]
    by_cases h2 : ∃ m : ℤ, (m : ℚ) / ((e * k : ℕ) : ℚ) = q
    · rcases h2 with ⟨m, rfl⟩
      rw [laurentEmb_coeff_apply L (Nat.mul_pos he hk)]
      refine laurentScale_coeff_of_not_dvd L hk f fun ⟨n, hn⟩ => h1 ⟨n, ?_⟩
      rw [hn, scale_div_eq he hk n]
    · exact laurentEmb_coeff_of_not_exists L (Nat.mul_pos he hk) _ h2

private lemma laurentEmb_congr (L : Type*) [Field L] {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (h : e₁ = e₂) (f : LaurentSeries L) :
    laurentEmb L he₁ f = laurentEmb L he₂ f := by
  subst h; rfl

private lemma laurentEmb_scale_left (L : Type*) [Field L] {e k : ℕ} (he : 0 < e) (hk : 0 < k)
    (f : LaurentSeries L) :
    laurentEmb L (Nat.mul_pos hk he) (laurentScale L hk f) = laurentEmb L he f := by
  rw [laurentEmb_congr L (Nat.mul_pos hk he) (Nat.mul_pos he hk) (Nat.mul_comm k e),
    laurentEmb_scale_right L he hk]

private noncomputable def puiseuxSubfield (L : Type*) [Field L] :
    Subfield (HahnSeries ℚ L) where
  carrier := { x | ∃ (e : ℕ) (he : 0 < e) (f : LaurentSeries L), laurentEmb L he f = x }
  mul_mem' := by
    rintro _ _ ⟨e₁, he₁, f₁, rfl⟩ ⟨e₂, he₂, f₂, rfl⟩
    refine ⟨e₁ * e₂, Nat.mul_pos he₁ he₂, laurentScale L he₂ f₁ * laurentScale L he₁ f₂, ?_⟩
    rw [map_mul, laurentEmb_scale_right L he₁ he₂, laurentEmb_scale_left L he₂ he₁]
  one_mem' := ⟨1, Nat.one_pos, 1, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨e₁, he₁, f₁, rfl⟩ ⟨e₂, he₂, f₂, rfl⟩
    refine ⟨e₁ * e₂, Nat.mul_pos he₁ he₂, laurentScale L he₂ f₁ + laurentScale L he₁ f₂, ?_⟩
    rw [map_add, laurentEmb_scale_right L he₁ he₂, laurentEmb_scale_left L he₂ he₁]
  zero_mem' := ⟨1, Nat.one_pos, 0, map_zero _⟩
  neg_mem' := by rintro _ ⟨e, he, f, rfl⟩; exact ⟨e, he, -f, map_neg _ _⟩
  inv_mem' := by rintro _ ⟨e, he, f, rfl⟩; exact ⟨e, he, f⁻¹, map_inv₀ _ _⟩

private abbrev Puiseux (L : Type*) [Field L] : Type _ := puiseuxSubfield L

private lemma pSingle_mem (L : Type*) [Field L] (q : ℚ) (a : L) :
    HahnSeries.single q a ∈ puiseuxSubfield L := by
  refine ⟨q.den, q.den_pos, HahnSeries.single q.num a, ?_⟩
  have h : laurentEmb L q.den_pos (HahnSeries.single q.num a) =
      HahnSeries.single (intDivHom q.den_pos q.num) a :=
    HahnSeries.embDomain_single
  rw [h]
  change HahnSeries.single ((q.num : ℚ) / (q.den : ℚ)) a = HahnSeries.single q a
  rw [q.num_div_den]

private noncomputable def pSingle {L : Type*} [Field L] (q : ℚ) (a : L) : Puiseux L :=
  ⟨HahnSeries.single q a, pSingle_mem L q a⟩

private lemma pSingle_zero_one (L : Type*) [Field L] : pSingle 0 (1 : L) = 1 :=
  Subtype.ext rfl

private lemma pSingle_mul {L : Type*} [Field L] (q₁ q₂ : ℚ) (a₁ a₂ : L) :
    pSingle q₁ a₁ * pSingle q₂ a₂ = pSingle (q₁ + q₂) (a₁ * a₂) :=
  Subtype.ext (HahnSeries.single_mul_single)

private lemma pSingle_pow {L : Type*} [Field L] (q : ℚ) (n : ℕ) :
    (pSingle q (1 : L)) ^ n = pSingle ((n : ℚ) * q) 1 := by
  induction n with
  | zero => simp [pSingle_zero_one]
  | succ n ih =>
    rw [pow_succ, ih, pSingle_mul, one_mul]
    congr 1
    push_cast
    ring

private noncomputable def pConst (L : Type*) [Field L] : L →+* Puiseux L where
  toFun a := pSingle 0 a
  map_one' := pSingle_zero_one L
  map_mul' a b := by rw [pSingle_mul, zero_add]
  map_zero' := Subtype.ext (by simp [pSingle])
  map_add' a b := Subtype.ext (by simp [pSingle])

private noncomputable def psEmb (L : Type*) [Field L] {e : ℕ} (he : 0 < e) :
    PowerSeries L →+* Puiseux L where
  toFun p := ⟨laurentEmb L he (HahnSeries.ofPowerSeries ℤ L p), e, he, _, rfl⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

private lemma ofPowerSeries_eq_of_neg_zero {L : Type*} [Field L]
    {f : LaurentSeries L} (hf : ∀ k : ℤ, k < 0 → f.coeff k = 0) :
    HahnSeries.ofPowerSeries ℤ L (PowerSeries.mk fun n => f.coeff (n : ℤ)) = f := by
  ext k
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    simp [HahnSeries.ofPowerSeries_apply_coeff]
  · rw [hf k (lt_of_not_ge hk)]
    change (HahnSeries.embDomain ⟨⟨Nat.cast, Nat.cast_injective⟩, Nat.cast_le⟩ _).coeff k = 0
    refine HahnSeries.embDomain_of_notMem_range ?_
    rintro ⟨n, hn⟩
    change (n : ℤ) = k at hn
    omega

private lemma poly_common_laurent {L : Type*} [Field L] (P : Polynomial (Puiseux L)) :
    ∃ (e : ℕ) (he : 0 < e) (F : ℕ → LaurentSeries L),
      ∀ i ≤ P.natDegree, (P.coeff i : HahnSeries ℚ L) = laurentEmb L he (F i) := by
  have hfin : ∀ n : ℕ, ∃ (e : ℕ) (he : 0 < e) (F : ℕ → LaurentSeries L),
      ∀ i < n, (P.coeff i : HahnSeries ℚ L) = laurentEmb L he (F i) := by
    intro n
    induction n with
    | zero => exact ⟨1, Nat.one_pos, fun _ => 0, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ n ih =>
      rcases ih with ⟨e₁, he₁, F₁, hF₁⟩
      rcases (P.coeff n).2 with ⟨e₂, he₂, fn, hfn⟩
      refine ⟨e₁ * e₂, Nat.mul_pos he₁ he₂,
        fun i => if i = n then laurentScale L he₁ fn else laurentScale L he₂ (F₁ i), ?_⟩
      intro i hi
      by_cases hin : i = n
      · subst hin
        simp only [↓reduceIte, laurentEmb_scale_left L he₂ he₁, hfn]
      · simp only [hin, ↓reduceIte, laurentEmb_scale_right L he₁ he₂]
        exact hF₁ i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hin)
  rcases hfin (P.natDegree + 1) with ⟨e, he, F, hF⟩
  exact ⟨e, he, F, fun i hi => hF i (Nat.lt_succ_of_le hi)⟩

private noncomputable def henselStep {L : Type*} [Field L]
    (Pseq : ℕ → Polynomial L) (g₀ h₀ u v : Polynomial L) (n : ℕ)
    (prev : ∀ m ≤ n, Polynomial L × Polynomial L) : Polynomial L × Polynomial L :=
  let R : Polynomial L := Pseq (n + 1) -
    ∑ j : Fin n, (prev (j.1 + 1) (Nat.succ_le_of_lt j.2)).1 *
      (prev (n - j.1) (Nat.sub_le n j.1)).2
  (v * R + g₀ * ((u * R) /ₘ h₀), (u * R) %ₘ h₀)

private noncomputable def henselHistory {L : Type*} [Field L]
    (Pseq : ℕ → Polynomial L) (g₀ h₀ u v : Polynomial L) :
    (n : ℕ) → ∀ m ≤ n, Polynomial L × Polynomial L
  | 0, _, _ => (g₀, h₀)
  | n + 1, m, _ =>
    if h : m ≤ n then henselHistory Pseq g₀ h₀ u v n m h
    else henselStep Pseq g₀ h₀ u v n (henselHistory Pseq g₀ h₀ u v n)

private lemma henselHistory_irrel {L : Type*} [Field L]
    (Pseq : ℕ → Polynomial L) (g₀ h₀ u v : Polynomial L) :
    ∀ {n₁ n₂ m : ℕ} (h₁ : m ≤ n₁) (h₂ : m ≤ n₂),
      henselHistory Pseq g₀ h₀ u v n₁ m h₁ = henselHistory Pseq g₀ h₀ u v n₂ m h₂ := by
  have hle : ∀ {n₁ n₂ m : ℕ} (h₁ : m ≤ n₁) (h₂ : m ≤ n₂), n₁ ≤ n₂ →
      henselHistory Pseq g₀ h₀ u v n₁ m h₁ = henselHistory Pseq g₀ h₀ u v n₂ m h₂ := by
    intro n₁ n₂
    induction n₂ with
    | zero =>
      intro m h₁ h₂ hn
      have hn1 : n₁ = 0 := Nat.eq_zero_of_le_zero hn
      subst hn1; rfl
    | succ n₂ ih =>
      intro m h₁ h₂ hn
      by_cases heq : n₁ = n₂ + 1
      · subst heq; rfl
      · have hn' : n₁ ≤ n₂ := by omega
        have hm' : m ≤ n₂ := le_trans h₁ hn'
        simp only [henselHistory, hm', ↓reduceDIte]
        exact ih h₁ hm' hn'
  intro n₁ n₂ m h₁ h₂
  rcases le_total n₁ n₂ with h | h
  · exact hle h₁ h₂ h
  · exact (hle h₂ h₁ h).symm

private noncomputable def henselSeq {L : Type*} [Field L]
    (Pseq : ℕ → Polynomial L) (g₀ h₀ u v : Polynomial L) (n : ℕ) :
    Polynomial L × Polynomial L :=
  henselHistory Pseq g₀ h₀ u v n n le_rfl

private lemma henselSeq_zero {L : Type*} [Field L]
    (Pseq : ℕ → Polynomial L) (g₀ h₀ u v : Polynomial L) :
    henselSeq Pseq g₀ h₀ u v 0 = (g₀, h₀) := rfl

private lemma henselSeq_succ {L : Type*} [Field L]
    (Pseq : ℕ → Polynomial L) (g₀ h₀ u v : Polynomial L) (n : ℕ) :
    henselSeq Pseq g₀ h₀ u v (n + 1) =
      let R := Pseq (n + 1) - ∑ j : Fin n,
        (henselSeq Pseq g₀ h₀ u v (j.1 + 1)).1 * (henselSeq Pseq g₀ h₀ u v (n - j.1)).2
      (v * R + g₀ * ((u * R) /ₘ h₀), (u * R) %ₘ h₀) := by
  have hnot : ¬ n + 1 ≤ n := by omega
  change (if h : n + 1 ≤ n then henselHistory Pseq g₀ h₀ u v n (n + 1) h
    else henselStep Pseq g₀ h₀ u v n (henselHistory Pseq g₀ h₀ u v n)) = _
  rw [dif_neg hnot]
  simp only [henselStep, henselSeq]
  have hsum : (∑ j : Fin n,
      (henselHistory Pseq g₀ h₀ u v n (j.1 + 1) (Nat.succ_le_of_lt j.2)).1 *
        (henselHistory Pseq g₀ h₀ u v n (n - j.1) (Nat.sub_le n j.1)).2) =
      ∑ j : Fin n,
        (henselHistory Pseq g₀ h₀ u v (j.1 + 1) (j.1 + 1) le_rfl).1 *
          (henselHistory Pseq g₀ h₀ u v (n - j.1) (n - j.1) le_rfl).2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [henselHistory_irrel Pseq g₀ h₀ u v (Nat.succ_le_of_lt j.2) le_rfl,
      henselHistory_irrel Pseq g₀ h₀ u v (Nat.sub_le n j.1) le_rfl]
  rw [hsum]

private lemma henselSeq_spec {L : Type*} [Field L]
    (Pseq : ℕ → Polynomial L) {g₀ h₀ u v : Polynomial L}
    (hg₀ : g₀.Monic) (hh₀ : h₀.Monic) (huv : u * g₀ + v * h₀ = 1)
    (hP0 : Pseq 0 = g₀ * h₀)
    (hPdeg : ∀ n, 1 ≤ n → ∀ i, g₀.natDegree + h₀.natDegree ≤ i → (Pseq n).coeff i = 0) :
    (∀ n, 1 ≤ n → ∀ i, g₀.natDegree ≤ i → (henselSeq Pseq g₀ h₀ u v n).1.coeff i = 0) ∧
    (∀ n, 1 ≤ n → ∀ i, h₀.natDegree ≤ i → (henselSeq Pseq g₀ h₀ u v n).2.coeff i = 0) ∧
    (∀ n, ∑ k ∈ Finset.range (n + 1),
        (henselSeq Pseq g₀ h₀ u v k).1 * (henselSeq Pseq g₀ h₀ u v (n - k)).2 = Pseq n) := by
  have hstep : ∀ n : ℕ,
      (∀ m, 1 ≤ m → m ≤ n →
        (∀ i, g₀.natDegree ≤ i → (henselSeq Pseq g₀ h₀ u v m).1.coeff i = 0) ∧
        (∀ i, h₀.natDegree ≤ i → (henselSeq Pseq g₀ h₀ u v m).2.coeff i = 0)) ∧
      (∀ m ≤ n, ∑ k ∈ Finset.range (m + 1),
        (henselSeq Pseq g₀ h₀ u v k).1 * (henselSeq Pseq g₀ h₀ u v (m - k)).2 = Pseq m) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ h1 h0 => absurd (le_trans h1 h0) (by omega), fun m hm => ?_⟩
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      simp [henselSeq_zero, hP0]
    | succ n ih =>
      rcases ih with ⟨hdeg, hsum⟩
      set seq := henselSeq Pseq g₀ h₀ u v
      let R : Polynomial L := Pseq (n + 1) -
        ∑ j : Fin n, (seq (j.1 + 1)).1 * (seq (n - j.1)).2
      let q : Polynomial L := (u * R) /ₘ h₀
      let hn : Polynomial L := (u * R) %ₘ h₀
      let gn : Polynomial L := v * R + g₀ * q
      have hdef : seq (n + 1) = (gn, hn) := henselSeq_succ Pseq g₀ h₀ u v n
      have hcomb : g₀ * hn + h₀ * gn = R := by
        have hdm : hn + h₀ * q = u * R := Polynomial.modByMonic_add_div (u * R) h₀
        calc g₀ * hn + h₀ * gn
            = g₀ * (hn + h₀ * q) + v * h₀ * R := by simp only [gn]; ring
          _ = (u * g₀ + v * h₀) * R := by rw [hdm]; ring
          _ = R := by rw [huv, one_mul]
      have hhn_deg : ∀ i, h₀.natDegree ≤ i → hn.coeff i = 0 := by
        intro i hi
        by_cases h0 : hn = 0
        · simp [h0]
        · have hlt : hn.degree < h₀.degree := Polynomial.degree_modByMonic_lt (u * R) hh₀
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_lt_of_le (Polynomial.natDegree_lt_natDegree h0 hlt) hi)
      have hR_deg : ∀ i, g₀.natDegree + h₀.natDegree ≤ i → R.coeff i = 0 := by
        intro i hi
        simp only [R, Polynomial.coeff_sub, hPdeg (n + 1) (by omega) i hi, zero_sub, neg_eq_zero,
          Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_eq_zero fun a ha => ?_
        have hai : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        by_cases hga : g₀.natDegree ≤ a
        · rw [(hdeg (j.1 + 1) (by omega) (by omega)).1 a hga, zero_mul]
        · rw [(hdeg (n - j.1) (by omega) (by omega)).2 (i - a) (by omega), mul_zero]
      have hgn_deg : ∀ i, g₀.natDegree ≤ i → gn.coeff i = 0 := by
        intro i hi
        by_cases hgn0 : gn = 0
        · simp [hgn0]
        · by_cases hlt : gn.natDegree < g₀.natDegree
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hi)
          · exfalso
            have hge : g₀.natDegree ≤ gn.natDegree := le_of_not_gt hlt
            let k := h₀.natDegree + gn.natDegree
            have hkR : R.coeff k = 0 := hR_deg k (by omega)
            have hgh : (g₀ * hn).coeff k = 0 := by
              by_cases hhn0 : hn = 0
              · simp [hhn0]
              · have hnd : hn.natDegree < h₀.natDegree :=
                  Polynomial.natDegree_lt_natDegree hhn0
                    (Polynomial.degree_modByMonic_lt (u * R) hh₀)
                exact Polynomial.coeff_eq_zero_of_natDegree_lt
                  (lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega))
            have hhg : (h₀ * gn).coeff k ≠ 0 := by
              have hnd : (h₀ * gn).natDegree = k :=
                Polynomial.natDegree_mul hh₀.ne_zero hgn0
              rw [← hnd]
              exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hh₀.ne_zero hgn0)
            have hsumk : (g₀ * hn).coeff k + (h₀ * gn).coeff k = R.coeff k := by
              rw [← Polynomial.coeff_add, hcomb]
            rw [hgh, zero_add, hkR] at hsumk
            exact hhg hsumk
      have _ := hg₀
      refine ⟨fun m h1 hm => ?_, fun m hm => ?_⟩
      · by_cases hmn : m = n + 1
        · subst hmn; rw [hdef]; exact ⟨hgn_deg, hhn_deg⟩
        · exact hdeg m h1 (by omega)
      · by_cases hmn : m = n + 1
        · subst hmn
          rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_succ']
          simp only [Nat.sub_zero, seq, henselSeq_zero, hdef]
          have hmid : ∑ k ∈ Finset.range n,
              (seq (k + 1)).1 * (seq (n + 1 - (k + 1))).2 =
              ∑ j : Fin n, (seq (j.1 + 1)).1 * (seq (n - j.1)).2 := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Nat.succ_sub_succ]
          rw [hmid]
          calc (∑ j : Fin n, (seq (j.1 + 1)).1 * (seq (n - j.1)).2) + g₀ * hn + gn * h₀
              = (∑ j : Fin n, (seq (j.1 + 1)).1 * (seq (n - j.1)).2) + (g₀ * hn + h₀ * gn) := by
                  ring
            _ = Pseq (n + 1) := by rw [hcomb]; simp only [R]; abel
        · exact hsum m (by omega)
  exact ⟨fun n hn => ((hstep n).1 n hn le_rfl).1,
    fun n hn => ((hstep n).1 n hn le_rfl).2,
    fun n => (hstep n).2 n le_rfl⟩

private lemma poly_sum_range_coeff {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (k : ℕ) :
    (∑ i ∈ Finset.range (d + 1), Polynomial.C (c i) * Polynomial.X ^ i).coeff k =
      if k ≤ d then c k else 0 := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private lemma poly_sum_range_monic_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    (d : ℕ) (c : ℕ → R) (hcd : c d = 1) :
    (∑ i ∈ Finset.range (d + 1), Polynomial.C (c i) * Polynomial.X ^ i).Monic ∧
    (∑ i ∈ Finset.range (d + 1), Polynomial.C (c i) * Polynomial.X ^ i).natDegree = d := by
  let P := ∑ i ∈ Finset.range (d + 1), Polynomial.C (c i) * Polynomial.X ^ i
  have hcoeff : ∀ k, P.coeff k = if k ≤ d then c k else 0 := poly_sum_range_coeff d c
  have hle : P.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
    rw [hcoeff k, if_neg (not_le_of_gt hk)]
  have hcd' : P.coeff d = 1 := by rw [hcoeff d, if_pos le_rfl, hcd]
  have hge : d ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcd']; exact one_ne_zero)
  have hnd : P.natDegree = d := le_antisymm hle hge
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd, hcd'], hnd⟩

private lemma coeff_X_add_C_pow_pred {R : Type*} [CommRing R] (c : R) {d : ℕ} (hd : 1 ≤ d) :
    ((Polynomial.X + Polynomial.C c) ^ d).coeff (d - 1) = (d : R) * c := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  have hmem : d - 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (d - 1)]
  · have hsub : d - (d - 1) = 1 := by omega
    have hch : d.choose (d - 1) = d := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨k, rfl⟩
      exact Nat.choose_succ_self_right k
    rw [hsub, pow_one, hch, ← Polynomial.C_eq_natCast]
    have hmul : Polynomial.X ^ (d - 1) * Polynomial.C c * Polynomial.C (d : R) =
        Polynomial.C ((d : R) * c) * Polynomial.X ^ (d - 1) := by rw [map_mul]; ring
    rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · intro m _ hne
    have hmul : Polynomial.X ^ m * Polynomial.C c ^ (d - m) * (d.choose m : Polynomial R) =
        Polynomial.C (c ^ (d - m) * (d.choose m : R)) * Polynomial.X ^ m := by
      rw [map_mul, map_pow, Polynomial.C_eq_natCast]; ring
    rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hne), mul_zero]
  · intro h; exact absurd hmem h

private lemma hahn_orderTop_of_ne {L : Type*} [Field L] {x : HahnSeries ℚ L} (hx : x ≠ 0) :
    x.orderTop = (x.order : WithTop ℚ) := by
  unfold HahnSeries.order
  rw [dif_neg hx]
  exact HahnSeries.orderTop_of_ne_zero hx

private lemma hahn_leadingCoeff_of_ne {L : Type*} [Field L] {x : HahnSeries ℚ L} (hx : x ≠ 0) :
    x.leadingCoeff = x.coeff x.order := by
  unfold HahnSeries.leadingCoeff
  rw [hahn_orderTop_of_ne hx]; rfl

private lemma hahn_coeff_order_ne {L : Type*} [Field L] {x : HahnSeries ℚ L} (hx : x ≠ 0) :
    x.coeff x.order ≠ 0 :=
  HahnSeries.coeff_orderTop_ne (hahn_orderTop_of_ne hx)

private lemma puiseux_monic_exists_root (L : Type*) [Field L] [CharZero L] [IsAlgClosed L] :
    ∀ (d : ℕ) (P : Polynomial (Puiseux L)), P.Monic → P.natDegree = d → 1 ≤ d →
      ∃ x : Puiseux L, Polynomial.eval x P = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P hPmon hPdeg hd1
    by_cases hd_eq1 : d = 1
    · refine ⟨-P.coeff 0, ?_⟩
      rw [Polynomial.eq_X_add_C_of_natDegree_le_one (p := P) (by omega),
        show P.coeff 1 = 1 by rw [← hd_eq1, ← hPdeg]; exact hPmon.leadingCoeff]
      simp
    · have hd2 : 2 ≤ d := by omega
      have hchar : (d : Puiseux L) ≠ 0 := by
        intro h0
        have hmap : pConst L (d : L) = 0 := by rw [map_natCast, h0]
        have h1 : (d : L) = 0 := by
          have hc : (pConst L (d : L)).1.coeff 0 = 0 := by rw [hmap]; rfl
          change (HahnSeries.single (0 : ℚ) (d : L)).coeff 0 = 0 at hc
          rwa [HahnSeries.coeff_single_same] at hc
        exact Nat.cast_ne_zero.mpr (by omega) h1
      -- Step 1: Tschirnhausen shift to kill coeff (d - 1)
      let c : Puiseux L := -((d : Puiseux L)⁻¹ * P.coeff (d - 1))
      let P₁ : Polynomial (Puiseux L) := P.comp (Polynomial.X + Polynomial.C c)
      have hXC_mon : (Polynomial.X + Polynomial.C c).Monic := Polynomial.monic_X_add_C c
      have hXC_deg : (Polynomial.X + Polynomial.C c).natDegree = 1 := Polynomial.natDegree_X_add_C c
      have hP₁_deg : P₁.natDegree = d := by
        rw [Polynomial.natDegree_comp, hPdeg, hXC_deg, mul_one]
      have hP₁_mon : P₁.Monic := hPmon.comp hXC_mon (by rw [hXC_deg]; exact one_ne_zero)
      have hP₁_sub : P₁.coeff (d - 1) = 0 := by
        have hexp : P₁ = ∑ i ∈ Finset.range (d + 1),
            Polynomial.C (P.coeff i) * (Polynomial.X + Polynomial.C c) ^ i := by
          conv_lhs => rw [show P₁ = P.comp (Polynomial.X + Polynomial.C c) from rfl,
            Polynomial.as_sum_range_C_mul_X_pow P, hPdeg]
          simp [Polynomial.sum_comp, Polynomial.C_comp, Polynomial.X_comp, Polynomial.mul_comp,
            Polynomial.pow_comp]
        have hsub1 : d - 1 + 1 = d := by omega
        rw [hexp, Polynomial.finsetSum_coeff, Finset.sum_range_succ]
        conv_lhs => arg 1; rw [← hsub1, Finset.sum_range_succ]
        have hlow : ∑ x ∈ Finset.range (d - 1),
            (Polynomial.C (P.coeff x) * (Polynomial.X + Polynomial.C c) ^ x).coeff (d - 1) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Polynomial.coeff_C_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt (p := _ ^ _), mul_zero]
          rw [hXC_mon.natDegree_pow, hXC_deg, mul_one]
          exact Finset.mem_range.mp hi
        have hmid : (Polynomial.C (P.coeff (d - 1)) *
            (Polynomial.X + Polynomial.C c) ^ (d - 1)).coeff (d - 1) = P.coeff (d - 1) := by
          rw [Polynomial.coeff_C_mul]
          have hm := hXC_mon.pow (d - 1)
          have hnd : ((Polynomial.X + Polynomial.C c) ^ (d - 1)).natDegree = d - 1 := by
            rw [hXC_mon.natDegree_pow, hXC_deg, mul_one]
          have hlc : ((Polynomial.X + Polynomial.C c) ^ (d - 1)).coeff (d - 1) = 1 := by
            have := hm.leadingCoeff; rwa [Polynomial.leadingCoeff, hnd] at this
          rw [hlc, mul_one]
        have htop : (Polynomial.C (P.coeff d) *
            (Polynomial.X + Polynomial.C c) ^ d).coeff (d - 1) = (d : Puiseux L) * c := by
          have hpd : P.coeff d = 1 := by rw [← hPdeg]; exact hPmon.leadingCoeff
          rw [hpd, map_one, one_mul, coeff_X_add_C_pow_pred c (by omega)]
        have hexp' : ∑ x ∈ Finset.range (d - 1),
              (Polynomial.C (P.coeff x) * (Polynomial.X + Polynomial.C c) ^ x).coeff (d - 1) +
            (Polynomial.C (P.coeff (d - 1)) *
              (Polynomial.X + Polynomial.C c) ^ (d - 1)).coeff (d - 1) +
            (Polynomial.C (P.coeff d) *
              (Polynomial.X + Polynomial.C c) ^ d).coeff (d - 1) = 0 := by
          rw [hlow, zero_add, hmid, htop]
          simp only [c, mul_neg, mul_inv_cancel_left₀ hchar, add_neg_cancel]
        exact hexp'
      suffices hroot₁ : ∃ y : Puiseux L, Polynomial.eval y P₁ = 0 by
        rcases hroot₁ with ⟨y, hy⟩
        exact ⟨y + c, by simpa [P₁, Polynomial.eval_comp] using hy⟩
      -- Step 2: If all lower coefficients of P₁ vanish, 0 is a root
      classical
      let S : Finset ℕ := (Finset.range d).filter (fun i => P₁.coeff i ≠ 0)
      by_cases hS : S.Nonempty
      · -- Step 3: Rescale by minimal Newton slope μ
        let slope : ℕ → ℚ := fun i =>
          (P₁.coeff i : HahnSeries ℚ L).order / ((d - i : ℕ) : ℚ)
        rcases Finset.exists_min_image S slope hS with ⟨i₀, hi₀S, hi₀min⟩
        have hi₀_lt : i₀ < d := Finset.mem_range.mp (Finset.mem_filter.mp hi₀S).1
        have hi₀_ne : P₁.coeff i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
        have hi₀_ne_sub : i₀ ≠ d - 1 := fun h => hi₀_ne (h ▸ hP₁_sub)
        let μ : ℚ := slope i₀
        let c₂ : ℕ → Puiseux L := fun i =>
          P₁.coeff i * pSingle (((i : ℚ) - (d : ℚ)) * μ) 1
        have hc₂_d : c₂ d = 1 := by
          simp only [c₂, sub_self, zero_mul, pSingle_zero_one, mul_one]
          rw [← hP₁_deg]; exact hP₁_mon.leadingCoeff
        let P₂ : Polynomial (Puiseux L) :=
          ∑ i ∈ Finset.range (d + 1), Polynomial.C (c₂ i) * Polynomial.X ^ i
        have hP₂_coeff : ∀ i ≤ d, P₂.coeff i = c₂ i := fun i hi => by
          rw [poly_sum_range_coeff, if_pos hi]
        have hP₂_md := poly_sum_range_monic_natDegree d c₂ hc₂_d
        have hP₂_deg : P₂.natDegree = d := hP₂_md.2
        suffices hroot₂ : ∃ z : Puiseux L, Polynomial.eval z P₂ = 0 by
          rcases hroot₂ with ⟨z, hz⟩
          refine ⟨pSingle μ 1 * z, ?_⟩
          rw [Polynomial.eval_eq_sum_range, hP₁_deg]
          rw [Polynomial.eval_eq_sum_range, hP₂_deg] at hz
          have hscale : ∑ i ∈ Finset.range (d + 1), P₁.coeff i * (pSingle μ 1 * z) ^ i =
              pSingle ((d : ℚ) * μ) 1 *
                ∑ i ∈ Finset.range (d + 1), P₂.coeff i * z ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [hP₂_coeff i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
            simp only [c₂, mul_pow, pSingle_pow]
            calc P₁.coeff i * (pSingle ((i : ℚ) * μ) 1 * z ^ i)
                = P₁.coeff i * (pSingle ((d : ℚ) * μ) 1 *
                    pSingle (((i : ℚ) - (d : ℚ)) * μ) 1) * z ^ i := by
                      rw [pSingle_mul, one_mul, show (d : ℚ) * μ + ((i : ℚ) - (d : ℚ)) * μ =
                        (i : ℚ) * μ by ring]
                      ring
              _ = pSingle ((d : ℚ) * μ) 1 *
                    (P₁.coeff i * pSingle (((i : ℚ) - (d : ℚ)) * μ) 1 * z ^ i) := by ring
          rw [hscale, hz, mul_zero]
        have hP₂_ord : ∀ i ≤ d, (0 : WithTop ℚ) ≤ (P₂.coeff i : HahnSeries ℚ L).orderTop := by
          intro i hi
          rw [hP₂_coeff i hi]
          rcases eq_or_ne i d with rfl | hid
          · rw [hc₂_d]; simp
          · have hilt : i < d := lt_of_le_of_ne hi hid
            by_cases h0 : P₁.coeff i = 0
            · simp [c₂, h0]
            · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hilt, h0⟩
              have hsl : μ ≤ slope i := hi₀min i hiS
              have hpos : (0 : ℚ) < ((d - i : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
              have hval_ne : (P₁.coeff i : HahnSeries ℚ L) ≠ 0 := fun h => h0 (Subtype.ext h)
              have hsub_cast : ((d - i : ℕ) : ℚ) = (d : ℚ) - (i : ℚ) := Nat.cast_sub hilt.le
              have hineq : (0 : ℚ) ≤ (P₁.coeff i : HahnSeries ℚ L).order +
                  ((i : ℚ) - (d : ℚ)) * μ := by
                have h1 : μ * ((d - i : ℕ) : ℚ) ≤ (P₁.coeff i : HahnSeries ℚ L).order :=
                  (le_div_iff₀ hpos).mp hsl
                rw [hsub_cast] at h1
                linarith
              change (0 : WithTop ℚ) ≤
                ((P₁.coeff i : HahnSeries ℚ L) *
                  HahnSeries.single (((i : ℚ) - (d : ℚ)) * μ) (1 : L)).orderTop
              have ho : (P₁.coeff i : HahnSeries ℚ L).orderTop =
                  ((P₁.coeff i : HahnSeries ℚ L).order : WithTop ℚ) :=
                hahn_orderTop_of_ne hval_ne
              rw [HahnSeries.orderTop_mul, ho,
                HahnSeries.orderTop_single (one_ne_zero (α := L)), ← WithTop.coe_add]
              exact WithTop.coe_le_coe.mpr hineq
        have hP₂_i₀ : (P₂.coeff i₀ : HahnSeries ℚ L).coeff 0 ≠ 0 := by
          rw [hP₂_coeff i₀ hi₀_lt.le]
          have hval_ne : (P₁.coeff i₀ : HahnSeries ℚ L) ≠ 0 := fun h => hi₀_ne (Subtype.ext h)
          have hpos : ((d - i₀ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsub_cast : ((d - i₀ : ℕ) : ℚ) = (d : ℚ) - (i₀ : ℚ) := Nat.cast_sub hi₀_lt.le
          have hsum0 : (P₁.coeff i₀ : HahnSeries ℚ L).order + ((i₀ : ℚ) - (d : ℚ)) * μ = 0 := by
            simp only [μ, slope]
            have h1 : ((i₀ : ℚ) - (d : ℚ)) = -((d - i₀ : ℕ) : ℚ) := by linarith
            rw [h1]
            field_simp [hpos]
            ring
          have hord0 : ((c₂ i₀ : Puiseux L) : HahnSeries ℚ L).orderTop = 0 := by
            change ((P₁.coeff i₀ : HahnSeries ℚ L) *
              HahnSeries.single (((i₀ : ℚ) - (d : ℚ)) * μ) (1 : L)).orderTop = 0
            have ho : (P₁.coeff i₀ : HahnSeries ℚ L).orderTop =
                ((P₁.coeff i₀ : HahnSeries ℚ L).order : WithTop ℚ) :=
              hahn_orderTop_of_ne hval_ne
            rw [HahnSeries.orderTop_mul, ho,
              HahnSeries.orderTop_single (one_ne_zero (α := L)), ← WithTop.coe_add, hsum0,
              WithTop.coe_zero]
          exact HahnSeries.coeff_orderTop_ne hord0
        have hP₂_sub : P₂.coeff (d - 1) = 0 := by
          rw [hP₂_coeff (d - 1) (by omega)]; simp [c₂, hP₁_sub]
        -- Step 4: Pass to common ramification e and apply Hensel factorization
        rcases poly_common_laurent P₂ with ⟨e, he, F, hF⟩
        rw [hP₂_deg] at hF
        have hF_neg : ∀ i ≤ d, ∀ k : ℤ, k < 0 → (F i).coeff k = 0 := by
          intro i hi k hk
          rw [← laurentEmb_coeff_apply L he (F i) k, ← hF i hi]
          refine HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le ?_ (hP₂_ord i hi))
          exact WithTop.coe_lt_coe.mpr
            (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hk) (Nat.cast_pos.mpr he))
        have hFd : F d = 1 := laurentEmb_injective L he (by
          rw [← hF d le_rfl, hP₂_coeff d le_rfl, hc₂_d, map_one]; rfl)
        let Pseq : ℕ → Polynomial L := fun n =>
          ∑ i ∈ Finset.range (d + 1), Polynomial.C ((F i).coeff (n : ℤ)) * Polynomial.X ^ i
        have hPseq_coeff : ∀ n i, (Pseq n).coeff i = if i ≤ d then (F i).coeff (n : ℤ) else 0 :=
          fun n i => poly_sum_range_coeff d (fun j => (F j).coeff (n : ℤ)) i
        let Q₀ : Polynomial L := Pseq 0
        have hQ₀_md := poly_sum_range_monic_natDegree d (fun i => (F i).coeff 0)
          (by rw [hFd]; exact HahnSeries.coeff_single_same 0 1)
        have hQ₀_mon : Q₀.Monic := hQ₀_md.1
        have hQ₀_deg : Q₀.natDegree = d := hQ₀_md.2
        have hQ₀_sub : Q₀.coeff (d - 1) = 0 := by
          rw [hPseq_coeff 0 (d - 1), if_pos (by omega), Nat.cast_zero,
            ← laurentEmb_coeff_zero L he, ← hF (d - 1) (by omega), hP₂_sub]
          rfl
        have hQ₀_i₀ : Q₀.coeff i₀ ≠ 0 := by
          rw [hPseq_coeff 0 i₀, if_pos hi₀_lt.le, Nat.cast_zero,
            ← laurentEmb_coeff_zero L he, ← hF i₀ hi₀_lt.le]
          exact hP₂_i₀
        have hQ₀_dne : Q₀.degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree hQ₀_mon.ne_zero]
          exact fun h => (by omega : d ≠ 0) (WithBot.coe_injective (hQ₀_deg ▸ h))
        rcases IsAlgClosed.exists_root Q₀ hQ₀_dne with ⟨r, hr⟩
        let m : ℕ := Q₀.rootMultiplicity r
        have hm_pos : 1 ≤ m :=
          (Polynomial.rootMultiplicity_pos hQ₀_mon.ne_zero).mpr hr
        let g₀ : Polynomial L := (Polynomial.X - Polynomial.C r) ^ m
        have hg₀_mon : g₀.Monic := (Polynomial.monic_X_sub_C r).pow m
        have hg₀_deg : g₀.natDegree = m := by
          rw [(Polynomial.monic_X_sub_C r).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        rcases Polynomial.pow_rootMultiplicity_dvd Q₀ r with ⟨h₀, hP0⟩
        have hh₀_ne : h₀ ≠ 0 := fun h => hQ₀_mon.ne_zero (by rw [hP0, h, mul_zero])
        have hdeg_sum : g₀.natDegree + h₀.natDegree = d := by
          rw [← Polynomial.natDegree_mul hg₀_mon.ne_zero hh₀_ne, ← hP0, hQ₀_deg]
        have hh₀_mon : h₀.Monic := by
          rw [Polynomial.Monic]
          have h1 : (g₀ * h₀).leadingCoeff = 1 := hP0 ▸ hQ₀_mon.leadingCoeff
          rw [Polynomial.leadingCoeff_mul, hg₀_mon.leadingCoeff, one_mul] at h1
          exact h1
        have hh₀_ndvd : ¬ (Polynomial.X - Polynomial.C r) ∣ h₀ := by
          rintro ⟨t, ht⟩
          have hdvd : (Polynomial.X - Polynomial.C r) ^ (m + 1) ∣ Q₀ :=
            ⟨t, by change Q₀ = g₀ * (Polynomial.X - Polynomial.C r) * t; rw [hP0, ht]; ring⟩
          exact Polynomial.pow_rootMultiplicity_not_dvd hQ₀_mon.ne_zero r hdvd
        have hcop₁ : IsCoprime (Polynomial.X - Polynomial.C r) h₀ :=
          (Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd.mpr hh₀_ndvd
        rcases (hcop₁.pow_left : IsCoprime g₀ h₀) with ⟨u, v, huv⟩
        have hm_lt : m < d := by
          have hm_le : m ≤ d := by omega
          refine lt_of_le_of_ne hm_le fun hmd => ?_
          have hh₀_deg0 : h₀.natDegree = 0 := by omega
          have hh₀_eq1 : h₀ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hh₀_mon hh₀_deg0
          have hQ_eq : Q₀ = (Polynomial.X + Polynomial.C (-r)) ^ d := by
            rw [hP0, hh₀_eq1, mul_one]
            change (Polynomial.X - Polynomial.C r) ^ m = _
            rw [hmd, sub_eq_add_neg, map_neg]
          have hsub_eq := (coeff_X_add_C_pow_pred (-r) (by omega : 1 ≤ d)).symm
          rw [← hQ_eq, hQ₀_sub, mul_neg, neg_eq_zero, mul_eq_zero] at hsub_eq
          have hr0 : r = 0 := hsub_eq.resolve_left (Nat.cast_ne_zero.mpr (by omega))
          rw [hr0, neg_zero, map_zero, add_zero] at hQ_eq
          apply hQ₀_i₀
          rw [hQ_eq, Polynomial.coeff_X_pow, if_neg hi₀_lt.ne]
        have hPseq_deg : ∀ n, 1 ≤ n → ∀ i,
            g₀.natDegree + h₀.natDegree ≤ i → (Pseq n).coeff i = 0 := by
          intro n hn i hi
          rw [hdeg_sum] at hi
          rw [hPseq_coeff n i]
          rcases eq_or_lt_of_le hi with rfl | hgt
          · rw [if_pos le_rfl, hFd]
            have hne0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
            exact HahnSeries.coeff_single_of_ne hne0
          · exact if_neg (not_le_of_gt hgt)
        rcases henselSeq_spec Pseq hg₀_mon hh₀_mon huv hP0 hPseq_deg with
          ⟨hg_deg, hh_deg, hgh_mul⟩
        set seq := henselSeq Pseq g₀ h₀ u v
        let gCoeff : ℕ → Puiseux L := fun a =>
          psEmb L he (PowerSeries.mk fun n => (seq n).1.coeff a)
        let hCoeff : ℕ → Puiseux L := fun b =>
          psEmb L he (PowerSeries.mk fun n => (seq n).2.coeff b)
        have hgCoeff_m : gCoeff m = 1 := by
          have hps : (PowerSeries.mk fun n => (seq n).1.coeff m) = 1 := by
            ext n
            rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
            cases n with
            | zero =>
              simp only [↓reduceIte, seq, henselSeq_zero, ← hg₀_deg]
              exact hg₀_mon.leadingCoeff
            | succ n =>
              simp only [Nat.succ_ne_zero, ↓reduceIte]
              exact hg_deg (n + 1) (by omega) m (by omega)
          simp only [gCoeff, hps, map_one]
        let G : Polynomial (Puiseux L) :=
          ∑ a ∈ Finset.range (m + 1), Polynomial.C (gCoeff a) * Polynomial.X ^ a
        let H : Polynomial (Puiseux L) :=
          ∑ b ∈ Finset.range (h₀.natDegree + 1), Polynomial.C (hCoeff b) * Polynomial.X ^ b
        have hG_md := poly_sum_range_monic_natDegree m gCoeff hgCoeff_m
        have hGH : G * H = P₂ := Polynomial.ext fun i => by
          have hG_c : ∀ a, G.coeff a = if a ≤ m then gCoeff a else 0 :=
            poly_sum_range_coeff m gCoeff
          have hH_c : ∀ b, H.coeff b = if b ≤ h₀.natDegree then hCoeff b else 0 :=
            poly_sum_range_coeff h₀.natDegree hCoeff
          have hps_eq : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal i,
              (if ab.1 ≤ m then (PowerSeries.mk fun n => (seq n).1.coeff ab.1) else 0) *
              (if ab.2 ≤ h₀.natDegree then
                (PowerSeries.mk fun n => (seq n).2.coeff ab.2) else 0)) =
              if i ≤ d then (PowerSeries.mk fun n => (F i).coeff (n : ℤ)) else 0 := by
            ext n
            rw [map_sum]
            have hlhs : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal i,
                (PowerSeries.coeff n)
                  ((if ab.1 ≤ m then (PowerSeries.mk fun k => (seq k).1.coeff ab.1) else 0) *
                  (if ab.2 ≤ h₀.natDegree then
                    (PowerSeries.mk fun k => (seq k).2.coeff ab.2) else 0))) =
                (Pseq n).coeff i := by
              rw [← hgh_mul n, Polynomial.finsetSum_coeff]
              simp_rw [PowerSeries.coeff_mul, Polynomial.coeff_mul]
              rw [Finset.sum_comm (s := Finset.range (n + 1))]
              refine Finset.sum_congr rfl fun ab _ => ?_
              rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have h1 : (PowerSeries.coeff k)
                  (if ab.1 ≤ m then (PowerSeries.mk fun t => (seq t).1.coeff ab.1) else 0) =
                  (seq k).1.coeff ab.1 := by
                split_ifs with ha
                · exact PowerSeries.coeff_mk k _
                · rw [map_zero]
                  have hgt : g₀.natDegree < ab.1 := by omega
                  cases k with
                  | zero => exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
                  | succ k => exact (hg_deg (k + 1) (by omega) ab.1 hgt.le).symm
              have h2 : (PowerSeries.coeff (n - k))
                  (if ab.2 ≤ h₀.natDegree then
                    (PowerSeries.mk fun t => (seq t).2.coeff ab.2) else 0) =
                  (seq (n - k)).2.coeff ab.2 := by
                split_ifs with hb
                · exact PowerSeries.coeff_mk (n - k) _
                · rw [map_zero]
                  have hgt : h₀.natDegree < ab.2 := by omega
                  rcases Nat.eq_zero_or_pos (n - k) with h0 | hpos
                  · rw [h0]; exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
                  · exact (hh_deg (n - k) hpos ab.2 hgt.le).symm
              have _ := hkn
              rw [h1, h2]
            rw [hlhs, hPseq_coeff n i]
            split_ifs with hid
            · exact (PowerSeries.coeff_mk n (fun t => (F i).coeff (t : ℤ))).symm
            · simp
          rw [Polynomial.coeff_mul]
          have hmap : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, G.coeff x.1 * H.coeff x.2) =
              psEmb L he (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal i,
                (if ab.1 ≤ m then (PowerSeries.mk fun n => (seq n).1.coeff ab.1) else 0) *
                (if ab.2 ≤ h₀.natDegree then
                  (PowerSeries.mk fun n => (seq n).2.coeff ab.2) else 0)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun ab _ => ?_
            rw [map_mul, hG_c, hH_c]
            congr 1 <;> split_ifs <;> simp [gCoeff, hCoeff]
          have hgoal : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, G.coeff x.1 * H.coeff x.2 =
              P₂.coeff i := by
            rw [hmap, hps_eq]
            split_ifs with hid
            · refine Subtype.ext ?_
              change laurentEmb L he (HahnSeries.ofPowerSeries ℤ L _) =
                (P₂.coeff i : HahnSeries ℚ L)
              rw [ofPowerSeries_eq_of_neg_zero (hF_neg i hid), hF i hid]
            · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt
                (by rw [hP₂_deg]; exact lt_of_not_ge hid)]
          exact hgoal
        rcases ih m hm_lt G hG_md.1 hG_md.2 hm_pos with ⟨z, hz⟩
        exact ⟨z, by rw [← hGH, Polynomial.eval_mul, hz, zero_mul]⟩
      · refine ⟨0, ?_⟩
        rw [← Polynomial.coeff_zero_eq_eval_zero]
        by_contra h0
        exact hS ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩⟩

private instance instIsAlgClosedPuiseux (L : Type*) [Field L] [CharZero L] [IsAlgClosed L] :
    IsAlgClosed (Puiseux L) :=
  IsAlgClosed.of_exists_root _ fun P hPmon hPirr =>
    puiseux_monic_exists_root L P.natDegree P hPmon rfl
      (Nat.succ_le_of_lt hPirr.natDegree_pos)

end PuiseuxSection

section DiffFieldSection

private noncomputable def mkIField {K F : Type*} [Field K] [Field F] [Algebra K F]
    (S : Set F) (hadd : ∀ {a b}, a ∈ S → b ∈ S → a + b ∈ S) (hzero : (0 : F) ∈ S)
    (hneg : ∀ {a}, a ∈ S → -a ∈ S) (hmul : ∀ {a b}, a ∈ S → b ∈ S → a * b ∈ S)
    (hone : (1 : F) ∈ S) (hinv : ∀ a ∈ S, a⁻¹ ∈ S)
    (halg : ∀ c : K, algebraMap K F c ∈ S) : IntermediateField K F :=
  ({ carrier := S
     mul_mem' := hmul
     one_mem' := hone
     add_mem' := hadd
     zero_mem' := hzero
     neg_mem' := hneg
     inv_mem' := hinv } : Subfield F).toIntermediateField halg

private lemma mem_mkIField {K F : Type*} [Field K] [Field F] [Algebra K F]
    {S : Set F} {hadd hzero hneg hmul hone hinv halg} {x : F} :
    x ∈ mkIField (K := K) S hadd hzero hneg hmul hone hinv halg ↔ x ∈ S := Iff.rfl

private lemma charZero_of_algebra_C (K : Type*) [Field K] [Algebra ℂ K] : CharZero K :=
  ⟨fun a b h => Nat.cast_injective (R := ℂ) ((algebraMap ℂ K).injective (by simpa using h))⟩

private lemma mem_adjoin_simple_exists_div {K F : Type*} [Field K] [Field F] [Algebra K F]
    (z x : F) (hx : x ∈ IntermediateField.adjoin K ({z} : Set F)) :
    ∃ A B : Polynomial K, Polynomial.aeval z B ≠ 0 ∧
      x = Polynomial.aeval z A / Polynomial.aeval z B := by
  let S : IntermediateField K F := mkIField
    { u : F | ∃ A B : Polynomial K,
        Polynomial.aeval z B ≠ 0 ∧ u = Polynomial.aeval z A / Polynomial.aeval z B }
    (fun ⟨A₁, B₁, h₁, hu₁⟩ ⟨A₂, B₂, h₂, hu₂⟩ =>
      ⟨A₁ * B₂ + A₂ * B₁, B₁ * B₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂,
        by rw [hu₁, hu₂, div_add_div _ _ h₁ h₂, map_add, map_mul, map_mul, map_mul]; ring⟩)
    ⟨0, 1, by simp, by simp⟩
    (fun ⟨A, B, h, hu⟩ => ⟨-A, B, h, by rw [hu, map_neg, neg_div]⟩)
    (fun ⟨A₁, B₁, h₁, hu₁⟩ ⟨A₂, B₂, h₂, hu₂⟩ =>
      ⟨A₁ * A₂, B₁ * B₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂,
        by rw [hu₁, hu₂, div_mul_div_comm, map_mul, map_mul]⟩)
    ⟨1, 1, by simp, by simp⟩
    (fun _ ⟨A, B, h, hu⟩ => by
      by_cases hA : Polynomial.aeval z A = 0
      · exact ⟨0, 1, by simp, by simp [hu, hA]⟩
      · exact ⟨B, A, hA, by rw [hu, inv_div]⟩)
    (fun a => ⟨Polynomial.C a, 1, by simp, by simp⟩)
  have hle : IntermediateField.adjoin K ({z} : Set F) ≤ S :=
    IntermediateField.adjoin_le_iff.mpr fun u hu => by
      rcases Set.mem_singleton_iff.mp hu with rfl
      exact ⟨Polynomial.X, 1, by simp, by simp⟩
  exact hle hx

private lemma exists_complex_root_of_eval₂_zero {E : Type*} [Field E] [Algebra ℂ E]
    (x : E) : ∀ (n : ℕ) (P : Polynomial ℂ), P.natDegree = n → P ≠ 0 →
      Polynomial.eval₂ (algebraMap ℂ E) x P = 0 → ∃ c : ℂ, algebraMap ℂ E c = x := by
  intro n
  induction n with
  | zero =>
    intro P hdeg hne hev
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hne hev
    rw [Polynomial.eval₂_C] at hev
    exact absurd ((map_eq_zero_iff _ (algebraMap ℂ E).injective).mp hev)
      (fun h0 => hne (by simp [h0]))
  | succ n ih =>
    intro P hdeg hne hev
    have hd : P.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hne, hdeg]
      exact fun h => Nat.succ_ne_zero n (WithBot.coe_injective h)
    rcases IsAlgClosed.exists_root P hd with ⟨c, hc⟩
    rcases Polynomial.dvd_iff_isRoot.mpr hc with ⟨Q, hPQ⟩
    have hQne : Q ≠ 0 := fun h => hne (by rw [hPQ, h, mul_zero])
    have hQdeg : Q.natDegree = n := by
      have h1 := congrArg Polynomial.natDegree hPQ
      rw [hdeg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hQne,
        Polynomial.natDegree_X_sub_C] at h1
      omega
    rw [hPQ, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at hev
    rcases mul_eq_zero.mp hev with hxc | hQev
    · exact ⟨c, (sub_eq_zero.mp hxc).symm⟩
    · exact ih Q hQdeg hQne hQev

private structure CDiff (K : Type*) [Field K] [Algebra ℂ K] where
  der : K → K
  add' : ∀ x y, der (x + y) = der x + der y
  mul' : ∀ x y, der (x * y) = der x * y + x * der y
  algMap' : ∀ c : ℂ, der (algebraMap ℂ K c) = 0

private def CDiff.HasCConsts {K : Type*} [Field K] [Algebra ℂ K] (D : CDiff K) : Prop :=
  ∀ x : K, D.der x = 0 → ∃ c : ℂ, algebraMap ℂ K c = x

private lemma CDiff.zero' {K : Type*} [Field K] [Algebra ℂ K] (D : CDiff K) :
    D.der 0 = 0 := by
  simpa using D.algMap' 0

private lemma CDiff.one' {K : Type*} [Field K] [Algebra ℂ K] (D : CDiff K) :
    D.der 1 = 0 := by
  simpa using D.algMap' 1

private lemma CDiff.neg' {K : Type*} [Field K] [Algebra ℂ K] (D : CDiff K) (x : K) :
    D.der (-x) = -D.der x :=
  eq_neg_of_add_eq_zero_right (by rw [← D.add', add_neg_cancel, D.zero'])

private lemma CDiff.sub' {K : Type*} [Field K] [Algebra ℂ K] (D : CDiff K) (x y : K) :
    D.der (x - y) = D.der x - D.der y := by
  rw [sub_eq_add_neg, D.add', D.neg', sub_eq_add_neg]

private lemma CDiff.smul' {K : Type*} [Field K] [Algebra ℂ K] (D : CDiff K) (c : ℂ) (x : K) :
    D.der (c • x) = c • D.der x := by
  rw [Algebra.smul_def, D.mul', D.algMap', zero_mul, zero_add, Algebra.smul_def]

private lemma CDiff.ratCast' {K : Type*} [Field K] [Algebra ℂ K] (D : CDiff K) (q : ℚ) :
    D.der (q : K) = 0 := by
  simpa using D.algMap' (q : ℂ)

private lemma CDiff.pow' {K : Type*} [Field K] [Algebra ℂ K] (D : CDiff K) (x : K) (n : ℕ) :
    D.der (x ^ n) = (n : K) * x ^ (n - 1) * D.der x := by
  induction n with
  | zero => simp [D.one']
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [pow_succ, D.mul', ih]
      simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ x m]
      ring

private lemma CDiff.inv' {K : Type*} [Field K] [Algebra ℂ K] (D : CDiff K) (x : K) :
    D.der x⁻¹ = -D.der x / x ^ 2 := by
  by_cases hx : x = 0
  · simp [hx, D.zero']
  · have h : D.der x * x⁻¹ + x * D.der x⁻¹ = 0 := by
      rw [← D.mul', mul_inv_cancel₀ hx, D.one']
    have h2 : x * D.der x⁻¹ = -(D.der x * x⁻¹) := eq_neg_of_add_eq_zero_right h
    field_simp [hx] at h2 ⊢
    linear_combination h2

private lemma CDiff.div' {K : Type*} [Field K] [Algebra ℂ K] (D : CDiff K) (x y : K) :
    D.der (x / y) = (D.der x * y - x * D.der y) / y ^ 2 := by
  by_cases hy : y = 0
  · simp [hy, D.zero']
  · rw [div_eq_mul_inv, D.mul', D.inv']
    field_simp [hy]
    ring

private lemma CDiff.sum' {K ι : Type*} [Field K] [Algebra ℂ K] (D : CDiff K)
    (s : Finset ι) (f : ι → K) :
    D.der (∑ i ∈ s, f i) = ∑ i ∈ s, D.der (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact D.zero'
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, D.add', ih]

private lemma CDiff.listSum' {K : Type*} [Field K] [Algebra ℂ K] (D : CDiff K) (l : List K) :
    D.der l.sum = (l.map D.der).sum := by
  induction l with
  | nil => exact D.zero'
  | cons a l ih => simp [D.add', ih]

private lemma CDiff.log_mul {K : Type*} [Field K] [Algebra ℂ K] (D : CDiff K)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D.der (x * y) / (x * y) = D.der x / x + D.der y / y := by
  rw [D.mul']; field_simp [hx, hy]

private lemma CDiff.log_inv {K : Type*} [Field K] [Algebra ℂ K] (D : CDiff K) (x : K) :
    D.der x⁻¹ / x⁻¹ = -(D.der x / x) := by
  by_cases hx : x = 0
  · simp [hx, D.zero']
  · rw [D.inv']; field_simp [hx]

private noncomputable def polyMapDer {K : Type*} [Field K] [Algebra ℂ K]
    (D : CDiff K) (P : Polynomial K) : Polynomial K :=
  ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (D.der (P.coeff i)) * Polynomial.X ^ i

private lemma polyMapDer_coeff {K : Type*} [Field K] [Algebra ℂ K]
    (D : CDiff K) (P : Polynomial K) (i : ℕ) :
    (polyMapDer D P).coeff i = D.der (P.coeff i) := by
  simp only [polyMapDer, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_boole, Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h), D.zero']

private lemma polyMapDer_add {K : Type*} [Field K] [Algebra ℂ K]
    (D : CDiff K) (P Q : Polynomial K) :
    polyMapDer D (P + Q) = polyMapDer D P + polyMapDer D Q := by
  ext i; simp [polyMapDer_coeff, D.add']

private lemma polyMapDer_mul {K : Type*} [Field K] [Algebra ℂ K]
    (D : CDiff K) (P Q : Polynomial K) :
    polyMapDer D (P * Q) = polyMapDer D P * Q + P * polyMapDer D Q := by
  ext i
  simp only [polyMapDer_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, D.sum', D.mul',
    Finset.sum_add_distrib]

private lemma polyMapDer_C {K : Type*} [Field K] [Algebra ℂ K] (D : CDiff K) (a : K) :
    polyMapDer D (Polynomial.C a) = Polynomial.C (D.der a) := by
  ext i
  rw [polyMapDer_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp [D.zero']

private lemma polyMapDer_X {K : Type*} [Field K] [Algebra ℂ K] (D : CDiff K) :
    polyMapDer D (Polynomial.X : Polynomial K) = 0 := by
  ext i
  rw [polyMapDer_coeff, Polynomial.coeff_zero, Polynomial.coeff_X]
  split_ifs <;> simp [D.zero', D.one']

private lemma polyMapDer_pow {K : Type*} [Field K] [Algebra ℂ K]
    (D : CDiff K) (P : Polynomial K) (n : ℕ) :
    polyMapDer D (P ^ n) = (n : Polynomial K) * P ^ (n - 1) * polyMapDer D P := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul, ← Polynomial.C_1, polyMapDer_C, D.one',
      map_zero]
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [pow_succ, polyMapDer_mul, ih]
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      rw [show P ^ (m + 1) = P ^ m * P from pow_succ P m]
      ring

private lemma polyMapDer_comp {K : Type*} [Field K] [Algebra ℂ K]
    (D : CDiff K) (M R : Polynomial K) :
    polyMapDer D (M.comp R) =
      (polyMapDer D M).comp R + (Polynomial.derivative M).comp R * polyMapDer D R := by
  induction M using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [Polynomial.add_comp, polyMapDer_add, Polynomial.derivative_add, ihP, ihQ]
    ring
  | monomial n a =>
    have hm : Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n :=
      (Polynomial.C_mul_X_pow_eq_monomial).symm
    have hdm : Polynomial.derivative (Polynomial.monomial n a) =
        Polynomial.C a * Polynomial.C (n : K) * Polynomial.X ^ (n - 1) := by
      rw [Polynomial.derivative_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
        map_natCast]
    have hpm : polyMapDer D (Polynomial.monomial n a) =
        Polynomial.C (D.der a) * Polynomial.X ^ n := by
      rw [hm, polyMapDer_mul, polyMapDer_C, polyMapDer_pow, polyMapDer_X, mul_zero, mul_zero,
        add_zero]
    rw [hdm, hpm, hm, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, polyMapDer_mul, polyMapDer_C, polyMapDer_pow, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.mul_comp,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.C_eq_natCast]
    ring

private lemma der_eval₂_of_comm {K E : Type*} [Field K] [Algebra ℂ K] [Field E] [Algebra ℂ E]
    (D_K : CDiff K) (D_E : CDiff E) (σ : K →+* E)
    (hcomm : ∀ a : K, D_E.der (σ a) = σ (D_K.der a)) (P : Polynomial K) (x : E) :
    D_E.der (Polynomial.eval₂ σ x P) =
      Polynomial.eval₂ σ x (polyMapDer D_K P) +
        Polynomial.eval₂ σ x (Polynomial.derivative P) * D_E.der x := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [Polynomial.eval₂_add, D_E.add', ihP, ihQ, polyMapDer_add,
      Polynomial.derivative_add]
    ring
  | monomial n a =>
    have hm : Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n :=
      (Polynomial.C_mul_X_pow_eq_monomial).symm
    have hpm : polyMapDer D_K (Polynomial.monomial n a) =
        Polynomial.C (D_K.der a) * Polynomial.X ^ n := by
      rw [hm, polyMapDer_mul, polyMapDer_C, polyMapDer_pow, polyMapDer_X, mul_zero, mul_zero,
        add_zero]
    rw [hpm, Polynomial.derivative_monomial, hm, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, D_E.mul', hcomm, D_E.pow', Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_monomial, map_mul, map_natCast]
    ring

private lemma aeval_derivative_minpoly_ne_zero {K E : Type*} [Field K] [Algebra ℂ K]
    [Field E] [Algebra K E] {x : E} (hx : IsIntegral K x) :
    Polynomial.aeval x (Polynomial.derivative (minpoly K x)) ≠ 0 := by
  have _ : CharZero K := charZero_of_algebra_C K
  rcases (minpoly.irreducible hx).separable with ⟨u, v, huv⟩
  intro h0
  have hev := congrArg (Polynomial.aeval x) huv
  simp only [map_add, map_mul, minpoly.aeval, h0, mul_zero, add_zero, map_one] at hev
  exact one_ne_zero hev.symm

private noncomputable def algDerFun {K : Type*} [Field K] [Algebra ℂ K]
    (D : CDiff K) (E : Type*) [Field E] [Algebra K E] (x : E) : E :=
  -Polynomial.aeval x (polyMapDer D (minpoly K x)) /
    Polynomial.aeval x (Polynomial.derivative (minpoly K x))

private lemma algDerFun_poly_eq_zero {K E : Type*} [Field K] [Algebra ℂ K]
    [Field E] [Algebra K E] (D : CDiff K) {x : E} (hx : IsIntegral K x)
    {P : Polynomial K} (hP : Polynomial.aeval x P = 0) :
    Polynomial.aeval x (polyMapDer D P) +
      Polynomial.aeval x (Polynomial.derivative P) * algDerFun D E x = 0 := by
  rcases minpoly.dvd K x hP with ⟨Q, rfl⟩
  rw [polyMapDer_mul, Polynomial.derivative_mul]
  simp only [map_add, map_mul, minpoly.aeval K x]
  have hne := aeval_derivative_minpoly_ne_zero hx
  change _ + _ * (-_ / _) = 0
  field_simp [hne]
  ring

private noncomputable def CDiff.algExt {K : Type*} [Field K] [Algebra ℂ K]
    (D : CDiff K) (E : Type*) [Field E] [Algebra ℂ E] [Algebra K E]
    [IsScalarTower ℂ K E] [Algebra.IsAlgebraic K E] : CDiff E := by
  have _ : CharZero K := charZero_of_algebra_C K
  have hprim : ∀ (z : E) (R : Polynomial K),
      algDerFun D E (Polynomial.aeval z R) =
        Polynomial.aeval z (polyMapDer D R) +
          Polynomial.aeval z (Polynomial.derivative R) * algDerFun D E z := by
    intro z R
    let w := Polynomial.aeval z R
    let M := minpoly K w
    have hz : IsIntegral K z := Algebra.IsIntegral.isIntegral z
    have hw : IsIntegral K w := Algebra.IsIntegral.isIntegral w
    have h0 := algDerFun_poly_eq_zero D hz
      (show Polynomial.aeval z (M.comp R) = 0 by
        rw [Polynomial.aeval_comp]; exact minpoly.aeval K w)
    rw [polyMapDer_comp, Polynomial.derivative_comp] at h0
    simp only [map_add, map_mul, Polynomial.aeval_comp] at h0
    have hne := aeval_derivative_minpoly_ne_zero (K := K) hw
    change -_ / _ = _
    exact (div_eq_iff hne).mpr (by linear_combination -h0)
  have htwo : ∀ x y : E, ∃ (z : E) (A B : Polynomial K),
      Polynomial.aeval z A = x ∧ Polynomial.aeval z B = y := by
    intro x y
    let F : IntermediateField K E := IntermediateField.adjoin K ({x, y} : Set E)
    have _ : FiniteDimensional K F :=
      IntermediateField.finiteDimensional_adjoin fun t _ => Algebra.IsIntegral.isIntegral t
    rcases Field.exists_primitive_element K F with ⟨z, hz⟩
    have hex : ∀ (u : E) (hu : u ∈ F),
        (⟨u, hu⟩ : F) ∈ IntermediateField.adjoin K ({z} : Set F) →
        ∃ A : Polynomial K, Polynomial.aeval (z : E) A = u := by
      intro u _ hmem
      rcases mem_adjoin_simple_exists_div z _ hmem with ⟨P, Q, hQ, h⟩
      have hae_coe : ∀ R : Polynomial K, (Polynomial.aeval z R : E) = Polynomial.aeval (z : E) R :=
        fun R => by
          change F.val.toRingHom (Polynomial.eval₂ (algebraMap K F) z R) =
            Polynomial.eval₂ (algebraMap K E) (F.val.toRingHom z) R
          rw [Polynomial.hom_eval₂]; rfl
      have hQ' : Polynomial.aeval (z : E) Q ≠ 0 :=
        fun h0 => hQ (Subtype.ext (by rw [hae_coe Q, h0]; rfl))
      have hz_int : IsIntegral K (z : E) := Algebra.IsIntegral.isIntegral (z : E)
      have hndvd : ¬ minpoly K (z : E) ∣ Q := by
        rintro ⟨T, hT⟩; apply hQ'; rw [hT, map_mul, minpoly.aeval, zero_mul]
      rcases (minpoly.irreducible hz_int).coprime_iff_not_dvd.mpr hndvd with ⟨S, T, hST⟩
      refine ⟨P * T, ?_⟩
      have hTQ : Polynomial.aeval (z : E) T * Polynomial.aeval (z : E) Q = 1 := by
        have hev := congrArg (Polynomial.aeval (z : E)) hST
        simp only [map_add, map_mul, minpoly.aeval, mul_zero, zero_add, map_one] at hev
        exact hev
      have hu : u = Polynomial.aeval (z : E) P / Polynomial.aeval (z : E) Q := by
        have hv : u = (Polynomial.aeval z P : E) / (Polynomial.aeval z Q : E) :=
          congrArg Subtype.val h
        rwa [hae_coe, hae_coe] at hv
      rw [hu, map_mul, eq_div_iff hQ']
      calc Polynomial.aeval (z : E) P * Polynomial.aeval (z : E) T *
            Polynomial.aeval (z : E) Q
          = Polynomial.aeval (z : E) P *
              (Polynomial.aeval (z : E) T * Polynomial.aeval (z : E) Q) := by ring
        _ = Polynomial.aeval (z : E) P := by rw [hTQ, mul_one]
    rcases hex x (IntermediateField.subset_adjoin K _ (by simp))
      (by rw [hz]; trivial) with ⟨A, hA⟩
    rcases hex y (IntermediateField.subset_adjoin K _ (by simp))
      (by rw [hz]; trivial) with ⟨B, hB⟩
    exact ⟨z, A, B, hA, hB⟩
  exact
    { der := algDerFun D E
      add' := fun x y => by
        rcases htwo x y with ⟨z, A, B, hx, hy⟩
        have hsum_ab : Polynomial.aeval z A + Polynomial.aeval z B = Polynomial.aeval z (A + B) :=
          (map_add _ A B).symm
        rw [← hx, ← hy, hsum_ab, hprim z (A + B), hprim z A, hprim z B, polyMapDer_add,
          Polynomial.derivative_add, map_add, map_add]
        ring
      mul' := fun x y => by
        rcases htwo x y with ⟨z, A, B, hx, hy⟩
        have hmul_ab : Polynomial.aeval z A * Polynomial.aeval z B = Polynomial.aeval z (A * B) :=
          (map_mul _ A B).symm
        rw [← hx, ← hy, hmul_ab, hprim z (A * B), hprim z A, hprim z B, polyMapDer_mul,
          Polynomial.derivative_mul]
        simp only [map_add, map_mul]
        ring
      algMap' := fun c => by
        have h : algebraMap ℂ E c = Polynomial.aeval (0 : E)
            (Polynomial.C (algebraMap ℂ K c)) := by
          rw [Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply ℂ K E]
        rw [h, hprim 0, polyMapDer_C, D.algMap', Polynomial.derivative_C, map_zero, map_zero,
          zero_mul, add_zero] }

private lemma CDiff.algExt_comm {K E F : Type*} [Field K] [Algebra ℂ K]
    [Field E] [Algebra ℂ E] [Algebra K E] [IsScalarTower ℂ K E] [Algebra.IsAlgebraic K E]
    [Field F] [Algebra ℂ F] (D : CDiff K) (D_F : CDiff F) (σ : E →+* F)
    (hcomm : ∀ a : K, D_F.der (σ (algebraMap K E a)) = σ (algebraMap K E (D.der a)))
    (x : E) :
    D_F.der (σ x) = σ ((D.algExt E).der x) := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let M := minpoly K x
  let τ : K →+* F := σ.comp (algebraMap K E)
  have hev_eq : ∀ P : Polynomial K, Polynomial.eval₂ τ (σ x) P = σ (Polynomial.aeval x P) :=
    fun P => by simp [τ, Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hd := der_eval₂_of_comm D D_F τ hcomm M (σ x)
  rw [hev_eq M, minpoly.aeval K x, map_zero, D_F.zero', hev_eq, hev_eq] at hd
  have hne : σ (Polynomial.aeval x (Polynomial.derivative M)) ≠ 0 :=
    (map_ne_zero_iff σ σ.injective).mpr (aeval_derivative_minpoly_ne_zero hx)
  change D_F.der (σ x) = σ (algDerFun D E x)
  simp only [algDerFun, map_div₀, map_neg]
  exact (eq_div_iff hne).mpr (by linear_combination -hd)

private lemma CDiff.algExt_algebraMap {K E : Type*} [Field K] [Algebra ℂ K]
    [Field E] [Algebra ℂ E] [Algebra K E] [IsScalarTower ℂ K E] [Algebra.IsAlgebraic K E]
    (D : CDiff K) (a : K) :
    (D.algExt E).der (algebraMap K E a) = algebraMap K E (D.der a) := by
  have ha : IsIntegral K (algebraMap K E a) := Algebra.IsIntegral.isIntegral _
  let P : Polynomial K := Polynomial.X - Polynomial.C a
  have h0 := algDerFun_poly_eq_zero D ha (show Polynomial.aeval (algebraMap K E a) P = 0 by
    simp only [P, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_self])
  have hmap : polyMapDer D P = -Polynomial.C (D.der a) := by
    ext i
    have h1 : (polyMapDer D P).coeff i =
        (polyMapDer D Polynomial.X).coeff i - (polyMapDer D (Polynomial.C a)).coeff i := by
      simp only [P, polyMapDer_coeff, Polynomial.coeff_sub, D.sub']
    rw [h1, polyMapDer_X, polyMapDer_C, Polynomial.coeff_zero, zero_sub, Polynomial.coeff_neg]
  have hder : Polynomial.derivative P = 1 := by
    simp only [P, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero]
  rw [hmap, hder] at h0
  simp only [map_neg, Polynomial.aeval_C, map_one, one_mul] at h0
  change algDerFun D E (algebraMap K E a) = algebraMap K E (D.der a)
  exact eq_of_sub_eq_zero (by linear_combination h0)

private lemma CDiff.algExt_hasCConsts {K E : Type*} [Field K] [Algebra ℂ K]
    [Field E] [Algebra ℂ E] [Algebra K E] [IsScalarTower ℂ K E] [Algebra.IsAlgebraic K E]
    {D : CDiff K} (hC : D.HasCConsts) : (D.algExt E).HasCConsts := by
  intro x hx
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let M := minpoly K x
  have hmon : M.Monic := minpoly.monic hint
  have h0 := algDerFun_poly_eq_zero D hint (minpoly.aeval K x)
  change Polynomial.aeval x (polyMapDer D M) +
    Polynomial.aeval x (Polynomial.derivative M) * (D.algExt E).der x = 0 at h0
  rw [hx, mul_zero, add_zero] at h0
  have hmap0 : polyMapDer D M = 0 := by
    by_contra hne
    have hdvd : M ∣ polyMapDer D M := minpoly.dvd K x h0
    have hge : M.natDegree ≤ (polyMapDer D M).natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
    have hle : (polyMapDer D M).natDegree ≤ M.natDegree - 1 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
        rw [polyMapDer_coeff]
        have hm' : M.natDegree ≤ m := by omega
        rcases eq_or_lt_of_le hm' with rfl | hgt
        · rw [show M.coeff M.natDegree = 1 from hmon.leadingCoeff, D.one']
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, D.zero']
    have hpos : 0 < M.natDegree := minpoly.natDegree_pos hint
    omega
  have hc : ∀ i, ∃ c : ℂ, algebraMap ℂ K c = M.coeff i := fun i =>
    hC (M.coeff i) (by rw [← polyMapDer_coeff, hmap0, Polynomial.coeff_zero])
  choose cf hcf using hc
  let M₀ : Polynomial ℂ :=
    ∑ i ∈ Finset.range (M.natDegree + 1), Polynomial.C (cf i) * Polynomial.X ^ i
  have hM_map : M₀.map (algebraMap ℂ K) = M := Polynomial.ext fun i => by
    rw [Polynomial.coeff_map, poly_sum_range_coeff]
    split_ifs with h
    · exact hcf i
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)]
  have hM₀_ne : M₀ ≠ 0 := fun h => hmon.ne_zero (by rw [← hM_map, h, Polynomial.map_zero])
  have hM₀_deg : M₀.degree ≠ 0 := by
    intro hd0
    have hmap_deg : M.degree = 0 := by
      rw [← hM_map, Polynomial.degree_map_eq_of_injective (algebraMap ℂ K).injective, hd0]
    exact (ne_of_gt (minpoly.degree_pos hint)) hmap_deg
  have hM₀_ev : Polynomial.eval₂ (algebraMap ℂ E) x M₀ = 0 := by
    have heq : Polynomial.aeval x (M₀.map (algebraMap ℂ K)) =
        Polynomial.eval₂ (algebraMap ℂ E) x M₀ := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
      exact (IsScalarTower.algebraMap_eq ℂ K E).symm
    rw [← heq, hM_map, minpoly.aeval]
  have _ := hM₀_deg
  exact exists_complex_root_of_eval₂_zero x M₀.natDegree M₀ rfl hM₀_ne hM₀_ev

-- Unified shift-derivation on Puiseux L
private noncomputable instance instAlgebraCPuiseux (L : Type*) [Field L] [Algebra ℂ L] :
    Algebra ℂ (Puiseux L) :=
  ((pConst L).comp (algebraMap ℂ L)).toAlgebra

private lemma hahn_der_mul_left {L : Type*} [Field L] (u u' v : HahnSeries ℚ L)
    (hsupp : ∀ r, u'.coeff r ≠ 0 → u.coeff r ≠ 0) (q : ℚ) :
    ∑ p ∈ Finset.antidiagonal u.isPWO_support' v.isPWO_support' q,
      u'.coeff p.1 * v.coeff p.2 = (u' * v).coeff q := by
  rw [HahnSeries.coeff_mul]
  refine (Finset.sum_subset (fun p hp => ?_) (fun p hp hnp => ?_)).symm
  · rcases Finset.mem_antidiagonal.mp hp with ⟨h1, h2, h3⟩
    exact Finset.mem_antidiagonal.mpr ⟨hsupp p.1 h1, h2, h3⟩
  · rcases Finset.mem_antidiagonal.mp hp with ⟨_, h2, h3⟩
    by_cases h1 : u'.coeff p.1 = 0
    · rw [h1, zero_mul]
    · exact absurd (Finset.mem_antidiagonal.mpr ⟨h1, h2, h3⟩) hnp

private lemma hahn_shift_mul_left {L : Type*} [Field L] (s : ℚ) (b : L)
    (u su v : HahnSeries ℚ L)
    (hcoeff : ∀ r, su.coeff r = ((r - s : ℚ) : L) * b * u.coeff (r - s)) (q : ℚ) :
    ∑ p ∈ Finset.antidiagonal u.isPWO_support' v.isPWO_support' (q - s),
      ((p.1 : ℚ) : L) * b * u.coeff p.1 * v.coeff p.2 = (su * v).coeff q := by
  classical
  rw [HahnSeries.coeff_mul]
  let A := (Finset.antidiagonal u.isPWO_support' v.isPWO_support' (q - s)).filter
    (fun p => su.coeff (p.1 + s) ≠ 0)
  have hsub : ∑ p ∈ Finset.antidiagonal u.isPWO_support' v.isPWO_support' (q - s),
      ((p.1 : ℚ) : L) * b * u.coeff p.1 * v.coeff p.2 =
      ∑ p ∈ A, ((p.1 : ℚ) : L) * b * u.coeff p.1 * v.coeff p.2 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnp => ?_).symm
    have h0 : su.coeff (p.1 + s) = 0 := by
      by_contra hne; exact hnp (Finset.mem_filter.mpr ⟨hp, hne⟩)
    rw [hcoeff (p.1 + s), add_sub_cancel_right] at h0
    rw [h0, zero_mul]
  rw [hsub]
  refine Finset.sum_bij' (fun p _ => (p.1 + s, p.2)) (fun r _ => (r.1 - s, r.2))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp1, hsu⟩
    rcases Finset.mem_antidiagonal.mp hp1 with ⟨_, hv, hsum⟩
    exact Finset.mem_antidiagonal.mpr ⟨hsu, hv, by linarith⟩
  · intro r hr
    rcases Finset.mem_antidiagonal.mp hr with ⟨hsu, hv, hsum⟩
    have hu : u.coeff (r.1 - s) ≠ 0 := fun h0 => hsu (by rw [hcoeff r.1, h0, mul_zero])
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_antidiagonal.mpr ⟨hu, hv, by linarith⟩, ?_⟩
    rwa [sub_add_cancel]
  · intro p _; ext <;> simp
  · intro r _; ext <;> simp
  · intro p _; simp only [hcoeff (p.1 + s), add_sub_cancel_right]

private noncomputable def hahnShiftDerFun {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) (s : ℚ) (b : L) (x : HahnSeries ℚ L) : HahnSeries ℚ L where
  coeff q := D.der (x.coeff q) + ((q - s : ℚ) : L) * b * x.coeff (q - s)
  isPWO_support' := by
    have h1 := x.isPWO_support'
    have h2 := h1.image_of_monotone (fun a c (h : a ≤ c) => add_le_add_right h s)
    refine (h1.union h2).mono fun q hq => ?_
    by_cases hx1 : x.coeff q = 0
    · right
      refine ⟨q - s, fun hx2 => ?_, by linarith⟩
      have hq' : D.der (x.coeff q) + ((q - s : ℚ) : L) * b * x.coeff (q - s) ≠ 0 := hq
      exact hq' (by rw [hx1, hx2, D.zero', mul_zero, add_zero])
    · exact Or.inl hx1

private lemma hahnShiftDerFun_mem_puiseux {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) (s : ℚ) (b : L) (x : Puiseux L) :
    hahnShiftDerFun D s b x.1 ∈ puiseuxSubfield L := by
  rcases x.2 with ⟨e, he, f, hfx⟩
  let e' : ℕ := e * s.den
  have he' : 0 < e' := Nat.mul_pos he s.den_pos
  let f' : LaurentSeries L := laurentScale L s.den_pos f
  have hf' : laurentEmb L he' f' = x.1 := by
    rw [laurentEmb_scale_right L he s.den_pos, hfx]
  let m : ℤ := (e : ℤ) * s.num
  have hms : (m : ℚ) / (e' : ℚ) = s := by
    have heq : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
    simp only [m, e']
    push_cast
    rw [mul_div_mul_left _ _ heq, s.num_div_den]
  let g : LaurentSeries L :=
    { coeff := fun n =>
        D.der (f'.coeff n) + (((n - m : ℤ) : ℚ) / (e' : ℚ) : L) * b * f'.coeff (n - m)
      isPWO_support' := by
        have h1 := f'.isPWO_support'
        have h2 := h1.image_of_monotone (fun a c (h : a ≤ c) => add_le_add_right h m)
        refine (h1.union h2).mono fun n hn => ?_
        by_cases hfn : f'.coeff n = 0
        · right
          refine ⟨n - m, fun hfnm => ?_, by omega⟩
          have hn' : D.der (f'.coeff n) +
            (((n - m : ℤ) : ℚ) / (e' : ℚ) : L) * b * f'.coeff (n - m) ≠ 0 := hn
          exact hn' (by rw [hfn, hfnm, D.zero', mul_zero, add_zero])
        · exact Or.inl hfn }
  refine ⟨e', he', g, ?_⟩
  ext q
  by_cases hq : ∃ n : ℤ, (n : ℚ) / (e' : ℚ) = q
  · rcases hq with ⟨n, rfl⟩
    rw [laurentEmb_coeff_apply L he' g n]
    change D.der (f'.coeff n) + (((n - m : ℤ) : ℚ) / (e' : ℚ) : L) * b * f'.coeff (n - m) =
      D.der (x.1.coeff ((n : ℚ) / (e' : ℚ))) +
        (((n : ℚ) / (e' : ℚ) - s : ℚ) : L) * b * x.1.coeff ((n : ℚ) / (e' : ℚ) - s)
    have hsub : (n : ℚ) / (e' : ℚ) - s = ((n - m : ℤ) : ℚ) / (e' : ℚ) := by
      rw [← hms, ← sub_div]; push_cast; rfl
    have _ : CharZero L := charZero_of_algebra_C L
    rw [← hf', hsub, laurentEmb_coeff_apply L he' f' n, laurentEmb_coeff_apply L he' f' (n - m),
      Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  · rw [laurentEmb_coeff_of_not_exists L he' g hq]
    have hq2 : ¬ ∃ k : ℤ, (k : ℚ) / (e' : ℚ) = q - s := by
      rintro ⟨k, hk⟩
      exact hq ⟨k + m, by push_cast; rw [add_div, hk, hms, sub_add_cancel]⟩
    change (0 : L) = D.der (x.1.coeff q) + ((q - s : ℚ) : L) * b * x.1.coeff (q - s)
    rw [← hf', laurentEmb_coeff_of_not_exists L he' f' hq,
      laurentEmb_coeff_of_not_exists L he' f' hq2, D.zero', mul_zero, add_zero]

private noncomputable def pShiftDer {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) (s : ℚ) (b : L) : CDiff (Puiseux L) where
  der x := ⟨hahnShiftDerFun D s b x.1, hahnShiftDerFun_mem_puiseux D s b x⟩
  add' x y := Subtype.ext <| by
    ext q
    change D.der ((x.1 + y.1).coeff q) + ((q - s : ℚ) : L) * b * (x.1 + y.1).coeff (q - s) =
      (D.der (x.1.coeff q) + ((q - s : ℚ) : L) * b * x.1.coeff (q - s)) +
        (D.der (y.1.coeff q) + ((q - s : ℚ) : L) * b * y.1.coeff (q - s))
    simp only [HahnSeries.coeff_add, D.add']
    ring
  mul' x y := Subtype.ext <| by
    let mkD : HahnSeries ℚ L → HahnSeries ℚ L := fun u =>
      { coeff := fun r => D.der (u.coeff r)
        isPWO_support' := u.isPWO_support'.mono fun _ hr h0 =>
          (Function.mem_support.mp hr) (by rw [h0, D.zero']) }
    let mkS : HahnSeries ℚ L → HahnSeries ℚ L := fun u =>
      { coeff := fun r => ((r - s : ℚ) : L) * b * u.coeff (r - s)
        isPWO_support' := (u.isPWO_support'.image_of_monotone
          (fun a c (h : a ≤ c) => add_le_add_right h s)).mono fun r hr => by
            refine ⟨r - s, fun h0 => ?_, by linarith⟩
            have hr' : ((r - s : ℚ) : L) * b * u.coeff (r - s) ≠ 0 := hr
            exact hr' (by rw [h0, mul_zero]) }
    have hsplit : ∀ u, hahnShiftDerFun D s b u = mkD u + mkS u := fun _ => by ext; rfl
    have hd_l : ∀ u v q,
        ∑ p ∈ Finset.antidiagonal u.isPWO_support' v.isPWO_support' q,
          D.der (u.coeff p.1) * v.coeff p.2 = (mkD u * v).coeff q :=
      fun u v q => hahn_der_mul_left u (mkD u) v
        (fun r hr h0 => hr (by change D.der _ = 0; rw [h0, D.zero'])) q
    have hs_l : ∀ u v q,
        ∑ p ∈ Finset.antidiagonal u.isPWO_support' v.isPWO_support' (q - s),
          ((p.1 : ℚ) : L) * b * u.coeff p.1 * v.coeff p.2 = (mkS u * v).coeff q :=
      fun u v q => hahn_shift_mul_left s b u (mkS u) v (fun _ => rfl) q
    ext q
    change (mkD (x.1 * y.1)).coeff q + (mkS (x.1 * y.1)).coeff q =
      (hahnShiftDerFun D s b x.1 * y.1).coeff q + (x.1 * hahnShiftDerFun D s b y.1).coeff q
    have h1 : (mkD (x.1 * y.1)).coeff q = (mkD x.1 * y.1).coeff q + (mkD y.1 * x.1).coeff q := by
      change D.der ((x.1 * y.1).coeff q) = _
      rw [HahnSeries.coeff_mul, D.sum']
      simp_rw [D.mul']
      rw [Finset.sum_add_distrib]
      have hL := hd_l x.1 y.1 q
      have hR : (∑ p ∈ Finset.antidiagonal x.1.isPWO_support' y.1.isPWO_support' q,
          x.1.coeff p.1 * D.der (y.1.coeff p.2)) = (mkD y.1 * x.1).coeff q := by
        rw [← hd_l y.1 x.1 q]
        exact Finset.sum_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1))
          (fun p hp => by rcases Finset.mem_antidiagonal.mp hp with ⟨ha, hb, hc⟩
                          exact Finset.mem_antidiagonal.mpr ⟨hb, ha, by linarith⟩)
          (fun p hp => by rcases Finset.mem_antidiagonal.mp hp with ⟨ha, hb, hc⟩
                          exact Finset.mem_antidiagonal.mpr ⟨hb, ha, by linarith⟩)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => mul_comm _ _)
      exact congrArg₂ (· + ·) hL hR
    have h2 : (mkS (x.1 * y.1)).coeff q = (mkS x.1 * y.1).coeff q + (mkS y.1 * x.1).coeff q := by
      change ((q - s : ℚ) : L) * b * (x.1 * y.1).coeff (q - s) = _
      rw [HahnSeries.coeff_mul, Finset.mul_sum]
      have hsp : ∑ p ∈ Finset.antidiagonal x.1.isPWO_support' y.1.isPWO_support' (q - s),
          ((q - s : ℚ) : L) * b * (x.1.coeff p.1 * y.1.coeff p.2) =
          (∑ p ∈ Finset.antidiagonal x.1.isPWO_support' y.1.isPWO_support' (q - s),
            ((p.1 : ℚ) : L) * b * x.1.coeff p.1 * y.1.coeff p.2) +
          (∑ p ∈ Finset.antidiagonal x.1.isPWO_support' y.1.isPWO_support' (q - s),
            x.1.coeff p.1 * (((p.2 : ℚ) : L) * b * y.1.coeff p.2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        have _ : CharZero L := charZero_of_algebra_C L
        rw [← (Finset.mem_antidiagonal.mp hp).2.2, Rat.cast_add]
        ring
      refine hsp.trans ?_
      rw [hs_l x.1 y.1 q]
      congr 1
      have hr : ∑ p ∈ Finset.antidiagonal x.1.isPWO_support' y.1.isPWO_support' (q - s),
          x.1.coeff p.1 * (((p.2 : ℚ) : L) * b * y.1.coeff p.2) =
          ∑ p ∈ Finset.antidiagonal y.1.isPWO_support' x.1.isPWO_support' (q - s),
            ((p.1 : ℚ) : L) * b * y.1.coeff p.1 * x.1.coeff p.2 := by
        refine Finset.sum_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1))
          ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => mul_comm _ _) <;>
        · intro p hp
          rcases Finset.mem_antidiagonal.mp hp with ⟨ha, hb, hc⟩
          exact Finset.mem_antidiagonal.mpr ⟨hb, ha, by linarith⟩
      rw [hr, hs_l y.1 x.1 q]
    rw [hsplit x.1, hsplit y.1, h1, h2, add_mul, mul_add, mul_comm (mkD y.1) x.1,
      mul_comm (mkS y.1) x.1]
    simp only [HahnSeries.coeff_add]
    ring
  algMap' c := Subtype.ext <| by
    ext q
    change D.der ((HahnSeries.single (0 : ℚ) (algebraMap ℂ L c)).coeff q) +
      ((q - s : ℚ) : L) * b * (HahnSeries.single (0 : ℚ) (algebraMap ℂ L c)).coeff (q - s) = 0
    have h1 : D.der ((HahnSeries.single (0 : ℚ) (algebraMap ℂ L c)).coeff q) = 0 := by
      by_cases hq : q = 0
      · subst hq; simp [D.algMap']
      · simp [HahnSeries.coeff_single_of_ne hq, D.zero']
    have h2 : ((q - s : ℚ) : L) * b *
        (HahnSeries.single (0 : ℚ) (algebraMap ℂ L c)).coeff (q - s) = 0 := by
      by_cases hq : q - s = 0
      · simp [hq]
      · simp [HahnSeries.coeff_single_of_ne hq]
    rw [h1, h2, add_zero]

private lemma pShiftDer_coeff {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) (s : ℚ) (b : L) (x : Puiseux L) (q : ℚ) :
    ((pShiftDer D s b).der x).1.coeff q =
      D.der (x.1.coeff q) + ((q - s : ℚ) : L) * b * x.1.coeff (q - s) := rfl

private lemma pShiftDer_pConst {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) (s : ℚ) (b a : L) :
    (pShiftDer D s b).der (pConst L a) = pConst L (D.der a) := by
  apply Subtype.ext; ext q
  rw [pShiftDer_coeff]
  change D.der ((HahnSeries.single (0 : ℚ) a).coeff q) +
    ((q - s : ℚ) : L) * b * (HahnSeries.single (0 : ℚ) a).coeff (q - s) =
    (HahnSeries.single (0 : ℚ) (D.der a)).coeff q
  have h2 : ((q - s : ℚ) : L) * b * (HahnSeries.single (0 : ℚ) a).coeff (q - s) = 0 := by
    by_cases hq : q - s = 0
    · simp [hq]
    · simp [HahnSeries.coeff_single_of_ne hq]
  rw [h2, add_zero]
  by_cases hq : q = 0
  · subst hq; simp
  · simp [HahnSeries.coeff_single_of_ne hq, D.zero']

private lemma pShiftDer_pSingle_one {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) (s : ℚ) (b : L) (q₀ : ℚ) :
    (pShiftDer D s b).der (pSingle q₀ 1) = pSingle (q₀ + s) ((q₀ : L) * b) := by
  apply Subtype.ext; ext q
  rw [pShiftDer_coeff]
  have h1 : D.der ((pSingle q₀ (1 : L)).1.coeff q) = 0 := by
    change D.der ((HahnSeries.single q₀ (1 : L)).coeff q) = 0
    by_cases hq : q = q₀
    · subst hq; rw [HahnSeries.coeff_single_same, D.one']
    · rw [HahnSeries.coeff_single_of_ne hq, D.zero']
  rw [h1, zero_add]
  by_cases hq : q = q₀ + s
  · subst hq
    change _ * (HahnSeries.single q₀ (1 : L)).coeff _ = (HahnSeries.single _ _).coeff _; simp
  · have hq' : q - s ≠ q₀ := fun h => hq (by linarith)
    change ((q - s : ℚ) : L) * b * (HahnSeries.single q₀ (1 : L)).coeff (q - s) =
      (HahnSeries.single (q₀ + s) ((q₀ : L) * b)).coeff q
    rw [HahnSeries.coeff_single_of_ne hq', HahnSeries.coeff_single_of_ne hq, mul_zero]

-- Named specializations: derExp (s = 0), derPrim (s = 1, b = -β), derStd (D = 0, s = -1, b = 1)
private noncomputable def pDerExp {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) (α' : L) : CDiff (Puiseux L) :=
  pShiftDer D 0 α'

private noncomputable def pDerPrim {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) (β : L) : CDiff (Puiseux L) :=
  pShiftDer D 1 (-β)

private noncomputable def cZeroDiff : CDiff ℂ where
  der _ := 0
  add' _ _ := by simp
  mul' _ _ := by simp
  algMap' _ := rfl

private noncomputable def pDerStd : CDiff (Puiseux ℂ) :=
  pShiftDer cZeroDiff (-1) 1

private noncomputable def pDerInf : CDiff (Puiseux ℂ) :=
  pShiftDer cZeroDiff 1 (-1)

private lemma pDerStd_coeff_neg_one (x : Puiseux ℂ) :
    (pDerStd.der x).1.coeff (-1) = 0 := by
  simp [pDerStd, pShiftDer_coeff, cZeroDiff]

private lemma pDerInf_res_eq_zero (x : Puiseux ℂ) :
    (pSingle (-2) (-1 : ℂ) * pDerInf.der x).1.coeff (-1) = 0 := by
  change (HahnSeries.single (-2 : ℚ) (-1 : ℂ) * (pDerInf.der x).1).coeff (-1) = 0
  have h : (-1 : ℚ) = 1 + (-2 : ℚ) := by norm_num
  rw [h, HahnSeries.coeff_single_mul_add]
  simp [pDerInf, pShiftDer_coeff, cZeroDiff]

-- Restriction of a CDiff M to a differential intermediate field K ⊆ M
private noncomputable def restrictDiff {K M : Type*} [Field K] [Algebra ℂ K]
    [Field M] [Algebra ℂ M] [Algebra K M] [IsScalarTower ℂ K M]
    (D_M : CDiff M) (hclosed : ∀ x : K, ∃ y : K, algebraMap K M y = D_M.der (algebraMap K M x)) :
    CDiff K where
  der x := Classical.choose (hclosed x)
  add' x y := (algebraMap K M).injective <| by
    calc algebraMap K M (Classical.choose (hclosed (x + y)))
        = D_M.der (algebraMap K M (x + y)) := Classical.choose_spec (hclosed (x + y))
      _ = D_M.der (algebraMap K M x) + D_M.der (algebraMap K M y) := by rw [map_add, D_M.add']
      _ = algebraMap K M (Classical.choose (hclosed x) + Classical.choose (hclosed y)) := by
            rw [map_add, Classical.choose_spec (hclosed x), Classical.choose_spec (hclosed y)]
  mul' x y := (algebraMap K M).injective <| by
    calc algebraMap K M (Classical.choose (hclosed (x * y)))
        = D_M.der (algebraMap K M (x * y)) := Classical.choose_spec (hclosed (x * y))
      _ = D_M.der (algebraMap K M x) * algebraMap K M y +
            algebraMap K M x * D_M.der (algebraMap K M y) := by rw [map_mul, D_M.mul']
      _ = algebraMap K M (Classical.choose (hclosed x) * y +
            x * Classical.choose (hclosed y)) := by
            rw [map_add, map_mul, map_mul, Classical.choose_spec (hclosed x),
              Classical.choose_spec (hclosed y)]
  algMap' c := (algebraMap K M).injective <| by
    rw [Classical.choose_spec (hclosed _), ← IsScalarTower.algebraMap_apply ℂ K M,
      D_M.algMap', map_zero]

private lemma restrictDiff_spec {K M : Type*} [Field K] [Algebra ℂ K]
    [Field M] [Algebra ℂ M] [Algebra K M] [IsScalarTower ℂ K M]
    (D_M : CDiff M) (hclosed : ∀ x : K, ∃ y : K, algebraMap K M y = D_M.der (algebraMap K M x))
    (x : K) :
    algebraMap K M ((restrictDiff D_M hclosed).der x) = D_M.der (algebraMap K M x) :=
  Classical.choose_spec (hclosed x)

private lemma restrictDiff_hasCConsts {K M : Type*} [Field K] [Algebra ℂ K]
    [Field M] [Algebra ℂ M] [Algebra K M] [IsScalarTower ℂ K M]
    {D_M : CDiff M} (hC : D_M.HasCConsts)
    (hclosed : ∀ x : K, ∃ y : K, algebraMap K M y = D_M.der (algebraMap K M x)) :
    (restrictDiff D_M hclosed).HasCConsts := by
  intro x hx
  have h0 : D_M.der (algebraMap K M x) = 0 := by
    rw [← restrictDiff_spec D_M hclosed x, hx, map_zero]
  rcases hC _ h0 with ⟨c, hc⟩
  refine ⟨c, (algebraMap K M).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply ℂ K M, hc]

private lemma exists_lift_to_algClosed {K E M : Type*} [Field K] [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] [Field M] [IsAlgClosed M] (φ₀ : K →+* M) :
    ∃ ψ : E →+* M, ∀ x : K, ψ (algebraMap K E x) = φ₀ x := by
  let _ : Algebra K M := φ₀.toAlgebra
  have _ : Module.IsTorsionFree K M := inferInstance
  let ψ : E →ₐ[K] M := IsAlgClosed.lift
  exact ⟨ψ.toRingHom, ψ.commutes⟩

-- Embedding AlgebraicClosure K₁ →+* Puiseux (AlgebraicClosure K) for transcendental K₁ = K(θ)
private lemma embed_simple_trans_puiseux
    {K K₁ : Type*} [Field K] [Algebra ℂ K] [Field K₁] [Algebra ℂ K₁]
    [Algebra K K₁] [IsScalarTower ℂ K K₁]
    (D_K : CDiff K) (D₁ : CDiff K₁)
    (hext : ∀ a : K, D₁.der (algebraMap K K₁ a) = algebraMap K K₁ (D_K.der a))
    (θ : K₁) (hgen : IntermediateField.adjoin K ({θ} : Set K₁) = ⊤)
    (htrans : ∀ P : Polynomial K, Polynomial.aeval θ P = 0 → P = 0)
    (R_θ : Polynomial K) (hdθ : D₁.der θ = Polynomial.aeval θ R_θ)
    (q₀ s : ℚ) (hq₀ : q₀ ≠ 0) (b : AlgebraicClosure K)
    (hd_single : (pShiftDer (D_K.algExt (AlgebraicClosure K)) s b).der (pSingle q₀ 1) =
      Polynomial.eval₂ ((pConst (AlgebraicClosure K)).comp
        (algebraMap K (AlgebraicClosure K))) (pSingle q₀ 1) R_θ) :
    ∃ φ : AlgebraicClosure K₁ →+* Puiseux (AlgebraicClosure K),
      (∀ a : K, φ (algebraMap K₁ (AlgebraicClosure K₁) (algebraMap K K₁ a)) =
        pConst (AlgebraicClosure K) (algebraMap K (AlgebraicClosure K) a)) ∧
      φ (algebraMap K₁ (AlgebraicClosure K₁) θ) = pSingle q₀ 1 ∧
      (∀ z : AlgebraicClosure K₁,
        (pShiftDer (D_K.algExt (AlgebraicClosure K)) s b).der (φ z) =
          φ ((D₁.algExt (AlgebraicClosure K₁)).der z)) := by
  let L := AlgebraicClosure K
  let D_L : CDiff L := D_K.algExt L
  let D_P : CDiff (Puiseux L) := pShiftDer D_L s b
  let ι : K →+* Puiseux L := (pConst L).comp (algebraMap K L)
  let ev : Polynomial K →+* Puiseux L := Polynomial.eval₂RingHom ι (pSingle q₀ 1)
  have hev_inj : ∀ P : Polynomial K, ev P = 0 → P = 0 := by
    intro P hP
    ext i
    rw [Polynomial.coeff_zero]
    have hc : (ev P).1.coeff ((i : ℚ) * q₀) = 0 := by rw [hP]; rfl
    have heq : (ev P).1.coeff ((i : ℚ) * q₀) = algebraMap K L (P.coeff i) := by
      change (Polynomial.eval₂ ι (pSingle q₀ 1) P).1.coeff ((i : ℚ) * q₀) = _
      rw [Polynomial.eval₂_eq_sum_range]
      have hval : (∑ k ∈ Finset.range (P.natDegree + 1), ι (P.coeff k) * pSingle q₀ 1 ^ k).1 =
          ∑ k ∈ Finset.range (P.natDegree + 1),
            (ι (P.coeff k) * pSingle ((k : ℚ) * q₀) 1).1 := by
        simp_rw [pSingle_pow]
        exact AddSubmonoidClass.coe_finsetSum _ _
      rw [hval, HahnSeries.coeff_sum]
      by_cases hi : i < P.natDegree + 1
      · rw [Finset.sum_eq_single i]
        · change (pSingle 0 (algebraMap K L (P.coeff i)) * pSingle ((i : ℚ) * q₀) 1).1.coeff _ = _
          rw [pSingle_mul, zero_add, mul_one]
          exact HahnSeries.coeff_single_same _ _
        · intro k _ hki
          change (pSingle 0 (algebraMap K L (P.coeff k)) * pSingle ((k : ℚ) * q₀) 1).1.coeff _ = 0
          rw [pSingle_mul, zero_add, mul_one]
          have hne : (i : ℚ) * q₀ ≠ (k : ℚ) * q₀ :=
            fun h => hki (Nat.cast_injective (mul_right_cancel₀ hq₀ h)).symm
          exact HahnSeries.coeff_single_of_ne hne
        · intro h; exact absurd (Finset.mem_range.mpr hi) h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
        refine Finset.sum_eq_zero fun k hk => ?_
        change (pSingle 0 (algebraMap K L (P.coeff k)) * pSingle ((k : ℚ) * q₀) 1).1.coeff _ = 0
        rw [pSingle_mul, zero_add, mul_one]
        have hklt : k ≠ i := by have := Finset.mem_range.mp hk; omega
        exact HahnSeries.coeff_single_of_ne
          (fun h => hklt (Nat.cast_injective (mul_right_cancel₀ hq₀ h)).symm)
    rw [heq] at hc
    exact (map_eq_zero_iff _ (algebraMap K L).injective).mp hc
  have hrep : ∀ x : K₁, ∃ pq : Polynomial K × Polynomial K,
      pq.2 ≠ 0 ∧ x = Polynomial.aeval θ pq.1 / Polynomial.aeval θ pq.2 := by
    intro x
    have hx : x ∈ IntermediateField.adjoin K ({θ} : Set K₁) := by rw [hgen]; trivial
    rcases mem_adjoin_simple_exists_div θ x hx with ⟨A, B, _, hAB⟩
    by_cases hB : B = 0
    · exact ⟨(0, 1), one_ne_zero, by simp [hAB, hB]⟩
    · exact ⟨(A, B), hB, hAB⟩
  let φFun : K₁ → Puiseux L := fun x =>
    ev (Classical.choose (hrep x)).1 / ev (Classical.choose (hrep x)).2
  have hφ_eq : ∀ (x : K₁) (A B : Polynomial K), B ≠ 0 →
      x = Polynomial.aeval θ A / Polynomial.aeval θ B → φFun x = ev A / ev B := by
    intro x A B hB hx
    set pq := Classical.choose (hrep x)
    rcases Classical.choose_spec (hrep x) with ⟨hB₀, hx₀⟩
    have hB_ev : Polynomial.aeval θ B ≠ 0 := fun h => hB (htrans B h)
    have hB₀_ev : Polynomial.aeval θ pq.2 ≠ 0 := fun h => hB₀ (htrans pq.2 h)
    have hcr : Polynomial.aeval θ (pq.1 * B - A * pq.2) = 0 := by
      simp only [map_sub, map_mul]
      have h1 : Polynomial.aeval θ pq.1 / Polynomial.aeval θ pq.2 =
          Polynomial.aeval θ A / Polynomial.aeval θ B := hx₀.symm.trans hx
      rw [div_eq_div_iff hB₀_ev hB_ev] at h1
      exact sub_eq_zero.mpr h1
    have hpoly : pq.1 * B = A * pq.2 := sub_eq_zero.mp (htrans _ hcr)
    have hevB : ev B ≠ 0 := fun h => hB (hev_inj B h)
    have hevB₀ : ev pq.2 ≠ 0 := fun h => hB₀ (hev_inj pq.2 h)
    change ev pq.1 / ev pq.2 = ev A / ev B
    rw [div_eq_div_iff hevB₀ hevB, ← map_mul, ← map_mul, hpoly]
  let φ₀ : K₁ →+* Puiseux L :=
    { toFun := φFun
      map_one' := by
        rw [hφ_eq 1 1 1 one_ne_zero (by simp)]; simp
      map_zero' := by
        rw [hφ_eq 0 0 1 one_ne_zero (by simp)]; simp
      map_add' := fun x y => by
        rcases hrep x with ⟨⟨A₁, B₁⟩, hB₁, hx⟩
        rcases hrep y with ⟨⟨A₂, B₂⟩, hB₂, hy⟩
        have hB₁e : Polynomial.aeval θ B₁ ≠ 0 := fun h => hB₁ (htrans B₁ h)
        have hB₂e : Polynomial.aeval θ B₂ ≠ 0 := fun h => hB₂ (htrans B₂ h)
        rw [hφ_eq x A₁ B₁ hB₁ hx, hφ_eq y A₂ B₂ hB₂ hy,
          hφ_eq (x + y) (A₁ * B₂ + A₂ * B₁) (B₁ * B₂) (mul_ne_zero hB₁ hB₂)
            (by rw [hx, hy, div_add_div _ _ hB₁e hB₂e]; simp only [map_add, map_mul]; ring),
          div_add_div _ _ (fun h => hB₁ (hev_inj B₁ h)) (fun h => hB₂ (hev_inj B₂ h))]
        simp only [map_add, map_mul]; ring
      map_mul' := fun x y => by
        rcases hrep x with ⟨⟨A₁, B₁⟩, hB₁, hx⟩
        rcases hrep y with ⟨⟨A₂, B₂⟩, hB₂, hy⟩
        rw [hφ_eq x A₁ B₁ hB₁ hx, hφ_eq y A₂ B₂ hB₂ hy,
          hφ_eq (x * y) (A₁ * A₂) (B₁ * B₂) (mul_ne_zero hB₁ hB₂)
            (by rw [hx, hy, div_mul_div_comm]; simp),
          div_mul_div_comm]
        simp }
  have hι_comm : ∀ a : K, D_P.der (ι a) = ι (D_K.der a) := fun a => by
    simp only [ι, RingHom.comp_apply, D_P, pShiftDer_pConst, D_L, D_K.algExt_algebraMap]
  have hev_der : ∀ P : Polynomial K,
      D_P.der (ev P) = ev (polyMapDer D_K P + Polynomial.derivative P * R_θ) := fun P => by
    change D_P.der (Polynomial.eval₂ ι (pSingle q₀ 1) P) = _
    rw [der_eval₂_of_comm D_K D_P ι hι_comm P (pSingle q₀ 1), hd_single]
    change _ + _ * Polynomial.eval₂ ι (pSingle q₀ 1) R_θ =
      Polynomial.eval₂ ι (pSingle q₀ 1) _
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul]
  have hae_der : ∀ P : Polynomial K,
      D₁.der (Polynomial.aeval θ P) =
        Polynomial.aeval θ (polyMapDer D_K P + Polynomial.derivative P * R_θ) := fun P => by
    rw [Polynomial.aeval_def, der_eval₂_of_comm D_K D₁ (algebraMap K K₁) hext P θ,
      ← Polynomial.aeval_def, ← Polynomial.aeval_def, hdθ, map_add, map_mul]
  have hφ₀_comm : ∀ x : K₁, D_P.der (φ₀ x) = φ₀ (D₁.der x) := by
    intro x
    rcases hrep x with ⟨⟨A, B⟩, hB, hx⟩
    change D_P.der (φFun x) = φFun (D₁.der x)
    let dA := polyMapDer D_K A + Polynomial.derivative A * R_θ
    let dB := polyMapDer D_K B + Polynomial.derivative B * R_θ
    rw [hφ_eq x A B hB hx, D_P.div', hev_der A, hev_der B,
      hφ_eq (D₁.der x) (dA * B - A * dB) (B ^ 2) (pow_ne_zero 2 hB)
        (by rw [hx, D₁.div', hae_der A, hae_der B]; simp [dA, dB])]
    simp [dA, dB]
  have _ : CharZero L := charZero_of_algebra_C L
  rcases exists_lift_to_algClosed (E := AlgebraicClosure K₁) φ₀ with ⟨ψ, hψ_ext⟩
  refine ⟨ψ, fun a => ?_, ?_, fun z => ?_⟩
  · rw [hψ_ext]
    change φFun (algebraMap K K₁ a) = ι a
    rw [hφ_eq (algebraMap K K₁ a) (Polynomial.C a) 1 one_ne_zero (by simp)]
    simp [ev]
  · rw [hψ_ext]
    change φFun θ = pSingle q₀ 1
    rw [hφ_eq θ Polynomial.X 1 one_ne_zero (by simp)]
    simp [ev]
  · exact D₁.algExt_comm D_P ψ (fun x => by
      rw [hψ_ext, hψ_ext, hφ₀_comm]) z

end DiffFieldSection

section ELLiouvilleSection

private inductive EllKind : Type
  | first : EllKind
  | second : EllKind
  | third : EllKind

private structure RawEll (L : Type*) where
  d : ℂ
  kind : EllKind
  m : ℂ
  n : ℂ
  u : L
  w : L

private def RawEll.Valid {L : Type*} [Field L] [Algebra ℂ L] (t : RawEll L) : Prop :=
  t.w ^ 2 = (1 - t.u ^ 2) * (1 - t.m • t.u ^ 2) ∧ t.w ≠ 0 ∧
    (t.kind = EllKind.third → 1 - t.n • t.u ^ 2 ≠ 0)

private noncomputable def RawEll.val {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) (t : RawEll L) : L :=
  match t.kind with
  | EllKind.first => t.d • (D.der t.u / t.w)
  | EllKind.second => t.d • ((1 - t.m • t.u ^ 2) * D.der t.u / t.w)
  | EllKind.third => t.d • (D.der t.u / ((1 - t.n • t.u ^ 2) * t.w))

private def RawEll.Norm {L : Type*} [Field L] [Algebra ℂ L] (t : RawEll L) : Prop :=
  t.Valid ∧ t.m ≠ 0 ∧ t.m ≠ 1 ∧
    (t.kind = EllKind.third → t.n ≠ 0 ∧ t.n ≠ 1 ∧ t.n ≠ t.m)

private def IsELComb {L : Type*} [Field L] [Algebra ℂ L] (D : CDiff L) (η : L) : Prop :=
  ∃ (v₀ : L) (logs : List (ℂ × L)) (ells : List (RawEll L)),
    (∀ p ∈ logs, p.2 ≠ 0) ∧ (∀ t ∈ ells, t.Norm) ∧
    η = D.der v₀ + (logs.map fun p => p.1 • (D.der p.2 / p.2)).sum +
      (ells.map (RawEll.val D)).sum

private lemma isELComb_der {L : Type*} [Field L] [Algebra ℂ L] (D : CDiff L) (v : L) :
    IsELComb D (D.der v) :=
  ⟨v, [], [], by simp, by simp, by simp⟩

private lemma isELComb_zero {L : Type*} [Field L] [Algebra ℂ L] (D : CDiff L) :
    IsELComb D 0 :=
  ⟨0, [], [], by simp, by simp, by simp [D.zero']⟩

private lemma isELComb_log {L : Type*} [Field L] [Algebra ℂ L] (D : CDiff L)
    (c : ℂ) {v : L} (hv : v ≠ 0) :
    IsELComb D (c • (D.der v / v)) :=
  ⟨0, [(c, v)], [], by simpa using hv, by simp, by simp [D.zero']⟩

private lemma isELComb_norm {L : Type*} [Field L] [Algebra ℂ L] (D : CDiff L)
    {t : RawEll L} (ht : t.Norm) :
    IsELComb D (t.val D) :=
  ⟨0, [], [t], by simp, by simpa using ht, by simp [D.zero']⟩

private lemma isELComb_add {L : Type*} [Field L] [Algebra ℂ L] {D : CDiff L} {η₁ η₂ : L}
    (h₁ : IsELComb D η₁) (h₂ : IsELComb D η₂) :
    IsELComb D (η₁ + η₂) := by
  rcases h₁ with ⟨v₁, l₁, e₁, hl₁, he₁, rfl⟩
  rcases h₂ with ⟨v₂, l₂, e₂, hl₂, he₂, rfl⟩
  refine ⟨v₁ + v₂, l₁ ++ l₂, e₁ ++ e₂, ?_, ?_, ?_⟩
  · intro p hp; rcases List.mem_append.mp hp with h | h; exact hl₁ p h; exact hl₂ p h
  · intro t ht; rcases List.mem_append.mp ht with h | h; exact he₁ t h; exact he₂ t h
  · simp only [D.add', List.map_append, List.sum_append]; ring

private lemma isELComb_smul {L : Type*} [Field L] [Algebra ℂ L] {D : CDiff L}
    (c : ℂ) {η : L} (h : IsELComb D η) :
    IsELComb D (c • η) := by
  rcases h with ⟨v, l, e, hl, he, rfl⟩
  refine ⟨c • v, l.map (fun p => (c * p.1, p.2)), e.map (fun t => { t with d := c * t.d }),
    ?_, ?_, ?_⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hl q hq
  · intro t ht; rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩; exact he s hs
  · have hl_sum : ((l.map fun p => (c * p.1, p.2)).map fun p => p.1 • (D.der p.2 / p.2)).sum =
        c • (l.map fun p => p.1 • (D.der p.2 / p.2)).sum := by
      clear hl; induction l with
      | nil => simp
      | cons p l ih => simp only [List.map_cons, List.sum_cons, ih, mul_smul, smul_add]
    have he_sum : ((e.map fun t : RawEll L => { t with d := c * t.d }).map (RawEll.val D)).sum =
        c • (e.map (RawEll.val D)).sum := by
      clear he; induction e with
      | nil => simp
      | cons t e ih =>
        have htv : RawEll.val D { t with d := c * t.d } = c • RawEll.val D t := by
          cases hk : t.kind <;> simp only [RawEll.val, hk, mul_smul]
        simp only [List.map_cons, List.sum_cons, htv, ih, smul_add]
    rw [D.smul', hl_sum, he_sum, smul_add, smul_add]

private lemma isELComb_map {L₁ L₂ : Type*} [Field L₁] [Algebra ℂ L₁]
    [Field L₂] [Algebra ℂ L₂] {D₁ : CDiff L₁} {D₂ : CDiff L₂} (σ : L₁ →+* L₂)
    (halg : ∀ c : ℂ, σ (algebraMap ℂ L₁ c) = algebraMap ℂ L₂ c)
    (hcomm : ∀ x : L₁, D₂.der (σ x) = σ (D₁.der x)) {η : L₁} (h : IsELComb D₁ η) :
    IsELComb D₂ (σ η) := by
  have hsmul : ∀ (c : ℂ) (x : L₁), σ (c • x) = c • σ x := fun c x => by
    rw [Algebra.smul_def, map_mul, halg, Algebra.smul_def]
  have hne : ∀ x : L₁, x ≠ 0 → σ x ≠ 0 := fun x hx => (map_ne_zero_iff σ σ.injective).mpr hx
  rcases h with ⟨v₀, logs, ells, hlogs, hells, rfl⟩
  refine ⟨σ v₀, logs.map (fun p => (p.1, σ p.2)),
    ells.map (fun t => { t with u := σ t.u, w := σ t.w }), ?_, ?_, ?_⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hne q.2 (hlogs q hq)
  · intro t ht
    rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    rcases hells s hs with ⟨⟨hw2, hw0, hth⟩, hm0, hm1, hnth⟩
    refine ⟨⟨?_, hne s.w hw0, fun hk => ?_⟩, hm0, hm1, hnth⟩
    · have h := congrArg σ hw2
      simpa [map_pow, map_mul, map_sub, map_one, hsmul] using h
    · have h := hne _ (hth hk)
      simpa [map_sub, map_one, map_pow, hsmul] using h
  · have hl : σ (logs.map fun p => p.1 • (D₁.der p.2 / p.2)).sum =
        ((logs.map fun p => (p.1, σ p.2)).map fun p => p.1 • (D₂.der p.2 / p.2)).sum := by
      clear hlogs; induction logs with
      | nil => simp
      | cons p l ih => simp only [List.map_cons, List.sum_cons, map_add, hsmul, map_div₀, hcomm, ih]
    have he : σ (ells.map (RawEll.val D₁)).sum =
        ((ells.map fun t : RawEll L₁ => { t with u := σ t.u, w := σ t.w }).map
          (RawEll.val D₂)).sum := by
      clear hells; induction ells with
      | nil => simp
      | cons t l ih =>
        have htv : σ (RawEll.val D₁ t) = RawEll.val D₂ { t with u := σ t.u, w := σ t.w } := by
          cases hk : t.kind <;>
            simp only [RawEll.val, hk, hsmul, map_div₀, map_mul, map_sub, map_one, map_pow, hcomm]
        simp only [List.map_cons, List.sum_cons, map_add, htv, ih]
    rw [map_add, map_add, hcomm, hl, he]

private lemma exists_complex_sq (a : ℂ) : ∃ r : ℂ, r ^ 2 = a := by
  have hd : (Polynomial.X ^ 2 - Polynomial.C a).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < 2)]; exact by norm_num
  rcases IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C a) hd with ⟨r, hr⟩
  exact ⟨r, sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hr)⟩

private lemma isELComb_one_sub_cu_sq {L : Type*} [Field L] [Algebra ℂ L] (D : CDiff L)
    {c : ℂ} (hc : c ≠ 0) {u : L} (hne : 1 - c • u ^ 2 ≠ 0) :
    IsELComb D (D.der u / (1 - c • u ^ 2)) := by
  rcases exists_complex_sq c with ⟨ν, hν⟩
  have hν0 : ν ≠ 0 := fun h => hc (by rw [← hν, h]; norm_num)
  have hfac : (1 - ν • u) * (1 + ν • u) = 1 - c • u ^ 2 := by
    rw [← hν]; simp only [Algebra.smul_def, map_pow]; ring
  have h1 : 1 - ν • u ≠ 0 := fun h => hne (by rw [← hfac, h, zero_mul])
  have h2 : 1 + ν • u ≠ 0 := fun h => hne (by rw [← hfac, h, mul_zero])
  have hid : D.der u / (1 - c • u ^ 2) =
      (-(2 * ν)⁻¹) • (D.der (1 - ν • u) / (1 - ν • u)) +
      (2 * ν)⁻¹ • (D.der (1 + ν • u) / (1 + ν • u)) := by
    have hd1 : D.der (1 - ν • u) = -(ν • D.der u) := by
      rw [D.sub', D.one', zero_sub, D.smul']
    have hd2 : D.der (1 + ν • u) = ν • D.der u := by
      rw [D.add', D.one', zero_add, D.smul']
    have hνL : algebraMap ℂ L ν ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hν0
    have h2L : (2 : L) ≠ 0 := by have _ := charZero_of_algebra_C L; exact two_ne_zero
    rw [hd1, hd2, ← hfac]
    have h1' : 1 - algebraMap ℂ L ν * u ≠ 0 := by rwa [← Algebra.smul_def]
    have h2' : 1 + algebraMap ℂ L ν * u ≠ 0 := by rwa [← Algebra.smul_def]
    simp only [Algebra.smul_def, map_neg, map_inv₀, map_mul, map_ofNat]
    field_simp [h1', h2', hνL, h2L]; ring
  rw [hid]
  exact isELComb_add (isELComb_log D _ h1) (isELComb_log D _ h2)

-- Normalization of any valid RawEll L into IsELComb D (handles m ∈ {0, 1} and n ∈ {0, 1, m})
private lemma isELComb_raw {L : Type*} [Field L] [Algebra ℂ L] (D : CDiff L)
    {t : RawEll L} (ht : t.Valid) :
    IsELComb D (t.val D) := by
  have _ : CharZero L := charZero_of_algebra_C L
  rcases ht with ⟨hw2, hw0, hth⟩
  have h2L : (2 : L) ≠ 0 := two_ne_zero
  have hdw : D.der t.w =
      (-(t.u * ((1 - t.m • t.u ^ 2) + t.m • (1 - t.u ^ 2))) * D.der t.u) / t.w := by
    have h := congrArg D.der hw2
    rw [D.pow', D.mul', D.sub', D.sub', D.one', D.smul', D.pow'] at h
    simp only [Nat.cast_ofNat, zero_sub] at h; norm_num at h
    rw [eq_div_iff hw0]
    simp only [Algebra.smul_def] at h ⊢
    have h' : (2 : L) * (D.der t.w * t.w -
        -(t.u * (1 - algebraMap ℂ L t.m * t.u ^ 2 +
          algebraMap ℂ L t.m * (1 - t.u ^ 2))) * D.der t.u) = 0 := by
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left h2L)
  by_cases hm1 : t.m = 1
  · -- Case m = 1: w = ±(1 - u^2)
    have hsq : t.w ^ 2 = (1 - t.u ^ 2) ^ 2 := by rw [hw2, hm1, one_smul, ← sq]
    have h1u : 1 - t.u ^ 2 ≠ 0 :=
      fun h => hw0 (sq_eq_zero_iff.mp (by rw [hsq, h, zero_pow two_ne_zero]))
    have h1u' : 1 - (1 : ℂ) • t.u ^ 2 ≠ 0 := by simpa using h1u
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hweq | hweq
    all_goals
      classical
      let ε : ℂ := if t.w = 1 - t.u ^ 2 then 1 else -1
      have hwε : t.w = ε • (1 - t.u ^ 2) := by
        by_cases hc : t.w = 1 - t.u ^ 2
        · simp [ε, hc]
        · have hn : t.w = -(1 - t.u ^ 2) := by
            first | exact hweq | exact absurd hweq hc
          simp only [ε, if_neg hc, neg_smul, one_smul, hn]
    all_goals
      cases hk : t.kind
      · simp only [RawEll.val, hk, hwε]
        have heq : t.d • (D.der t.u / (ε • (1 - t.u ^ 2))) =
            (t.d * ε⁻¹) • (D.der t.u / (1 - (1 : ℂ) • t.u ^ 2)) := by
          simp [Algebra.smul_def, div_eq_mul_inv]; ring
        rw [heq]
        exact isELComb_smul _ (isELComb_one_sub_cu_sq D one_ne_zero h1u')
      · simp only [RawEll.val, hk, hm1, one_smul, hwε]
        have heq : t.d • ((1 - t.u ^ 2) * D.der t.u / (ε • (1 - t.u ^ 2))) =
            D.der ((t.d * ε⁻¹) • t.u) := by
          rw [D.smul']; simp only [Algebra.smul_def, map_mul, map_inv₀]
          field_simp [h1u]
        rw [heq]; exact isELComb_der D _
      · have hnu : 1 - t.n • t.u ^ 2 ≠ 0 := hth hk
        simp only [RawEll.val, hk, hwε]
        suffices hbase : IsELComb D (D.der t.u / ((1 - t.n • t.u ^ 2) * (1 - t.u ^ 2))) by
          have heq : t.d • (D.der t.u / ((1 - t.n • t.u ^ 2) * (ε • (1 - t.u ^ 2)))) =
              (t.d * ε⁻¹) • (D.der t.u / ((1 - t.n • t.u ^ 2) * (1 - t.u ^ 2))) := by
            simp [Algebra.smul_def, div_eq_mul_inv]; ring
          rw [heq]; exact isELComb_smul _ hbase
        by_cases hn0 : t.n = 0
        · simp only [hn0, zero_smul, sub_zero, one_mul]
          simpa using isELComb_one_sub_cu_sq D one_ne_zero h1u'
        · by_cases hn1 : t.n = 1
          · simp only [hn1, one_smul]
            have hid : D.der t.u / ((1 - t.u ^ 2) * (1 - t.u ^ 2)) =
                D.der ((2⁻¹ : ℂ) • (t.u / (1 - t.u ^ 2))) +
                (2⁻¹ : ℂ) • (D.der t.u / (1 - (1 : ℂ) • t.u ^ 2)) := by
              rw [D.smul', D.div', D.sub', D.one', D.pow', one_smul]
              simp only [Algebra.smul_def, map_inv₀, map_ofNat, Nat.cast_ofNat, zero_sub]; norm_num
              field_simp [h1u, h2L]; ring
            rw [hid]
            exact isELComb_add (isELComb_der D _)
              (isELComb_smul _ (isELComb_one_sub_cu_sq D one_ne_zero h1u'))
          · have h1n : 1 - t.n ≠ 0 := sub_ne_zero.mpr (Ne.symm hn1)
            have h1nL : algebraMap ℂ L (1 - t.n) ≠ 0 :=
              (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr h1n
            have hid : D.der t.u / ((1 - t.n • t.u ^ 2) * (1 - t.u ^ 2)) =
                (1 - t.n)⁻¹ • (D.der t.u / (1 - (1 : ℂ) • t.u ^ 2)) +
                (-(t.n * (1 - t.n)⁻¹)) • (D.der t.u / (1 - t.n • t.u ^ 2)) := by
              have hnu' : 1 - algebraMap ℂ L t.n * t.u ^ 2 ≠ 0 := by rwa [← Algebra.smul_def]
              rw [one_smul]; simp only [Algebra.smul_def, map_neg, map_mul, map_inv₀]
              field_simp [h1u, hnu', h1nL]
              rw [map_sub, map_one]; ring
            rw [hid]
            exact isELComb_add
              (isELComb_smul _ (isELComb_one_sub_cu_sq D one_ne_zero h1u'))
              (isELComb_smul _ (isELComb_one_sub_cu_sq D hn0 hnu))
  · by_cases hm0 : t.m = 0
    · -- Case m = 0: w^2 = 1 - u^2, τ = w + I • u
      have hw2' : t.w ^ 2 = 1 - t.u ^ 2 := by simpa [hm0] using hw2
      have hdw' : D.der t.w = -(t.u * D.der t.u) / t.w := by simpa [hm0] using hdw
      let τ : L := t.w + Complex.I • t.u
      have hτ_prod : τ * (t.w - Complex.I • t.u) = 1 := by
        have hI2 : (algebraMap ℂ L Complex.I) ^ 2 = -1 := by
          rw [← map_pow, Complex.I_sq, map_neg, map_one]
        calc τ * (t.w - Complex.I • t.u)
            = t.w ^ 2 - (algebraMap ℂ L Complex.I) ^ 2 * t.u ^ 2 := by
                simp only [τ, Algebra.smul_def]; ring
          _ = 1 := by rw [hI2, hw2']; ring
      have hτ0 : τ ≠ 0 := fun h => one_ne_zero (by rw [← hτ_prod, h, zero_mul])
      have hdτ : D.der τ = Complex.I • (τ * (D.der t.u / t.w)) := by
        have hI2 : (algebraMap ℂ L Complex.I) ^ 2 = -1 := by
          rw [← map_pow, Complex.I_sq, map_neg, map_one]
        rw [show D.der τ = D.der t.w + Complex.I • D.der t.u from by rw [D.add', D.smul'], hdw']
        simp only [τ, Algebra.smul_def]
        rw [div_add' _ _ _ hw0, mul_div_assoc', ← mul_div_assoc, div_eq_div_iff hw0 hw0]
        have hI2' : (algebraMap ℂ L Complex.I) ^ 2 + 1 = 0 := by rw [hI2]; ring
        linear_combination -(t.u * D.der t.u * t.w) * hI2'
      have hfirst : D.der t.u / t.w = (-Complex.I) • (D.der τ / τ) := by
        rw [hdτ]
        have hI2 : (algebraMap ℂ L Complex.I) ^ 2 = -1 := by
          rw [← map_pow, Complex.I_sq, map_neg, map_one]
        simp only [Algebra.smul_def, map_neg]
        field_simp [hτ0]
        rw [hI2]; ring
      cases hk : t.kind
      · simp only [RawEll.val, hk, hfirst]
        exact isELComb_smul _ (isELComb_log D _ hτ0)
      · simp only [RawEll.val, hk, hm0, zero_smul, sub_zero, one_mul, hfirst]
        exact isELComb_smul _ (isELComb_log D _ hτ0)
      · have hnu : 1 - t.n • t.u ^ 2 ≠ 0 := hth hk
        simp only [RawEll.val, hk]
        refine isELComb_smul t.d ?_
        by_cases hn0 : t.n = 0
        · simp only [hn0, zero_smul, sub_zero, one_mul, hfirst]
          exact isELComb_log D _ hτ0
        · by_cases hn1 : t.n = 1
          · simp only [hn1, one_smul]
            have hid : D.der t.u / ((1 - t.u ^ 2) * t.w) = D.der (t.u / t.w) := by
              rw [← hw2', D.div', hdw']
              field_simp [hw0]
              have hwu : t.w ^ 2 + t.u ^ 2 = 1 := by rw [hw2']; ring
              linear_combination D.der t.u * hwu.symm
            rw [hid]; exact isELComb_der D _
          · -- n ∉ {0, 1}: factor 1 - n u^2 in τ
            rcases exists_complex_sq (1 - t.n) with ⟨α, hα⟩
            have hα0 : α ≠ 0 := fun h => (sub_ne_zero.mpr (Ne.symm hn1)) (by rw [← hα, h]; norm_num)
            let r₁ : ℂ := -(1 + α) ^ 2 / t.n
            let r₂ : ℂ := -(1 - α) ^ 2 / t.n
            have hr_prod : r₁ * r₂ = 1 := by
              simp only [r₁, r₂]; field_simp [hn0]
              have h1 : (1 + α) ^ 2 * (1 - α) ^ 2 = (1 - α ^ 2) ^ 2 := by ring
              rw [h1, hα]; ring
            have hr_sum : r₁ + r₂ = -(4 - 2 * t.n) / t.n := by
              simp only [r₁, r₂]; field_simp [hn0]
              linear_combination -2 * hα
            have hr_diff : r₁ - r₂ ≠ 0 := by
              have h : r₁ - r₂ = -4 * α / t.n := by simp only [r₁, r₂]; field_simp [hn0]; ring
              rw [h]; exact div_ne_zero (mul_ne_zero (by norm_num) hα0) hn0
            have hr₁0 : r₁ ≠ 0 := fun h => one_ne_zero (by rw [← hr_prod, h, zero_mul])
            have hr₂0 : r₂ ≠ 0 := fun h => one_ne_zero (by rw [← hr_prod, h, mul_zero])
            have hu_τ : (2 : L) * (Complex.I • t.u) = τ - τ⁻¹ := by
              have hinv : τ⁻¹ = t.w - Complex.I • t.u :=
                mul_left_cancel₀ hτ0 (by rw [mul_inv_cancel₀ hτ0, hτ_prod])
              rw [hinv]; simp only [τ]; ring
            have hfac_n : 1 - t.n • t.u ^ 2 =
                ((t.n / 4) • (τ ^ 2)⁻¹) *
                  (τ ^ 2 - algebraMap ℂ L r₁) * (τ ^ 2 - algebraMap ℂ L r₂) := by
              have hu2 : (4 : L) * t.u ^ 2 = -(τ - τ⁻¹) ^ 2 := by
                have hsq := congrArg (fun z => z ^ 2) hu_τ
                have hI2 : (algebraMap ℂ L Complex.I) ^ 2 = -1 := by
                  rw [← map_pow, Complex.I_sq, map_neg, map_one]
                simp only [Algebra.smul_def] at hsq
                linear_combination -hsq + (4 : L) * t.u ^ 2 * hI2
              have hq : (τ ^ 2 - algebraMap ℂ L r₁) * (τ ^ 2 - algebraMap ℂ L r₂) =
                  τ ^ 4 + algebraMap ℂ L ((4 - 2 * t.n) / t.n) * τ ^ 2 + 1 := by
                have hs : algebraMap ℂ L r₁ + algebraMap ℂ L r₂ =
                    -algebraMap ℂ L ((4 - 2 * t.n) / t.n) := by
                  rw [← map_add, hr_sum, neg_div, map_neg]
                have hp : algebraMap ℂ L r₁ * algebraMap ℂ L r₂ = 1 := by
                  rw [← map_mul, hr_prod, map_one]
                calc (τ ^ 2 - algebraMap ℂ L r₁) * (τ ^ 2 - algebraMap ℂ L r₂)
                    = τ ^ 4 - (algebraMap ℂ L r₁ + algebraMap ℂ L r₂) * τ ^ 2 +
                        algebraMap ℂ L r₁ * algebraMap ℂ L r₂ := by ring
                  _ = _ := by rw [hs, hp]; ring
              have hnL : algebraMap ℂ L t.n ≠ 0 :=
                (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hn0
              have h4L : (4 : L) ≠ 0 := by norm_num
              rw [mul_assoc, hq]
              simp only [Algebra.smul_def, map_div₀, map_sub, map_mul, map_ofNat]
              field_simp [hτ0, hnL, h4L]
              have hu2' : (4 : L) * t.u ^ 2 * τ ^ 2 = -(τ ^ 2 - 1) ^ 2 := by
                have hm := congrArg (fun z => z * τ ^ 2) hu2
                field_simp [hτ0] at hm ⊢
                linear_combination hm
              linear_combination -algebraMap ℂ L t.n * hu2'
            have hq1 : τ ^ 2 - algebraMap ℂ L r₁ ≠ 0 :=
              fun h => hnu (by rw [hfac_n, h, mul_zero, zero_mul])
            have hq2 : τ ^ 2 - algebraMap ℂ L r₂ ≠ 0 :=
              fun h => hnu (by rw [hfac_n, h, mul_zero])
            have hlog_quad : ∀ (r : ℂ), r ≠ 0 → τ ^ 2 - algebraMap ℂ L r ≠ 0 →
                IsELComb D (D.der τ / (τ * (τ ^ 2 - algebraMap ℂ L r))) := by
              intro r hr0 hqr
              rcases exists_complex_sq r with ⟨s, hs⟩
              have hs0 : s ≠ 0 := fun h => hr0 (by rw [← hs, h]; norm_num)
              have hsL : algebraMap ℂ L s ≠ 0 :=
                (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hs0
              have hfs : (τ - algebraMap ℂ L s) * (τ + algebraMap ℂ L s) =
                  τ ^ 2 - algebraMap ℂ L r := by rw [← hs, map_pow]; ring
              have hms : τ - algebraMap ℂ L s ≠ 0 := fun h => hqr (by rw [← hfs, h, zero_mul])
              have hps : τ + algebraMap ℂ L s ≠ 0 := fun h => hqr (by rw [← hfs, h, mul_zero])
              have hid : D.der τ / (τ * (τ ^ 2 - algebraMap ℂ L r)) =
                  (-r⁻¹) • (D.der τ / τ) +
                  (2 * r)⁻¹ • (D.der (τ - algebraMap ℂ L s) / (τ - algebraMap ℂ L s)) +
                  (2 * r)⁻¹ • (D.der (τ + algebraMap ℂ L s) / (τ + algebraMap ℂ L s)) := by
                have hd1 : D.der (τ - algebraMap ℂ L s) = D.der τ := by
                  rw [D.sub', D.algMap', sub_zero]
                have hd2 : D.der (τ + algebraMap ℂ L s) = D.der τ := by
                  rw [D.add', D.algMap', add_zero]
                rw [hd1, hd2, ← hfs, ← hs]
                simp only [Algebra.smul_def, map_neg, map_inv₀, map_mul, map_pow, map_ofNat]
                field_simp [hτ0, hms, hps, hsL, h2L]
                ring
              rw [hid]
              exact isELComb_add
                (isELComb_add (isELComb_log D _ hτ0) (isELComb_log D _ hms))
                (isELComb_log D _ hps)
            have hpf : D.der t.u / ((1 - t.n • t.u ^ 2) * t.w) =
                ((-Complex.I) * (4 / t.n) * (r₁ / (r₁ - r₂))) •
                  (D.der τ / (τ * (τ ^ 2 - algebraMap ℂ L r₁))) +
                ((-Complex.I) * (4 / t.n) * (-r₂ / (r₁ - r₂))) •
                  (D.der τ / (τ * (τ ^ 2 - algebraMap ℂ L r₂))) := by
              have hsplit : D.der t.u / ((1 - t.n • t.u ^ 2) * t.w) =
                  (1 - t.n • t.u ^ 2)⁻¹ * (D.der t.u / t.w) := by
                rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]; ring
              have hnL : algebraMap ℂ L t.n ≠ 0 :=
                (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hn0
              have hdL : algebraMap ℂ L (r₁ - r₂) ≠ 0 :=
                (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hr_diff
              have h4L : (4 : L) ≠ 0 := by norm_num
              rw [hsplit, hfirst, hfac_n]
              have hmap4 : algebraMap ℂ L 4 = 4 := map_ofNat _ 4
              simp only [Algebra.smul_def, map_mul, map_div₀, map_neg, hmap4]
              field_simp [hτ0, hq1, hq2, hnL, hdL, h4L]
              rw [map_sub]; ring
            rw [hpf]
            exact isELComb_add
              (isELComb_smul _ (hlog_quad r₁ hr₁0 hq1))
              (isELComb_smul _ (hlog_quad r₂ hr₂0 hq2))
    · -- Case m ≠ 0 and m ≠ 1
      have hfirst_norm : ({ t with kind := EllKind.first } : RawEll L).Norm :=
        ⟨⟨hw2, hw0, fun h => by cases h⟩, hm0, hm1, fun h => by cases h⟩
      have hsec_norm : ({ t with kind := EllKind.second } : RawEll L).Norm :=
        ⟨⟨hw2, hw0, fun h => by cases h⟩, hm0, hm1, fun h => by cases h⟩
      cases hk : t.kind
      · exact isELComb_norm D ⟨⟨hw2, hw0, fun h => by rw [hk] at h; cases h⟩,
          hm0, hm1, fun h => by rw [hk] at h; cases h⟩
      · exact isELComb_norm D ⟨⟨hw2, hw0, fun h => by rw [hk] at h; cases h⟩,
          hm0, hm1, fun h => by rw [hk] at h; cases h⟩
      · have hnu : 1 - t.n • t.u ^ 2 ≠ 0 := hth hk
        by_cases hn0 : t.n = 0
        · have heq : t.val D = ({ t with kind := EllKind.first } : RawEll L).val D := by
            simp [RawEll.val, hk, hn0]
          rw [heq]; exact isELComb_norm D hfirst_norm
        · by_cases hn1 : t.n = 1
          · have h1m : 1 - t.m ≠ 0 := sub_ne_zero.mpr (Ne.symm hm1)
            have h1mL : algebraMap ℂ L (1 - t.m) ≠ 0 :=
              (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr h1m
            have h1u : 1 - t.u ^ 2 ≠ 0 := by simpa [hn1] using hnu
            have h1mu : 1 - t.m • t.u ^ 2 ≠ 0 :=
              fun h => hw0 (sq_eq_zero_iff.mp (by rw [hw2, h, mul_zero]))
            let g : L := t.u * (1 - t.m • t.u ^ 2) / t.w
            have hdg : D.der g =
                (1 - t.m) • (D.der t.u / ((1 - t.u ^ 2) * t.w)) +
                (1 - t.m • t.u ^ 2) * D.der t.u / t.w -
                (1 - t.m) • (D.der t.u / t.w) := by
              simp only [g]
              rw [D.div', D.mul', D.sub', D.one', D.smul', D.pow', hdw]
              simp only [zero_sub, Nat.cast_ofNat, Algebra.smul_def, map_sub, map_one]
              norm_num; field_simp [hw0, h1u]
              have hw2a : t.w ^ 2 = (1 - t.u ^ 2) * (1 - algebraMap ℂ L t.m * t.u ^ 2) := by
                simpa [Algebra.smul_def] using hw2
              rw [hw2a]; ring
            have _ := h1mu
            have hid : t.val D =
                D.der ((t.d * (1 - t.m)⁻¹) • g) +
                ({ t with kind := EllKind.first } : RawEll L).val D +
                (-(1 - t.m)⁻¹) • ({ t with kind := EllKind.second } : RawEll L).val D := by
              rw [D.smul', hdg]
              have h1mL' : 1 - algebraMap ℂ L t.m ≠ 0 := by
                rwa [← map_one (algebraMap ℂ L), ← map_sub]
              simp only [RawEll.val, hk, hn1, Algebra.smul_def,
                map_mul, map_inv₀, map_neg, map_sub, map_one]
              field_simp [h1mL']; ring
            rw [hid]
            exact isELComb_add
              (isELComb_add (isELComb_der D _) (isELComb_norm D hfirst_norm))
              (isELComb_smul _ (isELComb_norm D hsec_norm))
          · by_cases hnm : t.n = t.m
            · have hm1' : t.m - 1 ≠ 0 := sub_ne_zero.mpr hm1
              have hm1L : algebraMap ℂ L (t.m - 1) ≠ 0 :=
                (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hm1'
              have hmL : algebraMap ℂ L t.m ≠ 0 :=
                (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hm0
              have h1mu : 1 - t.m • t.u ^ 2 ≠ 0 := by simpa [hnm] using hnu
              let g : L := t.u * (1 - t.u ^ 2) / t.w
              have hdg : D.der g =
                  ((t.m - 1) / t.m) • (D.der t.u / ((1 - t.m • t.u ^ 2) * t.w)) +
                  (t.m)⁻¹ • ((1 - t.m • t.u ^ 2) * D.der t.u / t.w) := by
                have hw2a : t.w ^ 2 = (1 - t.u ^ 2) * (1 - algebraMap ℂ L t.m * t.u ^ 2) := by
                  simpa [Algebra.smul_def] using hw2
                have hlhs : D.der g * t.w ^ 3 =
                    (1 - 2 * t.u ^ 2 + algebraMap ℂ L t.m * t.u ^ 4) *
                      (1 - t.u ^ 2) * D.der t.u := by
                  simp only [g, D.div', D.mul', D.sub', D.one', D.pow', hdw, zero_sub,
                    Nat.cast_ofNat, Algebra.smul_def]
                  norm_num; field_simp [hw0]; rw [hw2a]; ring
                have hrhs : (((t.m - 1) / t.m) • (D.der t.u / ((1 - t.m • t.u ^ 2) * t.w)) +
                    (t.m)⁻¹ • ((1 - t.m • t.u ^ 2) * D.der t.u / t.w)) * t.w ^ 3 =
                    (1 - 2 * t.u ^ 2 + algebraMap ℂ L t.m * t.u ^ 4) *
                      (1 - t.u ^ 2) * D.der t.u := by
                  have h1mu' : 1 - algebraMap ℂ L t.m * t.u ^ 2 ≠ 0 := by rwa [← Algebra.smul_def]
                  have hw3 :
                      t.w ^ 3 = t.w * ((1 - t.u ^ 2) * (1 - algebraMap ℂ L t.m * t.u ^ 2)) := by
                    rw [← hw2a]; ring
                  simp only [Algebra.smul_def, map_div₀, map_sub, map_one, map_inv₀]
                  rw [add_mul, hw3]; field_simp [hw0, h1mu', hmL]; ring
                exact mul_right_cancel₀ (pow_ne_zero 3 hw0) (hlhs.trans hrhs.symm)
              have hid : t.val D =
                  D.der ((t.d * (t.m / (t.m - 1))) • g) +
                  (-(t.m - 1)⁻¹) • ({ t with kind := EllKind.second } : RawEll L).val D := by
                rw [D.smul', hdg]
                have hm1L' : algebraMap ℂ L t.m - 1 ≠ 0 := by
                  rwa [← map_one (algebraMap ℂ L), ← map_sub]
                simp only [RawEll.val, hk, hnm, Algebra.smul_def, map_mul,
                  map_div₀, map_neg, map_inv₀, map_sub, map_one]
                field_simp [hm1L', hmL]; ring
              rw [hid]
              exact isELComb_add (isELComb_der D _)
                (isELComb_smul _ (isELComb_norm D hsec_norm))
            · exact isELComb_norm D ⟨⟨hw2, hw0, hth⟩, hm0, hm1, fun _ => ⟨hn0, hn1, hnm⟩⟩

-- Valuation / positive-order helpers on Puiseux L
private def pPosOrd {L : Type*} [Field L] (x : Puiseux L) : Prop :=
  (0 : WithTop ℚ) < x.1.orderTop

private lemma pPosOrd_zero {L : Type*} [Field L] : pPosOrd (0 : Puiseux L) := by
  change (0 : WithTop ℚ) < (0 : HahnSeries ℚ L).orderTop; simp

private lemma pPosOrd_coeff_eq_zero {L : Type*} [Field L] {x : Puiseux L}
    (hx : pPosOrd x) {q : ℚ} (hq : q ≤ 0) : x.1.coeff q = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hq) hx)

private lemma pPosOrd_iff {L : Type*} [Field L] (x : Puiseux L) :
    pPosOrd x ↔ ∀ q : ℚ, q ≤ 0 → x.1.coeff q = 0 := by
  refine ⟨fun h q hq => pPosOrd_coeff_eq_zero h hq, fun h => ?_⟩
  by_cases hx : x.1 = 0
  · change (0 : WithTop ℚ) < x.1.orderTop; simp [hx]
  · change (0 : WithTop ℚ) < x.1.orderTop
    rw [hahn_orderTop_of_ne hx, WithTop.coe_pos]
    by_contra hle
    exact hahn_coeff_order_ne hx (h _ (le_of_not_gt (hle : ¬ (0 : ℚ) < x.1.order)))

private lemma pPosOrd_add {L : Type*} [Field L] {x y : Puiseux L}
    (hx : pPosOrd x) (hy : pPosOrd y) : pPosOrd (x + y) :=
  (pPosOrd_iff _).mpr fun q hq => by
    change x.1.coeff q + y.1.coeff q = 0
    rw [pPosOrd_coeff_eq_zero hx hq, pPosOrd_coeff_eq_zero hy hq, add_zero]

private lemma pPosOrd_smul {L : Type*} [Field L] [Algebra ℂ L] (c : ℂ) {x : Puiseux L}
    (hx : pPosOrd x) : pPosOrd (c • x) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]; exact pPosOrd_zero
  · change (0 : WithTop ℚ) < ((algebraMap ℂ (Puiseux L) c).1 * x.1).orderTop
    rw [HahnSeries.orderTop_mul]
    have hc' : algebraMap ℂ L c ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hc
    have ho : (algebraMap ℂ (Puiseux L) c).1.orderTop = 0 :=
      HahnSeries.orderTop_single hc'
    rw [ho, zero_add]; exact hx

private lemma pPosOrd_mul_of_nonneg {L : Type*} [Field L] {x y : Puiseux L}
    (hx : pPosOrd x) (hy : (0 : WithTop ℚ) ≤ y.1.orderTop) : pPosOrd (x * y) := by
  change (0 : WithTop ℚ) < (x.1 * y.1).orderTop
  rw [HahnSeries.orderTop_mul]
  exact add_pos_of_pos_of_nonneg hx hy

private lemma pOrd_nonneg_iff {L : Type*} [Field L] (x : Puiseux L) :
    (0 : WithTop ℚ) ≤ x.1.orderTop ↔ ∀ q : ℚ, q < 0 → x.1.coeff q = 0 := by
  refine ⟨fun h q hq => HahnSeries.coeff_eq_zero_of_lt_orderTop
    (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hq) h), fun h => ?_⟩
  by_cases hx : x.1 = 0
  · simp [hx]
  · rw [hahn_orderTop_of_ne hx, WithTop.coe_nonneg]
    by_contra hlt
    exact hahn_coeff_order_ne hx (h _ (lt_of_not_ge (hlt : ¬ (0 : ℚ) ≤ x.1.order)))

private lemma pOrd_eq_zero_iff {L : Type*} [Field L] (x : Puiseux L) :
    x.1.orderTop = 0 ↔ (0 : WithTop ℚ) ≤ x.1.orderTop ∧ x.1.coeff 0 ≠ 0 := by
  refine ⟨fun h => ⟨le_of_eq h.symm, HahnSeries.coeff_orderTop_ne h⟩, fun ⟨hle, hc0⟩ => ?_⟩
  refine le_antisymm ?_ hle
  by_contra hgt
  exact hc0 (pPosOrd_coeff_eq_zero (lt_of_not_ge (hgt : ¬ x.1.orderTop ≤ 0)) le_rfl)

private lemma pOrd_inv {L : Type*} [Field L] {x : Puiseux L} (hx : x ≠ 0) :
    (x⁻¹).1.orderTop = ((-x.1.order : ℚ) : WithTop ℚ) := by
  have hx1 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
  have hxi1 : (x⁻¹).1 ≠ 0 := fun h => inv_ne_zero hx (Subtype.ext h)
  have hmul : (x.1 * (x⁻¹).1).orderTop = 0 := by
    have h1 : x.1 * (x⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel₀ hx)
    rw [h1]; exact HahnSeries.orderTop_one
  rw [HahnSeries.orderTop_mul, hahn_orderTop_of_ne hx1,
    hahn_orderTop_of_ne hxi1, ← WithTop.coe_add] at hmul
  have h0 : x.1.order + (x⁻¹).1.order = 0 := WithTop.coe_injective hmul
  rw [hahn_orderTop_of_ne hxi1]
  exact WithTop.coe_eq_coe.mpr (by linarith)

private lemma pOrd_inv_zero {L : Type*} [Field L] {x : Puiseux L}
    (hx : x.1.orderTop = 0) : (x⁻¹).1.orderTop = 0 := by
  have hne : x ≠ 0 := fun h => by simp [h] at hx
  have hx1 : x.1 ≠ 0 := fun h => hne (Subtype.ext h)
  rw [hahn_orderTop_of_ne hx1] at hx
  have ho : x.1.order = 0 := WithTop.coe_injective hx
  rw [pOrd_inv hne, ho, neg_zero]; rfl

private lemma pPosOrd_sub_const_of_ord_zero {L : Type*} [Field L] {x : Puiseux L}
    (hx : (0 : WithTop ℚ) ≤ x.1.orderTop) :
    pPosOrd (x - pConst L (x.1.coeff 0)) := by
  rw [pPosOrd_iff]
  intro q hq
  change x.1.coeff q - (HahnSeries.single (0 : ℚ) (x.1.coeff 0)).coeff q = 0
  rcases lt_or_eq_of_le hq with hlt | rfl
  · rw [(pOrd_nonneg_iff x).mp hx q hlt, HahnSeries.coeff_single_of_ne hlt.ne, sub_zero]
  · simp

private lemma pPosOrd_inv_sub_const {L : Type*} [Field L] {x : Puiseux L}
    (hx : x.1.orderTop = 0) :
    pPosOrd (x⁻¹ - pConst L (x.1.coeff 0)⁻¹) := by
  have hc0 : x.1.coeff 0 ≠ 0 := ((pOrd_eq_zero_iff x).mp hx).2
  have hne : x ≠ 0 := fun h => hc0 (by rw [h]; rfl)
  have heq : x⁻¹ - pConst L (x.1.coeff 0)⁻¹ =
      -(pConst L (x.1.coeff 0)⁻¹ * (x - pConst L (x.1.coeff 0)) * x⁻¹) := by
    have hc_ne : pConst L (x.1.coeff 0) ≠ 0 :=
      (map_ne_zero_iff _ (pConst L).injective).mpr hc0
    have hmi : pConst L (x.1.coeff 0)⁻¹ = (pConst L (x.1.coeff 0))⁻¹ := map_inv₀ _ _
    rw [hmi]; field_simp [hne, hc_ne]; ring
  rw [heq]
  have h1 : pPosOrd (x - pConst L (x.1.coeff 0)) :=
    pPosOrd_sub_const_of_ord_zero (le_of_eq hx.symm)
  have h2 : pPosOrd ((x - pConst L (x.1.coeff 0)) * pConst L (x.1.coeff 0)⁻¹) :=
    pPosOrd_mul_of_nonneg h1
      (le_of_eq (HahnSeries.orderTop_single (inv_ne_zero hc0)).symm)
  rw [mul_comm (pConst L _), show -(
    (x - pConst L (x.1.coeff 0)) * pConst L (x.1.coeff 0)⁻¹ * x⁻¹) =
    -((x - pConst L (x.1.coeff 0)) * pConst L (x.1.coeff 0)⁻¹) * x⁻¹ by ring]
  have h2n : pPosOrd (-((x - pConst L (x.1.coeff 0)) * pConst L (x.1.coeff 0)⁻¹)) :=
    (pPosOrd_iff _).mpr fun q hq => neg_eq_zero.mpr (pPosOrd_coeff_eq_zero h2 hq)
  exact pPosOrd_mul_of_nonneg h2n (le_of_eq (pOrd_inv_zero hx).symm)

private lemma pShiftDer_orderTop_le {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) {s : ℚ} (hs : 0 ≤ s) (b : L) (x : Puiseux L) :
    x.1.orderTop ≤ ((pShiftDer D s b).der x).1.orderTop := by
  by_cases h0 : ((pShiftDer D s b).der x).1 = 0
  · simp [h0]
  · rw [hahn_orderTop_of_ne h0]
    by_contra hlt
    have hlt' := lt_of_not_ge hlt
    have hq1 : x.1.coeff ((pShiftDer D s b).der x).1.order = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop hlt'
    have hq2 : x.1.coeff (((pShiftDer D s b).der x).1.order - s) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (by linarith)) hlt')
    apply hahn_coeff_order_ne h0
    rw [pShiftDer_coeff, hq1, hq2, D.zero', mul_zero, add_zero]

private lemma pShiftDer_log_decomp {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) {s : ℚ} (hs : 0 ≤ s) (b : L) {v : Puiseux L} (hv : v ≠ 0) :
    ∃ (a₀ : L) (q₀ : ℚ) (rem : Puiseux L),
      a₀ ≠ 0 ∧ pPosOrd rem ∧
      (pShiftDer D s b).der v / v =
        pConst L (D.der a₀ / a₀ + (q₀ : ℂ) • (if s = 0 then b else 0)) + rem := by
  set D_P := pShiftDer D s b
  have hv1 : v.1 ≠ 0 := fun h => hv (Subtype.ext h)
  let q₀ : ℚ := v.1.order
  let a₀ : L := v.1.coeff q₀
  have ha₀ : a₀ ≠ 0 := hahn_coeff_order_ne hv1
  let v₁ : Puiseux L := pSingle (-q₀) a₀⁻¹ * v
  have hv_eq : v = pSingle q₀ 1 * (pConst L a₀ * v₁) := by
    calc v = pSingle 0 1 * v := by rw [pSingle_zero_one, one_mul]
      _ = (pSingle q₀ 1 * pSingle 0 a₀ * pSingle (-q₀) a₀⁻¹) * v := by
            rw [pSingle_mul, pSingle_mul, add_zero, one_mul, add_neg_cancel, mul_inv_cancel₀ ha₀]
      _ = pSingle q₀ 1 * (pConst L a₀ * v₁) := by
          change _ = pSingle q₀ 1 * (pSingle 0 a₀ * (pSingle (-q₀) a₀⁻¹ * v)); ring
  have hs0 : pSingle q₀ (1 : L) ≠ 0 := fun h =>
    one_ne_zero (α := L) (by
      have hc : (pSingle q₀ (1 : L)).1.coeff q₀ = 0 := by rw [h]; rfl
      rwa [show (pSingle q₀ (1 : L)).1.coeff q₀ = 1 from HahnSeries.coeff_single_same q₀ 1] at hc)
  have hc0 : pConst L a₀ ≠ 0 := (map_ne_zero_iff _ (pConst L).injective).mpr ha₀
  have hv₁0 : v₁ ≠ 0 := fun h => hv (by rw [hv_eq, h, mul_zero, mul_zero])
  have hv₁_ord : v₁.1.orderTop = 0 := by
    change (HahnSeries.single (-q₀) a₀⁻¹ * v.1).orderTop = 0
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single (inv_ne_zero ha₀),
      hahn_orderTop_of_ne hv1, ← WithTop.coe_add, neg_add_cancel]; rfl
  have hv₁_c0 : v₁.1.coeff 0 = 1 := by
    change (HahnSeries.single (-q₀) a₀⁻¹ * v.1).coeff 0 = 1
    have h0 : (0 : ℚ) = q₀ + -q₀ := by ring
    rw [h0, HahnSeries.coeff_single_mul_add]
    exact inv_mul_cancel₀ ha₀
  have hlog : D_P.der v / v =
      D_P.der (pSingle q₀ 1) / pSingle q₀ 1 +
      pConst L (D.der a₀ / a₀) + D_P.der v₁ / v₁ := by
    conv_lhs => rw [hv_eq]
    rw [D_P.log_mul hs0 (mul_ne_zero hc0 hv₁0), D_P.log_mul hc0 hv₁0, pShiftDer_pConst,
      ← map_div₀, add_assoc]
  have ht1 : D_P.der (pSingle q₀ 1) / pSingle q₀ 1 = pSingle s ((q₀ : L) * b) := by
    rw [pShiftDer_pSingle_one, div_eq_iff hs0, pSingle_mul, mul_one, add_comm s q₀]
  have hq_smul : (q₀ : L) * b = (q₀ : ℂ) • b := by
    rw [Algebra.smul_def, map_ratCast]
  have hrem₃ : pPosOrd (D_P.der v₁ / v₁) := by
    have hdv₁ : D_P.der v₁ = D_P.der (v₁ - pConst L (v₁.1.coeff 0)) := by
      rw [hv₁_c0, map_one, D_P.sub', D_P.one', sub_zero]
    rw [div_eq_mul_inv, hdv₁]
    exact pPosOrd_mul_of_nonneg
      (lt_of_lt_of_le (pPosOrd_sub_const_of_ord_zero (le_of_eq hv₁_ord.symm))
        (pShiftDer_orderTop_le D hs b _))
      (le_of_eq (pOrd_inv_zero hv₁_ord).symm)
  rcases eq_or_lt_of_le hs with rfl | hspos
  · refine ⟨a₀, q₀, D_P.der v₁ / v₁, ha₀, hrem₃, ?_⟩
    rw [hlog, ht1, if_pos rfl, hq_smul, map_add]
    have hp : pSingle 0 ((q₀ : ℂ) • b) = pConst L ((q₀ : ℂ) • b) := rfl
    rw [hp]; abel
  · refine ⟨a₀, q₀, pSingle s ((q₀ : L) * b) + D_P.der v₁ / v₁, ha₀, ?_, ?_⟩
    · refine pPosOrd_add ?_ hrem₃
      by_cases hqb : (q₀ : L) * b = 0
      · change (0 : WithTop ℚ) < (HahnSeries.single s ((q₀ : L) * b)).orderTop
        rw [hqb, map_zero, HahnSeries.orderTop_zero]; exact WithTop.coe_lt_top 0
      · change (0 : WithTop ℚ) < (HahnSeries.single s ((q₀ : L) * b)).orderTop
        rw [HahnSeries.orderTop_single hqb]; exact WithTop.coe_pos.mpr hspos
    · rw [hlog, ht1, if_neg hspos.ne', smul_zero, add_zero]; abel

private lemma pOrd_one_sub_cu_sq_neg {L : Type*} [Field L] [Algebra ℂ L]
    {c : ℂ} (hc : c ≠ 0) {u : Puiseux L} (hu : u.1.orderTop < 0) :
    (1 - c • u ^ 2).1.orderTop = ((2 * u.1.order : ℚ) : WithTop ℚ) ∧
    (1 - c • u ^ 2).1.coeff (2 * u.1.order) = -(c • (u.1.coeff u.1.order) ^ 2) := by
  have hu1 : u.1 ≠ 0 := fun h => by simp [h] at hu
  rw [hahn_orderTop_of_ne hu1] at hu
  have hq : u.1.order < 0 := WithTop.coe_lt_zero.mp hu
  have hcL : algebraMap ℂ L c ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hc
  have h2q : 2 * u.1.order < 0 := by linarith
  have hcu_coeff : (c • u ^ 2).1.coeff (2 * u.1.order) = c • (u.1.coeff u.1.order) ^ 2 := by
    have hmul_c : (u.1 * u.1).coeff (u.1.order + u.1.order) =
        u.1.coeff u.1.order * u.1.coeff u.1.order := by
      rw [HahnSeries.coeff_mul_order_add_order, hahn_leadingCoeff_of_ne hu1]
    have hval : (c • u ^ 2).1 = HahnSeries.single (0 : ℚ) (algebraMap ℂ L c) * (u.1 * u.1) := by
      rw [sq]; rfl
    rw [hval, show 2 * u.1.order = (u.1.order + u.1.order) + 0 by ring,
      HahnSeries.coeff_single_mul_add, hmul_c, Algebra.smul_def, sq]
  have hcoeff : (1 - c • u ^ 2).1.coeff (2 * u.1.order) = -(c • (u.1.coeff u.1.order) ^ 2) := by
    change (HahnSeries.single (0 : ℚ) (1 : L)).coeff (2 * u.1.order) -
      (c • u ^ 2).1.coeff (2 * u.1.order) = _
    rw [HahnSeries.coeff_single_of_ne h2q.ne, zero_sub, hcu_coeff]
  have hcu_ord : (c • u ^ 2).1.orderTop = ((2 * u.1.order : ℚ) : WithTop ℚ) := by
    have hval : (c • u ^ 2).1 = HahnSeries.single (0 : ℚ) (algebraMap ℂ L c) * (u.1 * u.1) := by
      rw [sq]; rfl
    rw [hval]
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, HahnSeries.orderTop_single hcL,
      hahn_orderTop_of_ne hu1, ← WithTop.coe_add, ← WithTop.coe_add, zero_add, two_mul]
  have hge : ((2 * u.1.order : ℚ) : WithTop ℚ) ≤ (1 - c • u ^ 2).1.orderTop := by
    have hsub_add : (1 - c • u ^ 2).1 = 1 + -(c • u ^ 2).1 := sub_eq_add_neg _ _
    rw [hsub_add]
    refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_add
    rw [HahnSeries.orderTop_neg, hcu_ord, HahnSeries.orderTop_one]
    exact le_min (WithTop.coe_le_coe.mpr h2q.le) le_rfl
  have hcne : (1 - c • u ^ 2).1.coeff (2 * u.1.order) ≠ 0 := by
    rw [hcoeff, neg_ne_zero, Algebra.smul_def]
    exact mul_ne_zero hcL (pow_ne_zero 2 (hahn_coeff_order_ne hu1))
  refine ⟨le_antisymm ?_ hge, hcoeff⟩
  by_contra hgt
  exact hcne (HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_not_ge hgt))

private lemma pOrd_smul_of_ne {L : Type*} [Field L] [Algebra ℂ L]
    {c : ℂ} (hc : c ≠ 0) (x : Puiseux L) :
    (c • x).1.orderTop = x.1.orderTop := by
  have hv : (c • x).1 = HahnSeries.single (0 : ℚ) (algebraMap ℂ L c) * x.1 := rfl
  rw [hv, HahnSeries.orderTop_mul,
    HahnSeries.orderTop_single ((map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hc),
    WithTop.coe_zero, zero_add]

private lemma pOrd_sq_half {L : Type*} [Field L] {w : Puiseux L} {q : ℚ}
    (h : (w ^ 2).1.orderTop = (q : WithTop ℚ)) : w.1.orderTop = ((q / 2 : ℚ) : WithTop ℚ) := by
  have hw : w.1 ≠ 0 := fun h0 => by
    have hw0 : w = 0 := Subtype.ext h0
    simp [hw0] at h
  have hw2v : (w ^ 2).1 = w.1 * w.1 := by rw [sq]; rfl
  have hmul_o : (w.1 * w.1).orderTop = (q : WithTop ℚ) := by rwa [← hw2v]
  clear h
  have h := hmul_o
  rw [HahnSeries.orderTop_mul, hahn_orderTop_of_ne hw, ← WithTop.coe_add] at h
  have hq : w.1.order + w.1.order = q := WithTop.coe_injective h
  rw [hahn_orderTop_of_ne hw]
  exact WithTop.coe_eq_coe.mpr (by linarith)

-- Decomposition of a single normalized elliptic term over Puiseux L
private lemma pShiftDer_normEll_decomp_neg {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) {s : ℚ} (hs : 0 ≤ s) (b : L) {t : RawEll (Puiseux L)} (ht : t.Norm)
    (huneg : t.u.1.orderTop < 0) :
    ∃ (v_abs : Puiseux L) (logs : List (ℂ × L)) (ells : List (RawEll L))
      (c_sh : ℂ) (rem : Puiseux L),
      (∀ p ∈ logs, p.2 ≠ 0) ∧ (∀ e ∈ ells, e.Norm) ∧ pPosOrd rem ∧
      t.val (pShiftDer D s b) =
        (pShiftDer D s b).der v_abs +
        pConst L ((logs.map fun p => p.1 • (D.der p.2 / p.2)).sum +
          (ells.map (RawEll.val D)).sum + c_sh • (if s = 0 then b else 0)) + rem := by
  have _ : CharZero L := charZero_of_algebra_C L
  set D_P := pShiftDer D s b
  rcases ht with ⟨⟨hw2, hw0, hth⟩, hm0, hm1, hnth⟩
  have hdu_ge : t.u.1.orderTop ≤ (D_P.der t.u).1.orderTop := pShiftDer_orderTop_le D hs b t.u
  have hpure_rem : pPosOrd (t.val D_P) →
      ∃ (v_abs : Puiseux L) (logs : List (ℂ × L)) (ells : List (RawEll L))
        (c_sh : ℂ) (rem : Puiseux L),
        (∀ p ∈ logs, p.2 ≠ 0) ∧ (∀ e ∈ ells, e.Norm) ∧ pPosOrd rem ∧
        t.val D_P = D_P.der v_abs +
          pConst L ((logs.map fun p => p.1 • (D.der p.2 / p.2)).sum +
            (ells.map (RawEll.val D)).sum + c_sh • (if s = 0 then b else 0)) + rem :=
    fun hr => ⟨0, [], [], 0, t.val D_P, by simp, by simp, hr, by simp [D_P.zero']⟩
  have hu1 : t.u.1 ≠ 0 := fun h => by simp [h] at huneg
  let q₀ : ℚ := t.u.1.order
  have hq₀ : q₀ < 0 := WithTop.coe_lt_zero.mp (by rwa [hahn_orderTop_of_ne hu1] at huneg)
  let a₀ : L := t.u.1.coeff q₀
  have ha₀ : a₀ ≠ 0 := hahn_coeff_order_ne hu1
  have h1u := pOrd_one_sub_cu_sq_neg (c := 1) one_ne_zero huneg
  simp only [one_smul] at h1u
  have h1mu := pOrd_one_sub_cu_sq_neg (c := t.m) hm0 huneg
  have hw2_ord : (t.w ^ 2).1.orderTop = ((4 * q₀ : ℚ) : WithTop ℚ) := by
    rw [hw2]
    change ((1 - t.u ^ 2).1 * (1 - t.m • t.u ^ 2).1).orderTop = _
    rw [HahnSeries.orderTop_mul, h1u.1, h1mu.1, ← WithTop.coe_add]
    exact WithTop.coe_eq_coe.mpr (by ring)
  have hw_ord : t.w.1.orderTop = ((2 * q₀ : ℚ) : WithTop ℚ) := by
    rw [pOrd_sq_half hw2_ord]; exact WithTop.coe_eq_coe.mpr (by ring)
  have hw1 : t.w.1 ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hw_o : t.w.1.order = 2 * q₀ :=
    WithTop.coe_injective (by rwa [hahn_orderTop_of_ne hw1] at hw_ord)
  have hdu_q : (q₀ : WithTop ℚ) ≤ (D_P.der t.u).1.orderTop := by
    rwa [← hahn_orderTop_of_ne hu1]
  have hpos_prod : ∀ {x y : Puiseux L} {qx qy : ℚ},
      (qx : WithTop ℚ) ≤ x.1.orderTop → (qy : WithTop ℚ) ≤ y.1.orderTop → 0 < qx + qy →
      pPosOrd (x * y) := by
    intro x y qx qy hx hy hqp
    change (0 : WithTop ℚ) < (x.1 * y.1).orderTop
    rw [HahnSeries.orderTop_mul]
    exact lt_of_lt_of_le (WithTop.coe_pos.mpr hqp)
      (by rw [WithTop.coe_add]; exact add_le_add hx hy)
  cases hk : t.kind
  · refine hpure_rem ?_
    simp only [RawEll.val, hk, div_eq_mul_inv]
    refine pPosOrd_smul t.d (hpos_prod hdu_q ?_ (show 0 < q₀ + -(2 * q₀) by linarith))
    rw [pOrd_inv hw0, hw_o]
  · -- Second kind at ord u < 0: absorb d • (-μ) • u into v_abs
    rcases exists_complex_sq t.m with ⟨μ₀, hμ₀⟩
    have hwc_sq : (t.w.1.coeff (2 * q₀)) ^ 2 = (μ₀ • a₀ ^ 2) ^ 2 := by
      have hl : (t.w ^ 2).1.coeff (4 * q₀) = (t.w.1.coeff (2 * q₀)) ^ 2 := by
        have hsqv : (t.w ^ 2).1 = t.w.1 * t.w.1 := by rw [sq]; rfl
        have hm0c := HahnSeries.coeff_mul_order_add_order t.w.1 t.w.1
        rw [hahn_leadingCoeff_of_ne hw1, hw_o, show 2 * q₀ + 2 * q₀ = 4 * q₀ by ring,
          ← sq (t.w.1.coeff (2 * q₀))] at hm0c
        rw [hsqv]; exact hm0c
      have hn1 : (1 - t.u ^ 2).1 ≠ 0 := fun h =>
        WithTop.top_ne_coe (by rw [h, HahnSeries.orderTop_zero] at h1u; exact h1u.1)
      have hn2 : (1 - t.m • t.u ^ 2).1 ≠ 0 := fun h =>
        WithTop.top_ne_coe (by rw [h, HahnSeries.orderTop_zero] at h1mu; exact h1mu.1)
      have h1_o : (1 - t.u ^ 2).1.order = 2 * q₀ :=
        WithTop.coe_injective (by rw [← hahn_orderTop_of_ne hn1, h1u.1])
      have h2_o : (1 - t.m • t.u ^ 2).1.order = 2 * q₀ :=
        WithTop.coe_injective (by rw [← hahn_orderTop_of_ne hn2, h1mu.1])
      have hr : (t.w ^ 2).1.coeff (4 * q₀) = t.m • a₀ ^ 4 := by
        have hm1c := HahnSeries.coeff_mul_order_add_order (1 - t.u ^ 2).1 (1 - t.m • t.u ^ 2).1
        rw [hahn_leadingCoeff_of_ne hn1, hahn_leadingCoeff_of_ne hn2, h1_o, h2_o,
          show 2 * q₀ + 2 * q₀ = 4 * q₀ by ring, h1u.2, h1mu.2] at hm1c
        rw [hw2]; exact hm1c.trans (by simp only [Algebra.smul_def]; ring)
      rw [← hl, hr, ← hμ₀]; simp only [Algebra.smul_def, map_pow]; ring
    classical
    let μ : ℂ := if t.w.1.coeff (2 * q₀) = μ₀ • a₀ ^ 2 then μ₀ else -μ₀
    have hμ_sq : μ ^ 2 = t.m := by
      by_cases hc : t.w.1.coeff (2 * q₀) = μ₀ • a₀ ^ 2
      · simp only [μ, if_pos hc, hμ₀]
      · simp only [μ, if_neg hc, neg_sq, hμ₀]
    have hwc : t.w.1.coeff (2 * q₀) = μ • a₀ ^ 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hwc_sq with hc | hc
      · simp only [μ, if_pos hc, hc]
      · by_cases hc' : t.w.1.coeff (2 * q₀) = μ₀ • a₀ ^ 2
        · simp only [μ, if_pos hc', hc']
        · simp only [μ, if_neg hc', hc, neg_smul]
    let diff_p : Puiseux L := (1 - t.m • t.u ^ 2) + μ • t.w
    let diff_m : Puiseux L := (1 - t.m • t.u ^ 2) - μ • t.w
    have hprod : diff_p * diff_m = (1 - t.m) • (1 - t.m • t.u ^ 2) := by
      have h : diff_p * diff_m = (1 - t.m • t.u ^ 2) ^ 2 - t.m • t.w ^ 2 := by
        simp only [diff_p, diff_m, ← hμ_sq, Algebra.smul_def, map_pow]; ring
      rw [h, hw2]; simp only [Algebra.smul_def, map_sub, map_one]; ring
    have hdm_c : diff_m.1.coeff (2 * q₀) ≠ 0 := by
      change (1 - t.m • t.u ^ 2).1.coeff (2 * q₀) - (μ • t.w).1.coeff (2 * q₀) ≠ 0
      have hμw : (μ • t.w).1.coeff (2 * q₀) = t.m • a₀ ^ 2 := by
        change (HahnSeries.single (0 : ℚ) (algebraMap ℂ L μ) * t.w.1).coeff (2 * q₀) = _
        rw [← add_zero (2 * q₀), HahnSeries.coeff_single_mul_add, hwc, ← hμ_sq]
        simp only [Algebra.smul_def, map_pow]; ring
      rw [h1mu.2, hμw, show -(t.m • a₀ ^ 2) - t.m • a₀ ^ 2 = (-(2 * t.m)) • a₀ ^ 2 by
        simp only [Algebra.smul_def, map_neg, map_mul, map_ofNat]; ring, Algebra.smul_def]
      exact mul_ne_zero
        ((map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr (by simp [hm0]))
        (pow_ne_zero 2 ha₀)
    have hdm_le : diff_m.1.orderTop ≤ ((2 * q₀ : ℚ) : WithTop ℚ) := by
      by_contra hgt
      exact hdm_c (HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_not_ge hgt))
    have h1m0 : 1 - t.m ≠ 0 := sub_ne_zero.mpr (Ne.symm hm1)
    have hprod_ord : (diff_p * diff_m).1.orderTop = ((2 * q₀ : ℚ) : WithTop ℚ) := by
      rw [hprod, pOrd_smul_of_ne h1m0, h1mu.1]
    have hdp_ge : (0 : WithTop ℚ) ≤ diff_p.1.orderTop := by
      by_cases hdp0 : diff_p.1 = 0
      · rw [hdp0, HahnSeries.orderTop_zero]; exact le_top
      · have hdm0 : diff_m.1 ≠ 0 := fun h => hdm_c (by rw [h]; rfl)
        change (diff_p.1 * diff_m.1).orderTop = _ at hprod_ord
        rw [HahnSeries.orderTop_mul, hahn_orderTop_of_ne hdp0,
          hahn_orderTop_of_ne hdm0, ← WithTop.coe_add] at hprod_ord
        rw [hahn_orderTop_of_ne hdm0] at hdm_le
        have h1 := WithTop.coe_injective hprod_ord
        have h2 := WithTop.coe_le_coe.mp hdm_le
        rw [hahn_orderTop_of_ne hdp0]
        exact WithTop.coe_nonneg.mpr (by linarith)
    let v_abs : Puiseux L := (-(t.d * μ)) • t.u
    let rem : Puiseux L := t.d • (diff_p * (D_P.der t.u * t.w⁻¹))
    have hrem : pPosOrd rem := by
      refine pPosOrd_smul t.d ?_
      rw [mul_comm diff_p]
      refine pPosOrd_mul_of_nonneg ?_ hdp_ge
      refine hpos_prod hdu_q ?_ (show 0 < q₀ + -(2 * q₀) by linarith)
      rw [pOrd_inv hw0, hw_o]
    refine ⟨v_abs, [], [], 0, rem, by simp, by simp, hrem, ?_⟩
    have hvw : t.val D_P = D_P.der v_abs + rem := by
      simp only [RawEll.val, hk, v_abs, rem, diff_p]
      rw [div_eq_mul_inv, mul_assoc, D_P.smul', add_mul, smul_mul_assoc,
        show t.w * (D_P.der t.u * t.w⁻¹) = D_P.der t.u by
          rw [mul_left_comm, mul_inv_cancel₀ hw0, mul_one],
        smul_add, smul_smul, neg_smul]
      abel
    simp only [List.map_nil, List.sum_nil, zero_smul, add_zero, map_zero]
    exact hvw
  · -- Third kind at ord u < 0
    refine hpure_rem ?_
    have hn0 : t.n ≠ 0 := (hnth hk).1
    have h1nu := pOrd_one_sub_cu_sq_neg (c := t.n) hn0 huneg
    have hnu0 : 1 - t.n • t.u ^ 2 ≠ 0 := hth hk
    have hnu1 : (1 - t.n • t.u ^ 2).1 ≠ 0 := fun h => hnu0 (Subtype.ext h)
    have hnu_o : (1 - t.n • t.u ^ 2).1.order = 2 * q₀ :=
      WithTop.coe_injective (by rw [← hahn_orderTop_of_ne hnu1, h1nu.1])
    have hinv_ord : ((-(4 * q₀) : ℚ) : WithTop ℚ) ≤
        ((1 - t.n • t.u ^ 2)⁻¹ * t.w⁻¹).1.orderTop := by
      have ho1 : ((1 - t.n • t.u ^ 2)⁻¹).1.orderTop = ((-(2 * q₀) : ℚ) : WithTop ℚ) := by
        rw [pOrd_inv hnu0, hnu_o]
      have ho2 : (t.w⁻¹).1.orderTop = ((-(2 * q₀) : ℚ) : WithTop ℚ) := by
        rw [pOrd_inv hw0, hw_o]
      have hmo := HahnSeries.orderTop_mul ((1 - t.n • t.u ^ 2)⁻¹).1 (t.w⁻¹).1
      rw [ho1, ho2, ← WithTop.coe_add] at hmo
      exact le_of_eq (hmo.trans (congrArg (fun r : ℚ => (r : WithTop ℚ)) (by ring))).symm
    have hval3 : t.val D_P = t.d • (D_P.der t.u * ((1 - t.n • t.u ^ 2)⁻¹ * t.w⁻¹)) := by
      simp only [RawEll.val, hk, div_eq_mul_inv, mul_inv_rev, mul_comm t.w⁻¹]
    rw [hval3]
    exact pPosOrd_smul t.d (hpos_prod hdu_q hinv_ord (show 0 < q₀ + -(4 * q₀) by linarith))

private lemma pShiftDer_normEll_decomp {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) {s : ℚ} (hs : 0 ≤ s) (b : L) {t : RawEll (Puiseux L)} (ht : t.Norm) :
    ∃ (v_abs : Puiseux L) (logs : List (ℂ × L)) (ells : List (RawEll L))
      (c_sh : ℂ) (rem : Puiseux L),
      (∀ p ∈ logs, p.2 ≠ 0) ∧ (∀ e ∈ ells, e.Norm) ∧ pPosOrd rem ∧
      t.val (pShiftDer D s b) =
        (pShiftDer D s b).der v_abs +
        pConst L ((logs.map fun p => p.1 • (D.der p.2 / p.2)).sum +
          (ells.map (RawEll.val D)).sum + c_sh • (if s = 0 then b else 0)) + rem := by
  have _ : CharZero L := charZero_of_algebra_C L
  set D_P := pShiftDer D s b
  rcases ht with ⟨⟨hw2, hw0, hth⟩, hm0, hm1, hnth⟩
  have hdu_ge : t.u.1.orderTop ≤ (D_P.der t.u).1.orderTop := pShiftDer_orderTop_le D hs b t.u
  have hpure_rem : pPosOrd (t.val D_P) →
      ∃ (v_abs : Puiseux L) (logs : List (ℂ × L)) (ells : List (RawEll L))
        (c_sh : ℂ) (rem : Puiseux L),
        (∀ p ∈ logs, p.2 ≠ 0) ∧ (∀ e ∈ ells, e.Norm) ∧ pPosOrd rem ∧
        t.val D_P = D_P.der v_abs +
          pConst L ((logs.map fun p => p.1 • (D.der p.2 / p.2)).sum +
            (ells.map (RawEll.val D)).sum + c_sh • (if s = 0 then b else 0)) + rem :=
    fun hr => ⟨0, [], [], 0, t.val D_P, by simp, by simp, hr, by simp [D_P.zero']⟩
  have h1_sub_pos : ∀ (c : ℂ), pPosOrd t.u → (1 - c • t.u ^ 2).1.orderTop = 0 := by
    intro c hpos
    have hcu : pPosOrd (c • t.u ^ 2) :=
      pPosOrd_smul c (by rw [sq]; exact pPosOrd_mul_of_nonneg hpos (le_of_lt hpos))
    rw [pOrd_eq_zero_iff]
    refine ⟨(pOrd_nonneg_iff _).mpr fun q hq => ?_, ?_⟩
    · change (HahnSeries.single (0 : ℚ) (1 : L)).coeff q - (c • t.u ^ 2).1.coeff q = 0
      rw [HahnSeries.coeff_single_of_ne hq.ne, pPosOrd_coeff_eq_zero hcu hq.le, sub_zero]
    · change (HahnSeries.single (0 : ℚ) (1 : L)).coeff 0 - (c • t.u ^ 2).1.coeff 0 ≠ 0
      rw [HahnSeries.coeff_single_same, pPosOrd_coeff_eq_zero hcu le_rfl, sub_zero]
      exact one_ne_zero
  rcases lt_trichotomy t.u.1.orderTop 0 with huneg | huzero | hupos
  · exact pShiftDer_normEll_decomp_neg D hs b ⟨⟨hw2, hw0, hth⟩, hm0, hm1, hnth⟩ huneg
  · -- Case C: ord u = 0
    let u₀ : L := t.u.1.coeff 0
    have hu₀ : u₀ ≠ 0 := ((pOrd_eq_zero_iff t.u).mp huzero).2
    let u₁ : Puiseux L := t.u - pConst L u₀
    have hu₁_pos : pPosOrd u₁ := pPosOrd_sub_const_of_ord_zero (le_of_eq huzero.symm)
    have hdu_split : D_P.der t.u = pConst L (D.der u₀) + D_P.der u₁ := by
      have h : t.u = pConst L u₀ + u₁ := by simp [u₁]
      conv_lhs => rw [h]
      rw [D_P.add', pShiftDer_pConst]
    have hdu₁_pos : pPosOrd (D_P.der u₁) :=
      lt_of_lt_of_le hu₁_pos (pShiftDer_orderTop_le D hs b u₁)
    have hquad_sub : ∀ c : ℂ,
        pPosOrd ((1 - c • t.u ^ 2) - pConst L (1 - c • u₀ ^ 2)) := by
      intro c
      have heq : (1 - c • t.u ^ 2) - pConst L (1 - c • u₀ ^ 2) =
          -(c • (u₁ * (pConst L (2 * u₀) + u₁))) := by
        have hu_eq : t.u = pConst L u₀ + u₁ := by simp [u₁]
        have hsm : ∀ (a : ℂ) (z : Puiseux L), a • z = pConst L (algebraMap ℂ L a) * z :=
          fun _ _ => rfl
        have hc_eq : pConst L (1 - c • u₀ ^ 2) =
            1 - pConst L (algebraMap ℂ L c) * pConst L u₀ ^ 2 := by
          simp only [Algebra.smul_def, map_sub, map_one, map_mul, map_pow]
        have h2u : pConst L (2 * u₀) = 2 * pConst L u₀ := by rw [map_mul, map_ofNat]
        rw [hu_eq, hsm, hsm, hc_eq, h2u]; ring
      rw [heq]
      have hsum_nn : (0 : WithTop ℚ) ≤ (pConst L (2 * u₀) + u₁).1.orderTop :=
        (pOrd_nonneg_iff _).mpr fun q hq => by
          change (HahnSeries.single (0 : ℚ) (2 * u₀)).coeff q + u₁.1.coeff q = 0
          rw [HahnSeries.coeff_single_of_ne hq.ne, pPosOrd_coeff_eq_zero hu₁_pos hq.le, add_zero]
      have hp := pPosOrd_smul c (pPosOrd_mul_of_nonneg hu₁_pos hsum_nn)
      exact (pPosOrd_iff _).mpr fun q hq => neg_eq_zero.mpr (pPosOrd_coeff_eq_zero hp hq)
    have hquad_nn : ∀ c : ℂ, (0 : WithTop ℚ) ≤ (1 - c • t.u ^ 2).1.orderTop := fun c =>
      (pOrd_nonneg_iff _).mpr fun q hq => by
        have h := pPosOrd_coeff_eq_zero (hquad_sub c) hq.le
        change (1 - c • t.u ^ 2).1.coeff q -
          (HahnSeries.single (0 : ℚ) (1 - c • u₀ ^ 2)).coeff q = 0 at h
        rwa [HahnSeries.coeff_single_of_ne hq.ne, sub_zero] at h
    have hquad_c0 : ∀ c : ℂ, (1 - c • t.u ^ 2).1.coeff 0 = 1 - c • u₀ ^ 2 := fun c => by
      have h := pPosOrd_coeff_eq_zero (hquad_sub c) le_rfl
      change (1 - c • t.u ^ 2).1.coeff 0 -
        (HahnSeries.single (0 : ℚ) (1 - c • u₀ ^ 2)).coeff 0 = 0 at h
      rw [HahnSeries.coeff_single_same] at h
      exact sub_eq_zero.mp h
    have hquad_van : ∀ (c : ℂ), c ≠ 0 → 1 - c • u₀ ^ 2 = 0 →
        u₁ ≠ 0 → (1 - c • t.u ^ 2).1.orderTop = u₁.1.orderTop := by
      intro c hc hvan hu₁0
      have hfac : 1 - c • t.u ^ 2 = (-c) • (u₁ * (pConst L (2 * u₀) + u₁)) := by
        have h : (1 - c • t.u ^ 2) - pConst L (1 - c • u₀ ^ 2) =
            (-c) • (u₁ * (pConst L (2 * u₀) + u₁)) := by
          have hu_eq : t.u = pConst L u₀ + u₁ := by simp [u₁]
          conv_lhs => rw [hu_eq]
          have hsm : ∀ (a : ℂ) (z : Puiseux L), a • z = pConst L (algebraMap ℂ L a) * z :=
            fun _ _ => rfl
          simp only [hsm, Algebra.smul_def, map_neg, map_sub, map_one, map_mul, map_pow, map_ofNat]
          ring
        simpa [hvan] using h
      have h2u_ord : (pConst L (2 * u₀) + u₁).1.orderTop = 0 := by
        rw [pOrd_eq_zero_iff]
        refine ⟨(pOrd_nonneg_iff _).mpr fun q hq => ?_, ?_⟩
        · change (HahnSeries.single (0 : ℚ) (2 * u₀)).coeff q + u₁.1.coeff q = 0
          rw [HahnSeries.coeff_single_of_ne hq.ne, pPosOrd_coeff_eq_zero hu₁_pos hq.le, add_zero]
        · change (HahnSeries.single (0 : ℚ) (2 * u₀)).coeff 0 + u₁.1.coeff 0 ≠ 0
          rw [HahnSeries.coeff_single_same, pPosOrd_coeff_eq_zero hu₁_pos le_rfl, add_zero]
          exact mul_ne_zero two_ne_zero hu₀
      have _ := hu₁0
      rw [hfac, pOrd_smul_of_ne (neg_ne_zero.mpr hc)]
      change (u₁.1 * (pConst L (2 * u₀) + u₁).1).orderTop = _
      rw [HahnSeries.orderTop_mul, h2u_ord, add_zero]
    have hdu₀_zero_of_cu2 : ∀ (c : ℂ), c ≠ 0 → 1 - c • u₀ ^ 2 = 0 →
        ∃ c₀ : ℂ, c₀ ≠ 0 ∧ c * c₀ ^ 2 = 1 ∧ algebraMap ℂ L c₀ = u₀ ∧ D.der u₀ = 0 := by
      intro c hc hvan
      rcases exists_complex_sq c⁻¹ with ⟨r, hr⟩
      have hu2 : u₀ ^ 2 = (algebraMap ℂ L r) ^ 2 := by
        rw [← map_pow, hr, map_inv₀]
        have hcL : algebraMap ℂ L c ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hc
        have h1 : algebraMap ℂ L c * u₀ ^ 2 = 1 := by
          rw [Algebra.smul_def] at hvan; exact (sub_eq_zero.mp hvan).symm
        exact mul_left_cancel₀ hcL (by rw [h1, mul_inv_cancel₀ hcL])
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu2 with h | h
      · refine ⟨r, fun h0 => hu₀ (by rw [h, h0, map_zero]), ?_, h.symm, ?_⟩
        · rw [hr, mul_inv_cancel₀ hc]
        · rw [h, D.algMap']
      · refine ⟨-r, fun h0 => hu₀ (by rw [h, ← map_neg, h0, map_zero]), ?_,
          by rw [map_neg, h], by rw [h, ← map_neg, D.algMap']⟩
        rw [neg_sq, hr, mul_inv_cancel₀ hc]
    by_cases hbranch : (1 - u₀ ^ 2) * (1 - t.m • u₀ ^ 2) = 0
    · -- Subcase C2: branch point 1 - u₀^2 = 0 or 1 - m • u₀^2 = 0
      refine hpure_rem ?_
      have hu₁0 : u₁ ≠ 0 := fun h => by
        have htu : t.u = pConst L u₀ := sub_eq_zero.mp h
        apply hw0; apply sq_eq_zero_iff.mp
        rw [hw2, htu]
        have : (1 - (pConst L u₀) ^ 2) * (1 - t.m • (pConst L u₀) ^ 2) =
            pConst L ((1 - u₀ ^ 2) * (1 - t.m • u₀ ^ 2)) := by
          change (1 - (pConst L u₀) ^ 2) *
            (1 - pConst L (algebraMap ℂ L t.m) * (pConst L u₀) ^ 2) = _
          simp only [Algebra.smul_def, map_mul, map_sub, map_one, map_pow]
        rw [this, hbranch, map_zero]
      have hu₁1 : u₁.1 ≠ 0 := fun h => hu₁0 (Subtype.ext h)
      let q₁ : ℚ := u₁.1.order
      have hq₁ : 0 < q₁ :=
        WithTop.coe_pos.mp (by rw [← hahn_orderTop_of_ne hu₁1]; exact hu₁_pos)
      have hboth : D.der u₀ = 0 ∧ (t.w ^ 2).1.orderTop = (q₁ : WithTop ℚ) ∧
          (t.kind = EllKind.third → (1 - t.n • t.u ^ 2).1.orderTop = 0) := by
        rcases mul_eq_zero.mp hbranch with hb1 | hbm
        · have hb1' : 1 - (1 : ℂ) • u₀ ^ 2 = 0 := by simpa using hb1
          rcases hdu₀_zero_of_cu2 1 one_ne_zero hb1' with ⟨c₀, _, hc₀2, hc₀u, hdu0⟩
          simp only [one_mul] at hc₀2
          have hu₀2 : u₀ ^ 2 = 1 := by rw [← hc₀u, ← map_pow, hc₀2, map_one]
          have ho1 : (1 - t.u ^ 2).1.orderTop = (q₁ : WithTop ℚ) := by
            have := hquad_van 1 one_ne_zero hb1' hu₁0
            simpa [hahn_orderTop_of_ne hu₁1] using this
          have hom : (1 - t.m • t.u ^ 2).1.orderTop = 0 :=
            (pOrd_eq_zero_iff _).mpr ⟨hquad_nn t.m, by
              rw [hquad_c0, hu₀2, Algebra.smul_def, mul_one, ← map_one (algebraMap ℂ L),
                ← map_sub]
              exact (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr
                (sub_ne_zero.mpr (Ne.symm hm1))⟩
          refine ⟨hdu0, ?_, fun hk => ?_⟩
          · rw [hw2]; change ((1 - t.u ^ 2).1 * (1 - t.m • t.u ^ 2).1).orderTop = _
            rw [HahnSeries.orderTop_mul, ho1, hom, add_zero]
          · exact (pOrd_eq_zero_iff _).mpr ⟨hquad_nn t.n, by
              rw [hquad_c0, hu₀2, Algebra.smul_def, mul_one, ← map_one (algebraMap ℂ L),
                ← map_sub]
              exact (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr
                (sub_ne_zero.mpr (Ne.symm (hnth hk).2.1))⟩
        · rcases hdu₀_zero_of_cu2 t.m hm0 hbm with ⟨c₀, _, hc₀2, hc₀u, hdu0⟩
          have hc₀2' : c₀ ^ 2 = t.m⁻¹ :=
            mul_left_cancel₀ hm0 (by rw [hc₀2, mul_inv_cancel₀ hm0])
          have hom : (1 - t.m • t.u ^ 2).1.orderTop = (q₁ : WithTop ℚ) := by
            rw [hquad_van t.m hm0 hbm hu₁0, hahn_orderTop_of_ne hu₁1]
          have ho1 : (1 - t.u ^ 2).1.orderTop = 0 := by
            have := (pOrd_eq_zero_iff (1 - (1 : ℂ) • t.u ^ 2)).mpr ⟨hquad_nn 1, by
              rw [hquad_c0, one_smul, ← hc₀u, ← map_pow, hc₀2', ← map_one (algebraMap ℂ L),
                ← map_sub]
              refine (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr ?_
              intro h; exact hm1 (inv_eq_one.mp (sub_eq_zero.mp h).symm)⟩
            simpa using this
          refine ⟨hdu0, ?_, fun hk => ?_⟩
          · rw [hw2]; change ((1 - t.u ^ 2).1 * (1 - t.m • t.u ^ 2).1).orderTop = _
            rw [HahnSeries.orderTop_mul, ho1, hom, zero_add]
          · refine (pOrd_eq_zero_iff _).mpr ⟨hquad_nn t.n, ?_⟩
            rw [hquad_c0, ← hc₀u, Algebra.smul_def, ← map_pow, ← map_mul, hc₀2',
              ← map_one (algebraMap ℂ L), ← map_sub]
            refine (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr fun h => ?_
            have h1 : t.n * t.m⁻¹ = 1 := (sub_eq_zero.mp h).symm
            exact (hnth hk).2.2 ((div_eq_one_iff_eq hm0).mp h1)
      rcases hboth with ⟨hdu0, hw2_o, hno⟩
      have hdu_q₁ : (q₁ : WithTop ℚ) ≤ (D_P.der t.u).1.orderTop := by
        rw [hdu_split, hdu0, map_zero, zero_add,
          show (q₁ : WithTop ℚ) = u₁.1.orderTop from (hahn_orderTop_of_ne hu₁1).symm]
        exact pShiftDer_orderTop_le D hs b u₁
      have hw_o : t.w.1.order = q₁ / 2 := by
        have hw1 : t.w.1 ≠ 0 := fun h => hw0 (Subtype.ext h)
        exact WithTop.coe_injective
          (by rw [← hahn_orderTop_of_ne hw1, pOrd_sq_half hw2_o])
      have hcore : pPosOrd (D_P.der t.u / t.w) := by
        rw [div_eq_mul_inv]
        change (0 : WithTop ℚ) < ((D_P.der t.u).1 * (t.w⁻¹).1).orderTop
        rw [HahnSeries.orderTop_mul, pOrd_inv hw0, hw_o]
        refine lt_of_lt_of_le (WithTop.coe_pos.mpr (show 0 < q₁ + -(q₁ / 2) by linarith)) ?_
        rw [WithTop.coe_add]; exact add_le_add hdu_q₁ le_rfl
      cases hk : t.kind
      · simp only [RawEll.val, hk]; exact pPosOrd_smul t.d hcore
      · simp only [RawEll.val, hk]
        rw [show (1 - t.m • t.u ^ 2) * D_P.der t.u / t.w =
          (D_P.der t.u / t.w) * (1 - t.m • t.u ^ 2) by ring]
        exact pPosOrd_smul t.d (pPosOrd_mul_of_nonneg hcore (hquad_nn t.m))
      · simp only [RawEll.val, hk]
        rw [show D_P.der t.u / ((1 - t.n • t.u ^ 2) * t.w) =
          (D_P.der t.u / t.w) * (1 - t.n • t.u ^ 2)⁻¹ by
            rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]; ring]
        exact pPosOrd_smul t.d
          (pPosOrd_mul_of_nonneg hcore (le_of_eq (pOrd_inv_zero (hno hk)).symm))
    · -- Non-branch: (1 - u₀^2)(1 - m • u₀^2) ≠ 0, so ord w = 0
      have ho1 : (1 - t.u ^ 2).1.orderTop = 0 := by
        have := (pOrd_eq_zero_iff (1 - (1 : ℂ) • t.u ^ 2)).mpr
          ⟨hquad_nn 1, by rw [hquad_c0, one_smul]; exact left_ne_zero_of_mul hbranch⟩
        simpa using this
      have hom : (1 - t.m • t.u ^ 2).1.orderTop = 0 :=
        (pOrd_eq_zero_iff _).mpr
          ⟨hquad_nn t.m, by rw [hquad_c0]; exact right_ne_zero_of_mul hbranch⟩
      have hw_ord0 : t.w.1.orderTop = 0 := by
        have hw2_0 : (t.w ^ 2).1.orderTop = (0 : WithTop ℚ) := by
          rw [hw2]; change ((1 - t.u ^ 2).1 * (1 - t.m • t.u ^ 2).1).orderTop = _
          rw [HahnSeries.orderTop_mul, ho1, hom, add_zero]
        simpa using pOrd_sq_half hw2_0
      let w₀ : L := t.w.1.coeff 0
      have hw₀ : w₀ ≠ 0 := ((pOrd_eq_zero_iff t.w).mp hw_ord0).2
      have hw₀2 : w₀ ^ 2 = (1 - u₀ ^ 2) * (1 - t.m • u₀ ^ 2) := by
        have hc0_mul : ∀ x y : Puiseux L,
            (0 : WithTop ℚ) ≤ x.1.orderTop → (0 : WithTop ℚ) ≤ y.1.orderTop →
            (x * y).1.coeff 0 = x.1.coeff 0 * y.1.coeff 0 := by
          intro x y hx hy
          have h1 := pPosOrd_sub_const_of_ord_zero hx
          have h2 := pPosOrd_sub_const_of_ord_zero hy
          have hid : x * y - pConst L (x.1.coeff 0 * y.1.coeff 0) =
              (x - pConst L (x.1.coeff 0)) * y +
              (y - pConst L (y.1.coeff 0)) * pConst L (x.1.coeff 0) := by
            rw [map_mul]; ring
          have hp : pPosOrd (x * y - pConst L (x.1.coeff 0 * y.1.coeff 0)) := by
            rw [hid]
            refine pPosOrd_add (pPosOrd_mul_of_nonneg h1 hy) (pPosOrd_mul_of_nonneg h2 ?_)
            exact (pOrd_nonneg_iff _).mpr fun q hq => HahnSeries.coeff_single_of_ne hq.ne
          have h0 := pPosOrd_coeff_eq_zero hp le_rfl
          change (x * y).1.coeff 0 - (HahnSeries.single (0 : ℚ) _).coeff 0 = 0 at h0
          rw [HahnSeries.coeff_single_same] at h0
          exact sub_eq_zero.mp h0
        have hl : (t.w ^ 2).1.coeff 0 = w₀ ^ 2 := by
          rw [sq, hc0_mul t.w t.w (le_of_eq hw_ord0.symm) (le_of_eq hw_ord0.symm), sq]
        have hr : ((1 - t.u ^ 2) * (1 - t.m • t.u ^ 2)).1.coeff 0 =
            (1 - u₀ ^ 2) * (1 - t.m • u₀ ^ 2) := by
          rw [hc0_mul _ _ (le_of_eq ho1.symm) (le_of_eq hom.symm)]
          have hc1 : (1 - t.u ^ 2).1.coeff 0 = 1 - u₀ ^ 2 := by simpa using hquad_c0 1
          rw [hc1, hquad_c0 t.m]
        rw [← hl, hw2, hr]
      have hprod_approx : ∀ {x y : Puiseux L} {x₀ y₀ : L},
          pPosOrd (x - pConst L x₀) → pPosOrd (y - pConst L y₀) →
          pPosOrd (x * y - pConst L (x₀ * y₀)) := by
        intro x y x₀ y₀ hx hy
        have hnn : ∀ {z : Puiseux L} {z₀ : L}, pPosOrd (z - pConst L z₀) →
            (0 : WithTop ℚ) ≤ z.1.orderTop := fun {z z₀} hz =>
          (pOrd_nonneg_iff z).mpr fun q hq => by
            have h := pPosOrd_coeff_eq_zero hz hq.le
            change z.1.coeff q - (HahnSeries.single (0 : ℚ) z₀).coeff q = 0 at h
            rwa [HahnSeries.coeff_single_of_ne hq.ne, sub_zero] at h
        have hid : x * y - pConst L (x₀ * y₀) =
            (x - pConst L x₀) * y + (y - pConst L y₀) * pConst L x₀ := by rw [map_mul]; ring
        rw [hid]
        exact pPosOrd_add (pPosOrd_mul_of_nonneg hx (hnn hy))
          (pPosOrd_mul_of_nonneg hy
            ((pOrd_nonneg_iff _).mpr fun q hq => HahnSeries.coeff_single_of_ne hq.ne))
      by_cases hnpole : t.kind = EllKind.third ∧ 1 - t.n • u₀ ^ 2 = 0
      · -- Subcase C3: third-kind simple pole 1 - n • u₀^2 = 0
        rcases hnpole with ⟨hk, hvan⟩
        have hn0 : t.n ≠ 0 := (hnth hk).1
        rcases hdu₀_zero_of_cu2 t.n hn0 hvan with ⟨c₀, hc₀0, _, hc₀u, hdu0⟩
        rcases exists_complex_sq ((1 - c₀ ^ 2) * (1 - t.m * c₀ ^ 2)) with ⟨d₀, hd₀⟩
        have hw₀_d : w₀ ^ 2 = (algebraMap ℂ L d₀) ^ 2 := by
          rw [← map_pow, hd₀, hw₀2, ← hc₀u]
          simp [Algebra.smul_def]
        classical
        let d₁ : ℂ := if w₀ = algebraMap ℂ L d₀ then d₀ else -d₀
        have hd₁w : algebraMap ℂ L d₁ = w₀ := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw₀_d with h | h
          · simp [d₁, h]
          · by_cases h' : w₀ = algebraMap ℂ L d₀
            · simp [d₁, h']
            · simp [d₁, if_neg h', h]
        have hd₁0 : d₁ ≠ 0 := fun h => hw₀ (by rw [← hd₁w, h, map_zero])
        have hu₁0 : u₁ ≠ 0 := fun h => by
          have htu : t.u = pConst L u₀ := sub_eq_zero.mp h
          apply hth hk
          rw [htu]
          have : 1 - t.n • (pConst L u₀) ^ 2 = pConst L (1 - t.n • u₀ ^ 2) := by
            change 1 - pConst L (algebraMap ℂ L t.n) * (pConst L u₀) ^ 2 = _
            simp only [Algebra.smul_def, map_sub, map_one, map_mul, map_pow]
          rw [this, hvan, map_zero]
        have hfac : 1 - t.n • t.u ^ 2 = u₁ * ((-t.n) • (pConst L (2 * u₀) + u₁)) := by
          have hu_eq : t.u = pConst L u₀ + u₁ := by simp [u₁]
          have h : (1 - t.n • t.u ^ 2) - pConst L (1 - t.n • u₀ ^ 2) =
              u₁ * ((-t.n) • (pConst L (2 * u₀) + u₁)) := by
            conv_lhs => rw [hu_eq]
            have hsm : ∀ (a : ℂ) (z : Puiseux L), a • z = pConst L (algebraMap ℂ L a) * z :=
              fun _ _ => rfl
            simp only [hsm, Algebra.smul_def, map_neg, map_sub, map_one, map_mul,
              map_pow, map_ofNat]
            ring
          simpa [hvan] using h
        let den : Puiseux L := ((-t.n) • (pConst L (2 * u₀) + u₁)) * t.w
        let γ₀ : ℂ := -(2 * t.n * c₀ * d₁)
        have hγ₀ : γ₀ ≠ 0 := neg_ne_zero.mpr
          (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hn0) hc₀0) hd₁0)
        have hden_sub : pPosOrd (den - pConst L (algebraMap ℂ L γ₀)) := by
          have h1 : pPosOrd ((-t.n) • (pConst L (2 * u₀) + u₁) -
              pConst L (algebraMap ℂ L (-(2 * t.n * c₀)))) := by
            have heq : (-t.n) • (pConst L (2 * u₀) + u₁) -
                pConst L (algebraMap ℂ L (-(2 * t.n * c₀))) = (-t.n) • u₁ := by
              have hsm : ∀ (a : ℂ) (z : Puiseux L), a • z = pConst L (algebraMap ℂ L a) * z :=
                fun _ _ => rfl
              rw [← hc₀u]
              simp only [hsm, map_neg, map_mul, map_ofNat]
              ring
            rw [heq]; exact pPosOrd_smul (-t.n) hu₁_pos
          have h2 : pPosOrd (t.w - pConst L (algebraMap ℂ L d₁)) := by
            rw [hd₁w]; exact pPosOrd_sub_const_of_ord_zero (le_of_eq hw_ord0.symm)
          have h3 := hprod_approx h1 h2
          have hmul : algebraMap ℂ L (-(2 * t.n * c₀)) * algebraMap ℂ L d₁ =
              algebraMap ℂ L γ₀ := by rw [← map_mul]; simp [γ₀, mul_assoc]
          rwa [hmul] at h3
        have hden_c0 : den.1.coeff 0 = algebraMap ℂ L γ₀ := by
          have h := pPosOrd_coeff_eq_zero hden_sub le_rfl
          change den.1.coeff 0 - (HahnSeries.single (0 : ℚ) _).coeff 0 = 0 at h
          rw [HahnSeries.coeff_single_same] at h; exact sub_eq_zero.mp h
        have hden_ord0 : den.1.orderTop = 0 := (pOrd_eq_zero_iff den).mpr
          ⟨(pOrd_nonneg_iff den).mpr fun q hq => by
            have h := pPosOrd_coeff_eq_zero hden_sub hq.le
            change den.1.coeff q - (HahnSeries.single (0 : ℚ) _).coeff q = 0 at h
            rwa [HahnSeries.coeff_single_of_ne hq.ne, sub_zero] at h,
          by rw [hden_c0]; exact (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hγ₀⟩
        have hden_inv : pPosOrd (den⁻¹ - pConst L (algebraMap ℂ L γ₀⁻¹)) := by
          rw [map_inv₀, ← hden_c0]; exact pPosOrd_inv_sub_const hden_ord0
        rcases pShiftDer_log_decomp D hs b hu₁0 with ⟨b₁, q₁, rem_u, hb₁, hrem_u, hlog_u⟩
        let L₀ : L := D.der b₁ / b₁ + (q₁ : ℂ) • (if s = 0 then b else 0)
        have hval_eq : t.val D_P = t.d • ((D_P.der u₁ / u₁) * den⁻¹) := by
          simp only [RawEll.val, hk, hdu_split, hdu0, map_zero, zero_add, hfac, den]
          congr 1; ring
        have hrem_p : pPosOrd ((D_P.der u₁ / u₁) * den⁻¹ -
            pConst L (L₀ * algebraMap ℂ L γ₀⁻¹)) :=
          hprod_approx (by
            rw [show D_P.der u₁ / u₁ - pConst L L₀ = rem_u by rw [hlog_u]; abel]; exact hrem_u)
            hden_inv
        let c' : ℂ := t.d * γ₀⁻¹
        refine ⟨0, [(c', b₁)], [], c' * (q₁ : ℂ),
          t.d • ((D_P.der u₁ / u₁) * den⁻¹ - pConst L (L₀ * algebraMap ℂ L γ₀⁻¹)),
          by simpa using hb₁, by simp, pPosOrd_smul t.d hrem_p, ?_⟩
        rw [hval_eq, D_P.zero', zero_add]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, c', L₀,
          smul_sub]
        have hlin : t.d • pConst L ((D.der b₁ / b₁ + (q₁ : ℂ) • (if s = 0 then b else 0)) *
              algebraMap ℂ L γ₀⁻¹) =
            pConst L ((t.d * γ₀⁻¹) • (D.der b₁ / b₁) +
              (t.d * γ₀⁻¹ * (q₁ : ℂ)) • (if s = 0 then b else 0)) := by
          have hsm : t.d • pConst L ((D.der b₁ / b₁ + (q₁ : ℂ) • (if s = 0 then b else 0)) *
              algebraMap ℂ L γ₀⁻¹) = pConst L (algebraMap ℂ L t.d) *
              pConst L ((D.der b₁ / b₁ + (q₁ : ℂ) • (if s = 0 then b else 0)) *
                algebraMap ℂ L γ₀⁻¹) := rfl
          rw [hsm, ← map_mul]; congr 1
          simp only [Algebra.smul_def, map_mul]; ring
        rw [← hlin]; abel
      · -- Subcase C1: regular point — reduces to t₀ : RawEll L
        have hnth₀ : t.kind = EllKind.third → 1 - t.n • u₀ ^ 2 ≠ 0 :=
          fun hk h0 => hnpole ⟨hk, h0⟩
        let t₀ : RawEll L := { t with u := u₀, w := w₀ }
        have ht₀_norm : t₀.Norm := ⟨⟨hw₀2, hw₀, hnth₀⟩, hm0, hm1, hnth⟩
        have hdu_sub : pPosOrd (D_P.der t.u - pConst L (D.der u₀)) := by
          rw [hdu_split, add_sub_cancel_left]; exact hdu₁_pos
        have hwinv_sub : pPosOrd (t.w⁻¹ - pConst L w₀⁻¹) := pPosOrd_inv_sub_const hw_ord0
        have hrem_val : pPosOrd (t.val D_P - pConst L (t₀.val D)) := by
          have hsmul_c : ∀ (x : L), pConst L (t.d • x) = t.d • pConst L x := fun x => by
            simp only [Algebra.smul_def, map_mul]; rfl
          cases hk : t.kind
          · simp only [RawEll.val, t₀, hk, hsmul_c, ← smul_sub, div_eq_mul_inv]
            exact pPosOrd_smul t.d (hprod_approx hdu_sub hwinv_sub)
          · simp only [RawEll.val, t₀, hk, hsmul_c, ← smul_sub, div_eq_mul_inv]
            exact pPosOrd_smul t.d
              (hprod_approx (hprod_approx (hquad_sub t.m) hdu_sub) hwinv_sub)
          · have hno : (1 - t.n • t.u ^ 2).1.orderTop = 0 :=
              (pOrd_eq_zero_iff _).mpr ⟨hquad_nn t.n, by rw [hquad_c0]; exact hnth₀ hk⟩
            have hninv_sub : pPosOrd ((1 - t.n • t.u ^ 2)⁻¹ - pConst L (1 - t.n • u₀ ^ 2)⁻¹) := by
              have := pPosOrd_inv_sub_const hno
              rwa [hquad_c0] at this
            have h := pPosOrd_smul t.d (hprod_approx hdu_sub (hprod_approx hninv_sub hwinv_sub))
            have heq_v : t.val D_P - pConst L (t₀.val D) =
                t.d • (D_P.der t.u * ((1 - t.n • t.u ^ 2)⁻¹ * t.w⁻¹) -
                  pConst L (D.der u₀ * ((1 - t.n • u₀ ^ 2)⁻¹ * w₀⁻¹))) := by
              simp only [RawEll.val, t₀, hk, hsmul_c, ← smul_sub, div_eq_mul_inv, mul_inv_rev,
                mul_comm t.w⁻¹, mul_comm w₀⁻¹]
            rwa [heq_v]
        refine ⟨0, [], [t₀], 0, t.val D_P - pConst L (t₀.val D),
          by simp, by simpa using ht₀_norm, hrem_val, ?_⟩
        simp [D_P.zero']
  · -- Case A: ord u > 0
    refine hpure_rem ?_
    have hdu_pos : pPosOrd (D_P.der t.u) := lt_of_lt_of_le hupos hdu_ge
    have ho1 : (1 - t.u ^ 2).1.orderTop = 0 := by simpa using h1_sub_pos 1 hupos
    have hom : (1 - t.m • t.u ^ 2).1.orderTop = 0 := h1_sub_pos t.m hupos
    have hw_ord0 : t.w.1.orderTop = 0 := by
      have hw2_0 : (t.w ^ 2).1.orderTop = (0 : WithTop ℚ) := by
        rw [hw2]; change ((1 - t.u ^ 2).1 * (1 - t.m • t.u ^ 2).1).orderTop = _
        rw [HahnSeries.orderTop_mul, ho1, hom, add_zero]
      simpa using pOrd_sq_half hw2_0
    have hcore : pPosOrd (D_P.der t.u / t.w) := by
      rw [div_eq_mul_inv]
      exact pPosOrd_mul_of_nonneg hdu_pos (le_of_eq (pOrd_inv_zero hw_ord0).symm)
    cases hk : t.kind
    · simp only [RawEll.val, hk]; exact pPosOrd_smul t.d hcore
    · simp only [RawEll.val, hk]
      rw [show (1 - t.m • t.u ^ 2) * D_P.der t.u / t.w =
        (D_P.der t.u / t.w) * (1 - t.m • t.u ^ 2) by ring]
      exact pPosOrd_smul t.d (pPosOrd_mul_of_nonneg hcore (le_of_eq hom.symm))
    · simp only [RawEll.val, hk]
      rw [show D_P.der t.u / ((1 - t.n • t.u ^ 2) * t.w) =
        (D_P.der t.u / t.w) * (1 - t.n • t.u ^ 2)⁻¹ by
          rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]; ring]
      exact pPosOrd_smul t.d
        (pPosOrd_mul_of_nonneg hcore (le_of_eq (pOrd_inv_zero (h1_sub_pos t.n hupos)).symm))

-- Aggregate decomposition of IsELComb (pShiftDer D s b) η for s ≥ 0
private lemma pShiftDer_elComb_decomp {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) {s : ℚ} (hs : 0 ≤ s) (b : L) {η : Puiseux L}
    (hη : IsELComb (pShiftDer D s b) η) :
    ∃ (V₀ : Puiseux L) (logs : List (ℂ × L)) (ells : List (RawEll L))
      (c_sh : ℂ) (rem : Puiseux L),
      (∀ p ∈ logs, p.2 ≠ 0) ∧ (∀ e ∈ ells, e.Norm) ∧ pPosOrd rem ∧
      η = (pShiftDer D s b).der V₀ +
        pConst L ((logs.map fun p => p.1 • (D.der p.2 / p.2)).sum +
          (ells.map (RawEll.val D)).sum + c_sh • (if s = 0 then b else 0)) + rem := by
  set D_P := pShiftDer D s b
  rcases hη with ⟨v₀, L_in, E_in, hL, hE, rfl⟩
  have hlogs : ∀ l : List (ℂ × Puiseux L), (∀ p ∈ l, p.2 ≠ 0) →
      ∃ (logs : List (ℂ × L)) (c_sh : ℂ) (rem : Puiseux L),
        (∀ p ∈ logs, p.2 ≠ 0) ∧ pPosOrd rem ∧
        (l.map fun p => p.1 • (D_P.der p.2 / p.2)).sum =
          pConst L ((logs.map fun p => p.1 • (D.der p.2 / p.2)).sum +
            c_sh • (if s = 0 then b else 0)) + rem := by
    intro l hl
    induction l with
    | nil => exact ⟨[], 0, 0, by simp, pPosOrd_zero, by simp⟩
    | cons p l ih =>
      rcases ih (fun q hq => hl q (List.mem_cons_of_mem p hq)) with
        ⟨logs₂, c₂, rem₂, hlogs₂, hrem₂, heq₂⟩
      rcases pShiftDer_log_decomp D hs b (hl p List.mem_cons_self) with
        ⟨a₀, q₀, rem₁, ha₀, hrem₁, heq₁⟩
      refine ⟨(p.1, a₀) :: logs₂, p.1 * (q₀ : ℂ) + c₂, p.1 • rem₁ + rem₂,
        fun q hq => ?_, pPosOrd_add (pPosOrd_smul p.1 hrem₁) hrem₂, ?_⟩
      · rcases List.mem_cons.mp hq with rfl | h; exact ha₀; exact hlogs₂ q h
      · have hsmul_c : ∀ x : L, p.1 • pConst L x = pConst L (p.1 • x) := fun x => by
          simp only [Algebra.smul_def, map_mul]; rfl
        simp only [List.map_cons, List.sum_cons]
        rw [heq₁, heq₂, smul_add, hsmul_c, map_add, smul_add, add_smul, mul_smul]
        simp only [map_add]; abel
  have hells : ∀ e : List (RawEll (Puiseux L)), (∀ t ∈ e, t.Norm) →
      ∃ (v_a : Puiseux L) (logs : List (ℂ × L)) (ells : List (RawEll L))
        (c_sh : ℂ) (rem : Puiseux L),
        (∀ p ∈ logs, p.2 ≠ 0) ∧ (∀ r ∈ ells, r.Norm) ∧ pPosOrd rem ∧
        (e.map (RawEll.val D_P)).sum = D_P.der v_a +
          pConst L ((logs.map fun p => p.1 • (D.der p.2 / p.2)).sum +
            (ells.map (RawEll.val D)).sum + c_sh • (if s = 0 then b else 0)) + rem := by
    intro e he
    induction e with
    | nil => exact ⟨0, [], [], 0, 0, by simp, by simp, pPosOrd_zero, by simp [D_P.zero']⟩
    | cons t e ih =>
      rcases ih (fun r hr => he r (List.mem_cons_of_mem t hr)) with
        ⟨v₂, l₂, e₂, c₂, rem₂, hl₂, he₂, hrem₂, heq₂⟩
      rcases pShiftDer_normEll_decomp D hs b (he t List.mem_cons_self) with
        ⟨v₁, l₁, e₁, c₁, rem₁, hl₁, he₁, hrem₁, heq₁⟩
      refine ⟨v₁ + v₂, l₁ ++ l₂, e₁ ++ e₂, c₁ + c₂, rem₁ + rem₂,
        fun p hp => (List.mem_append.mp hp).elim (hl₁ p) (hl₂ p),
        fun r hr => (List.mem_append.mp hr).elim (he₁ r) (he₂ r),
        pPosOrd_add hrem₁ hrem₂, ?_⟩
      rw [List.map_cons, List.sum_cons, heq₁, heq₂, D_P.add', List.map_append,
        List.sum_append, List.map_append, List.sum_append, add_smul]
      simp only [map_add]; abel
  rcases hlogs L_in hL with ⟨l₁, c₁, r₁, hl₁, hr₁, heq₁⟩
  rcases hells E_in hE with ⟨va, l₂, e₂, c₂, r₂, hl₂, he₂, hr₂, heq₂⟩
  refine ⟨v₀ + va, l₁ ++ l₂, e₂, c₁ + c₂, r₁ + r₂,
    fun p hp => (List.mem_append.mp hp).elim (hl₁ p) (hl₂ p), he₂, pPosOrd_add hr₁ hr₂, ?_⟩
  rw [heq₁, heq₂, D_P.add', List.map_append, List.sum_append, add_smul]
  simp only [map_add]; abel

-- Helper: negative-order cancellation for pDerPrim D β
private lemma pDerPrim_coeff {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) (β : L) (x : Puiseux L) (q : ℚ) :
    ((pDerPrim D β).der x).1.coeff q =
      D.der (x.1.coeff q) - ((q - 1 : ℚ) : L) * β * x.1.coeff (q - 1) := by
  simp only [pDerPrim, pShiftDer_coeff]; ring

private lemma pDerPrim_no_exact_step {L : Type*} [Field L] [Algebra ℂ L]
    {D : CDiff L} (hC : D.HasCConsts) {β : L} (hno : ¬ ∃ a : L, D.der a = β)
    (V : Puiseux L) {q₀ : ℚ} (hq₀ : q₀ ≠ 0)
    (hprev : V.1.coeff (q₀ - 1) = 0)
    (hcur : ((pDerPrim D β).der V).1.coeff q₀ = 0)
    (hnext : ((pDerPrim D β).der V).1.coeff (q₀ + 1) = 0) :
    V.1.coeff q₀ = 0 := by
  by_contra hne
  rw [pDerPrim_coeff, hprev, mul_zero, sub_zero] at hcur
  rcases hC _ hcur with ⟨c, hc⟩
  have hc0 : c ≠ 0 := fun h => hne (by rw [← hc, h, map_zero])
  rw [pDerPrim_coeff, add_sub_cancel_right, ← hc] at hnext
  have hcq : c * (q₀ : ℂ) ≠ 0 := mul_ne_zero hc0 (Rat.cast_ne_zero.mpr hq₀)
  have hcqL : algebraMap ℂ L (c * (q₀ : ℂ)) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hcq
  apply hno
  refine ⟨(c * (q₀ : ℂ))⁻¹ • V.1.coeff (q₀ + 1), ?_⟩
  rw [D.smul', Algebra.smul_def, map_inv₀]
  have h1 : D.der (V.1.coeff (q₀ + 1)) = algebraMap ℂ L (c * (q₀ : ℂ)) * β := by
    rw [map_mul, map_ratCast]; linear_combination hnext
  rw [h1, inv_mul_cancel_left₀ hcqL]

-- Corollary 1: Exponential descent on Puiseux L
private lemma pDerExp_descent {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) (α η₀ : L)
    (h : IsELComb (pDerExp D (D.der α)) (pConst L η₀)) :
    IsELComb D η₀ := by
  rcases pShiftDer_elComb_decomp D (le_rfl : (0 : ℚ) ≤ 0) (D.der α) h with
    ⟨V₀, logs, ells, c_sh, rem, hlogs, hells, hrem, heq⟩
  have hc0 : (pConst L η₀).1.coeff 0 =
      ((pShiftDer D 0 (D.der α)).der V₀).1.coeff 0 +
      (pConst L ((logs.map fun p => p.1 • (D.der p.2 / p.2)).sum +
        (ells.map (RawEll.val D)).sum + c_sh • (if (0 : ℚ) = 0 then D.der α else 0))).1.coeff 0 +
      rem.1.coeff 0 := congrArg (fun z : Puiseux L => z.1.coeff 0) heq
  have hpc : ∀ x : L, (pConst L x).1.coeff 0 = x := fun x => HahnSeries.coeff_single_same 0 x
  rw [hpc, hpc, pPosOrd_coeff_eq_zero hrem le_rfl, add_zero, if_pos rfl,
    pShiftDer_coeff, sub_zero, Rat.cast_zero, zero_mul, zero_mul, add_zero] at hc0
  refine ⟨V₀.1.coeff 0 + c_sh • α, logs, ells, hlogs, hells, ?_⟩
  rw [hc0, D.add', D.smul']; ring

-- Corollary 2: Primitive (log / elliptic) descent on Puiseux L
private lemma pDerPrim_descent {L : Type*} [Field L] [Algebra ℂ L]
    {D : CDiff L} (hC : D.HasCConsts) {β : L} (hno : ¬ ∃ a : L, D.der a = β)
    (hβ : IsELComb D β) (η₀ : L)
    (h : IsELComb (pDerPrim D β) (pConst L η₀)) :
    IsELComb D η₀ := by
  rcases pShiftDer_elComb_decomp D (by norm_num : (0 : ℚ) ≤ 1) (-β) h with
    ⟨V₀, logs, ells, c_sh, rem, hlogs, hells, hrem, heq⟩
  have hpc_ne : ∀ (x : L) {q : ℚ}, q ≠ 0 → (pConst L x).1.coeff q = 0 :=
    fun _ {_} hq => HahnSeries.coeff_single_of_ne hq
  have hneg : ∀ q : ℚ, q < 0 → ((pDerPrim D β).der V₀).1.coeff q = 0 := by
    intro q hq
    have hc := congrArg (fun z : Puiseux L => z.1.coeff q) heq
    change (pConst L η₀).1.coeff q = ((pDerPrim D β).der V₀).1.coeff q +
      (pConst L _).1.coeff q + rem.1.coeff q at hc
    rw [hpc_ne _ hq.ne, hpc_ne _ hq.ne, pPosOrd_coeff_eq_zero hrem hq.le,
      add_zero, add_zero] at hc
    exact hc.symm
  have hvan : ∀ q : ℚ, q < -1 → V₀.1.coeff q = 0 := by
    let S : Set ℚ := { q ∈ V₀.1.support | q < -1 }
    by_cases hS : S.Nonempty
    · exfalso
      have hwfS : S.IsWF := V₀.1.isWF_support.mono fun _ h => h.1
      let q₀ : ℚ := hwfS.min hS
      have hq₀S : q₀ ∈ S := hwfS.min_mem hS
      have hprev : V₀.1.coeff (q₀ - 1) = 0 := by
        by_contra hne
        exact hwfS.not_lt_min hS (show q₀ - 1 ∈ S from ⟨hne, by linarith [hq₀S.2]⟩) (by linarith)
      exact hq₀S.1 (pDerPrim_no_exact_step hC hno V₀ (by linarith [hq₀S.2]) hprev
        (hneg q₀ (by linarith [hq₀S.2])) (hneg (q₀ + 1) (by linarith [hq₀S.2])))
    · intro q hq
      by_contra hne
      exact hS ⟨q, hne, hq⟩
  have hc1_der : D.der (V₀.1.coeff (-1)) = 0 := by
    have h1 := hneg (-1) (by norm_num)
    rw [pDerPrim_coeff, show (-1 : ℚ) - 1 = -2 by norm_num, hvan (-2) (by norm_num),
      mul_zero, sub_zero] at h1
    exact h1
  rcases hC _ hc1_der with ⟨c₁, hc₁⟩
  have hc0 := congrArg (fun z : Puiseux L => z.1.coeff 0) heq
  change (pConst L η₀).1.coeff 0 = ((pDerPrim D β).der V₀).1.coeff 0 +
    (pConst L _).1.coeff 0 + rem.1.coeff 0 at hc0
  have hpc : ∀ x : L, (pConst L x).1.coeff 0 = x := fun x => HahnSeries.coeff_single_same 0 x
  rw [hpc, hpc, pPosOrd_coeff_eq_zero hrem le_rfl, add_zero, if_neg (by norm_num : (1 : ℚ) ≠ 0),
    smul_zero, add_zero, pDerPrim_coeff, zero_sub, ← hc₁] at hc0
  have hη : η₀ = c₁ • β + (D.der (V₀.1.coeff 0) +
      (logs.map fun p => p.1 • (D.der p.2 / p.2)).sum + (ells.map (RawEll.val D)).sum) := by
    rw [hc0, Algebra.smul_def]; push_cast; ring
  rw [hη]
  exact isELComb_add (isELComb_smul c₁ hβ) ⟨V₀.1.coeff 0, logs, ells, hlogs, hells, rfl⟩

-- Corollary 3: Pole descent for pSingle (-1) f under pDerPrim D β (used on arsinh(k s)!)
private lemma pDerPrim_pole_descent {L : Type*} [Field L] [Algebra ℂ L]
    {D : CDiff L} (hC : D.HasCConsts) {β : L} (hno : ¬ ∃ a : L, D.der a = β) (f : L)
    (h : IsELComb (pDerPrim D β) (pSingle (-1) f)) :
    ∃ (a₁ : L) (c : ℂ), f = D.der a₁ + c • β := by
  rcases pShiftDer_elComb_decomp D (by norm_num : (0 : ℚ) ≤ 1) (-β) h with
    ⟨V₀, logs, ells, c_sh, rem, _, _, hrem, heq⟩
  have hneg : ∀ q : ℚ, q < 0 → q ≠ -1 → ((pDerPrim D β).der V₀).1.coeff q = 0 := by
    intro q hq hq1
    have hc := congrArg (fun z : Puiseux L => z.1.coeff q) heq
    change (HahnSeries.single (-1 : ℚ) f).coeff q = ((pDerPrim D β).der V₀).1.coeff q +
      (HahnSeries.single (0 : ℚ) _).coeff q + rem.1.coeff q at hc
    rw [HahnSeries.coeff_single_of_ne hq1, HahnSeries.coeff_single_of_ne hq.ne,
      pPosOrd_coeff_eq_zero hrem hq.le, add_zero, add_zero] at hc
    exact hc.symm
  have hvan : ∀ q : ℚ, q < -1 → q ≠ -2 → V₀.1.coeff q = 0 := by
    let S : Set ℚ := { q ∈ V₀.1.support | q < -1 ∧ q ≠ -2 }
    by_cases hS : S.Nonempty
    · exfalso
      have hwfS : S.IsWF := V₀.1.isWF_support.mono fun _ h => h.1
      let q₀ : ℚ := hwfS.min hS
      have hq₀S : q₀ ∈ S := hwfS.min_mem hS
      have hprev : V₀.1.coeff (q₀ - 1) = 0 := by
        by_contra hne
        exact hwfS.not_lt_min hS
          (show q₀ - 1 ∈ S from ⟨hne, by linarith [hq₀S.2.1], by linarith [hq₀S.2.1]⟩)
          (by linarith)
      exact hq₀S.1 (pDerPrim_no_exact_step hC hno V₀ (by linarith [hq₀S.2.1]) hprev
        (hneg q₀ (by linarith [hq₀S.2.1]) (by linarith [hq₀S.2.1]))
        (hneg (q₀ + 1) (by linarith [hq₀S.2.1]) (fun h => hq₀S.2.2 (by linarith))))
    · intro q hq1 hq2
      by_contra hne
      exact hS ⟨q, hne, hq1, hq2⟩
  have hc2_der : D.der (V₀.1.coeff (-2)) = 0 := by
    have h2 := hneg (-2) (by norm_num) (by norm_num)
    rw [pDerPrim_coeff, show (-2 : ℚ) - 1 = -3 by norm_num,
      hvan (-3) (by norm_num) (by norm_num), mul_zero, sub_zero] at h2
    exact h2
  rcases hC _ hc2_der with ⟨c₂, hc₂⟩
  have hc1 := congrArg (fun z : Puiseux L => z.1.coeff (-1)) heq
  change (HahnSeries.single (-1 : ℚ) f).coeff (-1) = ((pDerPrim D β).der V₀).1.coeff (-1) +
    (HahnSeries.single (0 : ℚ) _).coeff (-1) + rem.1.coeff (-1) at hc1
  rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne (by norm_num),
    pPosOrd_coeff_eq_zero hrem (by norm_num), add_zero, add_zero, pDerPrim_coeff,
    show (-1 : ℚ) - 1 = -2 by norm_num, ← hc₂] at hc1
  refine ⟨V₀.1.coeff (-1), 2 * c₂, ?_⟩
  rw [hc1, Algebra.smul_def, map_mul, map_ofNat]; push_cast; ring

-- One-step EL-extension predicate and general finite-tower EL-Liouville descent inside (M, D_M)
private inductive IsELStep {M : Type*} [Field M] [Algebra ℂ M] (D_M : CDiff M)
    (K : IntermediateField ℂ M) : M → Prop
  | alg (θ : M) : IsIntegral K θ → IsELStep D_M K θ
  | exp (α : K) (θ : M) : D_M.der θ = D_M.der (α : M) * θ → IsELStep D_M K θ
  | log (u : K) (θ : M) : (u : M) ≠ 0 → D_M.der θ = D_M.der (u : M) / (u : M) →
      IsELStep D_M K θ
  | ell (t : RawEll K) (θ : M) :
      (t.w : M) ^ 2 = (1 - (t.u : M) ^ 2) * (1 - t.m • (t.u : M) ^ 2) →
      (t.w : M) ≠ 0 →
      (t.kind = EllKind.third → 1 - t.n • (t.u : M) ^ 2 ≠ 0) →
      D_M.der θ = (match t.kind with
        | EllKind.first => t.d • (D_M.der (t.u : M) / (t.w : M))
        | EllKind.second => t.d • ((1 - t.m • (t.u : M) ^ 2) * D_M.der (t.u : M) / (t.w : M))
        | EllKind.third => t.d • (D_M.der (t.u : M) / ((1 - t.n • (t.u : M) ^ 2) * (t.w : M)))) →
      IsELStep D_M K θ

private def DiffClosed {M : Type*} [Field M] [Algebra ℂ M] (D_M : CDiff M)
    (K : IntermediateField ℂ M) : Prop :=
  ∀ x ∈ K, D_M.der x ∈ K

private noncomputable def ifieldDiff {M : Type*} [Field M] [Algebra ℂ M]
    (D_M : CDiff M) (K : IntermediateField ℂ M) (hK : DiffClosed D_M K) : CDiff K where
  der x := ⟨D_M.der x.1, hK x.1 x.2⟩
  add' x y := Subtype.ext (D_M.add' x.1 y.1)
  mul' x y := Subtype.ext (D_M.mul' x.1 y.1)
  algMap' c := Subtype.ext (D_M.algMap' c)

private lemma ifieldDiff_hasCConsts {M : Type*} [Field M] [Algebra ℂ M]
    {D_M : CDiff M} (hCM : D_M.HasCConsts) {K : IntermediateField ℂ M}
    (hK : DiffClosed D_M K) : (ifieldDiff D_M K hK).HasCConsts := fun x hx => by
  rcases hCM x.1 (congrArg Subtype.val hx) with ⟨c, hc⟩
  exact ⟨c, Subtype.ext hc⟩

private lemma ifieldDiff_coe {M : Type*} [Field M] [Algebra ℂ M]
    (D_M : CDiff M) (K : IntermediateField ℂ M) (hK : DiffClosed D_M K) (x : K) :
    ((ifieldDiff D_M K hK).der x : M) = D_M.der (x : M) := rfl

private noncomputable def ifieldAdjoin {M : Type*} [Field M] [Algebra ℂ M]
    (K : IntermediateField ℂ M) (θ : M) : IntermediateField ℂ M :=
  IntermediateField.adjoin ℂ ((K : Set M) ∪ {θ})

private lemma ifield_le_adjoin {M : Type*} [Field M] [Algebra ℂ M]
    (K : IntermediateField ℂ M) (θ : M) : K ≤ ifieldAdjoin K θ :=
  fun _ hx => IntermediateField.subset_adjoin ℂ _ (Or.inl hx)

private lemma mem_ifieldAdjoin_self {M : Type*} [Field M] [Algebra ℂ M]
    (K : IntermediateField ℂ M) (θ : M) : θ ∈ ifieldAdjoin K θ :=
  IntermediateField.subset_adjoin ℂ _ (Or.inr rfl)

private lemma diffClosed_adjoin_of_step {M : Type*} [Field M] [Algebra ℂ M]
    {D_M : CDiff M} {K : IntermediateField ℂ M} (hK : DiffClosed D_M K)
    {θ : M} (hstep : IsELStep D_M K θ) :
    DiffClosed D_M (ifieldAdjoin K θ) := by
  let K₁ := ifieldAdjoin K θ
  have hle : K ≤ K₁ := ifield_le_adjoin K θ
  have hθ : θ ∈ K₁ := mem_ifieldAdjoin_self K θ
  have hdθ : D_M.der θ ∈ K₁ := by
    cases hstep with
    | alg θ hint =>
      let _ : Algebra K K₁ := (IntermediateField.inclusion hle).toAlgebra
      have _ : IsScalarTower ℂ K K₁ := IsScalarTower.of_algebraMap_eq' rfl
      have hchar : CharZero K := charZero_of_algebra_C K
      have _ := hchar
      let D_K := ifieldDiff D_M K hK
      let P := minpoly K θ
      have hev : Polynomial.eval₂ (algebraMap K M) θ P = 0 := minpoly.aeval K θ
      have hd := der_eval₂_of_comm D_K D_M (algebraMap K M) (fun _ => rfl) P θ
      rw [hev, D_M.zero'] at hd
      have hne : Polynomial.eval₂ (algebraMap K M) θ (Polynomial.derivative P) ≠ 0 :=
        aeval_derivative_minpoly_ne_zero hint
      have heq : D_M.der θ =
          -Polynomial.eval₂ (algebraMap K M) θ (polyMapDer D_K P) /
            Polynomial.eval₂ (algebraMap K M) θ (Polynomial.derivative P) :=
        (eq_div_iff hne).mpr (by linear_combination -hd)
      have hpoly_mem : ∀ Q : Polynomial K, Polynomial.eval₂ (algebraMap K M) θ Q ∈ K₁ := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add A B ihA ihB => rw [Polynomial.eval₂_add]; exact K₁.add_mem ihA ihB
        | monomial n a =>
          rw [Polynomial.eval₂_monomial]
          exact K₁.mul_mem (hle a.2) (pow_mem hθ n)
      rw [heq]
      exact K₁.div_mem (K₁.neg_mem (hpoly_mem _)) (hpoly_mem _)
    | exp α θ h => rw [h]; exact K₁.mul_mem (hle (hK α.1 α.2)) hθ
    | log u θ _ h => rw [h]; exact K₁.div_mem (hle (hK u.1 u.2)) (hle u.2)
    | ell t θ _ _ _ h =>
      rw [h]
      cases t.kind with
      | first =>
        exact Subalgebra.smul_mem K₁.toSubalgebra
          (K₁.div_mem (hle (hK t.u.1 t.u.2)) (hle t.w.2)) _
      | second =>
        exact Subalgebra.smul_mem K₁.toSubalgebra (K₁.div_mem
          (K₁.mul_mem (K₁.sub_mem K₁.one_mem
            (Subalgebra.smul_mem K₁.toSubalgebra (pow_mem (hle t.u.2) 2) _))
            (hle (hK t.u.1 t.u.2))) (hle t.w.2)) _
      | third =>
        exact Subalgebra.smul_mem K₁.toSubalgebra (K₁.div_mem (hle (hK t.u.1 t.u.2))
          (K₁.mul_mem (K₁.sub_mem K₁.one_mem
            (Subalgebra.smul_mem K₁.toSubalgebra (pow_mem (hle t.u.2) 2) _))
            (hle t.w.2))) _
  let S : IntermediateField ℂ M := mkIField { x ∈ K₁ | D_M.der x ∈ K₁ }
    (fun ha hb => ⟨K₁.add_mem ha.1 hb.1, by rw [D_M.add']; exact K₁.add_mem ha.2 hb.2⟩)
    ⟨K₁.zero_mem, by rw [D_M.zero']; exact K₁.zero_mem⟩
    (fun ha => ⟨K₁.neg_mem ha.1, by rw [D_M.neg']; exact K₁.neg_mem ha.2⟩)
    (fun ha hb => ⟨K₁.mul_mem ha.1 hb.1,
      by rw [D_M.mul']; exact K₁.add_mem (K₁.mul_mem ha.2 hb.1) (K₁.mul_mem ha.1 hb.2)⟩)
    ⟨K₁.one_mem, by rw [D_M.one']; exact K₁.zero_mem⟩
    (fun _ ha => ⟨K₁.inv_mem ha.1,
      by rw [D_M.inv']; exact K₁.div_mem (K₁.neg_mem ha.2) (pow_mem ha.1 2)⟩)
    (fun c => ⟨K₁.algebraMap_mem c, by rw [D_M.algMap']; exact K₁.zero_mem⟩)
  have hleS : K₁ ≤ S := IntermediateField.adjoin_le_iff.mpr fun x hx => by
    rcases hx with hxK | rfl
    · exact ⟨hle hxK, hle (hK x hxK)⟩
    · exact ⟨hθ, hdθ⟩
  exact fun x hx => (hleS hx).2

private lemma isIntegral_inclusion {M : Type*} [Field M] [Algebra ℂ M]
    {K K₁ : IntermediateField ℂ M} (hle : K ≤ K₁) {x : K₁}
    (hx : IsIntegral K (x : M)) :
    @IsIntegral K K₁ _ _ (IntermediateField.inclusion hle).toAlgebra x := by
  let _ : Algebra K K₁ := (IntermediateField.inclusion hle).toAlgebra
  rcases hx with ⟨P, hPm, hP0⟩
  refine ⟨P, hPm, Subtype.ext ?_⟩
  change K₁.val.toRingHom (Polynomial.eval₂ (algebraMap K K₁) x P) = 0
  rw [Polynomial.hom_eval₂]; exact hP0

private lemma isIntegral_of_inclusion {M : Type*} [Field M] [Algebra ℂ M]
    {K K₁ : IntermediateField ℂ M} (hle : K ≤ K₁) {x : K₁}
    (hx : @IsIntegral K K₁ _ _ (IntermediateField.inclusion hle).toAlgebra x) :
    IsIntegral K (x : M) := by
  let _ : Algebra K K₁ := (IntermediateField.inclusion hle).toAlgebra
  rcases hx with ⟨P, hPm, hP0⟩
  refine ⟨P, hPm, ?_⟩
  have hv : K₁.val.toRingHom (Polynomial.eval₂ (algebraMap K K₁) x P) = 0 :=
    congrArg Subtype.val hP0
  rw [Polynomial.hom_eval₂] at hv; exact hv

private lemma algClosure_lift_over_base {K K₁ M : Type*} [Field K] [Field K₁] [Algebra K K₁]
    [Algebra.IsAlgebraic K K₁] [Field M] [IsAlgClosed M] (φ₀ : K →+* M) :
    ∃ ψ : AlgebraicClosure K₁ →+* M,
      ∀ x : K, ψ (algebraMap K₁ (AlgebraicClosure K₁) (algebraMap K K₁ x)) = φ₀ x := by
  let algM : Algebra K M := φ₀.toAlgebra
  have halg : Algebra.IsAlgebraic K (AlgebraicClosure K₁) :=
    Algebra.IsAlgebraic.trans K K₁ (AlgebraicClosure K₁)
  have htfM : @Module.IsTorsionFree K M _ _ algM.toModule := by
    let _ : Algebra K M := algM; infer_instance
  let ψ : @AlgHom K (AlgebraicClosure K₁) M _ _ _ _ algM :=
    @IsAlgClosed.lift M _ _ K _ _ (AlgebraicClosure K₁) _ _ _ algM _ htfM halg
  exact ⟨ψ.toRingHom, fun x => by
    rw [← IsScalarTower.algebraMap_apply K K₁ (AlgebraicClosure K₁)]
    exact ψ.commutes x⟩

private lemma algClosure_alg_of_alg {K K₁ : Type*} [Field K] [Field K₁] [Algebra K K₁]
    [Algebra.IsAlgebraic K K₁] :
    ∃ ψ : AlgebraicClosure K₁ →+* AlgebraicClosure K,
      ∀ x : K, ψ (algebraMap K₁ (AlgebraicClosure K₁) (algebraMap K K₁ x)) =
        algebraMap K (AlgebraicClosure K) x :=
  algClosure_lift_over_base (algebraMap K (AlgebraicClosure K))

-- Algebraic step descent: K₁ = K(θ) algebraic over K
private lemma elStep_descent_alg {K K₁ : Type*} [Field K] [Algebra ℂ K]
    [Field K₁] [Algebra ℂ K₁] [Algebra K K₁] [IsScalarTower ℂ K K₁]
    [Algebra.IsAlgebraic K K₁]
    (D_K : CDiff K) (D₁ : CDiff K₁)
    (hext : ∀ a : K, D₁.der (algebraMap K K₁ a) = algebraMap K K₁ (D_K.der a))
    (η : K)
    (h : IsELComb (D₁.algExt (AlgebraicClosure K₁))
      (algebraMap K₁ (AlgebraicClosure K₁) (algebraMap K K₁ η))) :
    IsELComb (D_K.algExt (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K) η) := by
  rcases algClosure_alg_of_alg (K := K) (K₁ := K₁) with ⟨ψ, hψ_comm⟩
  have hhalg : ∀ c : ℂ, ψ (algebraMap ℂ (AlgebraicClosure K₁) c) =
      algebraMap ℂ (AlgebraicClosure K) c := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ K₁ (AlgebraicClosure K₁),
      IsScalarTower.algebraMap_apply ℂ K K₁,
      hψ_comm, ← IsScalarTower.algebraMap_apply ℂ K (AlgebraicClosure K)]
  have hcomm : ∀ z : AlgebraicClosure K₁,
      (D_K.algExt (AlgebraicClosure K)).der (ψ z) =
        ψ ((D₁.algExt (AlgebraicClosure K₁)).der z) := by
    refine D₁.algExt_comm (D_K.algExt (AlgebraicClosure K)) ψ ?_
    intro x
    have hx := D_K.algExt_comm (D_K.algExt (AlgebraicClosure K))
      (ψ.comp (algebraMap K₁ (AlgebraicClosure K₁)))
      (fun a => by
        change (D_K.algExt _).der (ψ (algebraMap K₁ _ (algebraMap K K₁ a))) =
          ψ (algebraMap K₁ _ (algebraMap K K₁ (D_K.der a)))
        rw [hψ_comm, hψ_comm, D_K.algExt_algebraMap]) x
    have hd1 : D₁.der x = (D_K.algExt K₁).der x := by
      simpa using D_K.algExt_comm D₁ (RingHom.id K₁) (fun a => hext a) x
    simpa [hd1] using hx
  have hmap := isELComb_map ψ hhalg hcomm h
  have hη : ψ (algebraMap K₁ (AlgebraicClosure K₁) (algebraMap K K₁ η)) =
      algebraMap K (AlgebraicClosure K) η := hψ_comm η
  rwa [hη] at hmap

-- Full one-step EL descent
private lemma rawEll_algExt_isELComb {K : Type*} [Field K] [Algebra ℂ K]
    (D_K : CDiff K) (t : RawEll K)
    (hw2 : t.w ^ 2 = (1 - t.u ^ 2) * (1 - t.m • t.u ^ 2))
    (hw0 : t.w ≠ 0) (hth : t.kind = EllKind.third → 1 - t.n • t.u ^ 2 ≠ 0) :
    IsELComb (D_K.algExt (AlgebraicClosure K))
      (algebraMap K (AlgebraicClosure K) (t.val D_K)) := by
  let f : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hsm : ∀ (c : ℂ) (x : K), f (c • x) = c • f x := fun c x => by
    simp only [f, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply ℂ K (AlgebraicClosure K)]
  let tL : RawEll (AlgebraicClosure K) :=
    { d := t.d, kind := t.kind, m := t.m, n := t.n, u := f t.u, w := f t.w }
  have htL : tL.Valid := by
    refine ⟨?_, (map_ne_zero_iff f f.injective).mpr hw0, fun hk => ?_⟩
    · have h1 := congrArg f hw2
      simpa only [tL, map_pow, map_mul, map_sub, map_one, hsm] using h1
    · have h1 := (map_ne_zero_iff f f.injective).mpr (hth hk)
      simpa only [tL, map_sub, map_one, hsm, map_pow] using h1
  have hdu : f (D_K.der t.u) = (D_K.algExt (AlgebraicClosure K)).der (f t.u) :=
    (D_K.algExt_algebraMap t.u).symm
  have heq : f (t.val D_K) = tL.val (D_K.algExt (AlgebraicClosure K)) := by
    cases hk : t.kind <;>
      simp only [tL, RawEll.val, hk, hsm, map_div₀, map_mul, map_sub, map_one, map_pow, hdu]
  rw [heq]; exact isELComb_raw (D_K.algExt (AlgebraicClosure K)) htL

private lemma elStep_descent {M : Type*} [Field M] [Algebra ℂ M]
    {D_M : CDiff M} (hCM : D_M.HasCConsts)
    {K : IntermediateField ℂ M} (hK : DiffClosed D_M K)
    {θ : M} (hstep : IsELStep D_M K θ)
    (η : K)
    (h : IsELComb ((ifieldDiff D_M (ifieldAdjoin K θ)
        (diffClosed_adjoin_of_step hK hstep)).algExt (AlgebraicClosure (ifieldAdjoin K θ)))
      (algebraMap (ifieldAdjoin K θ) (AlgebraicClosure (ifieldAdjoin K θ))
        (IntermediateField.inclusion (ifield_le_adjoin K θ) η))) :
    IsELComb ((ifieldDiff D_M K hK).algExt (AlgebraicClosure K))
      (algebraMap K (AlgebraicClosure K) η) := by
  let K₁ := ifieldAdjoin K θ
  have hK₁ : DiffClosed D_M K₁ := diffClosed_adjoin_of_step hK hstep
  let D_K := ifieldDiff D_M K hK
  let D₁ := ifieldDiff D_M K₁ hK₁
  let _ : Algebra K K₁ := (IntermediateField.inclusion (ifield_le_adjoin K θ)).toAlgebra
  have _ : IsScalarTower ℂ K K₁ := IsScalarTower.of_algebraMap_eq' rfl
  have hext : ∀ a : K, D₁.der (algebraMap K K₁ a) = algebraMap K K₁ (D_K.der a) :=
    fun _ => Subtype.ext rfl
  let θ₁ : K₁ := ⟨θ, mem_ifieldAdjoin_self K θ⟩
  have hgen : IntermediateField.adjoin K ({θ₁} : Set K₁) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let E : IntermediateField ℂ M := mkIField
      { y : M | ∃ hy : y ∈ K₁, (⟨y, hy⟩ : K₁) ∈ IntermediateField.adjoin K ({θ₁} : Set K₁) }
      (fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨K₁.add_mem ha hb, add_mem ha' hb'⟩)
      ⟨K₁.zero_mem, zero_mem _⟩
      (fun ⟨ha, ha'⟩ => ⟨K₁.neg_mem ha, neg_mem ha'⟩)
      (fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨K₁.mul_mem ha hb, mul_mem ha' hb'⟩)
      ⟨K₁.one_mem, one_mem _⟩
      (fun _ ⟨ha, ha'⟩ => ⟨K₁.inv_mem ha, inv_mem ha'⟩)
      (fun c => ⟨K₁.algebraMap_mem c,
        (IntermediateField.adjoin K ({θ₁} : Set K₁)).algebraMap_mem (algebraMap ℂ K c)⟩)
    have hleE : K₁ ≤ E := IntermediateField.adjoin_le_iff.mpr fun y hy => by
      rcases hy with hyK | rfl
      · exact ⟨ifield_le_adjoin K θ hyK,
          (IntermediateField.adjoin K ({θ₁} : Set K₁)).algebraMap_mem ⟨y, hyK⟩⟩
      · exact ⟨θ₁.2, IntermediateField.subset_adjoin K _ rfl⟩
    rcases hleE x.2 with ⟨_, hx'⟩
    exact hx'
  by_cases halg : IsIntegral K θ₁
  · have _ : Algebra.IsAlgebraic K K₁ := ⟨fun x => by
      have hx : x ∈ IntermediateField.adjoin K ({θ₁} : Set K₁) := by rw [hgen]; trivial
      have _ : FiniteDimensional K (IntermediateField.adjoin K ({θ₁} : Set K₁)) :=
        IntermediateField.adjoin.finiteDimensional halg
      have hi : IsIntegral K (⟨x, hx⟩ : IntermediateField.adjoin K ({θ₁} : Set K₁)) :=
        Algebra.IsIntegral.isIntegral _
      rcases hi with ⟨P, hPm, hP0⟩
      exact isAlgebraic_iff_isIntegral.mpr ⟨P, hPm, by
        have hv := congrArg Subtype.val hP0
        change (IntermediateField.adjoin K ({θ₁} : Set K₁)).val.toRingHom
          (Polynomial.eval₂ _ _ P) = 0 at hv
        rwa [Polynomial.hom_eval₂] at hv⟩⟩
    exact elStep_descent_alg D_K D₁ hext η h
  · have htrans : ∀ P : Polynomial K, Polynomial.aeval θ₁ P = 0 → P = 0 := by
      intro P hP
      by_contra hne
      exact halg (isAlgebraic_iff_isIntegral.mp ⟨P, hne, hP⟩)
    let L := AlgebraicClosure K
    let D_L := D_K.algExt L
    have hCL : D_L.HasCConsts :=
      CDiff.algExt_hasCConsts (ifieldDiff_hasCConsts hCM _)
    have hprim_case : ∀ (β : K), D₁.der θ₁ = algebraMap K K₁ β →
        IsELComb D_L (algebraMap K L β) →
        IsELComb D_L (algebraMap K L η) := by
      intro β hdβ hβ
      have hno : ¬ ∃ a : L, D_L.der a = algebraMap K L β := by
        rintro ⟨a, ha⟩
        let F := IntermediateField.adjoin K ({a} : Set L)
        have _ : Algebra.IsAlgebraic K F := inferInstance
        rcases exists_lift_to_algClosed (E := F)
          ((algebraMap K₁ (AlgebraicClosure K₁)).comp (algebraMap K K₁)) with ⟨ιF, hιF⟩
        let aF : F := ⟨a, IntermediateField.subset_adjoin K _ rfl⟩
        have hda : (D₁.algExt (AlgebraicClosure K₁)).der (ιF aF) =
            algebraMap K₁ (AlgebraicClosure K₁) (algebraMap K K₁ β) := by
          have h1 := D_K.algExt_comm (D₁.algExt (AlgebraicClosure K₁)) ιF
            (fun x => by
              change (D₁.algExt _).der (ιF (algebraMap K F x)) =
                ιF (algebraMap K F (D_K.der x))
              rw [hιF, hιF]
              change (D₁.algExt _).der (algebraMap K₁ _ (algebraMap K K₁ x)) = _
              rw [D₁.algExt_algebraMap, hext]; rfl) aF
          have h2 := D_K.algExt_comm D_L (F.val.toRingHom)
            (fun x => D_K.algExt_algebraMap x) aF
          have h3 : (D_K.algExt F).der aF = algebraMap K F β :=
            F.val.injective (by change _ = algebraMap K L β; rw [← h2]; exact ha)
          rw [h1, h3, hιF]; rfl
        have hdiff0 : (D₁.algExt (AlgebraicClosure K₁)).der
            (algebraMap K₁ (AlgebraicClosure K₁) θ₁ - ιF aF) = 0 := by
          rw [CDiff.sub', D₁.algExt_algebraMap, hdβ, hda, sub_self]
        have hCK₁ : (D₁.algExt (AlgebraicClosure K₁)).HasCConsts :=
          CDiff.algExt_hasCConsts (ifieldDiff_hasCConsts hCM _)
        rcases hCK₁ _ hdiff0 with ⟨c, hc⟩
        have hint_a : IsIntegral K aF := Algebra.IsIntegral.isIntegral aF
        rcases hint_a with ⟨Pa, hPam, hPa0⟩
        let Pc : Polynomial K := Pa.comp (Polynomial.X - Polynomial.C (algebraMap ℂ K c))
        have hPc_m : Pc.Monic := hPam.comp (Polynomial.monic_X_sub_C _)
          (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero)
        have hPc0 : Polynomial.aeval θ₁ Pc = 0 :=
          (algebraMap K₁ (AlgebraicClosure K₁)).injective (by
            rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
            simp only [Pc, Polynomial.eval₂_comp, Polynomial.eval₂_sub, Polynomial.eval₂_X,
              Polynomial.eval₂_C, RingHom.comp_apply]
            have hsub_a : algebraMap K₁ (AlgebraicClosure K₁) θ₁ -
                algebraMap K₁ (AlgebraicClosure K₁) (algebraMap K K₁ (algebraMap ℂ K c)) =
                ιF aF := by
              rw [← IsScalarTower.algebraMap_apply ℂ K K₁,
                ← IsScalarTower.algebraMap_apply ℂ K₁ (AlgebraicClosure K₁), hc]; abel
            rw [hsub_a]
            have h1 : Polynomial.eval₂ ((algebraMap K₁ (AlgebraicClosure K₁)).comp
                (algebraMap K K₁)) (ιF aF) Pa = ιF (Polynomial.aeval aF Pa) := by
              change _ = ιF (Polynomial.eval₂ (algebraMap K F) aF Pa)
              rw [Polynomial.hom_eval₂]
              exact congrArg (fun f => Polynomial.eval₂ f (ιF aF) Pa)
                (RingHom.ext fun y => (hιF y).symm)
            have h0a : ιF (Polynomial.aeval aF Pa) = 0 := by
              rw [Polynomial.aeval_def, hPa0, map_zero]
            exact h1.trans h0a)
        exact halg ⟨Pc, hPc_m, hPc0⟩
      rcases embed_simple_trans_puiseux D_K D₁ hext θ₁ hgen htrans (Polynomial.C β)
        (by simpa using hdβ) (-1) 1 (by norm_num) (-algebraMap K L β)
        (by rw [pShiftDer_pSingle_one]; simp [pConst]; rfl) with ⟨φ, hφK, _, hφD⟩
      have hhalg : ∀ c : ℂ, φ (algebraMap ℂ (AlgebraicClosure K₁) c) =
          algebraMap ℂ (Puiseux L) c := fun c => by
        rw [IsScalarTower.algebraMap_apply ℂ K₁ (AlgebraicClosure K₁),
          IsScalarTower.algebraMap_apply ℂ K K₁, hφK,
          ← IsScalarTower.algebraMap_apply ℂ K L]; rfl
      have hmap := isELComb_map φ hhalg hφD h
      change IsELComb _ (φ (algebraMap K₁ _ (algebraMap K K₁ η))) at hmap
      rw [hφK η] at hmap
      exact pDerPrim_descent hCL hno hβ _ hmap
    cases hstep with
    | alg _ hint =>
      exact absurd (isIntegral_inclusion (ifield_le_adjoin K θ) hint) halg
    | exp α _ hdθ =>
      have hdθ₁ : D₁.der θ₁ = algebraMap K K₁ (D_K.der α) * θ₁ := Subtype.ext hdθ
      rcases embed_simple_trans_puiseux D_K D₁ hext θ₁ hgen htrans
        (Polynomial.C (D_K.der α) * Polynomial.X) (by simpa using hdθ₁)
        1 0 one_ne_zero (algebraMap K L (D_K.der α))
        (by
          rw [pShiftDer_pSingle_one]
          simp only [add_zero, Rat.cast_one, one_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_X, RingHom.comp_apply]
          change _ = pSingle 0 _ * pSingle 1 1
          rw [pSingle_mul, zero_add, mul_one]) with
        ⟨φ, hφK, _, hφD⟩
      have hhalg : ∀ c : ℂ, φ (algebraMap ℂ (AlgebraicClosure K₁) c) =
          algebraMap ℂ (Puiseux L) c := fun c => by
        rw [IsScalarTower.algebraMap_apply ℂ K₁ (AlgebraicClosure K₁),
          IsScalarTower.algebraMap_apply ℂ K K₁, hφK,
          ← IsScalarTower.algebraMap_apply ℂ K L]; rfl
      have hmap := isELComb_map φ hhalg hφD h
      change IsELComb _ (φ (algebraMap K₁ _ (algebraMap K K₁ η))) at hmap
      rw [hφK η] at hmap
      have hdα : algebraMap K L (D_K.der α) = D_L.der (algebraMap K L α) :=
        (D_K.algExt_algebraMap α).symm
      rw [show pShiftDer D_L 0 (algebraMap K L (D_K.der α)) =
        pDerExp D_L (D_L.der (algebraMap K L α)) by rw [hdα]; rfl] at hmap
      exact pDerExp_descent D_L (algebraMap K L α) _ hmap
    | log u _ hu hdθ =>
      have huK : u ≠ 0 := fun h0 => hu (congrArg Subtype.val h0)
      refine hprim_case (D_K.der u / u) (Subtype.ext hdθ) ?_
      rw [map_div₀, ← D_K.algExt_algebraMap]
      simpa using isELComb_log D_L 1 ((map_ne_zero_iff _ (algebraMap K L).injective).mpr huK)
    | ell t _ hw2 hw0 hth hdθ =>
      let β : K := t.val D_K
      have hdβ : D₁.der θ₁ = algebraMap K K₁ β := Subtype.ext (by
        change D_M.der θ = (β : M)
        rw [hdθ]; cases hk : t.kind <;> simp only [β, RawEll.val, hk] <;> rfl)
      exact hprim_case β hdβ (rawEll_algExt_isELComb D_K t (Subtype.ext hw2)
        (fun h0 => hw0 (congrArg Subtype.val h0))
        (fun hk h0 => hth hk (congrArg Subtype.val h0)))

-- Finite EL-tower over K₀ inside (M, D_M)
private inductive IsELTower {M : Type*} [Field M] [Algebra ℂ M] (D_M : CDiff M) :
    IntermediateField ℂ M → IntermediateField ℂ M → Prop
  | refl (K : IntermediateField ℂ M) : IsELTower D_M K K
  | step {K₀ K : IntermediateField ℂ M} (θ : M) :
      IsELTower D_M K₀ K → IsELStep D_M K θ → IsELTower D_M K₀ (ifieldAdjoin K θ)

private lemma isELTower_le {M : Type*} [Field M] [Algebra ℂ M] {D_M : CDiff M}
    {K₀ K : IntermediateField ℂ M} (ht : IsELTower D_M K₀ K) : K₀ ≤ K := by
  induction ht with
  | refl => exact le_rfl
  | step θ _ _ ih => exact le_trans ih (ifield_le_adjoin _ θ)

private lemma isELTower_diffClosed {M : Type*} [Field M] [Algebra ℂ M] {D_M : CDiff M}
    {K₀ K : IntermediateField ℂ M} (ht : IsELTower D_M K₀ K) (hK₀ : DiffClosed D_M K₀) :
    DiffClosed D_M K := by
  induction ht with
  | refl => exact hK₀
  | step _ _ hs ih => exact diffClosed_adjoin_of_step ih hs

-- THE SINGER-SAUNDERS-CAVINESS EL-LIOUVILLE THEOREM!
private lemma elTower_liouville {M : Type*} [Field M] [Algebra ℂ M]
    {D_M : CDiff M} (hCM : D_M.HasCConsts)
    {K₀ K : IntermediateField ℂ M} (ht : IsELTower D_M K₀ K) (hK₀ : DiffClosed D_M K₀)
    (η : K₀)
    (h : IsELComb ((ifieldDiff D_M K (isELTower_diffClosed ht hK₀)).algExt (AlgebraicClosure K))
      (algebraMap K (AlgebraicClosure K) (IntermediateField.inclusion (isELTower_le ht) η))) :
    IsELComb ((ifieldDiff D_M K₀ hK₀).algExt (AlgebraicClosure K₀))
      (algebraMap K₀ (AlgebraicClosure K₀) η) := by
  induction ht with
  | refl => exact h
  | step θ ht' hs ih =>
    exact ih (elStep_descent hCM (isELTower_diffClosed ht' hK₀) hs
      (IntermediateField.inclusion (isELTower_le ht') η) h)

end ELLiouvilleSection

section KarneyObstructionSection

-- Exact derivative descent in any algebraic extension: if D_L a = η ∈ K, then ∃ b ∈ K, D_K b = η!
private lemma exact_deriv_alg_descent {K L : Type*} [Field K] [Algebra ℂ K]
    [Field L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L] [Algebra.IsAlgebraic K L]
    (D_K : CDiff K) {η : K} {a : L}
    (ha : (D_K.algExt L).der a = algebraMap K L η) :
    ∃ b : K, D_K.der b = η := by
  have _ : CharZero K := charZero_of_algebra_C K
  have hint : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  let M : Polynomial K := minpoly K a
  have hmon : M.Monic := minpoly.monic hint
  let m : ℕ := M.natDegree
  have hm : 1 ≤ m := minpoly.natDegree_pos hint
  let Q : Polynomial K := polyMapDer D_K M + Polynomial.C η * Polynomial.derivative M
  have hQ_ev : Polynomial.aeval a Q = 0 := by
    have h0 := algDerFun_poly_eq_zero D_K hint (minpoly.aeval K a)
    change Polynomial.aeval a (polyMapDer D_K M) +
      Polynomial.aeval a (Polynomial.derivative M) * (D_K.algExt L).der a = 0 at h0
    rw [ha] at h0
    simp only [Q, map_add, map_mul, Polynomial.aeval_C]
    linear_combination h0
  have hQ_high : ∀ j, m ≤ j → Q.coeff j = 0 := by
    intro j hj
    simp only [Q, Polynomial.coeff_add, polyMapDer_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_derivative]
    have h2 : M.coeff (j + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h2, zero_mul, mul_zero, add_zero]
    rcases eq_or_lt_of_le hj with rfl | hgt
    · rw [show M.coeff m = 1 from hmon.leadingCoeff, D_K.one']
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, D_K.zero']
  have hQ0 : Q = 0 := by
    by_contra hne
    have hge : m ≤ Q.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd K a hQ_ev) hne
    exact Polynomial.leadingCoeff_ne_zero.mpr hne (hQ_high Q.natDegree hge)
  have hc : Q.coeff (m - 1) = 0 := by rw [hQ0, Polynomial.coeff_zero]
  simp only [Q, Polynomial.coeff_add, polyMapDer_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_derivative, show m - 1 + 1 = m by omega,
    show M.coeff m = 1 from hmon.leadingCoeff, one_mul] at hc
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨-(m : K)⁻¹ * M.coeff (m - 1), ?_⟩
  have hmi : D_K.der (m : K)⁻¹ = 0 := by
    rw [show (m : K)⁻¹ = (((m : ℚ)⁻¹ : ℚ) : K) by push_cast; rfl]; exact D_K.ratCast' _
  rw [D_K.mul', D_K.neg', hmi,
    neg_zero, zero_mul, zero_add]
  have h1 : D_K.der (M.coeff (m - 1)) = -(m : K) * η := by
    have hc' : D_K.der (M.coeff (m - 1)) + η * (m : K) = 0 := by
      have hcast : ((m - 1 : ℕ) : K) + 1 = (m : K) := by
        rw [← Nat.cast_add_one, show m - 1 + 1 = m by omega]
      rwa [hcast] at hc
    linear_combination hc'
  rw [h1]; field_simp [hm0]

-- No rational solution r₁ = A/B ∈ ℂ(X) to 2 r₁' P + r₁ P' = 2 X² for P = (1 - X²)(1 + k² X²), k > 0
private lemma no_poly_elliptic_second_kind {kc : ℂ} (hk0 : kc ≠ 0) (hk2_1 : 1 + kc ^ 2 ≠ 0)
    (A B : Polynomial ℂ) (hB0 : B ≠ 0) :
    let P : Polynomial ℂ :=
      (1 - Polynomial.X ^ 2) * (1 + Polynomial.C (kc ^ 2) * Polynomial.X ^ 2)
    B * (2 * Polynomial.derivative A * P + A * Polynomial.derivative P -
        2 * Polynomial.X ^ 2 * B) ≠
      2 * A * Polynomial.derivative B * P := by
  intro P heq
  let g : Polynomial ℂ := EuclideanDomain.gcd A B
  have hg0 : g ≠ 0 := fun h => hB0 (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_right A B))
  rcases EuclideanDomain.gcd_dvd_left A B with ⟨A₀, hA₀⟩
  rcases EuclideanDomain.gcd_dvd_right A B with ⟨B₀, hB₀_eq⟩
  have hB₀0 : B₀ ≠ 0 := fun h => hB0 (by rw [hB₀_eq, h, mul_zero])
  have hcop : ∀ z : ℂ, Polynomial.eval z B₀ = 0 → Polynomial.eval z A₀ ≠ 0 := by
    intro z hzB hzA
    have hdA : (Polynomial.X - Polynomial.C z) * g ∣ A := by
      rcases Polynomial.dvd_iff_isRoot.mpr hzA with ⟨U, hU⟩
      exact ⟨U, by rw [hA₀, hU]; ring⟩
    have hdB : (Polynomial.X - Polynomial.C z) * g ∣ B := by
      rcases Polynomial.dvd_iff_isRoot.mpr hzB with ⟨V, hV⟩
      exact ⟨V, by rw [hB₀_eq, hV]; ring⟩
    rcases EuclideanDomain.dvd_gcd hdA hdB with ⟨W, hW⟩
    have hW' : g = (Polynomial.X - Polynomial.C z) * g * W := hW
    have hW0 : W ≠ 0 := fun h => hg0 (by rw [hW', h, mul_zero])
    have h1 := Polynomial.natDegree_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero z) hg0) hW0
    have h2 := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hg0
    have hxz : (Polynomial.X - Polynomial.C z).natDegree = 1 := Polynomial.natDegree_X_sub_C z
    have h3 : g.natDegree = ((Polynomial.X - Polynomial.C z) * g * W).natDegree :=
      congrArg Polynomial.natDegree (show g = _ from hW)
    omega
  have heq₀ : B₀ * (2 * Polynomial.derivative A₀ * P + A₀ * Polynomial.derivative P -
        2 * Polynomial.X ^ 2 * B₀) =
      2 * A₀ * Polynomial.derivative B₀ * P := by
    have hsub : (g * B₀) * (2 * (Polynomial.derivative g * A₀ + g * Polynomial.derivative A₀) * P +
        (g * A₀) * Polynomial.derivative P - 2 * Polynomial.X ^ 2 * (g * B₀)) =
        2 * (g * A₀) * (Polynomial.derivative g * B₀ + g * Polynomial.derivative B₀) * P := by
      have hdA : Polynomial.derivative A =
          Polynomial.derivative g * A₀ + g * Polynomial.derivative A₀ := by
        conv_lhs => rw [show A = g * A₀ from hA₀]
        exact Polynomial.derivative_mul
      have hdB : Polynomial.derivative B =
          Polynomial.derivative g * B₀ + g * Polynomial.derivative B₀ := by
        conv_lhs => rw [show B = g * B₀ from hB₀_eq]
        exact Polynomial.derivative_mul
      have hB' : B = g * B₀ := hB₀_eq
      have hA' : A = g * A₀ := hA₀
      calc (g * B₀) * (2 * (Polynomial.derivative g * A₀ + g * Polynomial.derivative A₀) * P +
              (g * A₀) * Polynomial.derivative P - 2 * Polynomial.X ^ 2 * (g * B₀))
          = B * (2 * Polynomial.derivative A * P + A * Polynomial.derivative P -
              2 * Polynomial.X ^ 2 * B) := by rw [← hdA, ← hA', ← hB']
        _ = 2 * A * Polynomial.derivative B * P := heq
        _ = _ := by rw [← hdB, ← hA']
    have hmul : g ^ 2 * (B₀ * (2 * Polynomial.derivative A₀ * P + A₀ * Polynomial.derivative P -
          2 * Polynomial.X ^ 2 * B₀) - 2 * A₀ * Polynomial.derivative B₀ * P) = 0 := by
      linear_combination hsub
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hg0))
  have hP_d : Polynomial.derivative P =
      -(2 : Polynomial ℂ) * Polynomial.X * (1 + Polynomial.C (kc ^ 2) * Polynomial.X ^ 2) +
      (1 - Polynomial.X ^ 2) * (2 * Polynomial.C (kc ^ 2) * Polynomial.X) := by
    have hdx2 : Polynomial.derivative ((Polynomial.X : Polynomial ℂ) ^ 2) =
        2 * Polynomial.X := by
      rw [sq, Polynomial.derivative_mul, Polynomial.derivative_X]; ring
    have hd1 : Polynomial.derivative (1 - (Polynomial.X : Polynomial ℂ) ^ 2) =
        -2 * Polynomial.X := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, hdx2, zero_sub, neg_mul]
    have hd2 : Polynomial.derivative (1 + Polynomial.C (kc ^ 2) * Polynomial.X ^ 2) =
        2 * Polynomial.C (kc ^ 2) * Polynomial.X := by
      rw [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_C_mul,
        hdx2, zero_add]; ring
    change Polynomial.derivative ((1 - Polynomial.X ^ 2) *
      (1 + Polynomial.C (kc ^ 2) * Polynomial.X ^ 2)) = _
    rw [Polynomial.derivative_mul, hd1, hd2]
  have hP_sep :
      ∀ z : ℂ, Polynomial.eval z P = 0 → Polynomial.eval z (Polynomial.derivative P) ≠ 0 := by
    intro z hz
    simp only [P, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hz
    rw [hP_d]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub]
    rcases mul_eq_zero.mp hz with h1 | h2
    · have hz2 : z ^ 2 = 1 := (sub_eq_zero.mp h1).symm
      have hz0 : z ≠ 0 := fun h => by simp [h] at hz2
      rw [hz2, sub_self, mul_one, zero_mul, add_zero]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hz0) hk2_1
    · have hk2z : kc ^ 2 * z ^ 2 = -1 := eq_neg_of_add_eq_zero_right h2
      have hz0 : z ≠ 0 := fun h => by simp [h] at hk2z
      have hval : -2 * z * (1 + kc ^ 2 * z ^ 2) + (1 - z ^ 2) * (2 * kc ^ 2 * z) =
          2 * z * (1 + kc ^ 2) := by
        rw [hk2z]; linear_combination -2 * z * hk2z
      rw [hval]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hz0) hk2_1
  by_cases hBdeg : B₀.natDegree = 0
  · -- B₀ is a nonzero constant
    let b₀ : ℂ := B₀.coeff 0
    have hB_c : B₀ = Polynomial.C b₀ := Polynomial.eq_C_of_natDegree_eq_zero hBdeg
    have hb₀ : b₀ ≠ 0 := fun h => hB₀0 (by rw [hB_c, h, map_zero])
    let A₁ : Polynomial ℂ := Polynomial.C b₀⁻¹ * A₀
    have hpoly : 2 * Polynomial.derivative A₁ * P + A₁ * Polynomial.derivative P =
        2 * Polynomial.X ^ 2 := by
      have hsub0 := heq₀
      rw [hB_c, Polynomial.derivative_C, mul_zero, zero_mul] at hsub0
      have heq₀ := hsub0
      have h1 : 2 * Polynomial.derivative A₀ * P + A₀ * Polynomial.derivative P =
          2 * Polynomial.X ^ 2 * Polynomial.C b₀ :=
        sub_eq_zero.mp ((mul_eq_zero.mp heq₀).resolve_left
          (by rw [← hB_c]; exact hB₀0))
      simp only [A₁, Polynomial.derivative_C_mul]
      have h2 := congrArg (fun R => Polynomial.C b₀⁻¹ * R) h1
      calc 2 * (Polynomial.C b₀⁻¹ * Polynomial.derivative A₀) * P +
            Polynomial.C b₀⁻¹ * A₀ * Polynomial.derivative P
          = Polynomial.C b₀⁻¹ *
              (2 * Polynomial.derivative A₀ * P + A₀ * Polynomial.derivative P) := by ring
        _ = Polynomial.C (b₀⁻¹ * b₀) * (2 * Polynomial.X ^ 2) := by
              rw [h2, map_mul]; ring
        _ = 2 * Polynomial.X ^ 2 := by rw [inv_mul_cancel₀ hb₀, map_one, one_mul]
    by_cases hA₁ : A₁ = 0
    · simp only [hA₁, map_zero, mul_zero, zero_mul, add_zero] at hpoly
      have hc := congrArg (fun R : Polynomial ℂ => R.coeff 2) hpoly
      have hr : ((2 : Polynomial ℂ) * Polynomial.X ^ 2).coeff 2 = 2 := by
        rw [show (2 : Polynomial ℂ) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow_self, mul_one]
      rw [Polynomial.coeff_zero, hr] at hc
      exact two_ne_zero hc.symm
    · let n : ℕ := A₁.natDegree
      have hP_exp : P = 1 + Polynomial.C (kc ^ 2 - 1) * Polynomial.X ^ 2 +
          Polynomial.C (-kc ^ 2) * Polynomial.X ^ 4 := by
        simp only [P, map_sub, map_one, map_neg]; ring
      have hPd_exp : Polynomial.derivative P =
          Polynomial.C (2 * (kc ^ 2 - 1)) * Polynomial.X +
          Polynomial.C (-4 * kc ^ 2) * Polynomial.X ^ 3 := by
        rw [hP_d]; simp only [map_mul, map_sub, map_neg, map_one, map_ofNat]; ring
      have htop : (2 * Polynomial.derivative A₁ * P + A₁ * Polynomial.derivative P).coeff
          (n + 3) = -((2 * (n : ℂ) + 4) * kc ^ 2 * A₁.leadingCoeff) := by
        have hlow : ∀ (R : Polynomial ℂ) (c : ℂ) (k : ℕ),
            (∀ j, n < j → R.coeff j = 0) → k < 3 →
            (R * (Polynomial.C c * Polynomial.X ^ k)).coeff (n + 3) = 0 := by
          intro R c k hR hk
          rw [show R * (Polynomial.C c * Polynomial.X ^ k) =
            Polynomial.C c * (R * Polynomial.X ^ k) by ring,
            Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
          rw [if_pos (by omega), hR _ (by omega), mul_zero]
        have hA_hi : ∀ j, n < j → A₁.coeff j = 0 := fun j hj =>
          Polynomial.coeff_eq_zero_of_natDegree_lt hj
        have hdA_hi : ∀ j, n ≤ j → (Polynomial.derivative A₁).coeff j = 0 := fun j hj => by
          rw [Polynomial.coeff_derivative, hA_hi (j + 1) (by omega), zero_mul]
        have ht1 : (2 * Polynomial.derivative A₁ * P).coeff (n + 3) =
            -(2 * (n : ℂ) * kc ^ 2 * A₁.leadingCoeff) := by
          rw [hP_exp, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
          have hz1 : (2 * Polynomial.derivative A₁ * 1).coeff (n + 3) = 0 := by
            rw [mul_one, show (2 : Polynomial ℂ) = Polynomial.C 2 from rfl,
              Polynomial.coeff_C_mul, hdA_hi _ (by omega), mul_zero]
          have hz2 : (2 * Polynomial.derivative A₁ *
              (Polynomial.C (kc ^ 2 - 1) * Polynomial.X ^ 2)).coeff (n + 3) = 0 := by
            rw [show (2 : Polynomial ℂ) = Polynomial.C 2 from rfl, mul_assoc,
              Polynomial.coeff_C_mul,
              hlow _ _ 2 (fun j hj => hdA_hi j (by omega)) (by omega), mul_zero]
          have hz3 : (2 * Polynomial.derivative A₁ *
              (Polynomial.C (-kc ^ 2) * Polynomial.X ^ 4)).coeff (n + 3) =
              -(2 * (n : ℂ) * kc ^ 2 * A₁.leadingCoeff) := by
            by_cases hn0 : n = 0
            · rw [hn0, Polynomial.eq_C_of_natDegree_eq_zero hn0,
                Polynomial.derivative_C]
              simp
            · have h2c : (2 : Polynomial ℂ) = Polynomial.C 2 := rfl
              have hmv :
                  2 * Polynomial.derivative A₁ * (Polynomial.C (-kc ^ 2) * Polynomial.X ^ 4) =
                  Polynomial.C (-(2 * kc ^ 2)) * (Polynomial.derivative A₁ * Polynomial.X ^ 4) := by
                have hc2 : Polynomial.C (-(2 * kc ^ 2)) = -(2 * Polynomial.C (kc ^ 2)) := by
                  rw [map_neg, map_mul, map_ofNat]
                rw [hc2, map_neg]; ring
              rw [hmv, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow', if_pos (by omega),
                Polynomial.coeff_derivative]
              have hidx : n + 3 - 4 + 1 = n := by omega
              have hcast : ((n + 3 - 4 : ℕ) : ℂ) + 1 = (n : ℂ) := by
                rw [← Nat.cast_add_one, hidx]
              rw [hidx, hcast, show A₁.coeff n = A₁.leadingCoeff from rfl]; ring
          rw [hz1, hz2, hz3, zero_add, zero_add]
        have ht2 : (A₁ * Polynomial.derivative P).coeff (n + 3) =
            -(4 * kc ^ 2 * A₁.leadingCoeff) := by
          rw [hPd_exp, mul_add, Polynomial.coeff_add,
            show Polynomial.C (2 * (kc ^ 2 - 1)) * Polynomial.X =
              Polynomial.C (2 * (kc ^ 2 - 1)) * Polynomial.X ^ 1 by rw [pow_one],
            hlow A₁ _ 1 hA_hi (by omega), zero_add,
            show A₁ * (Polynomial.C (-4 * kc ^ 2) * Polynomial.X ^ 3) =
              Polynomial.C (-4 * kc ^ 2) * (A₁ * Polynomial.X ^ 3) by ring,
            Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow', if_pos (by omega),
            Nat.add_sub_cancel, show A₁.coeff n = A₁.leadingCoeff from rfl]
          ring
        rw [Polynomial.coeff_add, ht1, ht2]; ring
      have hr : ((2 : Polynomial ℂ) * Polynomial.X ^ 2).coeff (n + 3) = 0 := by
        rw [show (2 : Polynomial ℂ) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      have hc := congrArg (fun R : Polynomial ℂ => R.coeff (n + 3)) hpoly
      rw [htop, hr, neg_eq_zero] at hc
      have h2n4 : (2 * (n : ℂ) + 4) ≠ 0 := by
        exact_mod_cast (by omega : 2 * n + 4 ≠ 0)
      exact mul_ne_zero (mul_ne_zero h2n4 (pow_ne_zero 2 hk0))
        (Polynomial.leadingCoeff_ne_zero.mpr hA₁) hc
  · -- B₀ has a complex root z of multiplicity m ≥ 1
    have hBd : B₀.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hB₀0]
      exact fun h => hBdeg (WithBot.coe_injective h)
    rcases IsAlgClosed.exists_root B₀ hBd with ⟨z, hz⟩
    let m : ℕ := B₀.rootMultiplicity z
    have hm : 1 ≤ m := (Polynomial.rootMultiplicity_pos hB₀0).mpr hz
    rcases Polynomial.pow_rootMultiplicity_dvd B₀ z with ⟨B₁, hB₁⟩
    have hB₁_ev : Polynomial.eval z B₁ ≠ 0 := by
      intro h0
      rcases Polynomial.dvd_iff_isRoot.mpr h0 with ⟨U, hU⟩
      exact Polynomial.pow_rootMultiplicity_not_dvd hB₀0 z
        ⟨U, by change B₀ = (Polynomial.X - Polynomial.C z) ^ (m + 1) * U; rw [hB₁, hU]; ring⟩
    have hA₀_ev : Polynomial.eval z A₀ ≠ 0 := hcop z hz
    have hdB : Polynomial.derivative B₀ =
        (Polynomial.X - Polynomial.C z) ^ (m - 1) *
          (Polynomial.C (m : ℂ) * B₁ + (Polynomial.X - Polynomial.C z) *
            Polynomial.derivative B₁) := by
      conv_lhs => rw [hB₁]
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
        Polynomial.C_eq_natCast]
      have hpm : (Polynomial.X - Polynomial.C z) ^ m =
          (Polynomial.X - Polynomial.C z) ^ (m - 1) * (Polynomial.X - Polynomial.C z) := by
        rw [← pow_succ, show m - 1 + 1 = m by omega]
      conv_lhs => arg 2; arg 1; rw [hpm]
      ring
    by_cases hPz : Polynomial.eval z P = 0
    · rcases Polynomial.dvd_iff_isRoot.mpr hPz with ⟨Q, hPQ⟩
      have hQz : Polynomial.eval z Q ≠ 0 := by
        have hdP := hP_sep z hPz
        rw [hPQ, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul] at hdP
        simpa using hdP
      have hdP_eq : Polynomial.derivative P =
          Q + (Polynomial.X - Polynomial.C z) * Polynomial.derivative Q := by
        rw [hPQ, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul]
      have hcancel : B₁ * (2 * Polynomial.derivative A₀ * P + A₀ * Polynomial.derivative P -
            2 * Polynomial.X ^ 2 * B₀) =
          2 * A₀ * (Polynomial.C (m : ℂ) * B₁ +
            (Polynomial.X - Polynomial.C z) * Polynomial.derivative B₁) * Q := by
        have hpm : (Polynomial.X - Polynomial.C z) ^ (m - 1) * (Polynomial.X - Polynomial.C z) =
            (Polynomial.X - Polynomial.C z) ^ m := by
          rw [← pow_succ, show m - 1 + 1 = m by omega]
        have hsub := heq₀
        conv_lhs at hsub => arg 1; rw [hB₁]
        conv_rhs at hsub => rw [hdB, hPQ]
        have hmul : (Polynomial.X - Polynomial.C z) ^ m *
            (B₁ * (2 * Polynomial.derivative A₀ * P + A₀ * Polynomial.derivative P -
              2 * Polynomial.X ^ 2 * B₀) -
              2 * A₀ * (Polynomial.C (m : ℂ) * B₁ +
                (Polynomial.X - Polynomial.C z) * Polynomial.derivative B₁) * Q) = 0 := by
          linear_combination hsub + 2 * A₀ * (Polynomial.C (m : ℂ) * B₁ +
            (Polynomial.X - Polynomial.C z) * Polynomial.derivative B₁) * Q * hpm
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
          (pow_ne_zero m (Polynomial.X_sub_C_ne_zero z)))
      have hev := congrArg (Polynomial.eval z) hcancel
      have hBz : Polynomial.eval z B₀ = 0 := hz
      have hPd_z : Polynomial.eval z (Polynomial.derivative P) = Polynomial.eval z Q := by
        rw [hdP_eq]; simp
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_X, hPz, hBz, hPd_z,
        mul_zero, zero_add, sub_zero, sub_self] at hev
      have hfac : (2 * (m : ℂ) - 1) *
          (Polynomial.eval z A₀ * Polynomial.eval z B₁ * Polynomial.eval z Q) = 0 := by
        linear_combination -hev
      have h2m1 : (2 * (m : ℂ) - 1) ≠ 0 := by
        intro h0
        have h1 : (2 * m : ℕ) = 1 := by
          have : ((2 * m : ℕ) : ℂ) = (1 : ℕ) := by push_cast; linear_combination h0
          exact Nat.cast_injective this
        omega
      exact mul_ne_zero h2m1 (mul_ne_zero (mul_ne_zero hA₀_ev hB₁_ev) hQz) hfac
    · have hpm : (Polynomial.X - Polynomial.C z) ^ m =
          (Polynomial.X - Polynomial.C z) ^ (m - 1) * (Polynomial.X - Polynomial.C z) := by
        rw [← pow_succ, show m - 1 + 1 = m by omega]
      have hsub := heq₀
      conv_lhs at hsub => arg 1; rw [hB₁, hpm]
      rw [hdB] at hsub
      have hmul : (Polynomial.X - Polynomial.C z) ^ (m - 1) *
          ((Polynomial.X - Polynomial.C z) * B₁ *
            (2 * Polynomial.derivative A₀ * P + A₀ * Polynomial.derivative P -
              2 * Polynomial.X ^ 2 * B₀) -
            2 * A₀ * (Polynomial.C (m : ℂ) * B₁ +
              (Polynomial.X - Polynomial.C z) * Polynomial.derivative B₁) * P) = 0 := by
        linear_combination hsub
      have hcancel := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
        (pow_ne_zero (m - 1) (Polynomial.X_sub_C_ne_zero z)))
      have hev := congrArg (Polynomial.eval z) hcancel
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, sub_self, zero_mul,
        add_zero] at hev
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA₀_ev)
        (mul_ne_zero hm0 hB₁_ev)) hPz hev.symm

-- P(X) = (1 - X²)(1 + kc² X²) is not a square in ℂ(X) when 1 + kc² ≠ 0
private lemma not_rat_sq_elliptic {kc : ℂ} (hk2_1 : 1 + kc ^ 2 ≠ 0)
    (A B : Polynomial ℂ) (hB0 : B ≠ 0) :
    A ^ 2 ≠ B ^ 2 *
      ((1 - Polynomial.X ^ 2) * (1 + Polynomial.C (kc ^ 2) * Polynomial.X ^ 2)) := by
  intro heq
  let P : Polynomial ℂ :=
    (1 - Polynomial.X ^ 2) * (1 + Polynomial.C (kc ^ 2) * Polynomial.X ^ 2)
  have hP_fac : P = (Polynomial.X - 1) *
      (-(1 + Polynomial.X) * (1 + Polynomial.C (kc ^ 2) * Polynomial.X ^ 2)) := by
    simp only [P]; ring
  let Q : Polynomial ℂ := -(1 + Polynomial.X) * (1 + Polynomial.C (kc ^ 2) * Polynomial.X ^ 2)
  have hQ1 : Polynomial.eval (1 : ℂ) Q ≠ 0 := by
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow,
      one_pow, mul_one]
    exact mul_ne_zero (by norm_num) hk2_1
  have hQ0 : Q ≠ 0 := fun h => hQ1 (by simp [h])
  have hP0 : P ≠ 0 := by rw [hP_fac]; exact mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) hQ0
  have hA0 : A ≠ 0 :=
    fun h => mul_ne_zero (pow_ne_zero 2 hB0) hP0 (by rw [← heq, h, zero_pow two_ne_zero])
  have hP_rm : P.rootMultiplicity 1 = 1 := by
    have hQ_rm : Q.rootMultiplicity 1 = 0 :=
      Polynomial.rootMultiplicity_eq_zero hQ1
    change P.rootMultiplicity 1 = 1
    have h1C : (Polynomial.X - (1 : Polynomial ℂ)) = Polynomial.X - Polynomial.C 1 := by simp
    change P.rootMultiplicity 1 = 1
    rw [show P = (Polynomial.X - Polynomial.C 1) * Q by rw [← h1C]; exact hP_fac,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) hQ0),
      Polynomial.rootMultiplicity_X_sub_C_self, hQ_rm, add_zero]
  have hrm := congrArg (fun R : Polynomial ℂ => R.rootMultiplicity 1) heq
  change (A ^ 2).rootMultiplicity 1 = (B ^ 2 * P).rootMultiplicity 1 at hrm
  rw [sq A, sq B, Polynomial.rootMultiplicity_mul (mul_ne_zero hA0 hA0),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hB0 hB0) hP0),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hB0 hB0), hP_rm] at hrm
  omega

-- Puiseux embedding of AlgebraicClosure (ℂ(s)) at a finite point z₀ ∈ ℂ and at ∞
private lemma s_transcendental {M : Type*} [Field M] [Algebra ℂ M]
    (D_M : CDiff M) {s : M} (hds : D_M.der s = 1) :
    ∀ P : Polynomial ℂ, Polynomial.aeval s P = 0 → P = 0 := by
  have hdeg : ∀ (n : ℕ) (P : Polynomial ℂ), P.natDegree = n →
      Polynomial.aeval s P = 0 → P = 0 := by
    intro n
    induction n with
    | zero =>
      intro P hn hev
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn] at hev ⊢
      rw [Polynomial.aeval_C] at hev
      rw [(map_eq_zero_iff _ (algebraMap ℂ M).injective).mp hev, map_zero]
    | succ n ih =>
      intro P hn hev
      have hne : P ≠ 0 := fun h => by simp [h] at hn
      have hd := der_eval₂_of_comm cZeroDiff D_M (algebraMap ℂ M)
        (fun c => by rw [D_M.algMap']; simp [cZeroDiff]) P s
      change D_M.der (Polynomial.aeval s P) = _ at hd
      have hpm : polyMapDer cZeroDiff P = 0 := by ext i; rw [polyMapDer_coeff]; rfl
      rw [hev, D_M.zero', hpm, Polynomial.eval₂_zero, zero_add, hds, mul_one] at hd
      have hdP_ne : Polynomial.derivative P ≠ 0 := fun h => by
        have hc := congrArg (fun R : Polynomial ℂ => R.coeff n) h
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
        have hlc : P.coeff (n + 1) ≠ 0 := by
          rw [← hn]; exact Polynomial.leadingCoeff_ne_zero.mpr hne
        have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        exact mul_ne_zero hlc hn1 hc
      have hdP_deg : (Polynomial.derivative P).natDegree = n := by
        have hle := Polynomial.natDegree_derivative_lt (by omega : P.natDegree ≠ 0)
        have hge : n ≤ (Polynomial.derivative P).natDegree :=
          Polynomial.le_natDegree_of_ne_zero (by
            rw [Polynomial.coeff_derivative]
            have hlc : P.coeff (n + 1) ≠ 0 := by
              rw [← hn]; exact Polynomial.leadingCoeff_ne_zero.mpr hne
            exact mul_ne_zero hlc (by exact_mod_cast Nat.succ_ne_zero n))
        omega
      exact absurd (ih _ hdP_deg hd.symm) hdP_ne
  exact fun P hP => hdeg P.natDegree P rfl hP

private lemma diffClosed_adjoin_single {M : Type*} [Field M] [Algebra ℂ M]
    (D_M : CDiff M) {s : M} (hds : D_M.der s ∈ IntermediateField.adjoin ℂ ({s} : Set M)) :
    DiffClosed D_M (IntermediateField.adjoin ℂ ({s} : Set M)) := by
  let K_s := IntermediateField.adjoin ℂ ({s} : Set M)
  let S : IntermediateField ℂ M := mkIField { x ∈ K_s | D_M.der x ∈ K_s }
    (fun ha hb => ⟨K_s.add_mem ha.1 hb.1, by rw [D_M.add']; exact K_s.add_mem ha.2 hb.2⟩)
    ⟨K_s.zero_mem, by rw [D_M.zero']; exact K_s.zero_mem⟩
    (fun ha => ⟨K_s.neg_mem ha.1, by rw [D_M.neg']; exact K_s.neg_mem ha.2⟩)
    (fun ha hb => ⟨K_s.mul_mem ha.1 hb.1,
      by rw [D_M.mul']; exact K_s.add_mem (K_s.mul_mem ha.2 hb.1) (K_s.mul_mem ha.1 hb.2)⟩)
    ⟨K_s.one_mem, by rw [D_M.one']; exact K_s.zero_mem⟩
    (fun _ ha => ⟨K_s.inv_mem ha.1,
      by rw [D_M.inv']; exact K_s.div_mem (K_s.neg_mem ha.2) (pow_mem ha.1 2)⟩)
    (fun c => ⟨K_s.algebraMap_mem c, by rw [D_M.algMap']; exact K_s.zero_mem⟩)
  have hleS : K_s ≤ S := IntermediateField.adjoin_le_iff.mpr fun x hx => by
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact ⟨IntermediateField.subset_adjoin ℂ _ rfl, hds⟩
  exact fun x hx => (hleS hx).2

private lemma isIntegral_ifieldAdjoin {M : Type*} [Field M] [Algebra ℂ M]
    (K : IntermediateField ℂ M) {θ : M} (hθ : IsIntegral K θ) :
    ∀ y : ifieldAdjoin K θ, IsIntegral K (y : M) := by
  let S : IntermediateField ℂ M := mkIField { z : M | IsIntegral K z }
    IsIntegral.add isIntegral_zero IsIntegral.neg IsIntegral.mul isIntegral_one
    (fun _ hz =>
      isAlgebraic_iff_isIntegral.mp (IsAlgebraic.inv (isAlgebraic_iff_isIntegral.mpr hz)))
    (fun c => isIntegral_algebraMap (x := algebraMap ℂ K c))
  have hle : ifieldAdjoin K θ ≤ S := IntermediateField.adjoin_le_iff.mpr fun z hz => by
    rcases hz with hzK | rfl
    · exact isIntegral_algebraMap (x := (⟨z, hzK⟩ : K))
    · exact hθ
  exact fun y => hle y.2

private lemma embed_alg_over_s_puiseux {M : Type*} [Field M] [Algebra ℂ M]
    (D_M : CDiff M) {s : M} (hds : D_M.der s = 1)
    {E : IntermediateField ℂ M} (hE : DiffClosed D_M E)
    (hsE : s ∈ E)
    (halg : ∀ x : E, IsIntegral (IntermediateField.adjoin ℂ ({s} : Set M)) (x : M))
    (D_P : CDiff (Puiseux ℂ)) (s_img : Puiseux ℂ)
    (hds_img : D_P.der s_img = 1)
    (hs_trans : ∀ P : Polynomial ℂ,
      Polynomial.eval₂ (algebraMap ℂ (Puiseux ℂ)) s_img P = 0 → P = 0) :
    ∃ ψ : AlgebraicClosure E →+* Puiseux ℂ,
      (∀ c : ℂ, ψ (algebraMap ℂ (AlgebraicClosure E) c) = algebraMap ℂ (Puiseux ℂ) c) ∧
      ψ (algebraMap E (AlgebraicClosure E) ⟨s, hsE⟩) = s_img ∧
      (∀ z : AlgebraicClosure E,
        D_P.der (ψ z) = ψ (((ifieldDiff D_M E hE).algExt (AlgebraicClosure E)).der z)) := by
  let K_s := IntermediateField.adjoin ℂ ({s} : Set M)
  have hle : K_s ≤ E := IntermediateField.adjoin_le_iff.mpr fun x hx => by
    rcases Set.mem_singleton_iff.mp hx with rfl; exact hsE
  have hKs : DiffClosed D_M K_s := diffClosed_adjoin_single D_M (by rw [hds]; exact K_s.one_mem)
  let D_s := ifieldDiff D_M K_s hKs
  let D_E := ifieldDiff D_M E hE
  have htr := s_transcendental D_M hds
  let ev : Polynomial ℂ →+* Puiseux ℂ :=
    Polynomial.eval₂RingHom (algebraMap ℂ (Puiseux ℂ)) s_img
  have hrep : ∀ x : K_s, ∃ pq : Polynomial ℂ × Polynomial ℂ,
      pq.2 ≠ 0 ∧ (x : M) = Polynomial.aeval s pq.1 / Polynomial.aeval s pq.2 := by
    intro x
    rcases mem_adjoin_simple_exists_div s (x : M) x.2 with ⟨A, B, hB, hx⟩
    exact ⟨(A, B), fun (h : B = 0) => hB (by rw [h, map_zero]), hx⟩
  let φFun : K_s → Puiseux ℂ := fun x =>
    ev (Classical.choose (hrep x)).1 / ev (Classical.choose (hrep x)).2
  have hφ_eq : ∀ (x : K_s) (A B : Polynomial ℂ), B ≠ 0 →
      (x : M) = Polynomial.aeval s A / Polynomial.aeval s B → φFun x = ev A / ev B := by
    intro x A B hB hx
    set pq := Classical.choose (hrep x)
    rcases Classical.choose_spec (hrep x) with ⟨hB₀, hx₀⟩
    have hBe : Polynomial.aeval s B ≠ 0 := fun h => hB (htr B h)
    have hB₀e : Polynomial.aeval s pq.2 ≠ 0 := fun h => hB₀ (htr pq.2 h)
    have hpoly : pq.1 * B = A * pq.2 := sub_eq_zero.mp (htr _ (by
      simp only [map_sub, map_mul]
      exact sub_eq_zero.mpr ((div_eq_div_iff hB₀e hBe).mp (hx₀.symm.trans hx))))
    change ev pq.1 / ev pq.2 = ev A / ev B
    have hev_inj : ∀ R : Polynomial ℂ, ev R = 0 → R = 0 := fun R h => hs_trans R h
    rw [div_eq_div_iff (fun h => hB₀ (hev_inj pq.2 h)) (fun h => hB (hev_inj B h)),
      ← map_mul, ← map_mul, hpoly]
  let φ₀ : K_s →+* Puiseux ℂ :=
    { toFun := φFun
      map_one' := by rw [hφ_eq 1 1 1 one_ne_zero (by simp)]; simp
      map_zero' := by rw [hφ_eq 0 0 1 one_ne_zero (by simp)]; simp
      map_add' := fun x y => by
        rcases hrep x with ⟨⟨A₁, B₁⟩, hB₁, hx⟩
        rcases hrep y with ⟨⟨A₂, B₂⟩, hB₂, hy⟩
        rw [hφ_eq x A₁ B₁ hB₁ hx, hφ_eq y A₂ B₂ hB₂ hy,
          hφ_eq (x + y) (A₁ * B₂ + A₂ * B₁) (B₁ * B₂) (mul_ne_zero hB₁ hB₂)
            (by change (x : M) + (y : M) = _; rw [hx, hy,
                  div_add_div _ _ (fun h => hB₁ (htr B₁ h)) (fun h => hB₂ (htr B₂ h))];
                simp only [map_add, map_mul]; ring),
          div_add_div _ _ (fun h : ev B₁ = 0 => hB₁ (hs_trans B₁ h))
            (fun h : ev B₂ = 0 => hB₂ (hs_trans B₂ h))]
        simp only [map_add, map_mul]; ring
      map_mul' := fun x y => by
        rcases hrep x with ⟨⟨A₁, B₁⟩, hB₁, hx⟩
        rcases hrep y with ⟨⟨A₂, B₂⟩, hB₂, hy⟩
        rw [hφ_eq x A₁ B₁ hB₁ hx, hφ_eq y A₂ B₂ hB₂ hy,
          hφ_eq (x * y) (A₁ * A₂) (B₁ * B₂) (mul_ne_zero hB₁ hB₂)
            (by change (x : M) * (y : M) = _; rw [hx, hy, div_mul_div_comm]; simp),
          div_mul_div_comm]; simp }
  have hev_d : ∀ P : Polynomial ℂ, D_P.der (ev P) = ev (Polynomial.derivative P) := fun P => by
    change D_P.der (Polynomial.eval₂ (algebraMap ℂ (Puiseux ℂ)) s_img P) = _
    rw [der_eval₂_of_comm cZeroDiff D_P (algebraMap ℂ (Puiseux ℂ))
      (fun c => by rw [D_P.algMap']; simp [cZeroDiff]) P s_img,
      show polyMapDer cZeroDiff P = 0 by ext i; rw [polyMapDer_coeff]; rfl,
      Polynomial.eval₂_zero, zero_add, hds_img, mul_one]; rfl
  have hae_d : ∀ P : Polynomial ℂ, D_M.der (Polynomial.aeval s P) =
      Polynomial.aeval s (Polynomial.derivative P) := fun P => by
    rw [Polynomial.aeval_def, der_eval₂_of_comm cZeroDiff D_M (algebraMap ℂ M)
      (fun c => by rw [D_M.algMap']; simp [cZeroDiff]) P s,
      show polyMapDer cZeroDiff P = 0 by ext i; rw [polyMapDer_coeff]; rfl,
      Polynomial.eval₂_zero, zero_add, hds, mul_one, ← Polynomial.aeval_def]
  have hφ₀_comm : ∀ x : K_s, D_P.der (φ₀ x) = φ₀ (D_s.der x) := fun x => by
    rcases hrep x with ⟨⟨A, B⟩, hB, hx⟩
    change D_P.der (φFun x) = φFun (D_s.der x)
    rw [hφ_eq x A B hB hx, D_P.div', hev_d A, hev_d B,
      hφ_eq (D_s.der x) (Polynomial.derivative A * B - A * Polynomial.derivative B) (B ^ 2)
        (pow_ne_zero 2 hB)
        (by change D_M.der (x : M) = _; rw [hx, D_M.div', hae_d A, hae_d B]; simp)]
    simp
  let _ : Algebra K_s E := (IntermediateField.inclusion hle).toAlgebra
  have _ : IsScalarTower ℂ K_s E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : Algebra.IsAlgebraic K_s E := ⟨fun x =>
    isAlgebraic_iff_isIntegral.mpr (isIntegral_inclusion hle (halg x))⟩
  rcases algClosure_lift_over_base (K := K_s) (K₁ := E) φ₀ with ⟨ψ, hψ_s⟩
  refine ⟨ψ, fun c => ?_, ?_, fun z => ?_⟩
  · rw [IsScalarTower.algebraMap_apply ℂ E (AlgebraicClosure E),
      IsScalarTower.algebraMap_apply ℂ K_s E, hψ_s]
    change φFun (algebraMap ℂ K_s c) = algebraMap ℂ (Puiseux ℂ) c
    rw [hφ_eq _ (Polynomial.C c) 1 one_ne_zero (by simp)]; simp [ev]
  · let sK : K_s := ⟨s, IntermediateField.subset_adjoin ℂ _ rfl⟩
    have heq : (⟨s, hsE⟩ : E) = algebraMap K_s E sK := rfl
    rw [heq, hψ_s]
    change φFun sK = s_img
    rw [hφ_eq sK Polynomial.X 1 one_ne_zero (by simp [sK])]; simp [ev]
  · refine D_E.algExt_comm D_P ψ (fun x => ?_) z
    have hx := D_s.algExt_comm D_P (ψ.comp (algebraMap E (AlgebraicClosure E)))
      (fun a => by change D_P.der (ψ _) = ψ _; rw [hψ_s, hψ_s, hφ₀_comm]) x
    have hdE : D_E.der x = (D_s.algExt E).der x := by
      simpa using D_s.algExt_comm D_E (RingHom.id E) (fun _ => Subtype.ext rfl) x
    simpa [hdE] using hx

-- Master algebraic non-integrability theorem for Karney's geodesic area integrand!
private lemma puiseux_inf_inv_sqrt_residue {k : ℝ} (hk_c : (k : ℂ) ≠ 0) {W : Puiseux ℂ}
    (hw₂_img : W ^ 2 = 1 + ((k : ℂ) ^ 2) • (pSingle (-1) (1 : ℂ)) ^ 2) :
    (pSingle (-2) (-1 : ℂ) * ((k : ℂ) • W⁻¹)).1.coeff (-1) ≠ 0 := by
  have hsq_eq : (1 : Puiseux ℂ) + ((k : ℂ) ^ 2) • (pSingle (-1) (1 : ℂ)) ^ 2 =
      pSingle (-2) ((k : ℂ) ^ 2) + 1 := by
    rw [pSingle_pow, Algebra.smul_def]
    change 1 + pSingle 0 ((k : ℂ) ^ 2) * pSingle (((2 : ℕ) : ℚ) * (-1)) 1 = _
    rw [pSingle_mul, mul_one, show (0 : ℚ) + ((2 : ℕ) : ℚ) * (-1) = -2 by norm_num, add_comm]
  rw [hsq_eq] at hw₂_img
  have hrhs_c : (pSingle (-2) ((k : ℂ) ^ 2) + 1).1.coeff (-2) = (k : ℂ) ^ 2 := by
    change (HahnSeries.single (-2 : ℚ) ((k : ℂ) ^ 2)).coeff (-2) +
      (HahnSeries.single (0 : ℚ) (1 : ℂ)).coeff (-2) = _
    rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne (by norm_num), add_zero]
  have hrhs_ord : (pSingle (-2) ((k : ℂ) ^ 2) + 1).1.orderTop = ((-2 : ℚ) : WithTop ℚ) := by
    have hge : ((-2 : ℚ) : WithTop ℚ) ≤ (pSingle (-2) ((k : ℂ) ^ 2) + 1).1.orderTop := by
      refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_add
      have ho1 : (pSingle (-2) ((k : ℂ) ^ 2)).1.orderTop = ((-2 : ℚ) : WithTop ℚ) :=
        HahnSeries.orderTop_single (pow_ne_zero 2 hk_c)
      have ho2 : (1 : Puiseux ℂ).1.orderTop = ((0 : ℚ) : WithTop ℚ) :=
        HahnSeries.orderTop_single one_ne_zero
      rw [ho1, ho2]
      exact le_min le_rfl (WithTop.coe_le_coe.mpr (by norm_num))
    refine le_antisymm ?_ hge
    by_contra hgt
    exact pow_ne_zero 2 hk_c (hrhs_c ▸ HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_not_ge hgt))
  have hW_ord : W.1.orderTop = ((-1 : ℚ) : WithTop ℚ) := by
    rw [← hw₂_img] at hrhs_ord
    simpa [show (-2 : ℚ) / 2 = -1 by norm_num] using pOrd_sq_half hrhs_ord
  have hW1 : W.1 ≠ 0 := fun h =>
    WithTop.top_ne_coe (by rw [h, HahnSeries.orderTop_zero] at hW_ord; exact hW_ord)
  have hWo : W.1.order = -1 :=
    WithTop.coe_injective (by rw [← hahn_orderTop_of_ne hW1, hW_ord])
  let c₀ : ℂ := W.1.coeff (-1)
  have hc₀ : c₀ ≠ 0 := by change W.1.coeff (-1) ≠ 0; rw [← hWo]; exact hahn_coeff_order_ne hW1
  let U : Puiseux ℂ := pSingle 1 c₀⁻¹ * W
  have hU_ord : U.1.orderTop = 0 := by
    change (HahnSeries.single (1 : ℚ) c₀⁻¹ * W.1).orderTop = 0
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single (inv_ne_zero hc₀), hW_ord,
      ← WithTop.coe_add]; norm_num
  have hU_c0 : U.1.coeff 0 = 1 := by
    change (HahnSeries.single (1 : ℚ) c₀⁻¹ * W.1).coeff 0 = 1
    rw [show (0 : ℚ) = (-1 : ℚ) + 1 by norm_num, HahnSeries.coeff_single_mul_add]
    exact inv_mul_cancel₀ hc₀
  have hU_inv : pPosOrd (U⁻¹ - 1) := by
    have := pPosOrd_inv_sub_const hU_ord
    simpa [hU_c0] using this
  have hW_inv : W⁻¹ = pSingle 1 c₀⁻¹ * U⁻¹ := by
    have hWU : W = pSingle (-1) c₀ * U := by
      simp only [U, ← mul_assoc, pSingle_mul, mul_inv_cancel₀ hc₀]
      simp [pSingle_zero_one]
    have hU0 : U ≠ 0 := fun h => WithTop.top_ne_coe (by
      rw [h, show (0 : Puiseux ℂ).1.orderTop = ⊤ from HahnSeries.orderTop_zero] at hU_ord
      exact hU_ord)
    have hW0 : W ≠ 0 := fun h => hW1 (congrArg Subtype.val h)
    refine mul_left_cancel₀ hW0 ?_
    rw [mul_inv_cancel₀ hW0]; symm
    calc W * (pSingle 1 c₀⁻¹ * U⁻¹)
        = pSingle (-1) c₀ * U * (pSingle 1 c₀⁻¹ * U⁻¹) := by rw [hWU]
      _ = (pSingle (-1) c₀ * pSingle 1 c₀⁻¹) * (U * U⁻¹) := by ring
      _ = 1 := by
          rw [pSingle_mul, mul_inv_cancel₀ hc₀, mul_inv_cancel₀ hU0]; simp [pSingle_zero_one]
  have hprod : pSingle (-2) (-1 : ℂ) * ((k : ℂ) • W⁻¹) =
      pSingle (-1) (-(k : ℂ) * c₀⁻¹) + pSingle (-1) (-(k : ℂ) * c₀⁻¹) * (U⁻¹ - 1) := by
    rw [Algebra.smul_def, hW_inv]
    change pSingle (-2) (-1) * (pSingle 0 (k : ℂ) * (pSingle 1 c₀⁻¹ * U⁻¹)) = _
    calc pSingle (-2) (-1) * (pSingle 0 (k : ℂ) * (pSingle 1 c₀⁻¹ * U⁻¹))
        = (pSingle (-2) (-1) * pSingle 0 (k : ℂ) * pSingle 1 c₀⁻¹) * (1 + (U⁻¹ - 1)) := by ring
      _ = _ := by
          rw [pSingle_mul, pSingle_mul]
          have he : (-2 : ℚ) + 0 + 1 = -1 := by norm_num
          have hm : (-1 : ℂ) * (k : ℂ) * c₀⁻¹ = -(k : ℂ) * c₀⁻¹ := by ring
          rw [he, hm, mul_add, mul_one]
  have hrem_pos : ((-1 : ℚ) : WithTop ℚ) <
      (pSingle (-1) (-(k : ℂ) * c₀⁻¹) * (U⁻¹ - 1)).1.orderTop := by
    by_cases hr : (U⁻¹ - 1).1 = 0
    · change _ < (_ * (U⁻¹ - 1).1).orderTop; rw [hr, mul_zero, HahnSeries.orderTop_zero]
      exact WithTop.coe_lt_top _
    · have hknz : -(k : ℂ) * c₀⁻¹ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hk_c) (inv_ne_zero hc₀)
      change _ < (HahnSeries.single (-1 : ℚ) (-(k : ℂ) * c₀⁻¹) * (U⁻¹ - 1).1).orderTop
      rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single hknz, hahn_orderTop_of_ne hr,
        ← WithTop.coe_add]
      have hpo : (0 : ℚ) < (U⁻¹ - 1).1.order :=
        WithTop.coe_lt_coe.mp (by rw [← hahn_orderTop_of_ne hr]; exact hU_inv)
      exact WithTop.coe_lt_coe.mpr (by linarith)
  rw [hprod]
  change (HahnSeries.single (-1 : ℚ) (-(k : ℂ) * c₀⁻¹)).coeff (-1) +
    (pSingle (-1) (-(k : ℂ) * c₀⁻¹) * (U⁻¹ - 1)).1.coeff (-1) ≠ 0
  rw [HahnSeries.coeff_single_same, HahnSeries.coeff_eq_zero_of_lt_orderTop hrem_pos, add_zero]
  exact mul_ne_zero (neg_ne_zero.mpr hk_c) (inv_ne_zero hc₀)

private lemma puiseux_std_quad_orderTop (z₀ a b : ℂ) (hab : a + b * z₀ ^ 2 ≠ 0) :
    (pConst ℂ a + b • (pConst ℂ z₀ + pSingle 1 1) ^ 2).1.orderTop = 0 := by
  have hexp : pConst ℂ a + b • (pConst ℂ z₀ + pSingle 1 1) ^ 2 =
      pConst ℂ (a + b * z₀ ^ 2) + (pSingle 1 (2 * b * z₀) + pSingle 2 b) := by
    have hmul : (pConst ℂ a + b • (pConst ℂ z₀ + pSingle 1 1) ^ 2) =
        pSingle 0 a + pSingle 0 b * pSingle 0 z₀ * pSingle 0 z₀ +
        (pSingle 0 b * pSingle 0 z₀ * pSingle 1 1 + pSingle 0 b * pSingle 0 z₀ * pSingle 1 1) +
        pSingle 0 b * pSingle 1 1 * pSingle 1 1 := by
      rw [Algebra.smul_def]
      change pSingle 0 a + pSingle 0 b * (pSingle 0 z₀ + pSingle 1 1) ^ 2 = _; ring
    apply Subtype.ext; ext q
    rw [hmul]; simp only [pSingle_mul]
    change (HahnSeries.single (0 : ℚ) a).coeff q +
        (HahnSeries.single ((0 : ℚ) + 0 + 0) (b * z₀ * z₀)).coeff q +
        ((HahnSeries.single ((0 : ℚ) + 0 + 1) (b * z₀ * 1)).coeff q +
          (HahnSeries.single ((0 : ℚ) + 0 + 1) (b * z₀ * 1)).coeff q) +
        (HahnSeries.single ((0 : ℚ) + 1 + 1) (b * 1 * 1)).coeff q =
      (HahnSeries.single (0 : ℚ) (a + b * z₀ ^ 2)).coeff q +
        ((HahnSeries.single (1 : ℚ) (2 * b * z₀)).coeff q +
          (HahnSeries.single (2 : ℚ) b).coeff q)
    norm_num
    by_cases h0 : q = 0
    · subst h0; simp; ring
    · by_cases h1 : q = 1
      · subst h1; simp; ring
      · by_cases h2 : q = 2
        · subst h2; simp
        · simp [HahnSeries.coeff_single_of_ne h0, HahnSeries.coeff_single_of_ne h1,
            HahnSeries.coeff_single_of_ne h2]
  rw [hexp]
  have hge : (0 : WithTop ℚ) ≤
      (pConst ℂ (a + b * z₀ ^ 2) + (pSingle 1 (2 * b * z₀) + pSingle 2 b)).1.orderTop :=
    (pOrd_nonneg_iff _).mpr fun q hq => by
      rw [Subfield.coe_add, Subfield.coe_add,
        HahnSeries.coeff_add, HahnSeries.coeff_add]
      change (HahnSeries.single (0 : ℚ) _).coeff q +
        ((HahnSeries.single (1 : ℚ) _).coeff q + (HahnSeries.single (2 : ℚ) _).coeff q) = 0
      rw [HahnSeries.coeff_single_of_ne hq.ne,
        HahnSeries.coeff_single_of_ne (by linarith),
        HahnSeries.coeff_single_of_ne (by linarith), add_zero, add_zero]
  refine le_antisymm ?_ hge
  by_contra hgt
  have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_not_ge hgt)
  rw [Subfield.coe_add, Subfield.coe_add,
    HahnSeries.coeff_add, HahnSeries.coeff_add] at hc0
  change (HahnSeries.single (0 : ℚ) (a + b * z₀ ^ 2)).coeff 0 +
    ((HahnSeries.single (1 : ℚ) (2 * b * z₀)).coeff 0 +
      (HahnSeries.single (2 : ℚ) b).coeff 0) = 0 at hc0
  simp [HahnSeries.coeff_single_of_ne] at hc0
  exact hab hc0

private lemma puiseux_std_den_orderTop {e' k z₀ : ℂ} (he_c : e' ≠ 0) (hk_c : k ≠ 0)
    (hkz : k * z₀ = e') :
    (algebraMap ℂ (Puiseux ℂ) (e' ^ 2) -
      (k ^ 2) • (pConst ℂ z₀ + pSingle 1 1) ^ 2).1.orderTop = ((1 : ℚ) : WithTop ℚ) := by
  have hez : e' ^ 2 = k ^ 2 * z₀ ^ 2 := by rw [← hkz]; ring
  have hexp : algebraMap ℂ (Puiseux ℂ) (e' ^ 2) -
      (k ^ 2) • (pConst ℂ z₀ + pSingle 1 1) ^ 2 =
      pSingle 1 (-2 * k * e') + pSingle 2 (-k ^ 2) := by
    have hmul : (k ^ 2) • (pConst ℂ z₀ + pSingle 1 1) ^ 2 =
        pSingle 0 (k ^ 2) * pSingle 0 z₀ * pSingle 0 z₀ +
        (pSingle 0 (k ^ 2) * pSingle 0 z₀ * pSingle 1 1 +
          pSingle 0 (k ^ 2) * pSingle 0 z₀ * pSingle 1 1) +
        pSingle 0 (k ^ 2) * pSingle 1 1 * pSingle 1 1 := by
      rw [Algebra.smul_def]
      change pSingle 0 (k ^ 2) * (pSingle 0 z₀ + pSingle 1 1) ^ 2 = _; ring
    apply Subtype.ext; ext q
    rw [hmul, hez]; simp only [pSingle_mul]
    rw [Subfield.coe_sub, Subfield.coe_add, Subfield.coe_add,
      Subfield.coe_add, Subfield.coe_add,
      HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_add,
      HahnSeries.coeff_add, HahnSeries.coeff_add]
    change (HahnSeries.single (0 : ℚ) (k ^ 2 * z₀ ^ 2)).coeff q -
      ((HahnSeries.single ((0 : ℚ) + 0 + 0) (k ^ 2 * z₀ * z₀)).coeff q +
        ((HahnSeries.single ((0 : ℚ) + 0 + 1) (k ^ 2 * z₀ * 1)).coeff q +
          (HahnSeries.single ((0 : ℚ) + 0 + 1) (k ^ 2 * z₀ * 1)).coeff q) +
        (HahnSeries.single ((0 : ℚ) + 1 + 1) (k ^ 2 * 1 * 1)).coeff q) =
      (HahnSeries.single (1 : ℚ) (-2 * k * e')).coeff q +
        (HahnSeries.single (2 : ℚ) (-k ^ 2)).coeff q
    norm_num
    by_cases hq0 : q = 0
    · subst hq0; simp; ring
    · by_cases hq1 : q = 1
      · subst hq1; simp; rw [show k ^ 2 * z₀ = k * (k * z₀) by ring, hkz]; ring
      · by_cases hq2 : q = 2
        · subst hq2; simp
        · simp [HahnSeries.coeff_single_of_ne hq0, HahnSeries.coeff_single_of_ne hq1,
            HahnSeries.coeff_single_of_ne hq2]
  rw [hexp]
  have hc1_ne : -2 * k * e' ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hk_c) he_c
  have hge : ((1 : ℚ) : WithTop ℚ) ≤
      (pSingle 1 (-2 * k * e') + pSingle 2 (-k ^ 2)).1.orderTop := by
    refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_add
    have ho1 : (pSingle 1 (-2 * k * e')).1.orderTop = ((1 : ℚ) : WithTop ℚ) :=
      HahnSeries.orderTop_single hc1_ne
    have ho2 : (pSingle 2 (-k ^ 2)).1.orderTop = ((2 : ℚ) : WithTop ℚ) :=
      HahnSeries.orderTop_single (neg_ne_zero.mpr (pow_ne_zero 2 hk_c))
    rw [ho1, ho2]
    exact le_min le_rfl (WithTop.coe_le_coe.mpr (by norm_num))
  refine le_antisymm ?_ hge
  by_contra hgt
  have hc1 := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_not_ge hgt)
  rw [Subfield.coe_add, HahnSeries.coeff_add] at hc1
  change (HahnSeries.single (1 : ℚ) (-2 * k * e')).coeff 1 +
    (HahnSeries.single (2 : ℚ) (-k ^ 2)).coeff 1 = 0 at hc1
  simp [HahnSeries.coeff_single_of_ne] at hc1
  exact hc1.elim hk_c he_c

private lemma pOrd_div_neg_one {x d w : Puiseux ℂ} {c : ℂ} (hc : c ≠ 0)
    (hx : x.1.orderTop = 0) (hd : d.1.orderTop = ((1 : ℚ) : WithTop ℚ)) (hw : w.1.orderTop = 0) :
    (x / (c • d * w)).1.orderTop = ((-1 : ℚ) : WithTop ℚ) := by
  have hcd : (c • d).1.orderTop = ((1 : ℚ) : WithTop ℚ) := by
    change (HahnSeries.single (0 : ℚ) c * d.1).orderTop = _
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single hc, hd, ← WithTop.coe_add, zero_add]
  have hden : (c • d * w).1.orderTop = ((1 : ℚ) : WithTop ℚ) := by
    change ((c • d).1 * w.1).orderTop = _
    rw [HahnSeries.orderTop_mul, hcd, hw]
    change ((1 : ℚ) : WithTop ℚ) + ((0 : ℚ) : WithTop ℚ) = _
    rw [← WithTop.coe_add, add_zero]
  have hinv : ((c • d * w)⁻¹).1.orderTop = ((-1 : ℚ) : WithTop ℚ) := by
    have hne : c • d * w ≠ 0 := fun h => WithTop.top_ne_coe (by
      rw [h, show (0 : Puiseux ℂ).1.orderTop = ⊤ from HahnSeries.orderTop_zero] at hden
      exact hden)
    have hmul : ((c • d * w) * (c • d * w)⁻¹).1.orderTop = ((0 : ℚ) : WithTop ℚ) := by
      rw [mul_inv_cancel₀ hne]; exact HahnSeries.orderTop_single one_ne_zero
    change ((c • d * w).1 * ((c • d * w)⁻¹).1).orderTop = _ at hmul
    rw [HahnSeries.orderTop_mul, hden] at hmul
    have hne' : ((c • d * w)⁻¹).1 ≠ 0 := fun h => WithTop.top_ne_coe (by
      rw [h, HahnSeries.orderTop_zero] at hmul; exact hmul)
    rw [hahn_orderTop_of_ne hne', ← WithTop.coe_add] at hmul
    rw [hahn_orderTop_of_ne hne']
    exact WithTop.coe_eq_coe.mpr (by linarith [WithTop.coe_injective hmul])
  rw [div_eq_mul_inv]
  change (x.1 * ((c • d * w)⁻¹).1).orderTop = _
  rw [HahnSeries.orderTop_mul, hx, hinv]
  change ((0 : ℚ) : WithTop ℚ) + ((-1 : ℚ) : WithTop ℚ) = _
  rw [← WithTop.coe_add, zero_add]

private lemma pOrd_inf_eq_f {W₁ W₂ : Puiseux ℂ} {c3 : ℂ} (hc3 : c3 ≠ 0)
    (hw₁_o : W₁.1.orderTop = ((-1 : ℚ) : WithTop ℚ))
    (hw₂_o : W₂.1.orderTop = ((-1 : ℚ) : WithTop ℚ)) :
    (0 : WithTop ℚ) ≤ (pSingle (-2) (-1 : ℂ) * (c3 • (W₂ * (W₁ ^ 3)⁻¹))).1.orderTop := by
  have hW₁3_o : (W₁ ^ 3).1.orderTop = ((-3 : ℚ) : WithTop ℚ) := by
    rw [pow_three]
    change (W₁.1 * (W₁.1 * W₁.1)).orderTop = _
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hw₁_o, ← WithTop.coe_add,
      ← WithTop.coe_add]; norm_num
  have hW₁3_ne : W₁ ^ 3 ≠ 0 := fun h => WithTop.top_ne_coe (by
    rw [h, show (0 : Puiseux ℂ).1.orderTop = ⊤ from HahnSeries.orderTop_zero] at hW₁3_o
    exact hW₁3_o)
  have hW₁3_ord : (W₁ ^ 3).1.order = -3 :=
    WithTop.coe_injective (by
      rw [← hahn_orderTop_of_ne (fun h => hW₁3_ne (Subtype.ext h)), hW₁3_o])
  have hinv_o : ((W₁ ^ 3)⁻¹).1.orderTop = ((3 : ℚ) : WithTop ℚ) := by
    rw [pOrd_inv hW₁3_ne, hW₁3_ord]; norm_num
  have h1 : (W₂ * (W₁ ^ 3)⁻¹).1.orderTop = ((2 : ℚ) : WithTop ℚ) := by
    change (W₂.1 * ((W₁ ^ 3)⁻¹).1).orderTop = _
    rw [HahnSeries.orderTop_mul, hw₂_o, hinv_o, ← WithTop.coe_add]; norm_num
  have h2 : (c3 • (W₂ * (W₁ ^ 3)⁻¹)).1.orderTop = ((2 : ℚ) : WithTop ℚ) := by
    change (HahnSeries.single (0 : ℚ) c3 * (W₂ * (W₁ ^ 3)⁻¹).1).orderTop = _
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single hc3, h1, ← WithTop.coe_add]; norm_num
  change (0 : WithTop ℚ) ≤
    (HahnSeries.single (-2 : ℚ) (-1 : ℂ) * (c3 • (W₂ * (W₁ ^ 3)⁻¹)).1).orderTop
  rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single (by norm_num), h2, ← WithTop.coe_add]
  exact le_of_eq (by norm_num)

private lemma no_exact_s_sq_div_w {M : Type*} [Field M] [Algebra ℂ M] (D_M : CDiff M)
    {kc : ℂ} (hk0 : kc ≠ 0) (hk2_1 : 1 + kc ^ 2 ≠ 0) {s w : M}
    (hds : D_M.der s = 1) (htr : ∀ P : Polynomial ℂ, Polynomial.aeval s P = 0 → P = 0)
    (hw_ne : w ≠ 0) (hw_sq : w ^ 2 = (1 - s ^ 2) * (1 + (kc ^ 2) • s ^ 2))
    {b : M} (hb_mem : b ∈ ifieldAdjoin (IntermediateField.adjoin ℂ ({s} : Set M)) w)
    (hdb : D_M.der b = s ^ 2 / w) : False := by
  have _ : CharZero M := charZero_of_algebra_C M
  have h2M : (2 : M) ≠ 0 := two_ne_zero
  let E_s := IntermediateField.adjoin ℂ ({s} : Set M)
  have hs_Es : s ∈ E_s := IntermediateField.subset_adjoin ℂ _ rfl
  have hEs : DiffClosed D_M E_s := diffClosed_adjoin_single D_M (by rw [hds]; exact E_s.one_mem)
  let pm : M := (1 - s ^ 2) * (1 + (kc ^ 2) • s ^ 2)
  have hpm_Es : pm ∈ E_s := E_s.mul_mem
    (E_s.sub_mem E_s.one_mem (pow_mem hs_Es 2))
    (E_s.add_mem E_s.one_mem (Subalgebra.smul_mem E_s.toSubalgebra (pow_mem hs_Es 2) _))
  let E_w := ifieldAdjoin E_s w
  let P : Polynomial ℂ :=
    (1 - Polynomial.X ^ 2) * (1 + Polynomial.C (kc ^ 2) * Polynomial.X ^ 2)
  have hpm_ae : pm = Polynomial.aeval s P := by
    simp only [P, pm, Algebra.smul_def, map_mul, map_sub, map_add, map_one, map_pow,
      Polynomial.aeval_X, Polynomial.aeval_C]
  have hw_not_Es : w ∉ E_s := fun hwEs => by
    rcases mem_adjoin_simple_exists_div s w hwEs with ⟨A, B, hBe, hAB⟩
    have hB0 : B ≠ 0 := fun h => hBe (by simp [h])
    have hpoly0 : Polynomial.aeval s (A ^ 2 - B ^ 2 * P) = 0 := by
      simp only [map_sub, map_mul, map_pow, ← hpm_ae]
      have hws : w ^ 2 = pm := hw_sq
      rw [← hws, hAB]; field_simp [hBe]; ring
    exact not_rat_sq_elliptic hk2_1 A B hB0 (sub_eq_zero.mp (htr _ hpoly0))
  have hquad_rep : ∀ z ∈ E_w, ∃ r₀ r₁ : E_s, z = (r₀ : M) + (r₁ : M) * w := by
    let S : IntermediateField ℂ M := mkIField
      { z : M | ∃ r₀ r₁ : E_s, z = (r₀ : M) + (r₁ : M) * w }
      (fun ⟨a₀, a₁, ha⟩ ⟨b₀, b₁, hb⟩ =>
        ⟨a₀ + b₀, a₁ + b₁, by
          change _ = ((a₀ : M) + b₀) + ((a₁ : M) + b₁) * w; rw [ha, hb]; ring⟩)
      ⟨0, 0, by simp⟩
      (fun ⟨a₀, a₁, ha⟩ =>
        ⟨-a₀, -a₁, by change _ = -(a₀ : M) + -(a₁ : M) * w; rw [ha]; ring⟩)
      (fun ⟨a₀, a₁, ha⟩ ⟨b₀, b₁, hb⟩ =>
        ⟨a₀ * b₀ + a₁ * b₁ * ⟨pm, hpm_Es⟩, a₀ * b₁ + a₁ * b₀, by
          change _ = ((a₀ : M) * b₀ + (a₁ : M) * b₁ * pm) + ((a₀ : M) * b₁ + (a₁ : M) * b₀) * w
          rw [ha, hb]; have hws : w ^ 2 = pm := hw_sq; rw [← hws]; ring⟩)
      ⟨1, 0, by simp⟩
      (fun z ⟨a₀, a₁, ha⟩ => by
        by_cases ha₁ : (a₁ : M) = 0
        · exact ⟨a₀⁻¹, 0, by simp [ha, ha₁]⟩
        · let N : E_s := a₀ ^ 2 - a₁ ^ 2 * ⟨pm, hpm_Es⟩
          have hN : (N : M) ≠ 0 := fun hN0 => by
            have hdiff : ((a₀ : M) + (a₁ : M) * w) * ((a₀ : M) - (a₁ : M) * w) = 0 := by
              have hws : w ^ 2 = pm := hw_sq
              calc ((a₀ : M) + (a₁ : M) * w) * ((a₀ : M) - (a₁ : M) * w)
                  = (a₀ : M) ^ 2 - (a₁ : M) ^ 2 * w ^ 2 := by ring
                _ = (N : M) := by rw [hws]; rfl
                _ = 0 := hN0
            rcases mul_eq_zero.mp hdiff with hp | hm
            · exact hw_not_Es (by
                rw [(eq_div_iff ha₁).mpr (show w * (a₁ : M) = -(a₀ : M) by linear_combination hp)]
                exact E_s.div_mem (E_s.neg_mem a₀.2) a₁.2)
            · exact hw_not_Es (by
                rw [(eq_div_iff ha₁).mpr (show w * (a₁ : M) = (a₀ : M) by linear_combination -hm)]
                exact E_s.div_mem a₀.2 a₁.2)
          refine ⟨a₀ / N, -a₁ / N, inv_eq_of_mul_eq_one_right ?_⟩
          change z * ((a₀ : M) / (N : M) + -(a₁ : M) / (N : M) * w) = 1
          have hws : w ^ 2 = pm := hw_sq
          rw [ha]; field_simp [hN]
          change _ = (a₀ : M) ^ 2 - (a₁ : M) ^ 2 * pm
          rw [← hws]; ring)
      (fun c => ⟨algebraMap ℂ E_s c, 0, by simp⟩)
    have hleS : E_w ≤ S := IntermediateField.adjoin_le_iff.mpr fun z hz => by
      rcases hz with hzEs | rfl
      · exact ⟨⟨z, hzEs⟩, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    exact fun z hz => hleS hz
  rcases hquad_rep b hb_mem with ⟨r₀, r₁, hbr⟩
  have hdw : D_M.der w = D_M.der pm / (2 * w) := by
    have h := congrArg D_M.der hw_sq
    rw [D_M.pow'] at h
    simp only [Nat.cast_ofNat] at h
    rw [eq_div_iff (mul_ne_zero h2M hw_ne)]
    have h1 : (2 : M) * w ^ (2 - 1) * D_M.der w = D_M.der pm := h
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h1
    linear_combination h1
  have hr₀_eq : D_M.der (r₀ : M) = 0 := by
    by_contra hne
    have hlin : D_M.der (r₀ : M) * (2 * w) =
        2 * s ^ 2 - (2 * D_M.der (r₁ : M) * pm + (r₁ : M) * D_M.der pm) := by
      have hd := hdb
      rw [hbr, D_M.add', D_M.mul', hdw] at hd
      have hws : w ^ 2 = pm := hw_sq
      field_simp [hw_ne, h2M] at hd
      rw [hws] at hd; linear_combination hd
    have hw_eq : w = (2 * s ^ 2 - (2 * D_M.der (r₁ : M) * pm + (r₁ : M) * D_M.der pm)) /
        (2 * D_M.der (r₀ : M)) :=
      (eq_div_iff (mul_ne_zero h2M hne)).mpr (by linear_combination hlin)
    have hnum : 2 * s ^ 2 - (2 * D_M.der (r₁ : M) * pm + (r₁ : M) * D_M.der pm) ∈ E_s :=
      E_s.sub_mem (E_s.mul_mem (ofNat_mem E_s 2) (pow_mem hs_Es 2))
        (E_s.add_mem (E_s.mul_mem (E_s.mul_mem (ofNat_mem E_s 2) (hEs _ r₁.2)) hpm_Es)
          (E_s.mul_mem r₁.2 (hEs _ hpm_Es)))
    exact hw_not_Es (hw_eq ▸ E_s.div_mem hnum (E_s.mul_mem (ofNat_mem E_s 2) (hEs _ r₀.2)))
  have hr₁_ode : 2 * D_M.der (r₁ : M) * pm + (r₁ : M) * D_M.der pm = 2 * s ^ 2 := by
    have hd := hdb
    rw [hbr, D_M.add', hr₀_eq, zero_add, D_M.mul', hdw] at hd
    have hws : w ^ 2 = pm := hw_sq
    field_simp [hw_ne, h2M] at hd
    rw [hws] at hd; linear_combination hd
  have haev_der : ∀ Q : Polynomial ℂ, D_M.der (Polynomial.aeval s Q) =
      Polynomial.aeval s (Polynomial.derivative Q) := fun Q => by
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq => simp only [map_add, D_M.add', ihp, ihq]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
        D_M.mul', D_M.algMap', zero_mul, zero_add]
      cases n with
      | zero => simp [D_M.one']
      | succ n =>
        rw [D_M.pow', hds, mul_one, add_tsub_cancel_right, map_mul, map_natCast, mul_assoc]
  rcases mem_adjoin_simple_exists_div s (r₁ : M) r₁.2 with ⟨A, B, hBe, hAB⟩
  have hB0 : B ≠ 0 := fun h => hBe (by simp [h])
  have hdr₁ : D_M.der (r₁ : M) =
      (Polynomial.aeval s (Polynomial.derivative A) * Polynomial.aeval s B -
        Polynomial.aeval s A * Polynomial.aeval s (Polynomial.derivative B)) /
        (Polynomial.aeval s B) ^ 2 := by
    rw [hAB, D_M.div', haev_der, haev_der]
  have hdpm : D_M.der pm = Polynomial.aeval s (Polynomial.derivative P) := by
    rw [hpm_ae, haev_der]
  have hpoly : Polynomial.aeval s
      (B * (2 * Polynomial.derivative A * P + A * Polynomial.derivative P -
        2 * Polynomial.X ^ 2 * B) - 2 * A * Polynomial.derivative B * P) = 0 := by
    have hode := hr₁_ode
    rw [hdr₁, hAB, hdpm, hpm_ae] at hode
    field_simp [hBe] at hode
    simp only [map_sub, map_add, map_mul, map_ofNat, map_pow, Polynomial.aeval_X]
    linear_combination hode
  exact no_poly_elliptic_second_kind hk0 hk2_1 A B hB0 (sub_eq_zero.mp (htr _ hpoly))

private lemma pOrd_sqrt_inf {W : Puiseux ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : W ^ 2 = 1 - c • (pSingle (-1) (1 : ℂ)) ^ 2) :
    W.1.orderTop = ((-1 : ℚ) : WithTop ℚ) := by
  have hu : (pSingle (-1) (1 : ℂ)).1.orderTop < 0 := by
    change (HahnSeries.single (-1 : ℚ) (1 : ℂ)).orderTop < 0
    rw [HahnSeries.orderTop_single one_ne_zero]
    exact WithTop.coe_lt_zero.mpr (by norm_num)
  have ho := (pOrd_one_sub_cu_sq_neg (L := ℂ) hc hu).1
  have h1ne : (pSingle (-1) (1 : ℂ)).1 ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have ho1 : (pSingle (-1) (1 : ℂ)).1.order = -1 :=
    WithTop.coe_injective (by
      rw [← hahn_orderTop_of_ne h1ne]
      exact HahnSeries.orderTop_single one_ne_zero)
  rw [ho1, ← h] at ho
  simpa [show (2 * (-1 : ℚ)) / 2 = -1 by norm_num] using pOrd_sq_half ho

private lemma descend_exact_E0_to_Ew {M : Type*} [Field M] [Algebra ℂ M] (D_M : CDiff M)
    {s w₁ w₂ : M} {kc : ℂ} (hk0 : kc ≠ 0) (hk2_1 : 1 + kc ^ 2 ≠ 0)
    (hds : D_M.der s = 1) (htr : ∀ P : Polynomial ℂ, Polynomial.aeval s P = 0 → P = 0)
    (hw₁_sq : w₁ ^ 2 = 1 - s ^ 2) (hw₁_ne : w₁ ≠ 0)
    (hw₂_sq : w₂ ^ 2 = 1 + (kc ^ 2) • s ^ 2) (hw₂_ne : w₂ ≠ 0)
    {E₀ : IntermediateField ℂ M} (hE₀ : DiffClosed D_M E₀)
    (halg_E₀ : ∀ x : E₀, IsIntegral (IntermediateField.adjoin ℂ ({s} : Set M)) (x : M))
    (hs_E₀ : s ∈ E₀) (hw₁_E₀ : w₁ ∈ E₀) (hw₂_E₀ : w₂ ∈ E₀)
    {b₀ : E₀} (hdb₀ : D_M.der (b₀ : M) = s ^ 2 / (w₁ * w₂)) : False := by
  let E_s := IntermediateField.adjoin ℂ ({s} : Set M)
  have hs_Es : s ∈ E_s := IntermediateField.subset_adjoin ℂ _ rfl
  have hEs : DiffClosed D_M E_s := diffClosed_adjoin_single D_M (by rw [hds]; exact E_s.one_mem)
  let w : M := w₁ * w₂
  have hw_ne : w ≠ 0 := mul_ne_zero hw₁_ne hw₂_ne
  let pm : M := (1 - s ^ 2) * (1 + (kc ^ 2) • s ^ 2)
  have hw_sq : w ^ 2 = pm := by simp only [w, pm, mul_pow, hw₁_sq, hw₂_sq]
  have hpm_Es : pm ∈ E_s := E_s.mul_mem
    (E_s.sub_mem E_s.one_mem (pow_mem hs_Es 2))
    (E_s.add_mem E_s.one_mem (Subalgebra.smul_mem E_s.toSubalgebra (pow_mem hs_Es 2) _))
  let E_w := ifieldAdjoin E_s w
  have hw_int : IsIntegral E_s w :=
    ⟨Polynomial.X ^ 2 - Polynomial.C ⟨pm, hpm_Es⟩,
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, by simp [hw_sq]⟩
  have hEw : DiffClosed D_M E_w := diffClosed_adjoin_of_step hEs (IsELStep.alg w hw_int)
  have hEw_le : E_w ≤ E₀ := IntermediateField.adjoin_le_iff.mpr fun x hx => by
    rcases hx with hxEs | rfl
    · exact (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hs_E₀)) hxEs
    · exact E₀.mul_mem hw₁_E₀ hw₂_E₀
  let D_w := ifieldDiff D_M E_w hEw
  let D₀ := ifieldDiff D_M E₀ hE₀
  let _ : Algebra E_w E₀ := (IntermediateField.inclusion hEw_le).toAlgebra
  have _ : IsScalarTower ℂ E_w E₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : Algebra.IsAlgebraic E_w E₀ := ⟨fun x => by
    rcases halg_E₀ x with ⟨P, hPm, hP0⟩
    let inc : E_s →+* E_w := IntermediateField.inclusion (ifield_le_adjoin E_s w)
    refine isAlgebraic_iff_isIntegral.mpr ⟨P.map inc, hPm.map inc, Subtype.ext ?_⟩
    change E₀.val.toRingHom (Polynomial.eval₂ (algebraMap E_w E₀) x (P.map inc)) = 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]; exact hP0⟩
  let η_w : E_w := ⟨s ^ 2 / w, E_w.div_mem
    (pow_mem (ifield_le_adjoin E_s w hs_Es) 2) (mem_ifieldAdjoin_self E_s w)⟩
  have hdb₀' : (D_w.algExt E₀).der b₀ = algebraMap E_w E₀ η_w := by
    have heq : D₀.der b₀ = (D_w.algExt E₀).der b₀ :=
      D_w.algExt_comm D₀ (RingHom.id E₀) (fun _ => Subtype.ext rfl) b₀
    rw [← heq]; exact Subtype.ext hdb₀
  rcases exact_deriv_alg_descent D_w hdb₀' with ⟨b, hb⟩
  exact no_exact_s_sq_div_w D_M hk0 hk2_1 hds htr hw_ne hw_sq b.2 (congrArg Subtype.val hb)

private lemma karney_eq_sub_deriv {M : Type*} [Field M] [Algebra ℂ M] (D_M : CDiff M)
    {kc : ℂ} (hk_c : kc ≠ 0) {s w₁ w₂ : M}
    (hds : D_M.der s = 1) (hw₁_sq : w₁ ^ 2 = 1 - s ^ 2) (hw₁_ne : w₁ ≠ 0)
    (hw₂_sq : w₂ ^ 2 = 1 + (kc ^ 2) • s ^ 2) (hw₂_ne : w₂ ≠ 0) :
    D_M.der (s * w₂ / ((2 * kc ^ 3) • w₁)) =
      w₂ / ((2 * kc) • (algebraMap ℂ M (kc ^ 2) - (kc ^ 2) • s ^ 2) * w₁) +
        s ^ 2 / ((2 * kc) • (w₁ * w₂)) := by
  have _ : CharZero M := charZero_of_algebra_C M
  have h2M : (2 : M) ≠ 0 := two_ne_zero
  have hdw₁ : D_M.der w₁ = -s / w₁ := by
    have h := congrArg D_M.der hw₁_sq
    rw [D_M.pow', D_M.sub', D_M.one', D_M.pow', hds] at h
    simp only [Nat.cast_ofNat, zero_sub, mul_one] at h
    rw [eq_div_iff hw₁_ne]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : M) * (D_M.der w₁ * w₁ - -s) = 0 by
      linear_combination h)).resolve_left h2M)
  have hdw₂ : D_M.der w₂ = (kc ^ 2) • s / w₂ := by
    have h := congrArg D_M.der hw₂_sq
    rw [D_M.pow', D_M.add', D_M.one', D_M.smul', D_M.pow', hds] at h
    simp only [Nat.cast_ofNat, zero_add, mul_one, Algebra.smul_def] at h
    rw [eq_div_iff hw₂_ne, Algebra.smul_def]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : M) *
      (D_M.der w₂ * w₂ - algebraMap ℂ M (kc ^ 2) * s) = 0 by
        linear_combination h)).resolve_left h2M)
  have hden_k : algebraMap ℂ M (kc ^ 2) - (kc ^ 2) • s ^ 2 = (kc ^ 2) • w₁ ^ 2 := by
    simp only [Algebra.smul_def]; rw [hw₁_sq]; ring
  have hkM : algebraMap ℂ M kc ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℂ M).injective).mpr hk_c
  rw [D_M.div', D_M.mul', D_M.smul', hds, hdw₁, hdw₂, hden_k]
  simp only [one_mul, Algebra.smul_def, map_mul, map_pow, map_ofNat]
  field_simp [hw₁_ne, hw₂_ne, hkM]
  have hw₂' : w₂ ^ 2 = 1 + algebraMap ℂ M kc ^ 2 * s ^ 2 := by
    simpa [Algebra.smul_def, map_pow] using hw₂_sq
  rw [hw₁_sq, hw₂']; ring

private lemma karney_eq_exact_contradiction {M : Type*} [Field M] [Algebra ℂ M] (D_M : CDiff M)
    {s w₁ w₂ : M} {kc : ℂ} (hk0 : kc ≠ 0) (hk2_1 : 1 + kc ^ 2 ≠ 0)
    (hds : D_M.der s = 1) (htr : ∀ P : Polynomial ℂ, Polynomial.aeval s P = 0 → P = 0)
    (hw₁_sq : w₁ ^ 2 = 1 - s ^ 2) (hw₁_ne : w₁ ≠ 0)
    (hw₂_sq : w₂ ^ 2 = 1 + (kc ^ 2) • s ^ 2) (hw₂_ne : w₂ ≠ 0)
    {E₀ : IntermediateField ℂ M} (hE₀ : DiffClosed D_M E₀)
    (halg_E₀ : ∀ x : E₀, IsIntegral (IntermediateField.adjoin ℂ ({s} : Set M)) (x : M))
    (hs_E₀ : s ∈ E₀) (hw₁_E₀ : w₁ ∈ E₀) (hw₂_E₀ : w₂ ∈ E₀)
    {f₀ : E₀} (hf₀ : (f₀ : M) =
      w₂ / ((2 * kc) • (algebraMap ℂ M (kc ^ 2) - (kc ^ 2) • s ^ 2) * w₁))
    {a₁ : AlgebraicClosure E₀}
    (hrel : algebraMap E₀ (AlgebraicClosure E₀) f₀ =
      ((ifieldDiff D_M E₀ hE₀).algExt (AlgebraicClosure E₀)).der a₁) : False := by
  let D₀ := ifieldDiff D_M E₀ hE₀
  rcases exact_deriv_alg_descent D₀ hrel.symm with ⟨g₀, hg₀⟩
  have hsub := karney_eq_sub_deriv D_M hk0 hds hw₁_sq hw₁_ne hw₂_sq hw₂_ne
  have hh_mem : s * w₂ / ((2 * kc ^ 3) • w₁) ∈ E₀ :=
    E₀.div_mem (E₀.mul_mem hs_E₀ hw₂_E₀) (Subalgebra.smul_mem E₀.toSubalgebra hw₁_E₀ _)
  let b₀ : E₀ := (2 * kc) • (⟨_, hh_mem⟩ - g₀)
  have hdb₀ : D_M.der (b₀ : M) = s ^ 2 / (w₁ * w₂) := by
    have hdg : D_M.der (g₀ : M) = (f₀ : M) := congrArg Subtype.val hg₀
    change D_M.der ((2 * kc) • (s * w₂ / ((2 * kc ^ 3) • w₁) - (g₀ : M))) = _
    rw [D_M.smul', D_M.sub', hsub, hdg, hf₀, add_sub_cancel_left]
    have h2kM : algebraMap ℂ M (2 * kc) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℂ M).injective).mpr (mul_ne_zero two_ne_zero hk0)
    simp only [Algebra.smul_def]
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm (algebraMap ℂ M (2 * kc)),
      mul_assoc (s ^ 2), mul_inv_cancel_left₀ h2kM, ← div_eq_mul_inv]
  exact descend_exact_E0_to_Ew D_M hk0 hk2_1 hds htr hw₁_sq hw₁_ne hw₂_sq hw₂_ne
    hE₀ halg_E₀ hs_E₀ hw₁_E₀ hw₂_E₀ hdb₀

private lemma pDerInf_c_eq_zero {F A B : Puiseux ℂ} {c : ℂ}
    (hf_ord : (0 : WithTop ℚ) ≤ (pSingle (-2) (-1 : ℂ) * F).1.orderTop)
    (hβ_res : (pSingle (-2) (-1 : ℂ) * B).1.coeff (-1) ≠ 0)
    (hrel : F = pDerInf.der A + c • B) : c = 0 := by
  have hlhs : (pSingle (-2) (-1 : ℂ) * F).1.coeff (-1) = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop
      (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num)) hf_ord)
  have hsm : pSingle (-2) (-1 : ℂ) * (c • B) = c • (pSingle (-2) (-1 : ℂ) * B) := by
    simp only [Algebra.smul_def]; ring
  rw [hrel, mul_add, hsm, Subfield.coe_add, HahnSeries.coeff_add, pDerInf_res_eq_zero,
    zero_add] at hlhs
  change (HahnSeries.single (0 : ℚ) c * (pSingle (-2) (-1 : ℂ) * B).1).coeff (-1) = 0 at hlhs
  rw [show (-1 : ℚ) = (-1 : ℚ) + 0 by norm_num, HahnSeries.coeff_single_mul_add] at hlhs
  exact (mul_eq_zero.mp hlhs).resolve_right hβ_res

private lemma karney_lt_contradiction {M : Type*} [Field M] [Algebra ℂ M] (D_M : CDiff M)
    {e' k : ℝ} (hk : 0 < k) (he_pos : 0 < e') (hlt : k < e')
    {s w₁ w₂ : M} (hds : D_M.der s = 1)
    (hw₁_sq : w₁ ^ 2 = 1 - s ^ 2) (hw₂_sq : w₂ ^ 2 = 1 + ((k : ℂ) ^ 2) • s ^ 2)
    {E₀ : IntermediateField ℂ M} (hE₀ : DiffClosed D_M E₀)
    (halg_E₀ : ∀ x : E₀, IsIntegral (IntermediateField.adjoin ℂ ({s} : Set M)) (x : M))
    (hs_E₀ : s ∈ E₀) (hw₁_E₀ : w₁ ∈ E₀) (hw₂_E₀ : w₂ ∈ E₀)
    {f₀ : E₀} (hf₀ : (f₀ : M) =
      w₂ / ((2 * (k : ℂ)) • (algebraMap ℂ M ((e' : ℂ) ^ 2) - ((k : ℂ) ^ 2) • s ^ 2) * w₁))
    {a₁ : AlgebraicClosure E₀} {c : ℂ}
    (hrel : algebraMap E₀ (AlgebraicClosure E₀) f₀ =
      ((ifieldDiff D_M E₀ hE₀).algExt (AlgebraicClosure E₀)).der a₁ +
        c • algebraMap E₀ (AlgebraicClosure E₀) ((k : ℂ) • (⟨w₂, hw₂_E₀⟩ : E₀)⁻¹)) :
    False := by
  have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have he_c : (e' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he_pos.ne'
  let L₀ := AlgebraicClosure E₀
  let D_L₀ := (ifieldDiff D_M E₀ hE₀).algExt L₀
  let s₀ : E₀ := ⟨s, hs_E₀⟩
  let w₁₀ : E₀ := ⟨w₁, hw₁_E₀⟩
  let w₂₀ : E₀ := ⟨w₂, hw₂_E₀⟩
  let β₀ : E₀ := (k : ℂ) • w₂₀⁻¹
  have hden_E₀ : algebraMap ℂ M ((e' : ℂ) ^ 2) - ((k : ℂ) ^ 2) • s ^ 2 ∈ E₀ :=
    E₀.sub_mem (E₀.algebraMap_mem _) (Subalgebra.smul_mem E₀.toSubalgebra (pow_mem hs_E₀ 2) _)
  have hsmL₀ : ∀ (a : ℂ) (x : E₀), algebraMap E₀ L₀ (a • x) = a • algebraMap E₀ L₀ x :=
    fun a x => by simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ E₀ L₀]
  let z₀ : ℂ := ((e' / k : ℝ) : ℂ)
  have hkz : (k : ℂ) * z₀ = (e' : ℂ) := by
    simp only [z₀]; exact_mod_cast mul_div_cancel₀ e' hk.ne'
  have h1_z2 : (1 : ℂ) - z₀ ^ 2 ≠ 0 := by
    have hr : (1 : ℝ) - (e' / k) ^ 2 ≠ 0 := by
      have hgt : 1 < e' / k := (one_lt_div hk).mpr hlt
      nlinarith
    intro h0
    have h0' : (1 : ℂ) - ((e' / k : ℝ) : ℂ) ^ 2 = 0 := by simpa [z₀] using h0
    exact hr (by exact_mod_cast h0')
  have h1_k2z2 : (1 : ℂ) + (k : ℂ) ^ 2 * z₀ ^ 2 ≠ 0 := by
    have hr : (1 : ℝ) + k ^ 2 * (e' / k) ^ 2 ≠ 0 := by positivity
    intro h0
    have h0' : (1 : ℂ) + (k : ℂ) ^ 2 * ((e' / k : ℝ) : ℂ) ^ 2 = 0 := by simpa [z₀] using h0
    exact hr (by exact_mod_cast h0')
  have hfin_trans : ∀ P : Polynomial ℂ,
      Polynomial.eval₂ (algebraMap ℂ (Puiseux ℂ)) (pConst ℂ z₀ + pSingle 1 1) P = 0 → P = 0 := by
    intro P hP
    let Q : Polynomial ℂ := P.comp (Polynomial.X + Polynomial.C z₀)
    have hQ0 : Polynomial.eval₂ (algebraMap ℂ (Puiseux ℂ)) (pSingle 1 1) Q = 0 := by
      have hev : Polynomial.eval₂ (algebraMap ℂ (Puiseux ℂ)) (pSingle 1 1) Q =
          Polynomial.eval₂ (algebraMap ℂ (Puiseux ℂ)) (pConst ℂ z₀ + pSingle 1 1) P := by
        simp only [Q, Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_X,
          Polynomial.eval₂_C]
        exact congrArg (fun u => Polynomial.eval₂ (algebraMap ℂ (Puiseux ℂ)) u P)
          (add_comm (pSingle 1 1) (pConst ℂ z₀))
      rw [hev, hP]
    have hQ : Q = 0 := by
      ext i; rw [Polynomial.coeff_zero]
      have hc : (Polynomial.eval₂ (algebraMap ℂ (Puiseux ℂ)) (pSingle 1 1) Q).1.coeff (i : ℚ) = 0 :=
        by rw [hQ0]; rfl
      rw [Polynomial.eval₂_eq_sum_range] at hc
      have hval : (∑ j ∈ Finset.range (Q.natDegree + 1),
          algebraMap ℂ (Puiseux ℂ) (Q.coeff j) * pSingle 1 (1 : ℂ) ^ j).1 =
          ∑ j ∈ Finset.range (Q.natDegree + 1), (pSingle (j : ℚ) (Q.coeff j)).1 := by
        have ht : ∀ j, algebraMap ℂ (Puiseux ℂ) (Q.coeff j) * pSingle 1 (1 : ℂ) ^ j =
            pSingle (j : ℚ) (Q.coeff j) := fun j => by
          rw [pSingle_pow, mul_one]
          change pSingle 0 (Q.coeff j) * pSingle (j : ℚ) 1 = _
          rw [pSingle_mul, zero_add, mul_one]
        simp_rw [ht]; exact AddSubmonoidClass.coe_finsetSum _ _
      rw [hval, HahnSeries.coeff_sum] at hc
      by_cases hi : i < Q.natDegree + 1
      · rw [Finset.sum_eq_single i (fun j _ hji =>
          show (pSingle (j : ℚ) (Q.coeff j)).1.coeff (i : ℚ) = 0 from
            HahnSeries.coeff_single_of_ne (Nat.cast_injective.ne hji.symm))
          (fun h => absurd (Finset.mem_range.mpr hi) h)] at hc
        simpa [pSingle] using hc
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    calc P = Q.comp (Polynomial.X - Polynomial.C z₀) := by simp [Q, Polynomial.comp_assoc]
      _ = 0 := by rw [hQ, Polynomial.zero_comp]
  have hd_fin : pDerStd.der (pConst ℂ z₀ + pSingle 1 1) = 1 := by
    rw [CDiff.add']
    change (pShiftDer cZeroDiff (-1) 1).der _ + (pShiftDer cZeroDiff (-1) 1).der _ = 1
    rw [pShiftDer_pConst, pShiftDer_pSingle_one]
    simp [cZeroDiff, pSingle_zero_one]
  rcases embed_alg_over_s_puiseux D_M hds hE₀ hs_E₀ halg_E₀ pDerStd
    (pConst ℂ z₀ + pSingle 1 1) hd_fin hfin_trans with ⟨ψ, hψ_C, hψ_s, hψ_D⟩
  have hψ_smul : ∀ (a : ℂ) (z : L₀), ψ (a • z) = a • ψ z := fun a z => by
    rw [Algebra.smul_def, map_mul, hψ_C, Algebra.smul_def]
  have hw₁_o : (ψ (algebraMap E₀ L₀ w₁₀)).1.orderTop = 0 := by
    have h := congrArg (fun x => ψ (algebraMap E₀ L₀ x))
      (Subtype.ext hw₁_sq : w₁₀ ^ 2 = 1 - s₀ ^ 2)
    rw [map_pow, map_pow, map_sub, map_sub, map_one, map_one, map_pow, map_pow, hψ_s] at h
    have ho : ((ψ (algebraMap E₀ L₀ w₁₀)) ^ 2).1.orderTop = (0 : WithTop ℚ) := by
      rw [h, show (1 : Puiseux ℂ) - (pConst ℂ z₀ + pSingle 1 1) ^ 2 =
        pConst ℂ 1 + (-1 : ℂ) • (pConst ℂ z₀ + pSingle 1 1) ^ 2 by simp [sub_eq_add_neg]]
      exact puiseux_std_quad_orderTop z₀ 1 (-1) (by simpa [sub_eq_add_neg] using h1_z2)
    simpa using pOrd_sq_half ho
  have hw₂_o : (ψ (algebraMap E₀ L₀ w₂₀)).1.orderTop = 0 := by
    have h := congrArg (fun x => ψ (algebraMap E₀ L₀ x))
      (Subtype.ext hw₂_sq : w₂₀ ^ 2 = 1 + ((k : ℂ) ^ 2) • s₀ ^ 2)
    rw [map_pow, map_pow, map_add, map_add, map_one, map_one, hsmL₀, hψ_smul,
      map_pow, map_pow, hψ_s] at h
    have ho : ((ψ (algebraMap E₀ L₀ w₂₀)) ^ 2).1.orderTop = (0 : WithTop ℚ) := by
      have h1p : (1 : Puiseux ℂ) + ((k : ℂ) ^ 2) • (pConst ℂ z₀ + pSingle 1 1) ^ 2 =
          pConst ℂ 1 + ((k : ℂ) ^ 2) • (pConst ℂ z₀ + pSingle 1 1) ^ 2 := by rw [map_one]
      rw [h, h1p]; exact puiseux_std_quad_orderTop z₀ 1 ((k : ℂ) ^ 2) h1_k2z2
    simpa using pOrd_sq_half ho
  let den₀ : E₀ := ⟨_, hden_E₀⟩
  have hden_o : (ψ (algebraMap E₀ L₀ den₀)).1.orderTop = ((1 : ℚ) : WithTop ℚ) := by
    have h : den₀ = algebraMap ℂ E₀ ((e' : ℂ) ^ 2) - ((k : ℂ) ^ 2) • s₀ ^ 2 := rfl
    have h2 := congrArg (fun x => ψ (algebraMap E₀ L₀ x)) h
    rw [map_sub, map_sub, ← IsScalarTower.algebraMap_apply ℂ E₀ L₀, hψ_C, hsmL₀, hψ_smul,
      map_pow (algebraMap E₀ L₀), map_pow ψ, hψ_s] at h2
    rw [h2]; exact puiseux_std_den_orderTop he_c hk_c hkz
  have hf_ord : (ψ (algebraMap E₀ L₀ f₀)).1.orderTop = ((-1 : ℚ) : WithTop ℚ) := by
    have hf0_e : f₀ = w₂₀ / ((2 * (k : ℂ)) • den₀ * w₁₀) := Subtype.ext hf₀
    have hf_eq : ψ (algebraMap E₀ L₀ f₀) = ψ (algebraMap E₀ L₀ w₂₀) /
        ((2 * (k : ℂ)) • ψ (algebraMap E₀ L₀ den₀) * ψ (algebraMap E₀ L₀ w₁₀)) := by
      rw [hf0_e, map_div₀, map_div₀, map_mul, map_mul, hsmL₀, hψ_smul]
    rw [hf_eq]; exact pOrd_div_neg_one (mul_ne_zero two_ne_zero hk_c) hw₂_o hden_o hw₁_o
  have hflhs : (ψ (algebraMap E₀ L₀ f₀)).1.coeff (-1) ≠ 0 := HahnSeries.coeff_orderTop_ne hf_ord
  have hfrhs : (ψ (D_L₀.der a₁ + c • algebraMap E₀ L₀ β₀)).1.coeff (-1) = 0 := by
    rw [map_add, ← hψ_D a₁, hψ_smul]
    change (pDerStd.der (ψ a₁)).1.coeff (-1) + (c • ψ (algebraMap E₀ L₀ β₀)).1.coeff (-1) = 0
    rw [pDerStd_coeff_neg_one, zero_add]
    have hβ_o : (0 : WithTop ℚ) ≤ (c • ψ (algebraMap E₀ L₀ β₀)).1.orderTop := by
      by_cases hc0 : c = 0
      · simp [hc0]
      · have hβ_eq : ψ (algebraMap E₀ L₀ β₀) = (k : ℂ) • (ψ (algebraMap E₀ L₀ w₂₀))⁻¹ := by
          change ψ (algebraMap E₀ L₀ ((k : ℂ) • w₂₀⁻¹)) = _
          rw [hsmL₀, hψ_smul, map_inv₀, map_inv₀]
        rw [hβ_eq, smul_smul]
        change (0 : WithTop ℚ) ≤ (HahnSeries.single (0 : ℚ) (c * (k : ℂ)) *
          ((ψ (algebraMap E₀ L₀ w₂₀))⁻¹).1).orderTop
        rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single (mul_ne_zero hc0 hk_c),
          pOrd_inv_zero hw₂_o]
        exact le_of_eq (by
          change (0 : WithTop ℚ) = ((0 : ℚ) : WithTop ℚ) + ((0 : ℚ) : WithTop ℚ)
          rw [← WithTop.coe_add, add_zero]; rfl)
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num)) hβ_o)
  exact hflhs (by rw [hrel, hfrhs])

private lemma prim_pole_trans_descent {M : Type*} [Field M] [Algebra ℂ M]
    {D_M : CDiff M} (hCM : D_M.HasCConsts)
    {E₀ : IntermediateField ℂ M} (hE₀ : DiffClosed D_M E₀)
    {T : M} {β₀ f₀ : E₀} (hdT : D_M.der T = (β₀ : M))
    (hno_β : ¬ ∃ a : AlgebraicClosure E₀,
      ((ifieldDiff D_M E₀ hE₀).algExt (AlgebraicClosure E₀)).der a =
        algebraMap E₀ (AlgebraicClosure E₀) β₀)
    (hK₀ : DiffClosed D_M (ifieldAdjoin E₀ T))
    {η : ifieldAdjoin E₀ T} (hη : (η : M) = (f₀ : M) * T)
    (hcomb : IsELComb ((ifieldDiff D_M (ifieldAdjoin E₀ T) hK₀).algExt
        (AlgebraicClosure (ifieldAdjoin E₀ T)))
      (algebraMap (ifieldAdjoin E₀ T) (AlgebraicClosure (ifieldAdjoin E₀ T)) η)) :
    ∃ (a₁ : AlgebraicClosure E₀) (c : ℂ),
      algebraMap E₀ (AlgebraicClosure E₀) f₀ =
        ((ifieldDiff D_M E₀ hE₀).algExt (AlgebraicClosure E₀)).der a₁ +
          c • algebraMap E₀ (AlgebraicClosure E₀) β₀ := by
  let K₀ := ifieldAdjoin E₀ T
  let D₀ := ifieldDiff D_M E₀ hE₀
  let L₀ := AlgebraicClosure E₀
  let D_L₀ := D₀.algExt L₀
  let D_K₀ := ifieldDiff D_M K₀ hK₀
  let _ : Algebra E₀ K₀ := (IntermediateField.inclusion (ifield_le_adjoin E₀ T)).toAlgebra
  have _ : IsScalarTower ℂ E₀ K₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hext₀ : ∀ a : E₀, D_K₀.der (algebraMap E₀ K₀ a) = algebraMap E₀ K₀ (D₀.der a) :=
    fun _ => Subtype.ext rfl
  let T₁ : K₀ := ⟨T, mem_ifieldAdjoin_self E₀ T⟩
  have hdT₁ : D_K₀.der T₁ = algebraMap E₀ K₀ β₀ := Subtype.ext hdT
  have hT_trans : ∀ P : Polynomial E₀, Polynomial.aeval T₁ P = 0 → P = 0 := by
    intro P hP
    by_contra hP0
    have hint : IsIntegral E₀ T₁ := isAlgebraic_iff_isIntegral.mp ⟨P, hP0, hP⟩
    let M_T := minpoly E₀ T₁
    have hmon : M_T.Monic := minpoly.monic hint
    have hm_pos : 0 < M_T.natDegree := minpoly.natDegree_pos hint
    have hdeg_lt : (polyMapDer D₀ M_T + Polynomial.C β₀ * Polynomial.derivative M_T).natDegree <
        M_T.natDegree := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
      · by_cases hp0 : polyMapDer D₀ M_T = 0
        · rw [hp0, Polynomial.natDegree_zero]; exact hm_pos
        · refine lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_)
            (Nat.sub_lt hm_pos Nat.one_pos)
          rw [polyMapDer_coeff]
          by_cases hnm : n = M_T.natDegree
          · rw [hnm, hmon.coeff_natDegree, D₀.one']
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), D₀.zero']
      · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le β₀ _)
          (Polynomial.natDegree_derivative_lt hm_pos.ne')
    have hd_ev : Polynomial.aeval T₁
        (polyMapDer D₀ M_T + Polynomial.C β₀ * Polynomial.derivative M_T) = 0 := by
      have h0 : D_K₀.der (Polynomial.eval₂ (algebraMap E₀ K₀) T₁ M_T) = 0 := by
        rw [show Polynomial.eval₂ (algebraMap E₀ K₀) T₁ M_T = 0 from minpoly.aeval E₀ T₁,
          D_K₀.zero']
      rw [der_eval₂_of_comm D₀ D_K₀ (algebraMap E₀ K₀) hext₀ M_T T₁, hdT₁] at h0
      rw [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C]
      linear_combination h0
    have hzero_p : polyMapDer D₀ M_T + Polynomial.C β₀ * Polynomial.derivative M_T = 0 := by
      by_contra hne
      exact not_le_of_gt hdeg_lt (Polynomial.natDegree_le_of_dvd (minpoly.dvd E₀ T₁ hd_ev) hne)
    set m := M_T.natDegree
    have hc := congrArg (fun Q => Polynomial.coeff Q (m - 1)) hzero_p
    simp only [Polynomial.coeff_zero, Polynomial.coeff_add, polyMapDer_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_derivative, show m - 1 + 1 = m by omega,
      show M_T.coeff m = 1 from hmon.leadingCoeff, one_mul] at hc
    have hm0 : (m : E₀) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have _ : CharZero E₀ := charZero_of_algebra_C E₀
    have hex : D₀.der (-(m : E₀)⁻¹ * M_T.coeff (m - 1)) = β₀ := by
      have hmi : D₀.der (m : E₀)⁻¹ = 0 := by
        rw [show (m : E₀)⁻¹ = (((m : ℚ)⁻¹ : ℚ) : E₀) by push_cast; rfl]; exact D₀.ratCast' _
      rw [D₀.mul', D₀.neg', hmi, neg_zero, zero_mul, zero_add]
      have h1 : D₀.der (M_T.coeff (m - 1)) = -(m : E₀) * β₀ := by
        have hcast : ((m - 1 : ℕ) : E₀) + 1 = (m : E₀) := by
          rw [← Nat.cast_add_one, show m - 1 + 1 = m by omega]
        rw [hcast] at hc; linear_combination hc
      rw [h1]; field_simp [hm0]
    exact hno_β ⟨algebraMap E₀ L₀ (-(m : E₀)⁻¹ * M_T.coeff (m - 1)),
      by rw [D₀.algExt_algebraMap, hex]⟩
  have hgen₀ : IntermediateField.adjoin E₀ ({T₁} : Set K₀) = ⊤ := by
    rw [eq_top_iff]; intro x _
    let S : IntermediateField ℂ M := mkIField
      { y : M | ∃ hy : y ∈ K₀, (⟨y, hy⟩ : K₀) ∈ IntermediateField.adjoin E₀ ({T₁} : Set K₀) }
      (fun ⟨ha, h1⟩ ⟨hb, h2⟩ => ⟨K₀.add_mem ha hb, add_mem h1 h2⟩)
      ⟨K₀.zero_mem, zero_mem _⟩
      (fun ⟨ha, h1⟩ => ⟨K₀.neg_mem ha, neg_mem h1⟩)
      (fun ⟨ha, h1⟩ ⟨hb, h2⟩ => ⟨K₀.mul_mem ha hb, mul_mem h1 h2⟩)
      ⟨K₀.one_mem, one_mem _⟩
      (fun _ ⟨ha, h1⟩ => ⟨K₀.inv_mem ha, inv_mem h1⟩)
      (fun c => ⟨K₀.algebraMap_mem c,
        (IntermediateField.adjoin E₀ ({T₁} : Set K₀)).algebraMap_mem (algebraMap ℂ E₀ c)⟩)
    have hle : K₀ ≤ S := IntermediateField.adjoin_le_iff.mpr fun y hy => by
      rcases hy with hyE | hyT
      · exact ⟨ifield_le_adjoin E₀ T hyE,
          (IntermediateField.adjoin E₀ ({T₁} : Set K₀)).algebraMap_mem ⟨y, hyE⟩⟩
      · rw [Set.mem_singleton_iff.mp hyT]
        exact ⟨mem_ifieldAdjoin_self E₀ T, IntermediateField.mem_adjoin_simple_self E₀ T₁⟩
    rcases hle x.2 with ⟨_, hx⟩; exact hx
  rcases embed_simple_trans_puiseux D₀ D_K₀ hext₀ T₁ hgen₀ hT_trans (Polynomial.C β₀)
    (by simpa using hdT₁) (-1) 1 (by norm_num) (-algebraMap E₀ L₀ β₀)
    (by rw [pShiftDer_pSingle_one]; simp [pConst]; rfl) with ⟨φ, hφ₀, hφT, hφD⟩
  have hφ_C : ∀ c : ℂ, φ (algebraMap ℂ (AlgebraicClosure K₀) c) =
      algebraMap ℂ (Puiseux L₀) c := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ K₀ (AlgebraicClosure K₀),
      IsScalarTower.algebraMap_apply ℂ E₀ K₀, hφ₀,
      ← IsScalarTower.algebraMap_apply ℂ E₀ L₀]; rfl
  have hη_eq : η = algebraMap E₀ K₀ f₀ * T₁ := Subtype.ext hη
  have hφ_η : φ (algebraMap K₀ (AlgebraicClosure K₀) η) =
      pSingle (-1) (algebraMap E₀ L₀ f₀) := by
    rw [hη_eq, map_mul, map_mul, hφ₀, hφT]
    change pSingle 0 (algebraMap E₀ L₀ f₀) * pSingle (-1) 1 = _
    rw [pSingle_mul, zero_add, mul_one]
  have hmap := isELComb_map φ hφ_C hφD hcomb
  change IsELComb (pDerPrim D_L₀ (algebraMap E₀ L₀ β₀))
    (φ (algebraMap K₀ (AlgebraicClosure K₀) η)) at hmap
  rw [hφ_η] at hmap
  have hCL₀ : D_L₀.HasCConsts :=
    D₀.algExt_hasCConsts (ifieldDiff_hasCConsts hCM hE₀)
  exact pDerPrim_pole_descent hCL₀ hno_β _ hmap

private lemma karney_not_isELComb {M : Type*} [Field M] [Algebra ℂ M]
    {D_M : CDiff M} (hCM : D_M.HasCConsts)
    {e' k : ℝ} (hk : 0 < k) (hke : k ≤ e')
    {s w₁ w₂ T : M}
    (hds : D_M.der s = 1)
    (hw₁_sq : w₁ ^ 2 = 1 - s ^ 2) (hw₁_ne : w₁ ≠ 0)
    (hw₂_sq : w₂ ^ 2 = 1 + ((k : ℂ) ^ 2) • s ^ 2) (hw₂_ne : w₂ ≠ 0)
    (hdT : D_M.der T = (k : ℂ) • w₂⁻¹) :
    let E_s := IntermediateField.adjoin ℂ ({s} : Set M)
    let E₁ := ifieldAdjoin E_s w₁
    let E₀ := ifieldAdjoin E₁ w₂
    let K₀ := ifieldAdjoin E₀ T
    ∀ (hK₀ : DiffClosed D_M K₀) (η : K₀),
      (η : M) = (w₂ / (((2 * (k : ℂ)) • (algebraMap ℂ M ((e' : ℂ) ^ 2) -
        ((k : ℂ) ^ 2) • s ^ 2)) * w₁)) * T →
      ¬ IsELComb ((ifieldDiff D_M K₀ hK₀).algExt (AlgebraicClosure K₀))
          (algebraMap K₀ (AlgebraicClosure K₀) η) := by
  intro E_s E₁ E₀ K₀ hK₀ η hη hcomb
  have htr := s_transcendental D_M hds
  have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have he_pos : 0 < e' := lt_of_lt_of_le hk hke
  have he_c : (e' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he_pos.ne'
  have hk2_1 : (1 : ℂ) + (k : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (1 : ℝ) + k ^ 2 ≠ 0)
  have hs_Es : s ∈ E_s := IntermediateField.subset_adjoin ℂ _ rfl
  have hEs : DiffClosed D_M E_s := diffClosed_adjoin_single D_M (by rw [hds]; exact E_s.one_mem)
  have hw₁_int : IsIntegral E_s w₁ := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨1 - s ^ 2,
      E_s.sub_mem E_s.one_mem (pow_mem hs_Es 2)⟩,
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp [hw₁_sq]
  have hE₁ : DiffClosed D_M E₁ := diffClosed_adjoin_of_step hEs (IsELStep.alg w₁ hw₁_int)
  have hs_E₁ : s ∈ E₁ := ifield_le_adjoin E_s w₁ hs_Es
  have hw₂_int : IsIntegral E₁ w₂ := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨1 + ((k : ℂ) ^ 2) • s ^ 2,
      E₁.add_mem E₁.one_mem (Subalgebra.smul_mem E₁.toSubalgebra (pow_mem hs_E₁ 2) _)⟩,
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp [hw₂_sq]
  have hE₀ : DiffClosed D_M E₀ := diffClosed_adjoin_of_step hE₁ (IsELStep.alg w₂ hw₂_int)
  have hs_E₀ : s ∈ E₀ := ifield_le_adjoin E₁ w₂ hs_E₁
  have hw₁_E₀ : w₁ ∈ E₀ := ifield_le_adjoin E₁ w₂ (mem_ifieldAdjoin_self E_s w₁)
  have hw₂_E₀ : w₂ ∈ E₀ := mem_ifieldAdjoin_self E₁ w₂
  have halg_E₀ : ∀ x : E₀, IsIntegral E_s (x : M) := by
    let _ : Algebra E_s E₁ := (IntermediateField.inclusion (ifield_le_adjoin E_s w₁)).toAlgebra
    let _ : Algebra E₁ E₀ := (IntermediateField.inclusion (ifield_le_adjoin E₁ w₂)).toAlgebra
    let _ : Algebra E_s E₀ :=
      (IntermediateField.inclusion (le_trans (ifield_le_adjoin E_s w₁)
        (ifield_le_adjoin E₁ w₂))).toAlgebra
    have _ : IsScalarTower E_s E₁ E₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have _ : Algebra.IsIntegral E_s E₁ := ⟨fun y =>
      isIntegral_inclusion (ifield_le_adjoin E_s w₁) (isIntegral_ifieldAdjoin E_s hw₁_int y)⟩
    have _ : Algebra.IsIntegral E₁ E₀ := ⟨fun y =>
      isIntegral_inclusion (ifield_le_adjoin E₁ w₂) (isIntegral_ifieldAdjoin E₁ hw₂_int y)⟩
    have htr_int : Algebra.IsIntegral E_s E₀ := Algebra.IsIntegral.trans E₁
    exact fun x => isIntegral_of_inclusion
      (le_trans (ifield_le_adjoin E_s w₁) (ifield_le_adjoin E₁ w₂)) (htr_int.1 x)
  let D₀ := ifieldDiff D_M E₀ hE₀
  let L₀ := AlgebraicClosure E₀
  let D_L₀ := D₀.algExt L₀
  let s₀ : E₀ := ⟨s, hs_E₀⟩
  let w₁₀ : E₀ := ⟨w₁, hw₁_E₀⟩
  let w₂₀ : E₀ := ⟨w₂, hw₂_E₀⟩
  let β₀ : E₀ := (k : ℂ) • w₂₀⁻¹
  let den_m : M := algebraMap ℂ M ((e' : ℂ) ^ 2) - ((k : ℂ) ^ 2) • s ^ 2
  have hden_E₀ : den_m ∈ E₀ :=
    E₀.sub_mem (E₀.algebraMap_mem _) (Subalgebra.smul_mem E₀.toSubalgebra (pow_mem hs_E₀ 2) _)
  let f₀ : E₀ := w₂₀ / (((2 * (k : ℂ)) • ⟨den_m, hden_E₀⟩) * w₁₀)
  -- Helper: Puiseux embedding at ∞
  have hinf_trans : ∀ P : Polynomial ℂ,
      Polynomial.eval₂ (algebraMap ℂ (Puiseux ℂ)) (pSingle (-1) 1) P = 0 → P = 0 := by
    intro P hP; ext i; rw [Polynomial.coeff_zero]
    have hc : (Polynomial.eval₂ (algebraMap ℂ (Puiseux ℂ)) (pSingle (-1) 1) P).1.coeff
        (-(i : ℚ)) = 0 := by rw [hP]; rfl
    rw [Polynomial.eval₂_eq_sum_range] at hc
    have hval : (∑ j ∈ Finset.range (P.natDegree + 1),
        algebraMap ℂ (Puiseux ℂ) (P.coeff j) * pSingle (-1) (1 : ℂ) ^ j).1 =
        ∑ j ∈ Finset.range (P.natDegree + 1),
          (pSingle (-(j : ℚ)) (P.coeff j)).1 := by
      have hterm : ∀ j, algebraMap ℂ (Puiseux ℂ) (P.coeff j) * pSingle (-1) (1 : ℂ) ^ j =
          pSingle (-(j : ℚ)) (P.coeff j) := fun j => by
        rw [pSingle_pow]; change pSingle 0 (P.coeff j) * _ = _
        rw [pSingle_mul, zero_add, mul_one, mul_neg_one]
      simp_rw [hterm]; exact AddSubmonoidClass.coe_finsetSum _ _
    rw [hval, HahnSeries.coeff_sum] at hc
    by_cases hi : i < P.natDegree + 1
    · rw [Finset.sum_eq_single i (fun j _ hji =>
        show (pSingle (-(j : ℚ)) (P.coeff j)).1.coeff (-(i : ℚ)) = 0 from
          HahnSeries.coeff_single_of_ne (neg_injective.ne (Nat.cast_injective.ne hji.symm)))
        (fun h => absurd (Finset.mem_range.mpr hi) h)] at hc
      simpa [pSingle] using hc
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hd_inf : pDerInf.der (pSingle (-1) 1) = 1 := by
    have hs := pShiftDer_pSingle_one cZeroDiff 1 (-1 : ℂ) (-1)
    simpa [pDerInf, pSingle_zero_one] using hs
  rcases embed_alg_over_s_puiseux D_M hds hE₀ hs_E₀ halg_E₀ pDerInf (pSingle (-1) 1)
    hd_inf hinf_trans with ⟨ψi, hψi_C, hψi_s, hψi_D⟩
  have hψi_smul : ∀ (c : ℂ) (z : L₀), ψi (c • z) = c • ψi z := fun c z => by
    rw [Algebra.smul_def, map_mul, hψi_C, Algebra.smul_def]
  -- Compute residue of ψi β₀ at ∞: (pSingle (-2) (-1) * ψi β₀).1.coeff (-1) ≠ 0
  have hsmL₀ : ∀ (c : ℂ) (x : E₀), algebraMap E₀ L₀ (c • x) = c • algebraMap E₀ L₀ x :=
    fun c x => by simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ E₀ L₀]
  have hβ_res : (pSingle (-2) (-1 : ℂ) * ψi (algebraMap E₀ L₀ β₀)).1.coeff (-1) ≠ 0 := by
    have hw₂_img : (ψi (algebraMap E₀ L₀ w₂₀)) ^ 2 =
        1 + ((k : ℂ) ^ 2) • (pSingle (-1) (1 : ℂ)) ^ 2 := by
      have h2 := congrArg (fun x => ψi (algebraMap E₀ L₀ x))
        (show w₂₀ ^ 2 = 1 + ((k : ℂ) ^ 2) • s₀ ^ 2 from Subtype.ext hw₂_sq)
      rw [map_pow, map_pow, map_add, map_add, map_one, map_one, hsmL₀, hψi_smul,
        map_pow, map_pow, hψi_s] at h2
      exact h2
    have hβ_img : ψi (algebraMap E₀ L₀ β₀) = (k : ℂ) • (ψi (algebraMap E₀ L₀ w₂₀))⁻¹ := by
      change ψi (algebraMap E₀ L₀ ((k : ℂ) • w₂₀⁻¹)) = _
      rw [hsmL₀, hψi_smul, map_inv₀, map_inv₀]
    rw [hβ_img]
    exact puiseux_inf_inv_sqrt_residue hk_c hw₂_img
  -- Hence β₀ has no antiderivative in L₀!
  have hno_β : ¬ ∃ a : L₀, D_L₀.der a = algebraMap E₀ L₀ β₀ := by
    rintro ⟨a, ha⟩
    apply hβ_res
    rw [← ha, ← hψi_D a]
    exact pDerInf_res_eq_zero (ψi a)
  -- Hence T is transcendental over E₀!
  rcases prim_pole_trans_descent (f₀ := f₀) hCM hE₀ hdT hno_β hK₀ hη hcomb with ⟨a₁, c, hrel⟩
  rcases lt_or_eq_of_le hke with hlt | rfl
  · exact karney_lt_contradiction D_M hk he_pos hlt hds hw₁_sq hw₂_sq hE₀ halg_E₀
      hs_E₀ hw₁_E₀ hw₂_E₀ rfl hrel
  · -- Case 2: k = e' > 0!
    -- Step 2a: Residue at ∞ forces c = 0
    have hc0 : c = 0 := by
      have hf_ord : (0 : WithTop ℚ) ≤
          (pSingle (-2) (-1 : ℂ) * ψi (algebraMap E₀ L₀ f₀)).1.orderTop := by
        have hw₁_o : (ψi (algebraMap E₀ L₀ w₁₀)).1.orderTop = ((-1 : ℚ) : WithTop ℚ) :=
          pOrd_sqrt_inf one_ne_zero (by
            have h := congrArg (fun x => ψi (algebraMap E₀ L₀ x))
              (Subtype.ext hw₁_sq : w₁₀ ^ 2 = 1 - s₀ ^ 2)
            rw [map_pow, map_pow, map_sub, map_sub, map_one, map_one,
              map_pow, map_pow, hψi_s] at h
            rwa [one_smul])
        have hw₂_o : (ψi (algebraMap E₀ L₀ w₂₀)).1.orderTop = ((-1 : ℚ) : WithTop ℚ) :=
          pOrd_sqrt_inf (neg_ne_zero.mpr (pow_ne_zero 2 hk_c)) (by
            have h := congrArg (fun x => ψi (algebraMap E₀ L₀ x))
              (Subtype.ext hw₂_sq : w₂₀ ^ 2 = 1 + ((k : ℂ) ^ 2) • s₀ ^ 2)
            rw [map_pow, map_pow, map_add, map_add, map_one, map_one, hsmL₀, hψi_smul,
              map_pow, map_pow, hψi_s] at h
            rwa [neg_smul, sub_neg_eq_add])
        have hf_eq : f₀ = ((2 * (k : ℂ) ^ 3)⁻¹) • (w₂₀ * (w₁₀ ^ 3)⁻¹) := Subtype.ext (by
          have _ : CharZero M := charZero_of_algebra_C M
          have hden_k : den_m = algebraMap ℂ M ((k : ℂ) ^ 2) * w₁ ^ 2 := by
            simp only [den_m, Algebra.smul_def]; rw [hw₁_sq]; ring
          have hkM : algebraMap ℂ M (k : ℂ) ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap ℂ M).injective).mpr hk_c
          change w₂ / ((2 * (k : ℂ)) • den_m * w₁) =
            ((2 * (k : ℂ) ^ 3)⁻¹) • (w₂ * (w₁ ^ 3)⁻¹)
          rw [hden_k]
          simp only [Algebra.smul_def, map_inv₀, map_mul, map_pow, map_ofNat]
          field_simp [hw₁_ne, hkM])
        rw [hf_eq, hsmL₀, hψi_smul, map_mul, map_mul, map_inv₀, map_inv₀,
          map_pow (algebraMap E₀ L₀), map_pow ψi]
        exact pOrd_inf_eq_f (inv_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hk_c)))
          hw₁_o hw₂_o
      have hr : ψi (algebraMap E₀ L₀ f₀) =
          pDerInf.der (ψi a₁) + c • ψi (algebraMap E₀ L₀ β₀) := by
        rw [hrel, map_add, ← hψi_D a₁, hψi_smul]
      exact pDerInf_c_eq_zero hf_ord hβ_res hr
    rw [hc0, zero_smul, add_zero] at hrel
    exact karney_eq_exact_contradiction D_M hk_c hk2_1 hds htr hw₁_sq hw₁_ne hw₂_sq hw₂_ne
      hE₀ halg_E₀ hs_E₀ hw₁_E₀ hw₂_E₀ rfl hrel

section AnalyticBridgeSection

-- 1. Holomorphic and meromorphic germs at z₀ ∈ ℂ
private abbrev HoloFun (z₀ : ℂ) : Type := { f : ℂ → ℂ // AnalyticAt ℂ f z₀ }

private def holoSetoid (z₀ : ℂ) : Setoid (HoloFun z₀) where
  r f g := f.1 =ᶠ[nhds z₀] g.1
  iseqv := ⟨fun _ => Filter.EventuallyEq.rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

private abbrev HoloGerm (z₀ : ℂ) : Type := Quotient (holoSetoid z₀)

private noncomputable def holoMk (z₀ : ℂ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f z₀) :
    HoloGerm z₀ :=
  Quotient.mk (holoSetoid z₀) ⟨f, hf⟩

private noncomputable instance instCommRingHoloGerm (z₀ : ℂ) : CommRing (HoloGerm z₀) where
  zero := holoMk z₀ (fun _ => 0) analyticAt_const
  one := holoMk z₀ (fun _ => 1) analyticAt_const
  add := Quotient.lift₂ (fun f g => holoMk z₀ (fun z => f.1 z + g.1 z) (f.2.add g.2))
    (fun _ _ _ _ hf hg => Quotient.sound (hf.add hg))
  neg := Quotient.lift (fun f => holoMk z₀ (fun z => -f.1 z) f.2.neg)
    (fun _ _ hf => Quotient.sound hf.neg)
  mul := Quotient.lift₂ (fun f g => holoMk z₀ (fun z => f.1 z * g.1 z) (f.2.mul g.2))
    (fun _ _ _ _ hf hg => Quotient.sound (hf.mul hg))
  add_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => add_assoc _ _ _)
  zero_add a := Quotient.inductionOn a fun _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => zero_add _)
  add_zero a := Quotient.inductionOn a fun _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => add_zero _)
  add_comm a b := Quotient.inductionOn₂ a b fun _ _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => add_comm _ _)
  neg_add_cancel a := Quotient.inductionOn a fun _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => neg_add_cancel _)
  nsmul n := Quotient.lift (fun f => holoMk z₀ (fun z => n • f.1 z)
      (by have : (fun z => n • f.1 z) = fun z => (n : ℂ) * f.1 z := funext fun _ => nsmul_eq_mul _ _
          rw [this]; exact analyticAt_const.mul f.2))
    (fun _ _ hf => Quotient.sound (hf.const_smul n))
  nsmul_zero a := Quotient.inductionOn a fun _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => zero_nsmul _)
  nsmul_succ n a := Quotient.inductionOn a fun _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => succ_nsmul _ n)
  zsmul n := Quotient.lift (fun f => holoMk z₀ (fun z => n • f.1 z)
      (by have : (fun z => n • f.1 z) = fun z => (n : ℂ) * f.1 z := funext fun _ => zsmul_eq_mul _ _
          rw [this]; exact analyticAt_const.mul f.2))
    (fun _ _ hf => Quotient.sound (hf.const_smul n))
  zsmul_zero' a := Quotient.inductionOn a fun _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => zero_zsmul _)
  zsmul_succ' n a := Quotient.inductionOn a fun _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n a := Quotient.inductionOn a fun _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => SubNegMonoid.zsmul_neg' n _)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => mul_assoc _ _ _)
  one_mul a := Quotient.inductionOn a fun _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => one_mul _)
  mul_one a := Quotient.inductionOn a fun _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => mul_one _)
  mul_comm a b := Quotient.inductionOn₂ a b fun _ _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  left_distrib a b c := Quotient.inductionOn₃ a b c fun _ _ _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => left_distrib _ _ _)
  right_distrib a b c := Quotient.inductionOn₃ a b c fun _ _ _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => right_distrib _ _ _)
  zero_mul a := Quotient.inductionOn a fun _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => zero_mul _)
  mul_zero a := Quotient.inductionOn a fun _ =>
    Quotient.sound (Filter.Eventually.of_forall fun _ => mul_zero _)

private noncomputable def holoConstHom (z₀ : ℂ) : ℂ →+* HoloGerm z₀ where
  toFun c := holoMk z₀ (fun _ => c) analyticAt_const
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private noncomputable instance instAlgebraCHoloGerm (z₀ : ℂ) : Algebra ℂ (HoloGerm z₀) :=
  (holoConstHom z₀).toAlgebra

private instance instIsDomainHoloGerm (z₀ : ℂ) : IsDomain (HoloGerm z₀) := by
  have _ : Nontrivial (HoloGerm z₀) :=
    ⟨⟨0, 1, fun h => zero_ne_one (Quotient.exact h).self_of_nhds⟩⟩
  have hnb : (nhdsWithin z₀ ({z₀}ᶜ : Set ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun ε hε =>
      ⟨z₀ + ((ε / 2 : ℝ) : ℂ),
        by simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left,
            Complex.ofReal_eq_zero]; linarith,
        by rw [dist_comm]; simp [abs_of_pos hε]; linarith⟩)
  have _ : NoZeroDivisors (HoloGerm z₀) :=
    ⟨fun {a b} hab => by
      induction a using Quotient.inductionOn with | h f =>
      induction b using Quotient.inductionOn with | h g =>
      rcases f.2.eventually_eq_zero_or_eventually_ne_zero with hf0 | hfne
      · exact Or.inl (Quotient.sound hf0)
      · rcases g.2.eventually_eq_zero_or_eventually_ne_zero with hg0 | hgne
        · exact Or.inr (Quotient.sound hg0)
        · exfalso
          have hprod : ∀ᶠ z in nhdsWithin z₀ ({z₀}ᶜ : Set ℂ), f.1 z * g.1 z = 0 :=
            eventually_nhdsWithin_of_eventually_nhds (Quotient.exact hab)
          have hfalse : ∀ᶠ _ : ℂ in nhdsWithin z₀ ({z₀}ᶜ : Set ℂ), False :=
            (hprod.and (hfne.and hgne)).mono fun _ ⟨hp, h1, h2⟩ => mul_ne_zero h1 h2 hp
          exact hnb.ne (Filter.eventually_false_iff_eq_bot.mp hfalse)⟩
  exact NoZeroDivisors.to_isDomain (HoloGerm z₀)

private noncomputable def holoDer (z₀ : ℂ) : HoloGerm z₀ → HoloGerm z₀ :=
  Quotient.lift (fun f => holoMk z₀ (deriv f.1) f.2.deriv)
    (fun _ _ h => Quotient.sound h.deriv)

private lemma holoDer_add (z₀ : ℂ) (a b : HoloGerm z₀) :
    holoDer z₀ (a + b) = holoDer z₀ a + holoDer z₀ b :=
  Quotient.inductionOn₂ a b fun f g => Quotient.sound <| by
    filter_upwards [f.2.eventually_analyticAt, g.2.eventually_analyticAt] with z hfz hgz
    exact deriv_add hfz.differentiableAt hgz.differentiableAt

private lemma holoDer_mul (z₀ : ℂ) (a b : HoloGerm z₀) :
    holoDer z₀ (a * b) = holoDer z₀ a * b + a * holoDer z₀ b :=
  Quotient.inductionOn₂ a b fun f g => Quotient.sound <| by
    filter_upwards [f.2.eventually_analyticAt, g.2.eventually_analyticAt] with z hfz hgz
    exact deriv_mul hfz.differentiableAt hgz.differentiableAt

private lemma holoDer_const (z₀ c : ℂ) : holoDer z₀ (algebraMap ℂ (HoloGerm z₀) c) = 0 :=
  Quotient.sound (Filter.Eventually.of_forall fun _ => deriv_const _ c)

private abbrev MeroGerm (z₀ : ℂ) : Type := FractionRing (HoloGerm z₀)

private noncomputable def meroOf (z₀ : ℂ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f z₀) :
    MeroGerm z₀ :=
  algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoMk z₀ f hf)

private lemma meroOf_eq_of_eventuallyEq {z₀ : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) (h : f =ᶠ[nhds z₀] g) :
    meroOf z₀ f hf = meroOf z₀ g hg :=
  congrArg (algebraMap (HoloGerm z₀) (MeroGerm z₀)) (Quotient.sound h)

private lemma meroOf_eq_of_real_nhds {σ₀ : ℝ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f (σ₀ : ℂ)) (hg : AnalyticAt ℂ g (σ₀ : ℂ))
    (h : ∀ᶠ σ : ℝ in nhds σ₀, f (σ : ℂ) = g (σ : ℂ)) :
    meroOf (σ₀ : ℂ) f hf = meroOf (σ₀ : ℂ) g hg := by
  refine meroOf_eq_of_eventuallyEq hf hg ?_
  have hd : AnalyticAt ℂ (fun z => f z - g z) (σ₀ : ℂ) := hf.sub hg
  rcases hd.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exact h0.mono fun _ hz => sub_eq_zero.mp hz
  · exfalso
    rcases Metric.eventually_nhds_iff.mp h with ⟨δ₁, hδ₁, h₁⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
    rcases hne with ⟨δ₂, hδ₂, h₂⟩
    let ε : ℝ := min δ₁ δ₂ / 2
    have hε : 0 < ε := half_pos (lt_min hδ₁ hδ₂)
    have hlt₁ : dist (σ₀ + ε) σ₀ < δ₁ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
      have : ε < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left δ₁ δ₂)
      exact this
    have hlt₂ : dist ((σ₀ + ε : ℝ) : ℂ) (σ₀ : ℂ) < δ₂ := by
      rw [dist_eq_norm, show ((σ₀ + ε : ℝ) : ℂ) - (σ₀ : ℂ) = (ε : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      have : ε < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right δ₁ δ₂)
      exact this
    have hne_pt : ((σ₀ + ε : ℝ) : ℂ) ≠ (σ₀ : ℂ) :=
      Complex.ofReal_injective.ne (by linarith)
    exact h₂ hlt₂ hne_pt (sub_eq_zero.mpr (h₁ hlt₁))

private lemma meroOf_ne_zero {z₀ : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) (h0 : f z₀ ≠ 0) :
    meroOf z₀ f hf ≠ 0 := by
  intro heq
  have hg : holoMk z₀ f hf = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (HoloGerm z₀) (MeroGerm z₀))).mp heq
  exact h0 (Quotient.exact hg).self_of_nhds

private lemma meroOf_add {z₀ : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀)
    (hg : AnalyticAt ℂ g z₀) :
    meroOf z₀ (fun z => f z + g z) (hf.add hg) = meroOf z₀ f hf + meroOf z₀ g hg :=
  map_add (algebraMap (HoloGerm z₀) (MeroGerm z₀)) (holoMk z₀ f hf) (holoMk z₀ g hg)

private lemma meroOf_sub {z₀ : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀)
    (hg : AnalyticAt ℂ g z₀) :
    meroOf z₀ (fun z => f z - g z) (hf.sub hg) = meroOf z₀ f hf - meroOf z₀ g hg :=
  map_sub (algebraMap (HoloGerm z₀) (MeroGerm z₀)) (holoMk z₀ f hf) (holoMk z₀ g hg)

private lemma meroOf_neg {z₀ : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) :
    meroOf z₀ (fun z => -f z) hf.neg = -meroOf z₀ f hf :=
  map_neg (algebraMap (HoloGerm z₀) (MeroGerm z₀)) (holoMk z₀ f hf)

private lemma meroOf_mul {z₀ : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀)
    (hg : AnalyticAt ℂ g z₀) :
    meroOf z₀ (fun z => f z * g z) (hf.mul hg) = meroOf z₀ f hf * meroOf z₀ g hg :=
  map_mul (algebraMap (HoloGerm z₀) (MeroGerm z₀)) (holoMk z₀ f hf) (holoMk z₀ g hg)

private lemma meroOf_const (z₀ c : ℂ) :
    meroOf z₀ (fun _ => c) analyticAt_const = algebraMap ℂ (MeroGerm z₀) c := rfl

private lemma meroOf_zero (z₀ : ℂ) :
    meroOf z₀ (fun _ => (0 : ℂ)) analyticAt_const = 0 :=
  map_zero (algebraMap ℂ (MeroGerm z₀))

private lemma meroOf_one (z₀ : ℂ) :
    meroOf z₀ (fun _ => (1 : ℂ)) analyticAt_const = 1 :=
  map_one (algebraMap ℂ (MeroGerm z₀))

private lemma meroOf_pow {z₀ : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) (n : ℕ) :
    meroOf z₀ (fun z => f z ^ n) (hf.pow n) = meroOf z₀ f hf ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using meroOf_one z₀
  | succ n ih =>
    have hmul : meroOf z₀ (fun z => f z ^ (n + 1)) (hf.pow (n + 1)) =
        meroOf z₀ (fun z => f z ^ n * f z) ((hf.pow n).mul hf) :=
      meroOf_eq_of_eventuallyEq _ _ (Filter.Eventually.of_forall fun z => pow_succ (f z) n)
    rw [hmul, meroOf_mul (f := fun z => f z ^ n) (g := f) (hf.pow n) hf, ih, pow_succ]

private lemma meroOf_inv {z₀ : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) (h0 : f z₀ ≠ 0) :
    meroOf z₀ (fun z => (f z)⁻¹) (hf.inv h0) = (meroOf z₀ f hf)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← meroOf_mul, ← meroOf_one z₀]
  refine meroOf_eq_of_eventuallyEq _ _ ?_
  filter_upwards [hf.continuousAt.eventually_ne h0] with z hz
  exact inv_mul_cancel₀ hz

private lemma meroRep_exists (z₀ : ℂ) (x : MeroGerm z₀) :
    ∃ ab : HoloGerm z₀ × HoloGerm z₀, ab.2 ≠ 0 ∧
      x = algebraMap (HoloGerm z₀) (MeroGerm z₀) ab.1 /
          algebraMap (HoloGerm z₀) (MeroGerm z₀) ab.2 := by
  rcases IsLocalization.mk'_surjective (nonZeroDivisors (HoloGerm z₀)) x with ⟨⟨a, b⟩, rfl⟩
  exact ⟨(a, b.1), nonZeroDivisors.ne_zero b.2, IsFractionRing.mk'_eq_div b⟩

private noncomputable def meroDerFun (z₀ : ℂ) (x : MeroGerm z₀) : MeroGerm z₀ :=
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  let ab := Classical.choose (meroRep_exists z₀ x)
  (ι (holoDer z₀ ab.1) * ι ab.2 - ι ab.1 * ι (holoDer z₀ ab.2)) / (ι ab.2) ^ 2

private lemma meroDerFun_eq (z₀ : ℂ) (x : MeroGerm z₀) (a b : HoloGerm z₀) (hb : b ≠ 0)
    (hx : x = algebraMap (HoloGerm z₀) (MeroGerm z₀) a /
      algebraMap (HoloGerm z₀) (MeroGerm z₀) b) :
    meroDerFun z₀ x =
      (algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoDer z₀ a) *
          algebraMap (HoloGerm z₀) (MeroGerm z₀) b -
        algebraMap (HoloGerm z₀) (MeroGerm z₀) a *
          algebraMap (HoloGerm z₀) (MeroGerm z₀) (holoDer z₀ b)) /
      (algebraMap (HoloGerm z₀) (MeroGerm z₀) b) ^ 2 := by
  let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  set ab := Classical.choose (meroRep_exists z₀ x)
  rcases Classical.choose_spec (meroRep_exists z₀ x) with ⟨hb₀, hx₀⟩
  have hιb : ι b ≠ 0 := (map_ne_zero_iff ι hι).mpr hb
  have hιb₀ : ι ab.2 ≠ 0 := (map_ne_zero_iff ι hι).mpr hb₀
  have hcr : ab.1 * b = a * ab.2 := hι (by
    rw [map_mul, map_mul]; exact (div_eq_div_iff hιb₀ hιb).mp (hx₀.symm.trans hx))
  have hdcr := congrArg (fun u => ι (holoDer z₀ u)) hcr
  simp only [holoDer_mul, map_add, map_mul] at hdcr
  change (ι (holoDer z₀ ab.1) * ι ab.2 - ι ab.1 * ι (holoDer z₀ ab.2)) / (ι ab.2) ^ 2 =
    (ι (holoDer z₀ a) * ι b - ι a * ι (holoDer z₀ b)) / (ι b) ^ 2
  rw [div_eq_div_iff (pow_ne_zero 2 hιb₀) (pow_ne_zero 2 hιb)]
  have hcr' : ι ab.1 * ι b = ι a * ι ab.2 := by rw [← map_mul, ← map_mul, hcr]
  linear_combination (ι ab.2 * ι b) * hdcr -
    (ι (holoDer z₀ ab.2) * ι b + ι ab.2 * ι (holoDer z₀ b)) * hcr'

private noncomputable def meroDiff (z₀ : ℂ) : CDiff (MeroGerm z₀) where
  der := meroDerFun z₀
  add' x y := by
    let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
    have hι : Function.Injective ι := IsFractionRing.injective _ _
    rcases meroRep_exists z₀ x with ⟨⟨a₁, b₁⟩, hb₁, hx⟩
    rcases meroRep_exists z₀ y with ⟨⟨a₂, b₂⟩, hb₂, hy⟩
    have hι1 : ι b₁ ≠ 0 := (map_ne_zero_iff ι hι).mpr hb₁
    have hι2 : ι b₂ ≠ 0 := (map_ne_zero_iff ι hι).mpr hb₂
    rw [meroDerFun_eq z₀ x a₁ b₁ hb₁ hx, meroDerFun_eq z₀ y a₂ b₂ hb₂ hy,
      meroDerFun_eq z₀ (x + y) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) (mul_ne_zero hb₁ hb₂)
        (by rw [hx, hy, div_add_div _ _ hι1 hι2]; simp only [map_add, map_mul]; ring)]
    simp only [holoDer_add, holoDer_mul, map_add, map_mul]
    rw [div_add_div _ _ (pow_ne_zero 2 hι1) (pow_ne_zero 2 hι2),
      div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hι1 hι2))
        (mul_ne_zero (pow_ne_zero 2 hι1) (pow_ne_zero 2 hι2))]
    ring
  mul' x y := by
    let ι := algebraMap (HoloGerm z₀) (MeroGerm z₀)
    have hι : Function.Injective ι := IsFractionRing.injective _ _
    rcases meroRep_exists z₀ x with ⟨⟨a₁, b₁⟩, hb₁, hx⟩
    rcases meroRep_exists z₀ y with ⟨⟨a₂, b₂⟩, hb₂, hy⟩
    have hι1 : ι b₁ ≠ 0 := (map_ne_zero_iff ι hι).mpr hb₁
    have hι2 : ι b₂ ≠ 0 := (map_ne_zero_iff ι hι).mpr hb₂
    rw [meroDerFun_eq z₀ x a₁ b₁ hb₁ hx, meroDerFun_eq z₀ y a₂ b₂ hb₂ hy,
      meroDerFun_eq z₀ (x * y) (a₁ * a₂) (b₁ * b₂) (mul_ne_zero hb₁ hb₂)
        (by rw [hx, hy, div_mul_div_comm, map_mul, map_mul])]
    rw [hx, hy]
    simp only [holoDer_mul, map_add, map_mul]
    field_simp [hι1, hι2]; ring
  algMap' c := by
    have h1 : holoDer z₀ 1 = 0 := holoDer_const z₀ 1
    rw [meroDerFun_eq z₀ _ (algebraMap ℂ (HoloGerm z₀) c) 1 one_ne_zero
      (by rw [map_one, div_one]; rfl), holoDer_const, h1]
    simp

private lemma meroDiff_of (z₀ : ℂ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f z₀) :
    (meroDiff z₀).der (meroOf z₀ f hf) = meroOf z₀ (deriv f) hf.deriv := by
  have h1 : holoDer z₀ 1 = 0 := holoDer_const z₀ 1
  change meroDerFun z₀ (meroOf z₀ f hf) = _
  rw [meroDerFun_eq z₀ _ (holoMk z₀ f hf) 1 one_ne_zero (by rw [map_one, div_one]; rfl), h1]
  simp [meroOf, holoDer, holoMk]

private lemma meroDiff_hasCConsts (z₀ : ℂ) : (meroDiff z₀).HasCConsts := by
  intro x hx
  rcases meroRep_exists z₀ x with ⟨⟨a, b⟩, hb, rfl⟩
  revert hx hb
  refine Quotient.inductionOn₂ a b fun f g hgb hx => ?_
  have hg_ne : holoMk z₀ g.1 g.2 ≠ 0 := hgb
  have hmg_ne : meroOf z₀ g.1 g.2 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg_ne
  change (meroDiff z₀).der (meroOf z₀ f.1 f.2 / meroOf z₀ g.1 g.2) = 0 at hx
  rw [(meroDiff z₀).div', meroDiff_of, meroDiff_of, div_eq_zero_iff] at hx
  have hnum0 := hx.resolve_right (pow_ne_zero 2 hmg_ne)
  rw [← meroOf_mul, ← meroOf_mul, ← meroOf_sub] at hnum0
  have hev : ∀ᶠ z in nhds z₀, deriv f.1 z * g.1 z - f.1 z * deriv g.1 z = 0 :=
    Quotient.exact ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp hnum0)
  rcases Metric.eventually_nhds_iff.mp
    (f.2.eventually_analyticAt.and (g.2.eventually_analyticAt.and hev)) with ⟨r, hr, hball⟩
  have hex_z₁ : ∃ z₁ ∈ Metric.ball z₀ r, g.1 z₁ ≠ 0 := by
    by_contra hall
    apply hg_ne; apply Quotient.sound
    refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun z hz => ?_⟩
    by_contra hgz; exact hall ⟨z, hz, hgz⟩
  rcases hex_z₁ with ⟨z₁, hz₁, hgz₁⟩
  have hopen : IsOpen (Metric.ball z₀ r ∩ { z | g.1 z ≠ 0 }) := by
    refine isOpen_iff_mem_nhds.mpr fun z ⟨hz, hgz⟩ => Filter.inter_mem
      (Metric.isOpen_ball.mem_nhds hz) ((hball hz).2.1.continuousAt.eventually_ne hgz)
  rcases Metric.isOpen_iff.mp hopen z₁ ⟨hz₁, hgz₁⟩ with ⟨δ, hδ, hsub⟩
  let c : ℂ := f.1 z₁ / g.1 z₁
  have hconst : ∀ z ∈ Metric.ball z₁ δ, f.1 z / g.1 z = c := by
    have hd0 : ∀ z ∈ Metric.ball z₁ δ, deriv (fun w => f.1 w / g.1 w) z = 0 := by
      intro z hz
      rcases hsub hz with ⟨hzr, hgz⟩
      rcases hball hzr with ⟨hfz, hgaz, hq⟩
      exact ((hfz.differentiableAt.hasDerivAt.div hgaz.differentiableAt.hasDerivAt hgz).deriv).trans
        (by rw [hq, zero_div])
    have hdiff : DifferentiableOn ℂ (fun w => f.1 w / g.1 w) (Metric.ball z₁ δ) := fun z hz => by
      rcases hsub hz with ⟨hzr, hgz⟩
      exact ((hball hzr).1.differentiableAt.div
        (hball hzr).2.1.differentiableAt hgz).differentiableWithinAt
    intro z hz
    exact (convex_ball z₁ δ).is_const_of_fderivWithin_eq_zero hdiff
      (fun w hw => by
        have hdw : HasDerivAt (fun u => f.1 u / g.1 u) 0 w := by
          rw [← hd0 w hw]
          exact (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
        rw [DifferentiableAt.fderivWithin hdw.differentiableAt
          (Metric.isOpen_ball.uniqueDiffOn w hw), hdw.hasFDerivAt.fderiv]
        exact ContinuousLinearMap.ext fun _ => by simp) hz (Metric.mem_ball_self hδ)
  have han : AnalyticOnNhd ℂ (fun z => f.1 z - c * g.1 z) (Metric.ball z₀ r) :=
    fun z hz => (hball hz).1.sub (analyticAt_const.mul (hball hz).2.1)
  have hev₁ : (fun z => f.1 z - c * g.1 z) =ᶠ[nhds z₁] 0 :=
    Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun z hz =>
      sub_eq_zero.mpr ((div_eq_iff (hsub hz).2).mp (hconst z hz))⟩
  have hzero_all := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball z₀ r).isPreconnected hz₁ hev₁
  have hfg : meroOf z₀ f.1 f.2 = algebraMap ℂ (MeroGerm z₀) c * meroOf z₀ g.1 g.2 := by
    rw [← meroOf_const z₀ c, ← meroOf_mul]
    refine meroOf_eq_of_eventuallyEq _ _ (Metric.eventually_nhds_iff.mpr ⟨r, hr, fun z hz => ?_⟩)
    exact sub_eq_zero.mp (hzero_all hz)
  refine ⟨c, ?_⟩
  change algebraMap ℂ (MeroGerm z₀) c = meroOf z₀ f.1 f.2 / meroOf z₀ g.1 g.2
  rw [hfg, mul_div_cancel_right₀ _ hmg_ne]

-- Scaled derivation u * D on a field M (for change of variables d/ds = (cos σ)⁻¹ d/dσ)
private noncomputable def scaleDiff {M : Type*} [Field M] [Algebra ℂ M]
    (D : CDiff M) (u : M) : CDiff M where
  der x := u * D.der x
  add' x y := by rw [D.add', mul_add]
  mul' x y := by rw [D.mul']; ring
  algMap' c := by rw [D.algMap', mul_zero]

private lemma scaleDiff_hasCConsts {M : Type*} [Field M] [Algebra ℂ M]
    {D : CDiff M} (hC : D.HasCConsts) {u : M} (hu : u ≠ 0) :
    (scaleDiff D u).HasCConsts :=
  fun x hx => hC x ((mul_eq_zero.mp hx).resolve_left hu)

private lemma isELStep_scale {M : Type*} [Field M] [Algebra ℂ M]
    (D : CDiff M) {u : M} (hu : u ≠ 0) {K : IntermediateField ℂ M} {θ : M}
    (hs : IsELStep D K θ) : IsELStep (scaleDiff D u) K θ := by
  have _ := hu
  cases hs with
  | alg θ h => exact IsELStep.alg θ h
  | exp α θ h =>
    exact IsELStep.exp α θ (by change u * D.der θ = u * D.der (α : M) * θ; rw [h]; ring)
  | log v θ hv h =>
    exact IsELStep.log v θ hv (by change u * D.der θ = u * D.der (v : M) / v; rw [h]; ring)
  | ell t θ hw2 hw0 hth h =>
    refine IsELStep.ell t θ hw2 hw0 hth ?_
    cases hk : t.kind
    · simp only [hk] at h ⊢; change u * D.der θ = t.d • (u * D.der (t.u : M) / t.w)
      rw [h]; simp only [Algebra.smul_def, div_eq_mul_inv]; ring
    · simp only [hk] at h ⊢
      change u * D.der θ = t.d • ((1 - t.m • (t.u : M) ^ 2) * (u * D.der (t.u : M)) / t.w)
      rw [h]; simp only [Algebra.smul_def, div_eq_mul_inv]; ring
    · simp only [hk] at h ⊢
      change u * D.der θ = t.d • (u * D.der (t.u : M) / ((1 - t.n • (t.u : M) ^ 2) * t.w))
      rw [h]; simp only [Algebra.smul_def, div_eq_mul_inv]; ring

private lemma isELTower_scale {M : Type*} [Field M] [Algebra ℂ M]
    (D : CDiff M) {u : M} (hu : u ≠ 0) {K₀ K : IntermediateField ℂ M}
    (ht : IsELTower D K₀ K) : IsELTower (scaleDiff D u) K₀ K := by
  induction ht with
  | refl => exact IsELTower.refl _
  | step θ _ hs ih => exact IsELTower.step θ ih (isELStep_scale D hu hs)

private lemma isELTower_trans {M : Type*} [Field M] [Algebra ℂ M] {D : CDiff M}
    {K₀ K₁ K₂ : IntermediateField ℂ M}
    (h₁ : IsELTower D K₀ K₁) (h₂ : IsELTower D K₁ K₂) : IsELTower D K₀ K₂ := by
  induction h₂ with
  | refl => exact h₁
  | step θ _ hs ih => exact IsELTower.step θ ih hs

-- 2. Local holomorphic primitive, square root, Darboux sign constancy, and algebraic branch
private lemma powerSeries_primitive_on_ball (z₀ y₀ : ℂ) (a : ℕ → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hsum_a : Summable (fun n : ℕ => ‖a n‖ * ρ ^ n)) :
    ∃ Φ : ℂ → ℂ, Φ z₀ = y₀ ∧ ∀ z ∈ Metric.ball z₀ ρ,
      AnalyticAt ℂ Φ z ∧ HasDerivAt Φ (∑' n : ℕ, a n * (z - z₀) ^ n) z := by
  let c : ℕ → ℂ := fun n => Nat.casesOn n y₀ (fun k => ((k + 1 : ℂ)⁻¹) * a k)
  let Φ : ℂ → ℂ := fun z => ∑' n : ℕ, c n * (z - z₀) ^ n
  have hc_le : ∀ n, ‖c (n + 1)‖ ≤ ‖a n‖ := fun n => by
    change ‖((n + 1 : ℂ)⁻¹) * a n‖ ≤ ‖a n‖
    rw [norm_mul, norm_inv]
    have h1 : (1 : ℝ) ≤ ‖((n : ℂ) + 1)‖ := by
      rw [← Nat.cast_succ, Complex.norm_natCast]; exact_mod_cast Nat.succ_pos n
    exact le_trans (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1) (norm_nonneg _))
      (one_mul _).le
  have hsum_c : Summable (fun n : ℕ => ‖c n‖ * ρ ^ n) :=
    (summable_nat_add_iff 1).mp <| Summable.of_nonneg_of_le
      (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _))
      (fun n => by
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hc_le n) (pow_nonneg hρ.le n)) hρ.le)
      (hsum_a.mul_right ρ)
  have hsum_Φ : ∀ {w : ℂ}, ‖w‖ < ρ → Summable (fun n : ℕ => c n * w ^ n) := fun {w} hwn =>
    Summable.of_norm_bounded hsum_c fun n => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwn.le n) (norm_nonneg _)
  let q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hq_ball : HasFPowerSeriesOnBall Φ q z₀ (ENNReal.ofReal ρ) :=
    { r_le := FormalMultilinearSeries.le_radius_of_summable_norm q <|
        Summable.of_nonneg_of_le
          (fun n => mul_nonneg (norm_nonneg (q n)) (pow_nonneg (NNReal.coe_nonneg _) n))
          (fun n => le_of_eq (by
            rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal ρ hρ.le])) hsum_c
      r_pos := ENNReal.ofReal_pos.mpr hρ
      hasSum := fun {w} hw => by
        rw [Metric.mem_eball, edist_dist, dist_zero_right] at hw
        have hs := (hsum_Φ ((ENNReal.ofReal_lt_ofReal_iff hρ).mp hw)).hasSum
        change HasSum _ (∑' n : ℕ, c n * (z₀ + w - z₀) ^ n)
        rw [add_sub_cancel_left]
        refine hs.congr_fun fun n => ?_
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  have hΦ0 : Φ z₀ = y₀ := by
    change (∑' n : ℕ, c n * (z₀ - z₀) ^ n) = y₀
    rw [sub_self, tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, mul_zero])]
    change y₀ * 1 = y₀; exact mul_one y₀
  refine ⟨Φ, hΦ0, fun z hz => ⟨?_, ?_⟩⟩
  · refine hq_ball.analyticAt_of_mem ?_
    rw [Metric.mem_eball, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).mpr hz
  · have hzn : ‖z - z₀‖ < ρ := by simpa [dist_eq_norm] using hz
    let r₁ : ℝ := (‖z - z₀‖ + ρ) / 2
    have hr₁_lt : r₁ < ρ := by simp only [r₁]; linarith
    have hr₁_pos : 0 < r₁ := by have := norm_nonneg (z - z₀); simp only [r₁]; linarith
    have hz_r₁ : z ∈ Metric.ball z₀ r₁ := by
      rw [Metric.mem_ball, dist_eq_norm]; simp only [r₁]; linarith
    let fn : ℕ → ℂ → ℂ := fun k w => c (k + 1) * (w - z₀) ^ (k + 1)
    let fn' : ℕ → ℂ → ℂ := fun k w => a k * (w - z₀) ^ k
    have hfn_d : ∀ (k : ℕ) (w : ℂ), HasDerivAt (fn k) (fn' k w) w := fun k w => by
      have h1 : HasDerivAt (fun u : ℂ => (u - z₀) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (w - z₀) ^ (k + 1 - 1) * 1) w :=
        HasDerivAt.pow ((hasDerivAt_id w).sub_const z₀) (k + 1)
      have h2 : HasDerivAt (fn k)
          (c (k + 1) * (((k + 1 : ℕ) : ℂ) * (w - z₀) ^ (k + 1 - 1) * 1)) w :=
        h1.const_mul (c (k + 1))
      have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hs : c (k + 1) * (((k + 1 : ℕ) : ℂ) * (w - z₀) ^ (k + 1 - 1) * 1) = fn' k w := by
        rw [add_tsub_cancel_right, mul_one]
        change (((k : ℂ) + 1)⁻¹ * a k) * (((k + 1 : ℕ) : ℂ) * (w - z₀) ^ k) = a k * (w - z₀) ^ k
        rw [Nat.cast_succ]; field_simp [hne]
      rwa [hs] at h2
    have hub : Summable (fun k : ℕ => ‖a k‖ * r₁ ^ k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hr₁_pos.le k))
        (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁_pos.le hr₁_lt.le k)
          (norm_nonneg _)) hsum_a
    have hconv : TendstoUniformlyOn (fun (t : Finset ℕ) w => ∑ k ∈ t, fn' k w)
        (fun w => ∑' k, fn' k w) Filter.atTop (Metric.ball z₀ r₁) :=
      tendstoUniformlyOn_tsum hub fun k w hw => by
        have hwn : ‖w - z₀‖ ≤ r₁ := le_of_lt (by simpa [dist_eq_norm] using hw)
        simp only [fn', norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwn k) (norm_nonneg _)
    let Ψ : ℂ → ℂ := fun w => ∑' k : ℕ, fn k w
    have hpt : ∀ w ∈ Metric.ball z₀ r₁,
        Filter.Tendsto (fun (t : Finset ℕ) => ∑ k ∈ t, fn k w) Filter.atTop (nhds (Ψ w)) :=
      fun w hw => ((summable_nat_add_iff 1).mpr
        (hsum_Φ (lt_trans (by simpa [dist_eq_norm] using hw) hr₁_lt))).hasSum
    have hdΨ : HasDerivAt Ψ (∑' k : ℕ, fn' k z) z :=
      hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hconv
        (Filter.Eventually.of_forall fun t w _ => HasDerivAt.fun_sum fun k _ => hfn_d k w)
        hpt hz_r₁
    have hΦ_eq : ∀ᶠ w in nhds z, y₀ + Ψ w = Φ w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      have hs := hsum_Φ (by simpa [dist_eq_norm] using hw)
      rw [show Φ w = c 0 * (w - z₀) ^ 0 + Ψ w from hs.tsum_eq_zero_add]
      change y₀ + Ψ w = y₀ * 1 + Ψ w; rw [mul_one]
    exact (hdΨ.const_add y₀).congr_of_eventuallyEq (Filter.EventuallyEq.symm hΦ_eq)

private lemma fpowerSeries_scalar_bound {p : FormalMultilinearSeries ℂ ℂ ℂ} {r : ENNReal}
    {ρ : NNReal} (hρ_lt : (ρ : ENNReal) < r) (hr_le : r ≤ p.radius) :
    Summable (fun n : ℕ => ‖p n (fun _ => (1 : ℂ))‖ * (ρ : ℝ) ^ n) :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg ρ.coe_nonneg n))
    (fun n => mul_le_mul_of_nonneg_right
      (by
        have h := (p n).le_opNorm (fun _ : Fin n => (1 : ℂ))
        rw [Finset.prod_const, norm_one, one_pow, mul_one] at h
        exact h)
      (pow_nonneg ρ.coe_nonneg n))
    (p.summable_norm_mul_pow (lt_of_lt_of_le hρ_lt hr_le))

private lemma fpowerSeries_tsum_eq {ψ : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {z₀ z : ℂ} {r : ENNReal} (hp : HasFPowerSeriesOnBall ψ p z₀ r)
    (hz_em : z - z₀ ∈ Metric.eball (0 : ℂ) r) :
    (∑' n : ℕ, p n (fun _ => (1 : ℂ)) * (z - z₀) ^ n) = ψ z := by
  have h0 : HasSum (fun n => p n (fun _ => z - z₀)) (ψ z) := by
    have hh := hp.hasSum hz_em
    rwa [add_sub_cancel] at hh
  refine (h0.congr_fun fun n => ?_).tsum_eq
  have hh := (p n).map_smul_univ (fun _ : Fin n => z - z₀) (fun _ : Fin n => (1 : ℂ))
  simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] at hh
  rw [hh, mul_comm]

private lemma exists_ball_holo_primitive {z₀ : ℂ} {ψ : ℂ → ℂ}
    (hψ : AnalyticAt ℂ ψ z₀) (y₀ : ℂ) :
    ∃ (δ : ℝ) (Φ : ℂ → ℂ), 0 < δ ∧ Φ z₀ = y₀ ∧
      ∀ z ∈ Metric.ball z₀ δ, AnalyticAt ℂ Φ z ∧ HasDerivAt Φ (ψ z) z := by
  rcases hψ with ⟨p, r, hp⟩
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos with ⟨ρ, hρ_pos, hρ_lt⟩
  have hρ : 0 < (ρ : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hρ_pos)
  rcases powerSeries_primitive_on_ball z₀ y₀ (fun n => p n (fun _ => 1)) hρ
    (fpowerSeries_scalar_bound hρ_lt hp.r_le) with ⟨Φ, hΦ0, hball⟩
  refine ⟨(ρ : ℝ), Φ, hρ, hΦ0, fun z hz => ?_⟩
  rcases hball z hz with ⟨han, hd⟩
  have hz_em : z - z₀ ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ← dist_eq_norm]
    have h1 : ENNReal.ofReal (dist z z₀) < (ρ : ENNReal) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hρ).mpr hz
    exact lt_trans h1 hρ_lt
  exact ⟨han, (fpowerSeries_tsum_eq hp hz_em) ▸ hd⟩

private lemma exists_ball_holo_sqrt {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀)
    {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (hsq : w₀ ^ 2 = g z₀) :
    ∃ (δ : ℝ) (W : ℂ → ℂ), 0 < δ ∧ W z₀ = w₀ ∧
      ∀ z ∈ Metric.ball z₀ δ, AnalyticAt ℂ W z ∧ W z ^ 2 = g z ∧ W z ≠ 0 := by
  have hg₀ : g z₀ ≠ 0 := by rw [← hsq]; exact pow_ne_zero 2 hw₀
  let q : ℂ → ℂ := fun z => g z * (g z₀)⁻¹
  have hq0 : q z₀ = 1 := mul_inv_cancel₀ hg₀
  let W : ℂ → ℂ := fun z => w₀ * Complex.exp ((2⁻¹ : ℂ) * Complex.log (q z))
  have hW0 : W z₀ = w₀ := by simp [W, hq0]
  have hslit : ∀ᶠ z in nhds z₀, q z ∈ Complex.slitPlane :=
    (hg.continuousAt.mul continuousAt_const).eventually
      (Complex.isOpen_slitPlane.mem_nhds
        (by change q z₀ ∈ _; rw [hq0]; exact Complex.one_mem_slitPlane))
  have han : ∀ᶠ z in nhds z₀, AnalyticAt ℂ W z := by
    filter_upwards [hg.eventually_analyticAt, hslit] with z hgz hsz
    exact analyticAt_const.mul
      ((analyticAt_const.mul ((hgz.mul analyticAt_const).clog hsz)).cexp)
  have hWsq : ∀ᶠ z in nhds z₀, W z ^ 2 = g z ∧ W z ≠ 0 := by
    filter_upwards [hslit] with z hsz
    have hqne : q z ≠ 0 := Complex.slitPlane_ne_zero hsz
    have h1 : W z ^ 2 = g z := by
      have hexp2 : Complex.exp ((2⁻¹ : ℂ) * Complex.log (q z)) ^ 2 = q z := by
        rw [sq, ← Complex.exp_add, show (2⁻¹ : ℂ) * Complex.log (q z) +
          (2⁻¹ : ℂ) * Complex.log (q z) = Complex.log (q z) by ring, Complex.exp_log hqne]
      simp only [W, mul_pow, hexp2, hsq]
      simp only [q]; field_simp [hg₀]
    exact ⟨h1, mul_ne_zero hw₀ (Complex.exp_ne_zero _)⟩
  rcases Metric.eventually_nhds_iff.mp (han.and hWsq) with ⟨δ, hδ, h⟩
  exact ⟨δ, W, hδ, hW0, fun z hz => ⟨(h hz).1, (h hz).2.1, (h hz).2.2⟩⟩

private lemma real_eq_of_deriv_eq_on_Ioo {a b σ₁ : ℝ} {f g f' : ℝ → ℂ}
    (hσ₁ : σ₁ ∈ Set.Ioo a b) (hfg₁ : f σ₁ = g σ₁)
    (hdf : ∀ σ ∈ Set.Ioo a b, HasDerivAt f (f' σ) σ)
    (hdg : ∀ σ ∈ Set.Ioo a b, HasDerivAt g (f' σ) σ) :
    ∀ σ ∈ Set.Ioo a b, f σ = g σ := by
  have hd : ∀ σ ∈ Set.Ioo a b, HasDerivAt (fun t => f t - g t) 0 σ :=
    fun σ hσ => by rw [← sub_self (f' σ)]; exact (hdf σ hσ).sub (hdg σ hσ)
  have hdiff : DifferentiableOn ℝ (fun t => f t - g t) (Set.Ioo a b) :=
    fun σ hσ => (hd σ hσ).differentiableAt.differentiableWithinAt
  intro σ hσ
  have heq := (convex_Ioo a b).is_const_of_fderivWithin_eq_zero hdiff
    (fun t ht => by
      rw [DifferentiableAt.fderivWithin (hd t ht).differentiableAt
        (isOpen_Ioo.uniqueDiffOn t ht), (hd t ht).hasFDerivAt.fderiv]
      exact ContinuousLinearMap.ext fun v => by simp) hσ hσ₁
  exact sub_eq_zero.mp (by simpa [hfg₁] using heq)

private lemma darboux_sign_const {a b σ₁ : ℝ} {f f' ψ : ℝ → ℂ}
    (hσ₁ : σ₁ ∈ Set.Ioo a b) (hcont : ContinuousAt ψ σ₁) (hψ₁ : ψ σ₁ ≠ 0)
    (hdf : ∀ σ ∈ Set.Ioo a b, HasDerivAt f (f' σ) σ)
    (heq₁ : f' σ₁ = ψ σ₁)
    (hpm : ∀ σ ∈ Set.Ioo a b, f' σ = ψ σ ∨ f' σ = -ψ σ) :
    ∀ᶠ σ in nhds σ₁, f' σ = ψ σ := by
  have hproj : ∃ L : ℂ →L[ℝ] ℝ, 0 < L (ψ σ₁) := by
    have hre_or_im : (ψ σ₁).re ≠ 0 ∨ (ψ σ₁).im ≠ 0 := by
      by_contra h
      exact hψ₁ (Complex.ext
        (by by_contra h1; exact h (Or.inl h1)) (by by_contra h2; exact h (Or.inr h2)))
    rcases hre_or_im with hre | him
    · rcases lt_or_gt_of_ne hre with hlt | hgt
      · exact ⟨-Complex.reCLM, by simp [hlt]⟩
      · exact ⟨Complex.reCLM, hgt⟩
    · rcases lt_or_gt_of_ne him with hlt | hgt
      · exact ⟨-Complex.imCLM, by simp [hlt]⟩
      · exact ⟨Complex.imCLM, hgt⟩
  rcases hproj with ⟨L, hLpos⟩
  have hev : ∀ᶠ σ in nhds σ₁, σ ∈ Set.Ioo a b ∧ 0 < L (ψ σ) :=
    Filter.Eventually.and (isOpen_Ioo.mem_nhds hσ₁)
      ((L.continuous.continuousAt.comp hcont).eventually (isOpen_Ioi.mem_nhds hLpos))
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun σ hσ => ?_⟩
  rcases hpm σ (hball hσ).1 with hpos | hneg
  · exact hpos
  · exfalso
    have hLd : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => L (f s)) (L (f' t)) t :=
      fun t ht => L.hasFDerivAt.comp_hasDerivAt t (hdf t ht)
    have hLσ : L (f' σ) < 0 := by rw [hneg, ContinuousLinearMap.map_neg]; linarith [(hball hσ).2]
    have hL₁ : 0 < L (f' σ₁) := by rw [heq₁]; exact hLpos
    have hsub_ball : ∀ t, min σ σ₁ ≤ t → t ≤ max σ σ₁ → dist t σ₁ < δ := by
      intro t h1 h2
      have hd : |σ - σ₁| < δ := by simpa [Real.dist_eq] using hσ
      rw [Real.dist_eq, abs_lt]; rw [abs_lt] at hd
      rcases le_total σ σ₁ with hle | hle
      · rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2; constructor <;> linarith
      · rw [min_eq_right hle] at h1; rw [max_eq_left hle] at h2; constructor <;> linarith
    have hnz : ∀ t, min σ σ₁ ≤ t → t ≤ max σ σ₁ → L (f' t) ≠ 0 := by
      intro t h1 h2
      have htb := hball (hsub_ball t h1 h2)
      rcases hpm t htb.1 with hp | hm
      · rw [hp]; linarith [htb.2]
      · rw [hm, ContinuousLinearMap.map_neg]; linarith [htb.2]
    rcases lt_trichotomy σ σ₁ with hlt | rfl | hgt
    · rcases exists_hasDerivWithinAt_eq_of_gt_of_lt (f := fun s => L (f s))
        (f' := fun s => L (f' s)) hlt.le
        (fun t ht => (hLd t (hball (hsub_ball t (by simp [hlt.le, ht.1])
          (by simp [hlt.le, ht.2]))).1).hasDerivWithinAt) hLσ hL₁ with ⟨t, ht, ht0⟩
      exact hnz t (by simp [hlt.le, ht.1.le]) (by simp [hlt.le, ht.2.le]) ht0
    · linarith
    · have hLd' : ∀ t ∈ Set.Icc σ₁ σ,
          HasDerivWithinAt (fun s => -L (f s)) (-L (f' t)) (Set.Icc σ₁ σ) t :=
        fun t ht => (hLd t (hball (hsub_ball t (by simp [hgt.le, ht.1])
          (by simp [hgt.le, ht.2]))).1).neg.hasDerivWithinAt
      rcases exists_hasDerivWithinAt_eq_of_gt_of_lt hgt.le hLd'
        (neg_lt_zero.mpr hL₁) (neg_pos.mpr hLσ) with ⟨t, ht, ht0⟩
      exact hnz t (by simp [hgt.le, ht.1.le]) (by simp [hgt.le, ht.2.le]) (neg_eq_zero.mp ht0)

-- Local holomorphic branch of a continuous algebraic function via complex inverse function theorem
private lemma hasFDerivAt_fst_mul_snd_pow {Q : ℂ → ℂ} {p : ℂ × ℂ}
    (hQ : AnalyticAt ℂ Q p.1) (k : ℕ) :
    HasFDerivAt (fun r : ℂ × ℂ => Q r.1 * r.2 ^ k)
      ((p.2 ^ k) • (deriv Q p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ) +
        (Q p.1 * (k : ℂ) * p.2 ^ (k - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
  have hq : HasFDerivAt (fun r : ℂ × ℂ => Q r.1)
      (deriv Q p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ) p :=
    hQ.differentiableAt.hasDerivAt.comp_hasFDerivAt p (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
  have hp : HasFDerivAt (fun r : ℂ × ℂ => r.2 ^ k)
      (((k : ℂ) * p.2 ^ (k - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ) p :=
    (hasDerivAt_pow k p.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
  have hmul := hq.mul hp
  have heq : Q p.1 • (((k : ℂ) * p.2 ^ (k - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ) +
      p.2 ^ k • (deriv Q p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ) =
      (p.2 ^ k) • (deriv Q p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ) +
        (Q p.1 * (k : ℂ) * p.2 ^ (k - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
    refine ContinuousLinearMap.ext fun r => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  change HasFDerivAt (fun r : ℂ × ℂ => Q r.1 * r.2 ^ k) _ p at hmul
  rwa [heq] at hmul

private lemma exists_ball_holo_alg_branch :
    ∀ (d : ℕ) {a b : ℝ} (_ : a < b) (Q : Fin (d + 1) → ℂ → ℂ) (f : ℝ → ℂ),
      (∀ j, ∀ σ ∈ Set.Ioo a b, AnalyticAt ℂ (Q j) (σ : ℂ)) →
      (∃ σ ∈ Set.Ioo a b, ∃ j, Q j (σ : ℂ) ≠ 0) →
      ContinuousOn f (Set.Ioo a b) →
      (∀ σ ∈ Set.Ioo a b, ∑ j : Fin (d + 1), Q j (σ : ℂ) * f σ ^ (j : ℕ) = 0) →
      ∃ (σ₁ δ : ℝ) (Φ : ℂ → ℂ), σ₁ ∈ Set.Ioo a b ∧ 0 < δ ∧
        Set.Ioo (σ₁ - δ) (σ₁ + δ) ⊆ Set.Ioo a b ∧
        (∀ z ∈ Metric.ball (σ₁ : ℂ) δ, AnalyticAt ℂ Φ z) ∧
        (∀ σ ∈ Set.Ioo (σ₁ - δ) (σ₁ + δ), Φ (σ : ℂ) = f σ) := by
  intro d
  induction d with
  | zero =>
    intro a b _ Q f _ ⟨σ, hσ, j, hne⟩ _ hsum
    exfalso
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have h0 := hsum σ hσ
    rw [Fin.sum_univ_one] at h0
    exact hne (by simpa using h0)
  | succ m ih =>
    intro a b hab Q f hQan hQnz hcont hsum
    by_cases htop : ∀ σ ∈ Set.Ioo a b, Q (Fin.last (m + 1)) (σ : ℂ) = 0
    · refine ih hab (fun j => Q j.castSucc) f (fun j σ hσ => hQan j.castSucc σ hσ) ?_ hcont ?_
      · rcases hQnz with ⟨σ, hσ, j, hne⟩
        refine j.lastCases (fun h => absurd (htop σ hσ) h) (fun i hi => ⟨σ, hσ, i, hi⟩) hne
      · intro σ hσ
        have h0 := hsum σ hσ
        rw [Fin.sum_univ_castSucc, htop σ hσ, zero_mul, add_zero] at h0
        exact h0
    · have hex : ∃ σ ∈ Set.Ioo a b, Q (Fin.last (m + 1)) (σ : ℂ) ≠ 0 := by
        by_contra h; exact htop fun σ hσ => by by_contra hne; exact h ⟨σ, hσ, hne⟩
      rcases hex with ⟨σ₀, hσ₀, hQtop⟩
      let Q' : Fin (m + 1) → ℂ → ℂ := fun j z => ((j.1 + 1 : ℕ) : ℂ) * Q j.succ z
      by_cases hder0 : ∀ σ ∈ Set.Ioo a b, ∑ j : Fin (m + 1), Q' j (σ : ℂ) * f σ ^ (j : ℕ) = 0
      · refine ih hab Q' f
          (fun j σ hσ => analyticAt_const.mul (hQan j.succ σ hσ))
          ⟨σ₀, hσ₀, Fin.last m, mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m)
            (by rw [Fin.succ_last]; exact hQtop)⟩
          hcont hder0
      · have hex₁ : ∃ σ ∈ Set.Ioo a b, ∑ j : Fin (m + 1), Q' j (σ : ℂ) * f σ ^ (j : ℕ) ≠ 0 := by
          by_contra h; exact hder0 fun σ hσ => by by_contra hne; exact h ⟨σ, hσ, hne⟩
        rcases hex₁ with ⟨σ₁, hσ₁, hΔ⟩
        let z₁ : ℂ := (σ₁ : ℂ)
        let y₁ : ℂ := f σ₁
        let Δ : ℂ := ∑ j : Fin (m + 1), Q' j z₁ * y₁ ^ (j : ℕ)
        let A : ℂ := ∑ j : Fin (m + 2), deriv (Q j) z₁ * y₁ ^ (j : ℕ)
        let Ψ : ℂ × ℂ → ℂ := fun p => ∑ j : Fin (m + 2), Q j p.1 * p.2 ^ (j : ℕ)
        let Θ : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, Ψ p)
        have hΨ_an : AnalyticAt ℂ Ψ (z₁, y₁) := by
          have hterm : ∀ j : Fin (m + 2),
              AnalyticAt ℂ (fun p : ℂ × ℂ => Q j p.1 * p.2 ^ (j : ℕ)) (z₁, y₁) :=
            fun j => ((hQan j σ₁ hσ₁).comp (x := (z₁, y₁)) analyticAt_fst).mul
              (analyticAt_snd.pow (j : ℕ))
          have hfin : ∀ s : Finset (Fin (m + 2)),
              AnalyticAt ℂ (fun p : ℂ × ℂ => ∑ j ∈ s, Q j p.1 * p.2 ^ (j : ℕ)) (z₁, y₁) := by
            intro s
            induction s using Finset.induction_on with
            | empty => exact analyticAt_const
            | insert j s hj ihs =>
              have := (hterm j).add ihs
              exact this.congr (Filter.Eventually.of_forall fun p => by
                exact (Finset.sum_insert (f := fun i => Q i p.1 * p.2 ^ (i : ℕ)) hj).symm)
          exact hfin Finset.univ
        let LΨ : ℂ × ℂ →L[ℂ] ℂ :=
          A • ContinuousLinearMap.fst ℂ ℂ ℂ + Δ • ContinuousLinearMap.snd ℂ ℂ ℂ
        have hΨ_sd : HasStrictFDerivAt Ψ LΨ (z₁, y₁) := by
          have hfd : HasFDerivAt Ψ LΨ (z₁, y₁) := by
            have h1 : HasFDerivAt Ψ
                (∑ j : Fin (m + 2),
                  ((y₁ ^ (j : ℕ)) • ((deriv (Q j) z₁) • ContinuousLinearMap.fst ℂ ℂ ℂ) +
                    (Q j z₁ * ((j : ℕ) : ℂ) * y₁ ^ ((j : ℕ) - 1)) •
                      ContinuousLinearMap.snd ℂ ℂ ℂ)) (z₁, y₁) := by
              exact HasFDerivAt.fun_sum fun j _ =>
                hasFDerivAt_fst_mul_snd_pow (p := (z₁, y₁)) (hQan j σ₁ hσ₁) (j : ℕ)
            convert h1 using 1
            refine ContinuousLinearMap.ext fun p => ?_
            simp only [LΨ, add_apply, sum_apply, smul_apply, ContinuousLinearMap.coe_fst',
              ContinuousLinearMap.coe_snd', smul_eq_mul, Finset.sum_add_distrib]
            congr 1
            · simp only [A, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
            · simp only [Δ, Q', Finset.sum_mul]
              conv_rhs => rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add,
                Fin.val_succ, add_tsub_cancel_right, Nat.cast_add, Nat.cast_one]
              exact Finset.sum_congr rfl fun j _ => by ring
          have hsd := hΨ_an.hasStrictFDerivAt
          rwa [hsd.hasFDerivAt.unique hfd] at hsd
        let LΘ : ℂ × ℂ →L[ℂ] ℂ × ℂ := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod LΨ
        let LΘ_inv : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
          (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
            (Δ⁻¹ • (ContinuousLinearMap.snd ℂ ℂ ℂ - A • ContinuousLinearMap.fst ℂ ℂ ℂ))
        let eΘ : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := ContinuousLinearEquiv.equivOfInverse LΘ LΘ_inv
          (fun ⟨u, v⟩ => by
            ext
            · rfl
            · simp only [LΘ, LΘ_inv, LΨ, ContinuousLinearMap.prod_apply,
                ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
                add_apply, sub_apply,
                smul_apply, smul_eq_mul]
              field_simp [show Δ ≠ 0 from hΔ]; ring)
          (fun ⟨u, w⟩ => by
            ext
            · rfl
            · simp only [LΘ, LΘ_inv, LΨ, ContinuousLinearMap.prod_apply,
                ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
                add_apply, sub_apply,
                smul_apply, smul_eq_mul]
              field_simp [show Δ ≠ 0 from hΔ]; ring)
        have hΘ_sd : HasStrictFDerivAt Θ (eΘ : ℂ × ℂ →L[ℂ] ℂ × ℂ) (z₁, y₁) :=
          (hasStrictFDerivAt_fst).prodMk hΨ_sd
        have hΘ_pt : Θ (z₁, y₁) = (z₁, 0) := Prod.ext rfl (hsum σ₁ hσ₁)
        let oph := hΘ_sd.toOpenPartialHomeomorph Θ
        have hmem_src : (z₁, y₁) ∈ oph.source := hΘ_sd.mem_toOpenPartialHomeomorph_source
        have hmem_tgt : (z₁, 0) ∈ oph.target := by
          rw [← hΘ_pt]; exact oph.map_source hmem_src
        have hΘ_an_all : ∀ᶠ p in nhds (z₁, y₁), AnalyticAt ℂ Θ p :=
          (analyticAt_fst.prod hΨ_an).eventually_analyticAt
        -- Invertibility of fderiv ℂ Θ near (z₁, y₁) gives complex differentiability of oph.symm
        let detF : ℂ × ℂ → ℂ := fun p =>
          ∑ j : Fin (m + 1), Q' j p.1 * p.2 ^ (j : ℕ)
        have hdet_cont : ContinuousAt detF (z₁, y₁) := by
          exact tendsto_finsetSum Finset.univ fun j _ =>
            ContinuousAt.mul
              (continuousAt_const.mul
                ((hQan j.succ σ₁ hσ₁).continuousAt.comp_of_eq continuousAt_fst rfl))
              (continuousAt_snd.pow _)
        have hsrc_good : ∀ᶠ p in nhds (z₁, y₁),
            p ∈ oph.source ∧ (∀ j, AnalyticAt ℂ (Q j) p.1) ∧ detF p ≠ 0 := by
          have hallQ : ∀ᶠ p : ℂ × ℂ in nhds (z₁, y₁), ∀ j, AnalyticAt ℂ (Q j) p.1 := by
            rw [Filter.eventually_all]
            exact fun j => continuousAt_fst.eventually (hQan j σ₁ hσ₁).eventually_analyticAt
          exact Filter.Eventually.and (oph.open_source.mem_nhds hmem_src)
            (hallQ.and (hdet_cont.eventually_ne hΔ))
        have _ := hΘ_an_all
        have hsymm_good : ∀ᶠ q in nhds (z₁, 0),
            q ∈ oph.target ∧ oph.symm q ∈ oph.source ∧
              (∀ j, AnalyticAt ℂ (Q j) (oph.symm q).1) ∧ detF (oph.symm q) ≠ 0 := by
          have hsc : ContinuousAt oph.symm (z₁, 0) := oph.continuousAt_symm hmem_tgt
          have hsp : oph.symm (z₁, 0) = (z₁, y₁) := by
            rw [← hΘ_pt]; exact oph.left_inv hmem_src
          rw [← hsp] at hsrc_good
          exact Filter.Eventually.and (oph.open_target.mem_nhds hmem_tgt) (hsc.eventually hsrc_good)
        let Φ : ℂ → ℂ := fun z => (oph.symm (z, 0)).2
        have hΦ_diff : ∀ᶠ z in nhds z₁, DifferentiableAt ℂ Φ z := by
          have hc0 : ContinuousAt (fun z : ℂ => (z, (0 : ℂ))) z₁ :=
            continuousAt_id.prodMk continuousAt_const
          filter_upwards [hc0.eventually hsymm_good] with z ⟨hqt, hps, hQp, hdetp⟩
          set p := oph.symm (z, 0)
          let Ap : ℂ := ∑ j : Fin (m + 2), deriv (Q j) p.1 * p.2 ^ (j : ℕ)
          let Δp : ℂ := detF p
          let Lp : ℂ × ℂ →L[ℂ] ℂ :=
            Ap • ContinuousLinearMap.fst ℂ ℂ ℂ + Δp • ContinuousLinearMap.snd ℂ ℂ ℂ
          have hΨp : HasFDerivAt Ψ Lp p := by
            have h1 : HasFDerivAt Ψ
                (∑ j : Fin (m + 2),
                  ((p.2 ^ (j : ℕ)) • ((deriv (Q j) p.1) • ContinuousLinearMap.fst ℂ ℂ ℂ) +
                    (Q j p.1 * ((j : ℕ) : ℂ) * p.2 ^ ((j : ℕ) - 1)) •
                      ContinuousLinearMap.snd ℂ ℂ ℂ)) p := by
              exact HasFDerivAt.fun_sum fun j _ => hasFDerivAt_fst_mul_snd_pow (hQp j) (j : ℕ)
            convert h1 using 1
            refine ContinuousLinearMap.ext fun p_1 => ?_
            simp only [Lp, add_apply, sum_apply, smul_apply, ContinuousLinearMap.coe_fst',
              ContinuousLinearMap.coe_snd', smul_eq_mul, Finset.sum_add_distrib]
            congr 1
            · simp only [Ap, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
            · simp only [Δp, detF, Q', Finset.sum_mul]
              conv_rhs => rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add,
                Fin.val_succ, add_tsub_cancel_right, Nat.cast_add, Nat.cast_one]
              exact Finset.sum_congr rfl fun j _ => by ring
          let LΘp : ℂ × ℂ →L[ℂ] ℂ × ℂ := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod Lp
          let LΘp_i : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
            (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
              (Δp⁻¹ • (ContinuousLinearMap.snd ℂ ℂ ℂ - Ap • ContinuousLinearMap.fst ℂ ℂ ℂ))
          let ep : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := ContinuousLinearEquiv.equivOfInverse LΘp LΘp_i
            (fun ⟨u, v⟩ => Prod.ext rfl (by
              change Δp⁻¹ * ((Ap * u + Δp * v) - Ap * u) = v
              field_simp [show Δp ≠ 0 from hdetp]; ring))
            (fun ⟨u, w⟩ => Prod.ext rfl (by
              change Ap * u + Δp * (Δp⁻¹ * (w - Ap * u)) = w
              field_simp [show Δp ≠ 0 from hdetp]; ring))
          have hΘp : HasFDerivAt Θ (ep : ℂ × ℂ →L[ℂ] ℂ × ℂ) p :=
            (hasFDerivAt_fst).prodMk hΨp
          have hsymm_d : HasFDerivAt oph.symm (ep.symm : ℂ × ℂ →L[ℂ] ℂ × ℂ) (z, 0) :=
            oph.hasFDerivAt_symm hqt hΘp
          have _ := hps
          have hpair_d : DifferentiableAt ℂ (fun w : ℂ => (w, (0 : ℂ))) z :=
            differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ))
          exact differentiableAt_snd.comp z (hsymm_d.differentiableAt.comp z hpair_d)
        rcases Metric.eventually_nhds_iff.mp hΦ_diff with ⟨δ₁, hδ₁, hΦ_d1⟩
        have hΦ_an : ∀ z ∈ Metric.ball z₁ δ₁, AnalyticAt ℂ Φ z := fun z hz =>
          (show DifferentiableOn ℂ Φ (Metric.ball z₁ δ₁) from
            fun w hw => (hΦ_d1 hw).differentiableWithinAt).analyticAt
            (Metric.isOpen_ball.mem_nhds hz)
        have hreal_eq : ∀ᶠ σ : ℝ in nhds σ₁, Φ (σ : ℂ) = f σ := by
          have hf_cont : ContinuousAt f σ₁ := hcont.continuousAt (isOpen_Ioo.mem_nhds hσ₁)
          have hpair_src : ∀ᶠ σ : ℝ in nhds σ₁, ((σ : ℂ), f σ) ∈ oph.source :=
            (Complex.continuous_ofReal.continuousAt.prodMk hf_cont).eventually
              (oph.open_source.mem_nhds hmem_src)
          have htgt_real : ∀ᶠ σ : ℝ in nhds σ₁, ((σ : ℂ), (0 : ℂ)) ∈ oph.target :=
            (Complex.continuous_ofReal.continuousAt.prodMk continuousAt_const).eventually
              (oph.open_target.mem_nhds hmem_tgt)
          filter_upwards [isOpen_Ioo.mem_nhds hσ₁, hpair_src, htgt_real] with σ hσ hps hqt
          have heq_p : oph.symm ((σ : ℂ), 0) = ((σ : ℂ), f σ) := by
            have h1 : Θ ((σ : ℂ), f σ) = ((σ : ℂ), 0) := Prod.ext rfl (hsum σ hσ)
            have _ := hqt
            rw [← h1]; exact oph.left_inv hps
          exact congrArg Prod.snd heq_p
        rcases Metric.eventually_nhds_iff.mp
          (Filter.Eventually.and (isOpen_Ioo.mem_nhds hσ₁) hreal_eq) with ⟨δ₂, hδ₂, hδ₂_spec⟩
        let δ : ℝ := min δ₁ δ₂
        have hδ : 0 < δ := lt_min hδ₁ hδ₂
        have hIoo_ball : ∀ σ ∈ Set.Ioo (σ₁ - δ) (σ₁ + δ), dist σ σ₁ < δ₂ := fun σ hσ => by
          rw [Real.dist_eq, abs_lt]; have := min_le_right δ₁ δ₂
          constructor <;> linarith [hσ.1, hσ.2]
        refine ⟨σ₁, δ, Φ, hσ₁, hδ,
          fun σ hσ => (hδ₂_spec (hIoo_ball σ hσ)).1,
          fun z hz => hΦ_an z (lt_of_lt_of_le hz (min_le_left δ₁ δ₂)),
          fun σ hσ => (hδ₂_spec (hIoo_ball σ hσ)).2⟩

-- 3. Structural induction on OMA.S_mo_272100.IsEllipticElementaryOn
private def IsLocalELOn' (a b : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ c₁ d₁ : ℝ, a ≤ c₁ → c₁ < d₁ → d₁ ≤ b →
    ∃ (c₂ d₂ : ℝ) (Φ : ℂ → ℂ),
      c₁ ≤ c₂ ∧ c₂ < d₂ ∧ d₂ ≤ d₁ ∧
      (∀ σ ∈ Set.Ioo c₂ d₂, Φ (σ : ℂ) = f σ) ∧
      (∀ σ ∈ Set.Ioo c₂ d₂, ∃ hΦ : AnalyticAt ℂ Φ (σ : ℂ),
        ∀ (K₀ : IntermediateField ℂ (MeroGerm (σ : ℂ))),
          DiffClosed (meroDiff (σ : ℂ)) K₀ →
          meroOf (σ : ℂ) id analyticAt_id ∈ K₀ →
          ∃ K : IntermediateField ℂ (MeroGerm (σ : ℂ)),
            IsELTower (meroDiff (σ : ℂ)) K₀ K ∧ meroOf (σ : ℂ) Φ hΦ ∈ K)

private lemma real_deriv_agree {c d σ : ℝ} {Φ : ℂ → ℂ} {u u' : ℝ → ℂ}
    (hσ : σ ∈ Set.Ioo c d) (hΦ : AnalyticAt ℂ Φ (σ : ℂ))
    (heq : ∀ t ∈ Set.Ioo c d, Φ (t : ℂ) = u t) (hdu : HasDerivAt u (u' σ) σ) :
    deriv Φ (σ : ℂ) = u' σ := by
  have h1 : HasDerivAt (fun t : ℝ => Φ (t : ℂ)) (deriv Φ (σ : ℂ)) σ :=
    hΦ.differentiableAt.hasDerivAt.comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => Φ (t : ℂ)) (u' σ) σ :=
    hdu.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hσ) fun t ht => heq t ht)
  exact h1.unique h2

private lemma shrink_ball_sub_Ioo {c d σ₁ δ : ℝ} (hσ₁ : σ₁ ∈ Set.Ioo c d) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ c ≤ σ₁ - r ∧ σ₁ + r ≤ d ∧
      (∀ σ ∈ Set.Ioo (σ₁ - r) (σ₁ + r), ((σ : ℂ) ∈ Metric.ball (σ₁ : ℂ) δ)) := by
  let r : ℝ := min δ (min (σ₁ - c) (d - σ₁))
  have hr : 0 < r := lt_min hδ (lt_min (sub_pos.mpr hσ₁.1) (sub_pos.mpr hσ₁.2))
  have hrδ : r ≤ δ := min_le_left _ _
  have hrc : r ≤ σ₁ - c := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrd : r ≤ d - σ₁ := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨r, hr, hrδ, by linarith, by linarith, fun σ hσ => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_lt]
  constructor <;> linarith [hσ.1, hσ.2]

private lemma localEL_elliptic {a b : ℝ} (kind : EllKind) (m n : ℂ)
    {u u' w f : ℝ → ℂ}
    (ihu : IsLocalELOn' a b u)
    (hw2 : ∀ σ ∈ Set.Ioo a b, w σ ^ 2 = (1 - u σ ^ 2) * (1 - m * u σ ^ 2))
    (hw0 : ∀ σ ∈ Set.Ioo a b, w σ ≠ 0)
    (hnth : kind = EllKind.third → ∀ σ ∈ Set.Ioo a b, 1 - n * u σ ^ 2 ≠ 0)
    (hdu : ∀ σ ∈ Set.Ioo a b, HasDerivAt u (u' σ) σ)
    (hdf : ∀ σ ∈ Set.Ioo a b, HasDerivAt f
      (match kind with
        | EllKind.first => u' σ / w σ
        | EllKind.second => (1 - m * u σ ^ 2) * u' σ / w σ
        | EllKind.third => u' σ / ((1 - n * u σ ^ 2) * w σ)) σ) :
    IsLocalELOn' a b f := by
  intro c₁ d₁ hac hcd hdb
  rcases ihu c₁ d₁ hac hcd hdb with ⟨c', d', U, hc', hcd', hd', hUeq, hUtow⟩
  have hsub' : Set.Ioo c' d' ⊆ Set.Ioo a b :=
    fun σ hσ => ⟨lt_of_le_of_lt (le_trans hac hc') hσ.1, lt_of_lt_of_le hσ.2 (le_trans hd' hdb)⟩
  by_cases hu'0 : ∀ σ ∈ Set.Ioo c' d', u' σ = 0
  · let σ_m : ℝ := (c' + d') / 2
    have hσ_m : σ_m ∈ Set.Ioo c' d' := ⟨by simp only [σ_m]; linarith, by simp only [σ_m]; linarith⟩
    let c₀ : ℂ := f σ_m
    have hf_const : ∀ σ ∈ Set.Ioo c' d', f σ = c₀ :=
      real_eq_of_deriv_eq_on_Ioo (f' := fun _ => 0) hσ_m rfl
        (fun σ hσ => by
          have hd := hdf σ (hsub' hσ)
          cases kind <;> simpa [hu'0 σ hσ] using hd)
        (fun σ _ => hasDerivAt_const σ c₀)
    refine ⟨c', d', fun _ => c₀, hc', hcd', hd', fun σ hσ => (hf_const σ hσ).symm,
      fun σ _ => ⟨analyticAt_const, fun K₀ _ _ =>
        ⟨K₀, IsELTower.refl K₀, K₀.algebraMap_mem c₀⟩⟩⟩
  · have hex : ∃ σ ∈ Set.Ioo c' d', u' σ ≠ 0 := by
      by_contra h; exact hu'0 fun σ hσ => by by_contra hne; exact h ⟨σ, hσ, hne⟩
    rcases hex with ⟨σ₁, hσ₁, hu'₁⟩
    have hσ₁_ab : σ₁ ∈ Set.Ioo a b := hsub' hσ₁
    rcases hUtow σ₁ hσ₁ with ⟨hU₁, _⟩
    let g : ℂ → ℂ := fun z => (1 - U z ^ 2) * (1 - m * U z ^ 2)
    have hg₁ : AnalyticAt ℂ g (σ₁ : ℂ) :=
      (analyticAt_const.sub (hU₁.pow 2)).mul
        (analyticAt_const.sub (analyticAt_const.mul (hU₁.pow 2)))
    have hsq₁ : w σ₁ ^ 2 = g (σ₁ : ℂ) := by simpa [g, hUeq σ₁ hσ₁] using hw2 σ₁ hσ₁_ab
    rcases exists_ball_holo_sqrt hg₁ (hw0 σ₁ hσ₁_ab) hsq₁ with ⟨δ₁, W, hδ₁, hW₁, hWball⟩
    let ψ : ℂ → ℂ := fun z =>
      match kind with
      | EllKind.first => deriv U z / W z
      | EllKind.second => (1 - m * U z ^ 2) * deriv U z / W z
      | EllKind.third => deriv U z / ((1 - n * U z ^ 2) * W z)
    have hdU₁ : deriv U (σ₁ : ℂ) = u' σ₁ := real_deriv_agree hσ₁ hU₁ hUeq (hdu σ₁ hσ₁_ab)
    have hW₁_an : AnalyticAt ℂ W (σ₁ : ℂ) := (hWball _ (Metric.mem_ball_self hδ₁)).1
    have hW₁_ne : W (σ₁ : ℂ) ≠ 0 := hW₁.symm ▸ hw0 σ₁ hσ₁_ab
    have hψ₁_an : AnalyticAt ℂ ψ (σ₁ : ℂ) := by
      cases kind
      · exact hU₁.deriv.div hW₁_an hW₁_ne
      · exact ((analyticAt_const.sub (analyticAt_const.mul (hU₁.pow 2))).mul hU₁.deriv).div
          hW₁_an hW₁_ne
      · have hn₁ : 1 - n * U (σ₁ : ℂ) ^ 2 ≠ 0 := by
          rw [hUeq σ₁ hσ₁]; exact hnth rfl σ₁ hσ₁_ab
        exact hU₁.deriv.div
          ((analyticAt_const.sub (analyticAt_const.mul (hU₁.pow 2))).mul hW₁_an)
          (mul_ne_zero hn₁ hW₁_ne)
    have hψ₁_ne : ψ (σ₁ : ℂ) ≠ 0 := by
      cases kind
      · simp only [ψ, hdU₁]; exact div_ne_zero hu'₁ hW₁_ne
      · simp only [ψ, hdU₁]
        have hm₁ : 1 - m * U (σ₁ : ℂ) ^ 2 ≠ 0 := fun h0 =>
          hw0 σ₁ hσ₁_ab (sq_eq_zero_iff.mp (by rw [hsq₁]; simp [g, h0]))
        exact div_ne_zero (mul_ne_zero hm₁ hu'₁) hW₁_ne
      · simp only [ψ, hdU₁]
        have hn₁ : 1 - n * U (σ₁ : ℂ) ^ 2 ≠ 0 := by rw [hUeq σ₁ hσ₁]; exact hnth rfl σ₁ hσ₁_ab
        exact div_ne_zero hu'₁ (mul_ne_zero hn₁ hW₁_ne)
    rcases exists_ball_holo_primitive hψ₁_an (f σ₁) with ⟨δ₂, Φ, hδ₂, hΦ₁, hΦball⟩
    rcases shrink_ball_sub_Ioo hσ₁ (lt_min hδ₁ hδ₂) with ⟨r₁, hr₁, hr₁_le, hrc₁, hrd₁, hmem₁⟩
    let f' : ℝ → ℂ := fun σ =>
      match kind with
      | EllKind.first => u' σ / w σ
      | EllKind.second => (1 - m * u σ ^ 2) * u' σ / w σ
      | EllKind.third => u' σ / ((1 - n * u σ ^ 2) * w σ)
    have hpm : ∀ σ ∈ Set.Ioo (σ₁ - r₁) (σ₁ + r₁),
        f' σ = ψ (σ : ℂ) ∨ f' σ = -ψ (σ : ℂ) := by
      intro σ hσ
      have hσ' : σ ∈ Set.Ioo c' d' := ⟨lt_of_le_of_lt hrc₁ hσ.1, lt_of_lt_of_le hσ.2 hrd₁⟩
      rcases hUtow σ hσ' with ⟨hUσ, _⟩
      have hdUσ : deriv U (σ : ℂ) = u' σ := real_deriv_agree hσ' hUσ hUeq (hdu σ (hsub' hσ'))
      have hwW : w σ ^ 2 = W (σ : ℂ) ^ 2 := by
        rw [(hWball _ (Metric.ball_subset_ball (min_le_left _ _) (hmem₁ σ hσ))).2.1]
        simpa [g, hUeq σ hσ'] using hw2 σ (hsub' hσ')
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hwW with hwe | hwe
      · left; cases kind <;> simp [f', ψ, hdUσ, hUeq σ hσ', hwe]
      · right; cases kind <;> simp [f', ψ, hdUσ, hUeq σ hσ', hwe, div_neg, mul_neg]
    have hsign := darboux_sign_const (a := σ₁ - r₁) (b := σ₁ + r₁) (σ₁ := σ₁)
      (f := f) (f' := f') (ψ := fun σ => ψ (σ : ℂ))
      ⟨by linarith, by linarith⟩
      (hψ₁_an.continuousAt.comp Complex.continuous_ofReal.continuousAt)
      hψ₁_ne
      (fun σ hσ => by
        have hd := hdf σ (hsub' ⟨lt_of_le_of_lt hrc₁ hσ.1, lt_of_lt_of_le hσ.2 hrd₁⟩)
        cases kind <;> exact hd)
      (by cases kind <;> simp [f', ψ, hdU₁, hUeq σ₁ hσ₁, hW₁])
      hpm
    rcases Metric.eventually_nhds_iff.mp hsign with ⟨δ₃, hδ₃, hsign_b⟩
    rcases shrink_ball_sub_Ioo (c := σ₁ - r₁) (d := σ₁ + r₁) (σ₁ := σ₁) (δ := δ₃)
      ⟨by linarith, by linarith⟩ hδ₃ with ⟨r₂, hr₂, hr₂_le, hrc₂, hrd₂, _⟩
    let c₂ : ℝ := σ₁ - r₂
    let d₂ : ℝ := σ₁ + r₂
    have h2_sub_1 : Set.Ioo c₂ d₂ ⊆ Set.Ioo (σ₁ - r₁) (σ₁ + r₁) :=
      fun σ hσ => ⟨lt_of_le_of_lt hrc₂ hσ.1, lt_of_lt_of_le hσ.2 hrd₂⟩
    have hΦ_eq_f : ∀ σ ∈ Set.Ioo c₂ d₂, Φ (σ : ℂ) = f σ := by
      refine real_eq_of_deriv_eq_on_Ioo (f' := fun σ => ψ (σ : ℂ))
        (show σ₁ ∈ Set.Ioo c₂ d₂ from ⟨by simp only [c₂]; linarith, by simp only [d₂]; linarith⟩)
        hΦ₁
        (fun σ hσ => by
          have hm2 : ((σ : ℂ) ∈ Metric.ball (σ₁ : ℂ) δ₂) :=
            Metric.ball_subset_ball (min_le_right _ _) (hmem₁ σ (h2_sub_1 hσ))
          simpa using (hΦball _ hm2).2.comp_ofReal)
        (fun σ hσ => by
          have hd : dist σ σ₁ < δ₃ := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hσ.1, hσ.2]
          have hσ1 := h2_sub_1 hσ
          have hf_d : HasDerivAt f (f' σ) σ := by
            have := hdf σ (hsub' ⟨lt_of_le_of_lt hrc₁ hσ1.1, lt_of_lt_of_le hσ1.2 hrd₁⟩)
            cases kind <;> exact this
          rwa [hsign_b hd] at hf_d)
    refine ⟨c₂, d₂, Φ, by linarith, by simp only [c₂, d₂]; linarith, by linarith, hΦ_eq_f, ?_⟩
    intro σ hσ
    have hσ1 := h2_sub_1 hσ
    have hσ' : σ ∈ Set.Ioo c' d' := ⟨lt_of_le_of_lt hrc₁ hσ1.1, lt_of_lt_of_le hσ1.2 hrd₁⟩
    have hm1 : (σ : ℂ) ∈ Metric.ball (σ₁ : ℂ) δ₁ :=
      Metric.ball_subset_ball (min_le_left _ _) (hmem₁ σ hσ1)
    have hm2 : (σ : ℂ) ∈ Metric.ball (σ₁ : ℂ) δ₂ :=
      Metric.ball_subset_ball (min_le_right _ _) (hmem₁ σ hσ1)
    rcases hWball _ hm1 with ⟨hWσ, _, hWσ_ne⟩
    rcases hΦball _ hm2 with ⟨hΦσ, _⟩
    refine ⟨hΦσ, fun K₀ hK₀ hid => ?_⟩
    rcases hUtow σ hσ' with ⟨hUσ, hUK⟩
    rcases hUK K₀ hK₀ hid with ⟨K₁, ht₁, hUm⟩
    let D := meroDiff (σ : ℂ)
    let uG := meroOf (σ : ℂ) U hUσ
    let wG := meroOf (σ : ℂ) W hWσ
    let ΦG := meroOf (σ : ℂ) Φ hΦσ
    have hwG_sq : wG ^ 2 = (1 - uG ^ 2) * (1 - m • uG ^ 2) := by
      have hev : ∀ᶠ z in nhds (σ : ℂ), W z ^ 2 = (1 - U z ^ 2) * (1 - m * U z ^ 2) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hm1] with z hz
        exact (hWball _ hz).2.1
      have h1 : meroOf (σ : ℂ) (fun z => W z ^ 2) (hWσ.pow 2) =
          meroOf (σ : ℂ) g ((analyticAt_const.sub (hUσ.pow 2)).mul
            (analyticAt_const.sub (analyticAt_const.mul (hUσ.pow 2)))) :=
        meroOf_eq_of_eventuallyEq _ _ hev
      have hl : meroOf (σ : ℂ) (fun z => W z ^ 2) (hWσ.pow 2) = wG ^ 2 := by
        simp only [sq]; exact meroOf_mul hWσ hWσ
      have hr : meroOf (σ : ℂ) g ((analyticAt_const.sub (hUσ.pow 2)).mul
          (analyticAt_const.sub (analyticAt_const.mul (hUσ.pow 2)))) =
          (1 - uG ^ 2) * (1 - m • uG ^ 2) := by
        simp only [uG, Algebra.smul_def]
        rw [← meroOf_pow hUσ 2, ← meroOf_const (σ : ℂ) m,
          ← meroOf_mul (f := fun _ => m) (g := fun z => U z ^ 2) analyticAt_const (hUσ.pow 2),
          ← meroOf_one (σ : ℂ),
          ← meroOf_sub (f := fun _ => 1) (g := fun z => U z ^ 2) analyticAt_const (hUσ.pow 2),
          ← meroOf_sub (f := fun _ => 1) (g := fun z => m * U z ^ 2) analyticAt_const
            (analyticAt_const.mul (hUσ.pow 2)),
          ← meroOf_mul]
      rw [← hl, h1, hr]
    have hwG_ne : wG ≠ 0 := meroOf_ne_zero hWσ hWσ_ne
    have hrhs_mem : (1 - uG ^ 2) * (1 - m • uG ^ 2) ∈ K₁ :=
      K₁.mul_mem (K₁.sub_mem K₁.one_mem (pow_mem hUm 2))
        (K₁.sub_mem K₁.one_mem (Subalgebra.smul_mem K₁.toSubalgebra (pow_mem hUm 2) _))
    have hwG_int : IsIntegral K₁ wG :=
      ⟨Polynomial.X ^ 2 - Polynomial.C ⟨_, hrhs_mem⟩,
        Polynomial.monic_X_pow_sub_C _ two_ne_zero, by simp [hwG_sq]⟩
    let K₂ := ifieldAdjoin K₁ wG
    have ht₂ : IsELTower D K₀ K₂ := IsELTower.step wG ht₁ (IsELStep.alg wG hwG_int)
    let tK : RawEll K₂ :=
      { d := 1
        kind := kind
        m := m
        n := n
        u := ⟨uG, ifield_le_adjoin K₁ wG hUm⟩
        w := ⟨wG, mem_ifieldAdjoin_self K₁ wG⟩ }
    have hnthG : kind = EllKind.third → 1 - n • uG ^ 2 ≠ 0 := fun hk => by
      have hn_ne : 1 - n * U (σ : ℂ) ^ 2 ≠ 0 := by
        rw [hUeq σ hσ']; exact hnth hk σ (hsub' hσ')
      have heq : 1 - n • uG ^ 2 = meroOf (σ : ℂ) (fun z => 1 - n * U z ^ 2)
          (analyticAt_const.sub (analyticAt_const.mul (hUσ.pow 2))) := by
        simp only [uG, Algebra.smul_def]
        rw [← meroOf_pow hUσ 2, ← meroOf_const (σ : ℂ) n,
          ← meroOf_mul (f := fun _ => n) (g := fun z => U z ^ 2) analyticAt_const (hUσ.pow 2),
          ← meroOf_one (σ : ℂ),
          ← meroOf_sub (f := fun _ => 1) (g := fun z => n * U z ^ 2) analyticAt_const
            (analyticAt_const.mul (hUσ.pow 2))]
      rw [heq]; exact meroOf_ne_zero _ hn_ne
    have hdΦ : D.der ΦG = (match tK.kind with
        | EllKind.first => tK.d • (D.der (tK.u : MeroGerm (σ : ℂ)) / (tK.w : MeroGerm (σ : ℂ)))
        | EllKind.second =>
          tK.d • ((1 - tK.m • (tK.u : MeroGerm (σ : ℂ)) ^ 2) *
            D.der (tK.u : MeroGerm (σ : ℂ)) / (tK.w : MeroGerm (σ : ℂ)))
        | EllKind.third =>
          tK.d • (D.der (tK.u : MeroGerm (σ : ℂ)) /
            ((1 - tK.n • (tK.u : MeroGerm (σ : ℂ)) ^ 2) * (tK.w : MeroGerm (σ : ℂ))))) := by
      have hdΦ_ev : ∀ᶠ z in nhds (σ : ℂ), deriv Φ z = ψ z := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hm2] with z hz
        exact (hΦball _ hz).2.deriv
      change (meroDiff (σ : ℂ)).der (meroOf (σ : ℂ) Φ hΦσ) = _
      rw [meroDiff_of]
      cases kind
      · simp only [tK, one_smul, D, uG, wG, meroDiff_of, div_eq_mul_inv]
        rw [← meroOf_inv hWσ hWσ_ne, ← meroOf_mul]
        exact meroOf_eq_of_eventuallyEq _ _
          (hdΦ_ev.mono fun z hz => by simpa only [ψ, div_eq_mul_inv] using hz)
      · simp only [tK, D, uG, wG, meroDiff_of, div_eq_mul_inv, Algebra.smul_def, map_one, one_mul]
        rw [← meroOf_inv hWσ hWσ_ne, ← meroOf_pow hUσ 2, ← meroOf_const (σ : ℂ) m,
          ← meroOf_mul (f := fun _ => m) (g := fun z => U z ^ 2) analyticAt_const (hUσ.pow 2),
          ← meroOf_one (σ : ℂ),
          ← meroOf_sub (f := fun _ => 1) (g := fun z => m * U z ^ 2) analyticAt_const
            (analyticAt_const.mul (hUσ.pow 2)),
          ← meroOf_mul, ← meroOf_mul]
        exact meroOf_eq_of_eventuallyEq _ _
          (hdΦ_ev.mono fun z hz => by simpa only [ψ, div_eq_mul_inv] using hz)
      · have hn_ne : 1 - n * U (σ : ℂ) ^ 2 ≠ 0 := by
          rw [hUeq σ hσ']; exact hnth rfl σ (hsub' hσ')
        have hden_an : AnalyticAt ℂ (fun z => (1 - n * U z ^ 2) * W z) (σ : ℂ) :=
          (analyticAt_const.sub (analyticAt_const.mul (hUσ.pow 2))).mul hWσ
        have hden_eq : (1 - n • uG ^ 2) * wG =
            meroOf (σ : ℂ) (fun z => (1 - n * U z ^ 2) * W z) hden_an := by
          simp only [uG, wG, Algebra.smul_def]
          rw [← meroOf_pow hUσ 2, ← meroOf_const (σ : ℂ) n,
            ← meroOf_mul (f := fun _ => n) (g := fun z => U z ^ 2) analyticAt_const (hUσ.pow 2),
            ← meroOf_one (σ : ℂ),
            ← meroOf_sub (f := fun _ => 1) (g := fun z => n * U z ^ 2) analyticAt_const
              (analyticAt_const.mul (hUσ.pow 2)),
            ← meroOf_mul]
        simp only [tK, one_smul, D, uG, hden_eq, meroDiff_of, div_eq_mul_inv]
        rw [← meroOf_inv hden_an (mul_ne_zero hn_ne hWσ_ne), ← meroOf_mul]
        exact meroOf_eq_of_eventuallyEq _ _
          (hdΦ_ev.mono fun z hz => by simpa only [ψ, div_eq_mul_inv] using hz)
    exact ⟨ifieldAdjoin K₂ ΦG,
      IsELTower.step ΦG ht₂ (IsELStep.ell tK ΦG hwG_sq hwG_ne hnthG hdΦ),
      mem_ifieldAdjoin_self K₂ ΦG⟩

private lemma isLocalELOn_of_ellipticElementary {a b : ℝ} {f : ℝ → ℂ}
    (hf : OMA.S_mo_272100.IsEllipticElementaryOn (Set.Ioo a b) f) :
    IsLocalELOn' a b f := by
  induction hf with
  | const c =>
    exact fun c₁ d₁ _ hcd _ => ⟨c₁, d₁, fun _ => c, le_rfl, hcd, le_rfl, fun _ _ => rfl,
      fun _ _ => ⟨analyticAt_const, fun K₀ _ _ => ⟨K₀, IsELTower.refl K₀, K₀.algebraMap_mem c⟩⟩⟩
  | var =>
    exact fun c₁ d₁ _ hcd _ => ⟨c₁, d₁, id, le_rfl, hcd, le_rfl, fun _ _ => rfl,
      fun _ _ => ⟨analyticAt_id, fun K₀ _ hid => ⟨K₀, IsELTower.refl K₀, hid⟩⟩⟩
  | add _ _ ihf ihg =>
    intro c₁ d₁ hac hcd hdb
    rcases ihf c₁ d₁ hac hcd hdb with ⟨c', d', Φ₁, hc', hcd', hd', heq₁, htow₁⟩
    rcases ihg c' d' (le_trans hac hc') hcd' (le_trans hd' hdb) with
      ⟨c₂, d₂, Φ₂, hc₂, hcd₂, hd₂, heq₂, htow₂⟩
    refine ⟨c₂, d₂, fun z => Φ₁ z + Φ₂ z, le_trans hc' hc₂, hcd₂, le_trans hd₂ hd',
      fun σ hσ => by
        dsimp only; rw [heq₁ σ ⟨lt_of_le_of_lt hc₂ hσ.1, lt_of_lt_of_le hσ.2 hd₂⟩, heq₂ σ hσ],
      fun σ hσ => ?_⟩
    have hσ' : σ ∈ Set.Ioo c' d' := ⟨lt_of_le_of_lt hc₂ hσ.1, lt_of_lt_of_le hσ.2 hd₂⟩
    rcases htow₁ σ hσ' with ⟨h1, hK1⟩
    rcases htow₂ σ hσ with ⟨h2, hK2⟩
    refine ⟨h1.add h2, fun K₀ hK₀ hid => ?_⟩
    rcases hK1 K₀ hK₀ hid with ⟨K₁, ht₁, hm₁⟩
    rcases hK2 K₁ (isELTower_diffClosed ht₁ hK₀) (isELTower_le ht₁ hid) with ⟨K₂, ht₂, hm₂⟩
    exact ⟨K₂, isELTower_trans ht₁ ht₂,
      by rw [meroOf_add h1 h2]; exact K₂.add_mem (isELTower_le ht₂ hm₁) hm₂⟩
  | neg _ ihf =>
    intro c₁ d₁ hac hcd hdb
    rcases ihf c₁ d₁ hac hcd hdb with ⟨c₂, d₂, Φ, hc₂, hcd₂, hd₂, heq, htow⟩
    refine ⟨c₂, d₂, fun z => -Φ z, hc₂, hcd₂, hd₂,
      fun σ hσ => by dsimp only; rw [heq σ hσ], fun σ hσ => ?_⟩
    rcases htow σ hσ with ⟨h1, hK1⟩
    refine ⟨h1.neg, fun K₀ hK₀ hid => ?_⟩
    rcases hK1 K₀ hK₀ hid with ⟨K₁, ht₁, hm₁⟩
    exact ⟨K₁, ht₁, by rw [meroOf_neg h1]; exact K₁.neg_mem hm₁⟩
  | mul _ _ ihf ihg =>
    intro c₁ d₁ hac hcd hdb
    rcases ihf c₁ d₁ hac hcd hdb with ⟨c', d', Φ₁, hc', hcd', hd', heq₁, htow₁⟩
    rcases ihg c' d' (le_trans hac hc') hcd' (le_trans hd' hdb) with
      ⟨c₂, d₂, Φ₂, hc₂, hcd₂, hd₂, heq₂, htow₂⟩
    refine ⟨c₂, d₂, fun z => Φ₁ z * Φ₂ z, le_trans hc' hc₂, hcd₂, le_trans hd₂ hd',
      fun σ hσ => by
        dsimp only; rw [heq₁ σ ⟨lt_of_le_of_lt hc₂ hσ.1, lt_of_lt_of_le hσ.2 hd₂⟩, heq₂ σ hσ],
      fun σ hσ => ?_⟩
    have hσ' : σ ∈ Set.Ioo c' d' := ⟨lt_of_le_of_lt hc₂ hσ.1, lt_of_lt_of_le hσ.2 hd₂⟩
    rcases htow₁ σ hσ' with ⟨h1, hK1⟩
    rcases htow₂ σ hσ with ⟨h2, hK2⟩
    refine ⟨h1.mul h2, fun K₀ hK₀ hid => ?_⟩
    rcases hK1 K₀ hK₀ hid with ⟨K₁, ht₁, hm₁⟩
    rcases hK2 K₁ (isELTower_diffClosed ht₁ hK₀) (isELTower_le ht₁ hid) with ⟨K₂, ht₂, hm₂⟩
    exact ⟨K₂, isELTower_trans ht₁ ht₂,
      by rw [meroOf_mul h1 h2]; exact K₂.mul_mem (isELTower_le ht₂ hm₁) hm₂⟩
  | inv _ hnz ihf =>
    intro c₁ d₁ hac hcd hdb
    rcases ihf c₁ d₁ hac hcd hdb with ⟨c₂, d₂, Φ, hc₂, hcd₂, hd₂, heq, htow⟩
    refine ⟨c₂, d₂, fun z => (Φ z)⁻¹, hc₂, hcd₂, hd₂,
      fun σ hσ => by dsimp only; rw [heq σ hσ], fun σ hσ => ?_⟩
    rcases htow σ hσ with ⟨h1, hK1⟩
    have hΦ0 : Φ (σ : ℂ) ≠ 0 := by
      rw [heq σ hσ]
      exact hnz σ ⟨lt_of_le_of_lt (le_trans hac hc₂) hσ.1, lt_of_lt_of_le hσ.2 (le_trans hd₂ hdb)⟩
    refine ⟨h1.inv hΦ0, fun K₀ hK₀ hid => ?_⟩
    rcases hK1 K₀ hK₀ hid with ⟨K₁, ht₁, hm₁⟩
    exact ⟨K₁, ht₁, by rw [meroOf_inv h1 hΦ0]; exact K₁.inv_mem hm₁⟩
  | @alg d coeff g _ hnz hcont hsum ihc =>
    intro c₁ d₁ hac hcd hdb
    have hchain : ∀ k ≤ d + 1,
        ∃ (c' d' : ℝ) (Q : Fin (d + 1) → ℂ → ℂ),
          c₁ ≤ c' ∧ c' < d' ∧ d' ≤ d₁ ∧
          (∀ (j : Fin (d + 1)), j.1 < k →
            (∀ σ ∈ Set.Ioo c' d', Q j (σ : ℂ) = coeff j σ) ∧
            (∀ σ ∈ Set.Ioo c' d', AnalyticAt ℂ (Q j) (σ : ℂ))) ∧
          (∀ σ ∈ Set.Ioo c' d',
            ∀ (K₀ : IntermediateField ℂ (MeroGerm (σ : ℂ))),
              DiffClosed (meroDiff (σ : ℂ)) K₀ →
              meroOf (σ : ℂ) id analyticAt_id ∈ K₀ →
              ∃ K : IntermediateField ℂ (MeroGerm (σ : ℂ)),
                IsELTower (meroDiff (σ : ℂ)) K₀ K ∧
                ∀ (j : Fin (d + 1)) (hjk : j.1 < k) (han : AnalyticAt ℂ (Q j) (σ : ℂ)),
                  meroOf (σ : ℂ) (Q j) han ∈ K) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨c₁, d₁, fun _ _ => 0, le_rfl, hcd, le_rfl,
          fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ _ K₀ _ _ => ⟨K₀, IsELTower.refl K₀, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
      | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨c', d', Q₀, hc', hcd', hd', hQ₀, hQtow⟩
        let jk : Fin (d + 1) := ⟨k, hk⟩
        rcases ihc jk c' d' (le_trans hac hc') hcd' (le_trans hd' hdb) with
          ⟨c'', d'', Qk, hc'', hcd'', hd'', hQkeq, hQktow⟩
        let Q : Fin (d + 1) → ℂ → ℂ := fun j => if j = jk then Qk else Q₀ j
        refine ⟨c'', d'', Q, le_trans hc' hc'', hcd'', le_trans hd'' hd', fun j hj => ?_,
          fun σ hσ K₀ hK₀ hid => ?_⟩
        · by_cases hje : j = jk
          · subst hje; simp only [Q, ↓reduceIte]
            exact ⟨hQkeq, fun σ hσ => (hQktow σ hσ).1⟩
          · have hjlt : j.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj)
              (fun h => hje (Fin.ext h))
            simp only [Q, hje, ↓reduceIte]
            exact ⟨fun σ hσ =>
                (hQ₀ j hjlt).1 σ ⟨lt_of_le_of_lt hc'' hσ.1, lt_of_lt_of_le hσ.2 hd''⟩,
              fun σ hσ => (hQ₀ j hjlt).2 σ ⟨lt_of_le_of_lt hc'' hσ.1, lt_of_lt_of_le hσ.2 hd''⟩⟩
        · have hσ' : σ ∈ Set.Ioo c' d' := ⟨lt_of_le_of_lt hc'' hσ.1, lt_of_lt_of_le hσ.2 hd''⟩
          rcases hQtow σ hσ' K₀ hK₀ hid with ⟨K₁, ht₁, hm₁⟩
          rcases hQktow σ hσ with ⟨hQk_an, hQkK⟩
          rcases hQkK K₁ (isELTower_diffClosed ht₁ hK₀) (isELTower_le ht₁ hid) with ⟨K₂, ht₂, hm₂⟩
          refine ⟨K₂, isELTower_trans ht₁ ht₂, fun j hj han => ?_⟩
          by_cases hje : j = jk
          · subst hje
            have heq : meroOf (σ : ℂ) (Q jk) han = meroOf (σ : ℂ) Qk hQk_an :=
              meroOf_eq_of_eventuallyEq _ _ (by simp [Q])
            rw [heq]; exact hm₂
          · have hjlt : j.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj)
              (fun h => hje (Fin.ext h))
            have han₀ := (hQ₀ j hjlt).2 σ hσ'
            have heq : meroOf (σ : ℂ) (Q j) han = meroOf (σ : ℂ) (Q₀ j) han₀ :=
              meroOf_eq_of_eventuallyEq _ _ (by simp [Q, hje])
            rw [heq]; exact isELTower_le ht₂ (hm₁ j hjlt han₀)
    rcases hchain (d + 1) le_rfl with ⟨c', d', Q, hc', hcd', hd', hQ, hQtow⟩
    have hsub' : Set.Ioo c' d' ⊆ Set.Ioo a b :=
      fun σ hσ => ⟨lt_of_le_of_lt (le_trans hac hc') hσ.1, lt_of_lt_of_le hσ.2 (le_trans hd' hdb)⟩
    have hQnz : ∃ σ ∈ Set.Ioo c' d', ∃ j, Q j (σ : ℂ) ≠ 0 := by
      rcases hnz c' d' hcd' hsub' with ⟨σ, hσ, j, hjne⟩
      exact ⟨σ, hσ, j, by rw [(hQ j j.2).1 σ hσ]; exact hjne⟩
    have hQsum : ∀ σ ∈ Set.Ioo c' d', ∑ j : Fin (d + 1), Q j (σ : ℂ) * g σ ^ (j : ℕ) = 0 :=
      fun σ hσ => by
        simp_rw [(hQ _ (Fin.is_lt _)).1 σ hσ]
        exact hsum σ (hsub' hσ)
    rcases exists_ball_holo_alg_branch d hcd' Q g
      (fun j σ hσ => (hQ j j.2).2 σ hσ) hQnz (hcont.mono hsub') hQsum with
      ⟨σ₁, δ, Φ, hσ₁, hδ, hIsub, hΦan, hΦeq⟩
    rcases shrink_ball_sub_Ioo hσ₁ hδ with ⟨r, hr, hrδ, hrc, hrd, hrmem⟩
    refine ⟨σ₁ - r, σ₁ + r, Φ, le_trans hc' hrc, by linarith, le_trans hrd hd',
      fun σ hσ => hΦeq σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, fun σ hσ => ?_⟩
    have hσr : σ ∈ Set.Ioo (σ₁ - δ) (σ₁ + δ) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hσ' : σ ∈ Set.Ioo c' d' := hIsub hσr
    have hΦσ : AnalyticAt ℂ Φ (σ : ℂ) := hΦan _ (hrmem σ hσ)
    refine ⟨hΦσ, fun K₀ hK₀ hid => ?_⟩
    rcases hQtow σ hσ' K₀ hK₀ hid with ⟨K₁, ht₁, hm₁⟩
    let qK : Fin (d + 1) → K₁ := fun j =>
      ⟨meroOf (σ : ℂ) (Q j) ((hQ j j.2).2 σ hσ'), hm₁ j j.2 _⟩
    let P : Polynomial K₁ :=
      ∑ j : Fin (d + 1), Polynomial.C (qK j) * Polynomial.X ^ (j : ℕ)
    have hP_ne : P ≠ 0 := by
      have hex_j : ∃ j : Fin (d + 1), qK j ≠ 0 := by
        by_contra hall
        have hall0 : ∀ j : Fin (d + 1), Q j =ᶠ[nhds (σ : ℂ)] 0 := fun j => by
          have hj0 : qK j = 0 := by by_contra hne; exact hall ⟨j, hne⟩
          exact Quotient.exact ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp
            (congrArg Subtype.val hj0))
        have hall_ev : ∀ᶠ z in nhds (σ : ℂ), ∀ j : Fin (d + 1), Q j z = 0 :=
          Filter.eventually_all.mpr hall0
        rcases Metric.eventually_nhds_iff.mp hall_ev with ⟨ε, hε, hε0⟩
        rcases shrink_ball_sub_Ioo hσ' hε with ⟨ρ, hρ, _, hρc, hρd, hρm⟩
        rcases hnz (σ - ρ) (σ + ρ) (by linarith)
          (fun t ht => hsub' ⟨by linarith [ht.1], by linarith [ht.2]⟩) with ⟨t, ht, j, hjne⟩
        have ht' : t ∈ Set.Ioo c' d' := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact hjne (by rw [← (hQ j j.2).1 t ht']; exact hε0 (hρm t ht) j)
      rcases hex_j with ⟨j, hj⟩
      intro h0
      have hc := congrArg (fun R : Polynomial K₁ => R.coeff (j : ℕ)) h0
      simp only [P, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_boole] at hc
      rw [Finset.sum_eq_single j (fun i _ hij => if_neg (Fin.val_injective.ne hij.symm))
        (fun h => absurd (Finset.mem_univ j) h), if_pos rfl] at hc
      exact hj hc
    have hP_ev : Polynomial.aeval (meroOf (σ : ℂ) Φ hΦσ) P = 0 := by
      let S_fn : ℂ → ℂ := fun z => ∑ j : Fin (d + 1), Q j z * Φ z ^ (j : ℕ)
      have hS_an : AnalyticAt ℂ S_fn (σ : ℂ) := by
        have hfin : ∀ s : Finset (Fin (d + 1)),
            AnalyticAt ℂ (fun z => ∑ j ∈ s, Q j z * Φ z ^ (j : ℕ)) (σ : ℂ) := by
          intro s
          induction s using Finset.induction_on with
          | empty => exact analyticAt_const
          | insert j s hj ihs =>
            exact ((((hQ j j.2).2 σ hσ').mul (hΦσ.pow (j : ℕ))).add ihs).congr
              (Filter.Eventually.of_forall fun z => by
                exact (Finset.sum_insert (f := fun i => Q i z * Φ z ^ (i : ℕ)) hj).symm)
        exact hfin Finset.univ
      have hS_zero : meroOf (σ : ℂ) S_fn hS_an = 0 := by
        have h0c : (0 : MeroGerm (σ : ℂ)) = meroOf (σ : ℂ) (fun _ => 0) analyticAt_const :=
          (meroOf_zero (σ : ℂ)).symm
        rw [h0c]; refine meroOf_eq_of_real_nhds hS_an analyticAt_const ?_
        filter_upwards [isOpen_Ioo.mem_nhds hσ] with t ht
        have htδ : t ∈ Set.Ioo (σ₁ - δ) (σ₁ + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simp only [S_fn, hΦeq t htδ]
        exact hQsum t (hIsub htδ)
      have hS_eq : Polynomial.aeval (meroOf (σ : ℂ) Φ hΦσ) P = meroOf (σ : ℂ) S_fn hS_an := by
        have hpow : ∀ (n : ℕ), meroOf (σ : ℂ) (fun z => Φ z ^ n) (hΦσ.pow n) =
            meroOf (σ : ℂ) Φ hΦσ ^ n := meroOf_pow hΦσ
        have hsum_m : ∀ (s : Finset (Fin (d + 1)))
            (hs : AnalyticAt ℂ (fun z => ∑ j ∈ s, Q j z * Φ z ^ (j : ℕ)) (σ : ℂ)),
            meroOf (σ : ℂ) (fun z => ∑ j ∈ s, Q j z * Φ z ^ (j : ℕ)) hs =
              ∑ j ∈ s, (qK j : MeroGerm (σ : ℂ)) * meroOf (σ : ℂ) Φ hΦσ ^ (j : ℕ) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro hs; simpa using meroOf_const (σ : ℂ) 0
          | insert j s hj ihs =>
            intro hs
            have h1 : AnalyticAt ℂ (fun z => Q j z * Φ z ^ (j : ℕ)) (σ : ℂ) :=
              ((hQ j j.2).2 σ hσ').mul (hΦσ.pow (j : ℕ))
            have h2 : AnalyticAt ℂ (fun z => ∑ i ∈ s, Q i z * Φ z ^ (i : ℕ)) (σ : ℂ) := by
              have : (fun z => ∑ i ∈ s, Q i z * Φ z ^ (i : ℕ)) =
                  fun z => (∑ i ∈ insert j s, Q i z * Φ z ^ (i : ℕ)) - Q j z * Φ z ^ (j : ℕ) := by
                funext z; simp [Finset.sum_insert hj]
              rw [this]; exact hs.sub h1
            have heq : meroOf (σ : ℂ) _ hs =
                meroOf (σ : ℂ) (fun z => Q j z * Φ z ^ (j : ℕ) +
                  ∑ i ∈ s, Q i z * Φ z ^ (i : ℕ)) (h1.add h2) :=
              meroOf_eq_of_eventuallyEq _ _
                (Filter.Eventually.of_forall fun z => Finset.sum_insert hj)
            rw [heq, meroOf_add h1 h2,
              meroOf_mul (f := Q j) (g := fun z => Φ z ^ (j : ℕ))
                ((hQ j j.2).2 σ hσ') (hΦσ.pow (j : ℕ)),
              hpow, ihs h2, Finset.sum_insert hj]
        change Polynomial.aeval (meroOf (σ : ℂ) Φ hΦσ) P = _
        rw [hsum_m Finset.univ hS_an]
        simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]; rfl
      rw [hS_eq, hS_zero]
    have hint : IsIntegral K₁ (meroOf (σ : ℂ) Φ hΦσ) :=
      isAlgebraic_iff_isIntegral.mp ⟨P, hP_ne, hP_ev⟩
    exact ⟨ifieldAdjoin K₁ (meroOf (σ : ℂ) Φ hΦσ),
      IsELTower.step _ ht₁ (IsELStep.alg _ hint),
      mem_ifieldAdjoin_self K₁ _⟩
  | exp _ ihu =>
    intro c₁ d₁ hac hcd hdb
    rcases ihu c₁ d₁ hac hcd hdb with ⟨c₂, d₂, U, hc₂, hcd₂, hd₂, heq, htow⟩
    let Φ : ℂ → ℂ := fun z => Complex.exp (U z)
    refine ⟨c₂, d₂, Φ, hc₂, hcd₂, hd₂, fun σ hσ => by simp [Φ, heq σ hσ], fun σ hσ => ?_⟩
    rcases htow σ hσ with ⟨hU, hUK⟩
    have hΦ : AnalyticAt ℂ Φ (σ : ℂ) := hU.cexp
    refine ⟨hΦ, fun K₀ hK₀ hid => ?_⟩
    rcases hUK K₀ hK₀ hid with ⟨K₁, ht₁, hUm⟩
    let θ := meroOf (σ : ℂ) Φ hΦ
    have hdθ : (meroDiff (σ : ℂ)).der θ =
        (meroDiff (σ : ℂ)).der (meroOf (σ : ℂ) U hU) * θ := by
      rw [meroDiff_of, meroDiff_of, ← meroOf_mul]
      refine meroOf_eq_of_eventuallyEq _ _ ?_
      filter_upwards [hU.eventually_analyticAt] with z hUz
      simpa [Φ, mul_comm] using (hUz.differentiableAt.hasDerivAt.cexp).deriv
    exact ⟨ifieldAdjoin K₁ θ,
      IsELTower.step θ ht₁ (IsELStep.exp ⟨meroOf (σ : ℂ) U hU, hUm⟩ θ hdθ),
      mem_ifieldAdjoin_self K₁ θ⟩
  | @log u u' g _ hunz hdu hdg ihu =>
    intro c₁ d₁ hac hcd hdb
    rcases ihu c₁ d₁ hac hcd hdb with ⟨c', d', U, hc', hcd', hd', hUeq, hUtow⟩
    have hsub' : Set.Ioo c' d' ⊆ Set.Ioo a b :=
      fun σ hσ => ⟨lt_of_le_of_lt (le_trans hac hc') hσ.1, lt_of_lt_of_le hσ.2 (le_trans hd' hdb)⟩
    let σ₁ : ℝ := (c' + d') / 2
    have hσ₁ : σ₁ ∈ Set.Ioo c' d' := ⟨by simp only [σ₁]; linarith, by simp only [σ₁]; linarith⟩
    rcases hUtow σ₁ hσ₁ with ⟨hU₁, _⟩
    have hU₁_ne : U (σ₁ : ℂ) ≠ 0 := by rw [hUeq σ₁ hσ₁]; exact hunz σ₁ (hsub' hσ₁)
    have hψ₁ : AnalyticAt ℂ (fun z => deriv U z / U z) (σ₁ : ℂ) :=
      hU₁.deriv.div hU₁ hU₁_ne
    rcases exists_ball_holo_primitive hψ₁ (g σ₁) with ⟨δ, Φ, hδ, hΦ₁, hΦball⟩
    rcases shrink_ball_sub_Ioo hσ₁ hδ with ⟨r, hr, _, hrc, hrd, hrmem⟩
    let c₂ : ℝ := σ₁ - r
    let d₂ : ℝ := σ₁ + r
    have hΦeq : ∀ σ ∈ Set.Ioo c₂ d₂, Φ (σ : ℂ) = g σ :=
      real_eq_of_deriv_eq_on_Ioo (f' := fun σ => u' σ / u σ)
        (show σ₁ ∈ Set.Ioo c₂ d₂ from ⟨by simp only [c₂]; linarith, by simp only [d₂]; linarith⟩)
        hΦ₁
        (fun σ hσ => by
          have hσ' : σ ∈ Set.Ioo c' d' := ⟨lt_of_le_of_lt hrc hσ.1, lt_of_lt_of_le hσ.2 hrd⟩
          rcases hUtow σ hσ' with ⟨hUσ, _⟩
          have hdU := real_deriv_agree hσ' hUσ hUeq (hdu σ (hsub' hσ'))
          have hd := (hΦball _ (hrmem σ hσ)).2.comp_ofReal
          simpa [hdU, hUeq σ hσ'] using hd)
        (fun σ hσ => hdg σ (hsub' ⟨lt_of_le_of_lt hrc hσ.1, lt_of_lt_of_le hσ.2 hrd⟩))
    refine ⟨c₂, d₂, Φ, le_trans hc' hrc, by simp only [c₂, d₂]; linarith, le_trans hrd hd',
      hΦeq, fun σ hσ => ?_⟩
    have hσ' : σ ∈ Set.Ioo c' d' := ⟨lt_of_le_of_lt hrc hσ.1, lt_of_lt_of_le hσ.2 hrd⟩
    rcases hUtow σ hσ' with ⟨hUσ, hUK⟩
    rcases hΦball _ (hrmem σ hσ) with ⟨hΦσ, _⟩
    refine ⟨hΦσ, fun K₀ hK₀ hid => ?_⟩
    rcases hUK K₀ hK₀ hid with ⟨K₁, ht₁, hUm⟩
    have hUσ_ne : U (σ : ℂ) ≠ 0 := by rw [hUeq σ hσ']; exact hunz σ (hsub' hσ')
    let uG := meroOf (σ : ℂ) U hUσ
    let θ := meroOf (σ : ℂ) Φ hΦσ
    have hdθ : (meroDiff (σ : ℂ)).der θ = (meroDiff (σ : ℂ)).der uG / uG := by
      rw [meroDiff_of, meroDiff_of, div_eq_mul_inv, ← meroOf_inv hUσ hUσ_ne, ← meroOf_mul]
      refine meroOf_eq_of_eventuallyEq _ _ ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds (hrmem σ hσ)] with z hz
      simpa [div_eq_mul_inv] using (hΦball _ hz).2.deriv
    exact ⟨ifieldAdjoin K₁ θ,
      IsELTower.step θ ht₁ (IsELStep.log ⟨uG, hUm⟩ θ (meroOf_ne_zero hUσ hUσ_ne) hdθ),
      mem_ifieldAdjoin_self K₁ θ⟩
  | ellipticFirst m _ hw2 hw0 hdu hdf ihu =>
    exact localEL_elliptic EllKind.first m 0 ihu hw2 hw0 (fun h => by cases h) hdu hdf
  | ellipticSecond m _ hw2 hw0 hdu hdf ihu =>
    exact localEL_elliptic EllKind.second m 0 ihu hw2 hw0 (fun h => by cases h) hdu hdf
  | ellipticThird n m _ hw2 hw0 hnth hdu hdf ihu =>
    exact localEL_elliptic EllKind.third m n ihu hw2 hw0 (fun _ => hnth) hdu hdf

-- 4. Interval restriction and reflection σ ↦ π - σ for IsEllipticElementaryOn
private lemma ellipticElementary_mono {s t : Set ℝ} (hst : t ⊆ s) {f : ℝ → ℂ}
    (hf : OMA.S_mo_272100.IsEllipticElementaryOn s f) :
    OMA.S_mo_272100.IsEllipticElementaryOn t f := by
  induction hf with
  | const c => exact .const c
  | var => exact .var
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | neg _ ih => exact .neg ih
  | mul _ _ ih1 ih2 => exact .mul ih1 ih2
  | inv _ hnz ih => exact .inv ih (fun σ hσ => hnz σ (hst hσ))
  | alg _ hnz hcont hsum ih =>
    exact .alg ih (fun a b hab hsub => hnz a b hab (hsub.trans hst))
      (hcont.mono hst) (fun σ hσ => hsum σ (hst hσ))
  | exp _ ih => exact .exp ih
  | log _ hnz hdu hdf ih =>
    exact .log ih (fun σ hσ => hnz σ (hst hσ)) (fun σ hσ => hdu σ (hst hσ))
      (fun σ hσ => hdf σ (hst hσ))
  | ellipticFirst m _ hw2 hw0 hdu hdf ih =>
    exact .ellipticFirst m ih (fun σ hσ => hw2 σ (hst hσ)) (fun σ hσ => hw0 σ (hst hσ))
      (fun σ hσ => hdu σ (hst hσ)) (fun σ hσ => hdf σ (hst hσ))
  | ellipticSecond m _ hw2 hw0 hdu hdf ih =>
    exact .ellipticSecond m ih (fun σ hσ => hw2 σ (hst hσ)) (fun σ hσ => hw0 σ (hst hσ))
      (fun σ hσ => hdu σ (hst hσ)) (fun σ hσ => hdf σ (hst hσ))
  | ellipticThird n m _ hw2 hw0 hnth hdu hdf ih =>
    exact .ellipticThird n m ih (fun σ hσ => hw2 σ (hst hσ)) (fun σ hσ => hw0 σ (hst hσ))
      (fun σ hσ => hnth σ (hst hσ)) (fun σ hσ => hdu σ (hst hσ)) (fun σ hσ => hdf σ (hst hσ))

private lemma hasDerivAt_comp_pi_sub_c {f : ℝ → ℂ} {d : ℂ} {σ : ℝ}
    (h : HasDerivAt f d (Real.pi - σ)) :
    HasDerivAt (fun t : ℝ => f (Real.pi - t)) (-d) σ := by
  have h1 : HasDerivAt (fun t : ℝ => Real.pi - t) (-1 : ℝ) σ := by
    have := (hasDerivAt_const σ Real.pi).sub (hasDerivAt_id σ)
    rw [zero_sub] at this; exact this
  have h2 := h.scomp σ h1
  rw [neg_one_smul] at h2
  exact h2

private lemma ellipticElementary_pi_sub {s : Set ℝ} {f : ℝ → ℂ}
    (hf : OMA.S_mo_272100.IsEllipticElementaryOn s f) :
    OMA.S_mo_272100.IsEllipticElementaryOn { σ | Real.pi - σ ∈ s }
      (fun σ => f (Real.pi - σ)) := by
  induction hf with
  | const c => exact .const c
  | var =>
    have heq : (fun σ : ℝ => ((Real.pi - σ : ℝ) : ℂ)) =
        fun σ : ℝ => (Real.pi : ℂ) + -(σ : ℂ) := by
      funext σ; push_cast; ring
    rw [heq]; exact .add (.const (Real.pi : ℂ)) (.neg .var)
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | neg _ ih => exact .neg ih
  | mul _ _ ih1 ih2 => exact .mul ih1 ih2
  | inv _ hnz ih => exact .inv ih (fun σ hσ => hnz _ hσ)
  | alg _ hnz hcont hsum ih =>
    refine .alg ih (fun a b hab hsub => ?_)
      (hcont.comp (continuous_const.sub continuous_id).continuousOn fun _ h => h)
      (fun σ hσ => hsum _ hσ)
    rcases hnz (Real.pi - b) (Real.pi - a) (by linarith)
      (fun t ht => by
        have hm :=
          hsub (show Real.pi - t ∈ Set.Ioo a b from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        simpa only [Set.mem_ofPred_eq, sub_sub_cancel] using hm)
      with ⟨t, ht, j, hj⟩
    exact ⟨Real.pi - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, j, by simpa using hj⟩
  | exp _ ih => exact .exp ih
  | log _ hnz hdu hdf ih =>
    exact .log ih (fun _ h => hnz _ h)
      (fun _ h => hasDerivAt_comp_pi_sub_c (hdu _ h))
      (fun _ h => by simpa [neg_div] using hasDerivAt_comp_pi_sub_c (hdf _ h))
  | ellipticFirst m _ hw2 hw0 hdu hdf ih =>
    exact .ellipticFirst m ih (fun _ h => hw2 _ h) (fun _ h => hw0 _ h)
      (fun _ h => hasDerivAt_comp_pi_sub_c (hdu _ h))
      (fun _ h => by simpa [neg_div] using hasDerivAt_comp_pi_sub_c (hdf _ h))
  | ellipticSecond m _ hw2 hw0 hdu hdf ih =>
    exact .ellipticSecond m ih (fun _ h => hw2 _ h) (fun _ h => hw0 _ h)
      (fun _ h => hasDerivAt_comp_pi_sub_c (hdu _ h))
      (fun _ h => by simpa [mul_neg, neg_div] using hasDerivAt_comp_pi_sub_c (hdf _ h))
  | ellipticThird n m _ hw2 hw0 hnth hdu hdf ih =>
    exact .ellipticThird n m ih (fun _ h => hw2 _ h) (fun _ h => hw0 _ h)
      (fun _ h => hnth _ h) (fun _ h => hasDerivAt_comp_pi_sub_c (hdu _ h))
      (fun _ h => by simpa [neg_div] using hasDerivAt_comp_pi_sub_c (hdf _ h))

-- 5. Elementary EL-combination for the non-arsinh part η₀ of Karney's integrand
private lemma karney_eta0_isELComb {L : Type*} [Field L] [Algebra ℂ L]
    (D : CDiff L) {e' k : ℝ} (hk : 0 < k) (hke : k ≤ e') (t0 : ℝ)
    {s w₁ : L} (hds : D.der s = 1) (hw₁_sq : w₁ ^ 2 = 1 - s ^ 2) (hw₁_ne : w₁ ≠ 0)
    (hden_ne : algebraMap ℂ L ((e' : ℂ) ^ 2) - ((k : ℂ) ^ 2) • s ^ 2 ≠ 0) :
    IsELComb D (((algebraMap ℂ L (t0 : ℂ) - ((k : ℂ) ^ 2) • s ^ 2) * s) /
      ((2 : ℂ) • (algebraMap ℂ L ((e' : ℂ) ^ 2) - ((k : ℂ) ^ 2) • s ^ 2) * w₁)) := by
  have _ : CharZero L := charZero_of_algebra_C L
  have h2L : (2 : L) ≠ 0 := two_ne_zero
  have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hkL : algebraMap ℂ L (k : ℂ) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hk_c
  have hdw₁ : D.der w₁ = -s / w₁ := by
    have h := congrArg D.der hw₁_sq
    rw [D.pow', D.sub', D.one', D.pow', hds] at h
    simp only [Nat.cast_ofNat, zero_sub, mul_one] at h
    rw [eq_div_iff hw₁_ne]
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (show (2 : L) * (D.der w₁ * w₁ - -s) = 0 by linear_combination h)).resolve_left h2L)
  set den : L := algebraMap ℂ L ((e' : ℂ) ^ 2) - ((k : ℂ) ^ 2) • s ^ 2
  let c₀ : ℂ := ((t0 - e' ^ 2 : ℝ) : ℂ)
  have hsplit : ((algebraMap ℂ L (t0 : ℂ) - ((k : ℂ) ^ 2) • s ^ 2) * s) /
        ((2 : ℂ) • den * w₁) =
      D.der ((-(2⁻¹ : ℂ)) • w₁) + (c₀ * 2⁻¹) • (s / (den * w₁)) := by
    rw [D.smul', hdw₁]
    have hc₀ : algebraMap ℂ L c₀ = algebraMap ℂ L (t0 : ℂ) - algebraMap ℂ L ((e' : ℂ) ^ 2) := by
      simp only [c₀, ← map_sub]; congr 1; push_cast; rfl
    simp only [Algebra.smul_def, hc₀, map_neg, map_inv₀, map_mul, map_ofNat]
    field_simp [hden_ne, hw₁_ne, h2L]
    simp only [den, Algebra.smul_def]; ring
  rw [hsplit]
  refine isELComb_add (isELComb_der D _) (isELComb_smul _ ?_)
  rcases lt_or_eq_of_le hke with hlt | rfl
  · let γr : ℝ := Real.sqrt (e' ^ 2 - k ^ 2)
    have hγr_pos : 0 < γr := Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith))
    have hγr_sq : γr ^ 2 = e' ^ 2 - k ^ 2 := Real.sq_sqrt (by nlinarith)
    let γ : ℂ := (γr : ℂ)
    have hγ0 : γ ≠ 0 := Complex.ofReal_ne_zero.mpr hγr_pos.ne'
    have hγL : algebraMap ℂ L γ ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hγ0
    let u₁ : L := algebraMap ℂ L γ - (Complex.I * (k : ℂ)) • w₁
    let u₂ : L := algebraMap ℂ L γ + (Complex.I * (k : ℂ)) • w₁
    have hfac : u₁ * u₂ = den := by
      have hI2 : (algebraMap ℂ L Complex.I) ^ 2 = -1 := by
        rw [← map_pow, Complex.I_sq, map_neg, map_one]
      have hγ2 : (algebraMap ℂ L γ) ^ 2 =
          algebraMap ℂ L ((e' : ℂ) ^ 2) - algebraMap ℂ L ((k : ℂ) ^ 2) := by
        rw [← map_pow, ← map_sub]; congr 1; simp only [γ]; exact_mod_cast hγr_sq
      calc u₁ * u₂
          = (algebraMap ℂ L γ) ^ 2 -
              (algebraMap ℂ L Complex.I) ^ 2 * (algebraMap ℂ L ((k : ℂ) ^ 2) * w₁ ^ 2) := by
                simp only [u₁, u₂, Algebra.smul_def, map_mul, map_pow]; ring
        _ = den := by rw [hI2, hγ2, hw₁_sq]; simp only [den, Algebra.smul_def]; ring
    have hu₁0 : u₁ ≠ 0 := fun h => hden_ne (by rw [← hfac, h, zero_mul])
    have hu₂0 : u₂ ≠ 0 := fun h => hden_ne (by rw [← hfac, h, mul_zero])
    have hIL : algebraMap ℂ L Complex.I ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr Complex.I_ne_zero
    have hid : s / (den * w₁) =
        (2 * Complex.I * (k : ℂ) * γ)⁻¹ • (D.der u₁ / u₁) +
        (-(2 * Complex.I * (k : ℂ) * γ)⁻¹) • (D.der u₂ / u₂) := by
      have hdu₁ : D.der u₁ = -((Complex.I * (k : ℂ)) • D.der w₁) := by
        simp only [u₁, D.sub', D.algMap', zero_sub, D.smul']
      have hdu₂ : D.der u₂ = (Complex.I * (k : ℂ)) • D.der w₁ := by
        simp only [u₂, D.add', D.algMap', zero_add, D.smul']
      rw [hdu₁, hdu₂, hdw₁, ← hfac]
      simp only [Algebra.smul_def, map_neg, map_inv₀, map_mul, map_ofNat]
      field_simp [hu₁0, hu₂0, hw₁_ne, h2L, hIL, hkL, hγL]
      simp only [u₁, u₂, Algebra.smul_def, map_mul]; ring
    rw [hid]
    exact isELComb_add (isELComb_log D _ hu₁0) (isELComb_log D _ hu₂0)
  · have hden_eq : den = ((k : ℂ) ^ 2) • w₁ ^ 2 := by
      simp only [den, hw₁_sq, Algebra.smul_def, map_pow]; ring
    have hid : s / (den * w₁) = D.der (((k : ℂ) ^ 2)⁻¹ • w₁⁻¹) := by
      rw [hden_eq, D.smul', D.inv', hdw₁]
      simp only [Algebra.smul_def, map_inv₀, map_pow]
      field_simp [hw₁_ne, hkL]
    rw [hid]; exact isELComb_der D _

end AnalyticBridgeSection

private lemma karney_tower_contradiction {M : Type*} [Field M] [Algebra ℂ M]
    {D_s : CDiff M} (hCM : D_s.HasCConsts) {e' k : ℝ} (hk : 0 < k) (hke : k ≤ e') (t0 : ℝ)
    {s w₁ w₂ T φ : M}
    (hds : D_s.der s = 1) (hw₁_sq : w₁ ^ 2 = 1 - s ^ 2) (hw₁_ne : w₁ ≠ 0)
    (hw₂_sq : w₂ ^ 2 = 1 + ((k : ℂ) ^ 2) • s ^ 2) (hw₂_ne : w₂ ≠ 0)
    (hdT : D_s.der T = (k : ℂ) • w₂⁻¹)
    (hden_ne : algebraMap ℂ M ((e' : ℂ) ^ 2) - ((k : ℂ) ^ 2) • s ^ 2 ≠ 0)
    (hK₀ : DiffClosed D_s (ifieldAdjoin
      (ifieldAdjoin (ifieldAdjoin (IntermediateField.adjoin ℂ ({s} : Set M)) w₁) w₂) T))
    {K : IntermediateField ℂ M}
    (ht_s : IsELTower D_s (ifieldAdjoin
      (ifieldAdjoin (ifieldAdjoin (IntermediateField.adjoin ℂ ({s} : Set M)) w₁) w₂) T)
      K)
    (hφm : φ ∈ K)
    (hφ_ode : D_s.der φ =
      ((algebraMap ℂ M (t0 : ℂ) - ((k : ℂ) ^ 2) • s ^ 2) * s) /
        ((2 : ℂ) • (algebraMap ℂ M ((e' : ℂ) ^ 2) - ((k : ℂ) ^ 2) • s ^ 2) * w₁) -
      (w₂ / ((2 * (k : ℂ)) •
        (algebraMap ℂ M ((e' : ℂ) ^ 2) - ((k : ℂ) ^ 2) • s ^ 2) * w₁)) * T) :
    False := by
  let E_s := IntermediateField.adjoin ℂ ({s} : Set M)
  let E₁ := ifieldAdjoin E_s w₁
  let E₀ := ifieldAdjoin E₁ w₂
  let K₀ := ifieldAdjoin E₀ T
  have hs_K₀ : s ∈ K₀ := ifield_le_adjoin E₀ T (ifield_le_adjoin E₁ w₂
    (ifield_le_adjoin E_s w₁ (IntermediateField.mem_adjoin_simple_self ℂ s)))
  have hw₁_K₀ : w₁ ∈ K₀ :=
    ifield_le_adjoin E₀ T (ifield_le_adjoin E₁ w₂ (mem_ifieldAdjoin_self E_s w₁))
  have hw₂_K₀ : w₂ ∈ K₀ := ifield_le_adjoin E₀ T (mem_ifieldAdjoin_self E₁ w₂)
  have hT_K₀ : T ∈ K₀ := mem_ifieldAdjoin_self E₀ T
  have hK : DiffClosed D_s K := isELTower_diffClosed ht_s hK₀
  have hle : K₀ ≤ K := isELTower_le ht_s
  let den : M := algebraMap ℂ M ((e' : ℂ) ^ 2) - ((k : ℂ) ^ 2) • s ^ 2
  have hden_K₀ : den ∈ K₀ :=
    K₀.sub_mem (K₀.algebraMap_mem _) (Subalgebra.smul_mem K₀.toSubalgebra (pow_mem hs_K₀ 2) _)
  let f_m : M := w₂ / ((2 * (k : ℂ)) • den * w₁)
  have hf_K₀ : f_m ∈ K₀ := K₀.div_mem hw₂_K₀
    (K₀.mul_mem (Subalgebra.smul_mem K₀.toSubalgebra hden_K₀ _) hw₁_K₀)
  let η : K₀ := ⟨f_m * T, K₀.mul_mem hf_K₀ hT_K₀⟩
  let η_K : K := IntermediateField.inclusion hle η
  let sK : K := ⟨s, hle hs_K₀⟩
  let w₁K : K := ⟨w₁, hle hw₁_K₀⟩
  let denK : K := algebraMap ℂ K ((e' : ℂ) ^ 2) - algebraMap ℂ K ((k : ℂ) ^ 2) * sK ^ 2
  have hdenK_val : (denK : M) = den := by
    change algebraMap ℂ M ((e' : ℂ) ^ 2) - algebraMap ℂ M ((k : ℂ) ^ 2) * s ^ 2 = den
    simp only [den, Algebra.smul_def]
  let η₀K : K :=
    ((algebraMap ℂ K (t0 : ℂ) - algebraMap ℂ K ((k : ℂ) ^ 2) * sK ^ 2) * sK) /
      (algebraMap ℂ K 2 * denK * w₁K)
  have hη₀K_val : (η₀K : M) =
      ((algebraMap ℂ M (t0 : ℂ) - ((k : ℂ) ^ 2) • s ^ 2) * s) / ((2 : ℂ) • den * w₁) := by
    change ((algebraMap ℂ M (t0 : ℂ) - algebraMap ℂ M ((k : ℂ) ^ 2) * s ^ 2) * s) /
        (algebraMap ℂ M 2 * (denK : M) * w₁) = _
    rw [hdenK_val]; simp only [Algebra.smul_def]
  let D_K := ifieldDiff D_s K hK
  let LK := AlgebraicClosure K
  let D_LK := D_K.algExt LK
  have hη_split : algebraMap K LK η_K =
      D_LK.der (algebraMap K LK (-⟨φ, hφm⟩)) + algebraMap K LK η₀K := by
    rw [D_K.algExt_algebraMap, ← map_add]
    refine congrArg (algebraMap K LK) (Subtype.ext ?_)
    change f_m * T = D_s.der (-φ) + (η₀K : M)
    rw [hη₀K_val, D_s.neg', hφ_ode]; ring
  have hη₀_el : IsELComb D_LK (algebraMap K LK η₀K) := by
    let sL : LK := algebraMap K LK sK
    let w₁L : LK := algebraMap K LK w₁K
    have hdsL : D_LK.der sL = 1 := by
      change (D_K.algExt LK).der (algebraMap K LK sK) = 1
      rw [D_K.algExt_algebraMap, show D_K.der sK = 1 from Subtype.ext hds, map_one]
    have hw₁L_sq : w₁L ^ 2 = 1 - sL ^ 2 := by
      rw [← map_pow, ← map_pow, ← map_one (algebraMap K LK), ← map_sub]
      exact congrArg (algebraMap K LK) (Subtype.ext hw₁_sq)
    have hw₁L_ne : w₁L ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K LK).injective).mpr (fun h => hw₁_ne (congrArg Subtype.val h))
    have hdenL_eq : algebraMap ℂ LK ((e' : ℂ) ^ 2) - ((k : ℂ) ^ 2) • sL ^ 2 =
        algebraMap K LK denK := by
      simp only [denK, sL, Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ K LK,
        map_sub, map_mul, map_pow]
    have hdenL_ne : algebraMap ℂ LK ((e' : ℂ) ^ 2) - ((k : ℂ) ^ 2) • sL ^ 2 ≠ 0 := by
      rw [hdenL_eq]
      exact (map_ne_zero_iff _ (algebraMap K LK).injective).mpr
        (fun h => hden_ne (hdenK_val.symm.trans (congrArg Subtype.val h)))
    have hgoal := karney_eta0_isELComb D_LK hk hke t0 hdsL hw₁L_sq hw₁L_ne hdenL_ne
    have hmatch : algebraMap K LK η₀K =
        ((algebraMap ℂ LK (t0 : ℂ) - ((k : ℂ) ^ 2) • sL ^ 2) * sL) /
          ((2 : ℂ) • (algebraMap ℂ LK ((e' : ℂ) ^ 2) - ((k : ℂ) ^ 2) • sL ^ 2) * w₁L) := by
      simp only [η₀K, denK, sL, w₁L, Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ K LK,
        map_div₀, map_mul, map_sub, map_pow]
    rwa [hmatch]
  have hη_el : IsELComb D_LK (algebraMap K LK η_K) := by
    rw [hη_split]; exact isELComb_add (isELComb_der D_LK _) hη₀_el
  exact karney_not_isELComb hCM hk hke hds hw₁_sq hw₁_ne hw₂_sq hw₂_ne hdT hK₀ η rfl
    (elTower_liouville hCM ht_s hK₀ η hη_el)

/-- Disproof of `OMA.S_mo_272100.main`: for every `e', k ∈ ℝ` with `0 < k ≤ e'`, Charles Karney's
indefinite ellipsoidal geodesic area integral cannot be expressed in terms of elementary functions
and incomplete elliptic integrals on any nonempty open subinterval of `(0, π)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272100.main) := by
  rintro ⟨e', k, hk, hke, a, b, ha, hab, hb, F, hF, hdF⟩
  -- Step 1: Reduce from (a, b) ⊆ (0, π) to a nonempty open subinterval (a₁, b₁) ⊆ (0, π / 2)
  have hred : ∃ (a₁ b₁ : ℝ) (F₁ : ℝ → ℂ),
      0 ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ Real.pi / 2 ∧
      OMA.S_mo_272100.IsEllipticElementaryOn (Set.Ioo a₁ b₁) F₁ ∧
      ∀ σ ∈ Set.Ioo a₁ b₁,
        HasDerivAt F₁ (OMA.S_mo_272100.geodesicAreaIntegrand e' k σ : ℂ) σ := by
    by_cases hlt : a < Real.pi / 2
    · let b₁ := min b (Real.pi / 2)
      have hsub : Set.Ioo a b₁ ⊆ Set.Ioo a b :=
        fun σ hσ => ⟨hσ.1, lt_of_lt_of_le hσ.2 (min_le_left _ _)⟩
      exact ⟨a, b₁, F, ha, lt_min hab hlt, min_le_right _ _,
        ellipticElementary_mono hsub hF, fun σ hσ => hdF σ (hsub hσ)⟩
    · have hge : Real.pi / 2 ≤ a := le_of_not_gt hlt
      let a₁ := Real.pi - b
      let b₁ := Real.pi - a
      have hsub : Set.Ioo a₁ b₁ ⊆ { σ | Real.pi - σ ∈ Set.Ioo a b } :=
        fun σ hσ => ⟨by simp only [b₁] at hσ; linarith [hσ.2],
          by simp only [a₁] at hσ; linarith [hσ.1]⟩
      refine ⟨a₁, b₁, fun σ => -F (Real.pi - σ), by simp only [a₁]; linarith,
        by simp only [a₁, b₁]; linarith, by simp only [b₁]; linarith,
        .neg (ellipticElementary_mono hsub (ellipticElementary_pi_sub hF)), fun σ hσ => ?_⟩
      have hsym : OMA.S_mo_272100.geodesicAreaIntegrand e' k (Real.pi - σ) =
          OMA.S_mo_272100.geodesicAreaIntegrand e' k σ := by
        simp [OMA.S_mo_272100.geodesicAreaIntegrand, Real.sin_pi_sub]
      have hd : HasDerivAt (fun t => -F (Real.pi - t))
          (-(-(OMA.S_mo_272100.geodesicAreaIntegrand e' k (Real.pi - σ) : ℂ))) σ :=
        HasDerivAt.neg (hasDerivAt_comp_pi_sub_c (hdF (Real.pi - σ) (hsub hσ)))
      rwa [neg_neg, hsym] at hd
  rcases hred with ⟨a₁, b₁, F₁, ha₁, hab₁, hb₁, hF₁, hdF₁⟩
  -- Step 2: Obtain a holomorphic EL-tower germ representation at some σ₀ ∈ (a₁, b₁) ⊆ (0, π / 2)
  rcases isLocalELOn_of_ellipticElementary hF₁ a₁ b₁ le_rfl hab₁ le_rfl with
    ⟨c₂, d₂, Φ, hc₂, hcd₂, hd₂, hΦeq, hΦtow⟩
  let σ₀ : ℝ := (c₂ + d₂) / 2
  have hσ₀ : σ₀ ∈ Set.Ioo c₂ d₂ := ⟨by simp only [σ₀]; linarith, by simp only [σ₀]; linarith⟩
  have hσ₀_1 : σ₀ ∈ Set.Ioo a₁ b₁ := ⟨lt_of_le_of_lt hc₂ hσ₀.1, lt_of_lt_of_le hσ₀.2 hd₂⟩
  have hσ₀_pos : 0 < σ₀ := lt_of_le_of_lt ha₁ hσ₀_1.1
  have hσ₀_lt : σ₀ < Real.pi / 2 := lt_of_lt_of_le hσ₀_1.2 hb₁
  have hsin_pos : 0 < Real.sin σ₀ := Real.sin_pos_of_pos_of_lt_pi hσ₀_pos (by linarith)
  have hcos_pos : 0 < Real.cos σ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hσ₀_lt⟩
  let z₀ : ℂ := (σ₀ : ℂ)
  rcases hΦtow σ₀ hσ₀ with ⟨hΦan, hΦK⟩
  -- Step 3: Build s = sin, w₁ = cos, w₂ = √(1 + k² sin²), T = arsinh(k sin) in MeroGerm z₀
  have hsin_an : AnalyticAt ℂ Complex.sin z₀ :=
    Complex.differentiable_sin.differentiableOn.analyticAt Filter.univ_mem
  have hcos_an : AnalyticAt ℂ Complex.cos z₀ :=
    Complex.differentiable_cos.differentiableOn.analyticAt Filter.univ_mem
  let g₂ : ℂ → ℂ := fun z => 1 + (k : ℂ) ^ 2 * Complex.sin z ^ 2
  have hg₂_an : AnalyticAt ℂ g₂ z₀ :=
    analyticAt_const.add (analyticAt_const.mul (hsin_an.pow 2))
  let w₂_r : ℝ := Real.sqrt (1 + k ^ 2 * Real.sin σ₀ ^ 2)
  have hw₂_r_pos : 0 < w₂_r := Real.sqrt_pos.mpr (by positivity)
  rcases exists_ball_holo_sqrt hg₂_an (Complex.ofReal_ne_zero.mpr hw₂_r_pos.ne')
    (by simp only [g₂, z₀, ← Complex.ofReal_sin]
        exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + k ^ 2 * Real.sin σ₀ ^ 2))
    with ⟨δw, W₂, hδw, hW₂_0, hW₂_ball⟩
  have hW₂_an : AnalyticAt ℂ W₂ z₀ := (hW₂_ball _ (Metric.mem_ball_self hδw)).1
  have hW₂_ne0 : W₂ z₀ ≠ 0 := (hW₂_ball _ (Metric.mem_ball_self hδw)).2.2
  have hW₂_real : ∀ᶠ σ : ℝ in nhds σ₀,
      W₂ (σ : ℂ) = (Real.sqrt (1 + k ^ 2 * Real.sin σ ^ 2) : ℂ) := by
    have hre_pos : ∀ᶠ σ : ℝ in nhds σ₀, 0 < (W₂ (σ : ℂ)).re :=
      (ContinuousAt.comp (g := fun z : ℂ => (W₂ z).re) (f := fun t : ℝ => (t : ℂ))
        (Complex.continuous_re.continuousAt.comp hW₂_an.continuousAt)
        Complex.continuous_ofReal.continuousAt).eventually
        (isOpen_Ioi.mem_nhds (by change 0 < (W₂ z₀).re; simp [hW₂_0, hw₂_r_pos]))
    have hin : ∀ᶠ σ : ℝ in nhds σ₀, (σ : ℂ) ∈ Metric.ball z₀ δw :=
      Complex.continuous_ofReal.continuousAt.eventually (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hδw))
    filter_upwards [hre_pos, hin] with σ hre hmem
    have hsq : W₂ (σ : ℂ) ^ 2 = (Real.sqrt (1 + k ^ 2 * Real.sin σ ^ 2) : ℂ) ^ 2 := by
      rw [(hW₂_ball _ hmem).2.1]
      simp only [g₂, ← Complex.ofReal_sin]
      exact_mod_cast (Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + k ^ 2 * Real.sin σ ^ 2)).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · exfalso
      have : (W₂ (σ : ℂ)).re ≤ 0 := by
        rw [h, Complex.neg_re, Complex.ofReal_re]
        exact neg_nonpos.mpr (Real.sqrt_nonneg _)
      linarith
  rcases exists_ball_holo_primitive
    ((analyticAt_const.mul hcos_an).mul (hW₂_an.inv hW₂_ne0))
    (Real.arsinh (k * Real.sin σ₀) : ℂ) with ⟨δT, Tf, hδT, hTf_0, hTf_ball⟩
  have hTf_an : AnalyticAt ℂ Tf z₀ := (hTf_ball _ (Metric.mem_ball_self hδT)).1
  have hTf_real : ∀ᶠ σ : ℝ in nhds σ₀, Tf (σ : ℂ) = (Real.arsinh (k * Real.sin σ) : ℂ) := by
    have hin : ∀ᶠ σ : ℝ in nhds σ₀, (σ : ℂ) ∈ Metric.ball z₀ δT :=
      Complex.continuous_ofReal.continuousAt.eventually
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδT))
    rcases Metric.eventually_nhds_iff.mp (hin.and hW₂_real) with ⟨ε, hε, hεs⟩
    refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun σ hσ => ?_⟩
    have hI : σ ∈ Set.Ioo (σ₀ - ε) (σ₀ + ε) := by
      rw [Real.dist_eq, abs_lt] at hσ; exact ⟨by linarith, by linarith⟩
    have hmem_I : ∀ t ∈ Set.Ioo (σ₀ - ε) (σ₀ + ε), dist t σ₀ < ε := fun t ht => by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    exact real_eq_of_deriv_eq_on_Ioo
      (f' := fun t => ((k * Real.cos t / Real.sqrt (1 + k ^ 2 * Real.sin t ^ 2) : ℝ) : ℂ))
      (show σ₀ ∈ Set.Ioo (σ₀ - ε) (σ₀ + ε) from ⟨by linarith, by linarith⟩) hTf_0
      (fun t ht => by
        rcases hεs (hmem_I t ht) with ⟨htT, htW⟩
        have hd := (hTf_ball _ htT).2.comp_ofReal
        simpa [htW, ← Complex.ofReal_cos, div_eq_mul_inv] using hd)
      (fun t _ => by
        have hr : HasDerivAt (fun u : ℝ => Real.arsinh (k * Real.sin u))
            ((Real.sqrt (1 + (k * Real.sin t) ^ 2))⁻¹ * (k * Real.cos t)) t := by
          simpa using ((Real.hasDerivAt_sin t).const_mul k).arsinh
        have heq_d : (Real.sqrt (1 + (k * Real.sin t) ^ 2))⁻¹ * (k * Real.cos t) =
            k * Real.cos t / Real.sqrt (1 + k ^ 2 * Real.sin t ^ 2) := by
          rw [mul_pow]; ring
        rw [heq_d] at hr
        simpa using hr.ofReal_comp) σ hI
  -- Set up M = MeroGerm z₀ with scaled derivation D_s = w₁⁻¹ * meroDiff z₀
  let D_σ := meroDiff z₀
  let s : MeroGerm z₀ := meroOf z₀ Complex.sin hsin_an
  let w₁ : MeroGerm z₀ := meroOf z₀ Complex.cos hcos_an
  let w₂ : MeroGerm z₀ := meroOf z₀ W₂ hW₂_an
  let T : MeroGerm z₀ := meroOf z₀ Tf hTf_an
  have hw₁_ne : w₁ ≠ 0 := meroOf_ne_zero hcos_an (by
    simp only [z₀, ← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr hcos_pos.ne')
  have hw₂_ne : w₂ ≠ 0 := meroOf_ne_zero hW₂_an hW₂_ne0
  let D_s := scaleDiff D_σ w₁⁻¹
  have hCM : D_s.HasCConsts := scaleDiff_hasCConsts (meroDiff_hasCConsts z₀) (inv_ne_zero hw₁_ne)
  have hds : D_s.der s = 1 := by
    change w₁⁻¹ * D_σ.der s = 1
    have hd : D_σ.der s = w₁ := by
      simp only [D_σ, s, w₁, meroDiff_of]
      exact meroOf_eq_of_eventuallyEq _ _
        (Filter.Eventually.of_forall fun z => Complex.deriv_sin ▸ rfl)
    rw [hd, inv_mul_cancel₀ hw₁_ne]
  have hsin2_an : AnalyticAt ℂ (fun z => Complex.sin z ^ 2) z₀ := hsin_an.pow 2
  have hw₁_sq : w₁ ^ 2 = 1 - s ^ 2 := by
    rw [← meroOf_pow hcos_an 2, ← meroOf_pow hsin_an 2, ← meroOf_one z₀,
      ← meroOf_sub (f := fun _ => 1) (g := fun z => Complex.sin z ^ 2) analyticAt_const hsin2_an]
    exact meroOf_eq_of_eventuallyEq _ _ (Filter.Eventually.of_forall fun z => by
      linear_combination Complex.sin_sq_add_cos_sq z)
  have hw₂_sq : w₂ ^ 2 = 1 + ((k : ℂ) ^ 2) • s ^ 2 := by
    have hr : 1 + ((k : ℂ) ^ 2) • s ^ 2 = meroOf z₀ g₂ hg₂_an := by
      rw [Algebra.smul_def, ← meroOf_pow hsin_an 2, ← meroOf_const z₀ ((k : ℂ) ^ 2),
        ← meroOf_mul (f := fun _ => (k : ℂ) ^ 2) (g := fun z => Complex.sin z ^ 2)
            analyticAt_const hsin2_an,
        ← meroOf_one z₀, ← meroOf_add]
    rw [hr, sq, ← meroOf_mul]
    refine meroOf_eq_of_eventuallyEq _ _ ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδw)] with z hz
    simpa only [sq] using (hW₂_ball _ hz).2.1
  have hdT : D_s.der T = (k : ℂ) • w₂⁻¹ := by
    change w₁⁻¹ * D_σ.der T = (k : ℂ) • w₂⁻¹
    have hd : D_σ.der T = ((k : ℂ) • w₁) * w₂⁻¹ := by
      simp only [D_σ, T, w₁, w₂, meroDiff_of, Algebra.smul_def, ← meroOf_const z₀ (k : ℂ),
        ← meroOf_inv hW₂_an hW₂_ne0, ← meroOf_mul]
      refine meroOf_eq_of_eventuallyEq _ _ ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδT)] with z hz
      exact (hTf_ball _ hz).2.deriv
    rw [hd]; simp only [Algebra.smul_def]; field_simp [hw₁_ne]
  -- Build K₀ = ℂ(s)(w₁)(w₂)(T) and K_init = K₀(σ)
  let E_s := IntermediateField.adjoin ℂ ({s} : Set (MeroGerm z₀))
  let E₁ := ifieldAdjoin E_s w₁
  let E₀ := ifieldAdjoin E₁ w₂
  let K₀ := ifieldAdjoin E₀ T
  have hs_Es : s ∈ E_s := IntermediateField.subset_adjoin ℂ _ rfl
  have hEs : DiffClosed D_s E_s := diffClosed_adjoin_single D_s (by rw [hds]; exact E_s.one_mem)
  have hE₁ : DiffClosed D_s E₁ := diffClosed_adjoin_of_step hEs
    (IsELStep.alg w₁ ⟨Polynomial.X ^ 2 - Polynomial.C ⟨1 - s ^ 2,
      E_s.sub_mem E_s.one_mem (pow_mem hs_Es 2)⟩,
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, by simp [hw₁_sq]⟩)
  have hs_E₁ : s ∈ E₁ := ifield_le_adjoin E_s w₁ hs_Es
  have hE₀ : DiffClosed D_s E₀ := diffClosed_adjoin_of_step hE₁
    (IsELStep.alg w₂ ⟨Polynomial.X ^ 2 - Polynomial.C ⟨1 + ((k : ℂ) ^ 2) • s ^ 2,
      E₁.add_mem E₁.one_mem (Subalgebra.smul_mem E₁.toSubalgebra (pow_mem hs_E₁ 2) _)⟩,
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, by simp [hw₂_sq]⟩)
  have hs_K₀ : s ∈ K₀ := ifield_le_adjoin E₀ T (ifield_le_adjoin E₁ w₂ hs_E₁)
  have hw₁_K₀ : w₁ ∈ K₀ :=
    ifield_le_adjoin E₀ T (ifield_le_adjoin E₁ w₂ (mem_ifieldAdjoin_self E_s w₁))
  have hw₂_K₀ : w₂ ∈ K₀ := ifield_le_adjoin E₀ T (mem_ifieldAdjoin_self E₁ w₂)
  have hT_K₀ : T ∈ K₀ := mem_ifieldAdjoin_self E₀ T
  have hK₀ : DiffClosed D_s K₀ := by
    let S : IntermediateField ℂ (MeroGerm z₀) := mkIField { x ∈ K₀ | D_s.der x ∈ K₀ }
      (fun ha hb => ⟨K₀.add_mem ha.1 hb.1, by rw [D_s.add']; exact K₀.add_mem ha.2 hb.2⟩)
      ⟨K₀.zero_mem, by rw [D_s.zero']; exact K₀.zero_mem⟩
      (fun ha => ⟨K₀.neg_mem ha.1, by rw [D_s.neg']; exact K₀.neg_mem ha.2⟩)
      (fun ha hb => ⟨K₀.mul_mem ha.1 hb.1,
        by rw [D_s.mul']; exact K₀.add_mem (K₀.mul_mem ha.2 hb.1) (K₀.mul_mem ha.1 hb.2)⟩)
      ⟨K₀.one_mem, by rw [D_s.one']; exact K₀.zero_mem⟩
      (fun _ ha => ⟨K₀.inv_mem ha.1,
        by rw [D_s.inv']; exact K₀.div_mem (K₀.neg_mem ha.2) (pow_mem ha.1 2)⟩)
      (fun c => ⟨K₀.algebraMap_mem c, by rw [D_s.algMap']; exact K₀.zero_mem⟩)
    have hleS : K₀ ≤ S := IntermediateField.adjoin_le_iff.mpr fun x hx => by
      rcases hx with hxE | rfl
      · exact ⟨ifield_le_adjoin E₀ T hxE, ifield_le_adjoin E₀ T (hE₀ x hxE)⟩
      · exact ⟨hT_K₀, by rw [hdT]; exact Subalgebra.smul_mem K₀.toSubalgebra (K₀.inv_mem hw₂_K₀) _⟩
    exact fun x hx => (hleS hx).2
  let idG : MeroGerm z₀ := meroOf z₀ id analyticAt_id
  have hid_step : IsELStep D_s K₀ idG := by
    let t_id : RawEll K₀ :=
      { d := 1, kind := EllKind.first, m := 0, n := 0, u := ⟨s, hs_K₀⟩, w := ⟨w₁, hw₁_K₀⟩ }
    refine IsELStep.ell t_id idG (by simpa [t_id] using hw₁_sq) hw₁_ne (fun h => by cases h) ?_
    simp only [t_id, one_smul, hds, one_div]
    change w₁⁻¹ * D_σ.der idG = w₁⁻¹
    have hdid : D_σ.der idG = 1 := by
      rw [show D_σ.der idG = meroOf z₀ (deriv fun z => z) analyticAt_id.deriv from
        meroDiff_of z₀ _ analyticAt_id, ← meroOf_one z₀]
      exact meroOf_eq_of_eventuallyEq _ _ (Filter.Eventually.of_forall deriv_id)
    rw [hdid, mul_one]
  let K_init := ifieldAdjoin K₀ idG
  have hKi_s : DiffClosed D_s K_init := diffClosed_adjoin_of_step hK₀ hid_step
  have hKi_σ : DiffClosed D_σ K_init := fun x hx => by
    have heq : D_σ.der x = w₁ * D_s.der x := by
      change D_σ.der x = w₁ * (w₁⁻¹ * D_σ.der x); field_simp [hw₁_ne]
    rw [heq]; exact K_init.mul_mem (ifield_le_adjoin K₀ idG hw₁_K₀) (hKi_s x hx)
  rcases hΦK K_init hKi_σ (mem_ifieldAdjoin_self K₀ idG) with ⟨K, ht_σ, hΦm⟩
  have ht_s : IsELTower D_s K₀ K :=
    isELTower_trans (IsELTower.step idG (IsELTower.refl K₀) hid_step)
      (isELTower_scale D_σ (inv_ne_zero hw₁_ne) ht_σ)
  -- Step 4: Verify D_s (meroOf Φ) = η₀ - f * T in MeroGerm z₀!
  let t0 : ℝ := OMA.S_mo_272100.karneyT (e' ^ 2)
  let den : MeroGerm z₀ := algebraMap ℂ (MeroGerm z₀) ((e' : ℂ) ^ 2) - ((k : ℂ) ^ 2) • s ^ 2
  have hden_ne : den ≠ 0 := by
    have hden_r : e' ^ 2 - k ^ 2 * Real.sin σ₀ ^ 2 ≠ 0 := by
      have hsin_lt : Real.sin σ₀ < 1 := by
        rw [← Real.sin_pi_div_two]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hσ₀_lt
      have hs2 : Real.sin σ₀ ^ 2 < 1 := by nlinarith
      have hk2 : k ^ 2 ≤ e' ^ 2 := by nlinarith
      have hk2p : 0 < k ^ 2 := sq_pos_of_pos hk
      nlinarith
    have hdeq : den = meroOf z₀ (fun z => (e' : ℂ) ^ 2 - (k : ℂ) ^ 2 * Complex.sin z ^ 2)
        (analyticAt_const.sub (analyticAt_const.mul (hsin_an.pow 2))) := by
      simp only [den, s, Algebra.smul_def]
      rw [← meroOf_pow hsin_an 2, ← meroOf_const z₀ ((k : ℂ) ^ 2),
        ← meroOf_mul (f := fun _ => (k : ℂ) ^ 2) (g := fun z => Complex.sin z ^ 2)
            analyticAt_const hsin2_an,
        ← meroOf_const z₀ ((e' : ℂ) ^ 2), ← meroOf_sub]
    rw [hdeq]; refine meroOf_ne_zero _ ?_
    simp only [z₀, ← Complex.ofReal_sin]; exact_mod_cast hden_r
  let f_m : MeroGerm z₀ := w₂ / ((2 * (k : ℂ)) • den * w₁)
  let η₀_m : MeroGerm z₀ :=
    ((algebraMap ℂ (MeroGerm z₀) (t0 : ℂ) - ((k : ℂ) ^ 2) • s ^ 2) * s) /
      ((2 : ℂ) • den * w₁)
  have hΦ_ode : D_s.der (meroOf z₀ Φ hΦan) = η₀_m - f_m * T := by
    have hmul_eq : D_σ.der (meroOf z₀ Φ hΦan) = w₁ * (η₀_m - f_m * T) := by
      have hden_an : AnalyticAt ℂ (fun z => (e' : ℂ) ^ 2 - (k : ℂ) ^ 2 * Complex.sin z ^ 2) z₀ :=
        analyticAt_const.sub (analyticAt_const.mul (hsin_an.pow 2))
      let rhs_fn : ℂ → ℂ := fun z =>
        (((t0 : ℂ) - (k : ℂ) ^ 2 * Complex.sin z ^ 2) * Complex.sin z * (2 : ℂ)⁻¹ -
          W₂ z * (2 * (k : ℂ))⁻¹ * Tf z) *
          ((e' : ℂ) ^ 2 - (k : ℂ) ^ 2 * Complex.sin z ^ 2)⁻¹
      have hden0 : (e' : ℂ) ^ 2 - (k : ℂ) ^ 2 * Complex.sin z₀ ^ 2 ≠ 0 := by
        intro h0
        have hsin_lt : Real.sin σ₀ < 1 := by
          rw [← Real.sin_pi_div_two]
          exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hσ₀_lt
        have hr : e' ^ 2 - k ^ 2 * Real.sin σ₀ ^ 2 ≠ 0 := by
          have hs2 : Real.sin σ₀ ^ 2 < 1 := by nlinarith
          have hk2 : k ^ 2 ≤ e' ^ 2 := by nlinarith
          nlinarith [sq_pos_of_pos hk]
        exact (by exact_mod_cast hr : (e' : ℂ) ^ 2 - (k : ℂ) ^ 2 * (Real.sin σ₀ : ℂ) ^ 2 ≠ 0)
          (by simpa [z₀, ← Complex.ofReal_sin] using h0)
      have hrhs_an : AnalyticAt ℂ rhs_fn z₀ :=
        ((((analyticAt_const.sub (analyticAt_const.mul (hsin_an.pow 2))).mul hsin_an).mul
          analyticAt_const).sub ((hW₂_an.mul analyticAt_const).mul hTf_an)).mul
          (hden_an.inv hden0)
      have hrhs_germ : w₁ * (η₀_m - f_m * T) = meroOf z₀ rhs_fn hrhs_an := by
        have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
        have hkM : algebraMap ℂ (MeroGerm z₀) (k : ℂ) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap ℂ (MeroGerm z₀)).injective).mpr hk_c
        have h2M : (2 : MeroGerm z₀) ≠ 0 :=
          by have _ := charZero_of_algebra_C (MeroGerm z₀); exact two_ne_zero
        have halg : w₁ * (η₀_m - f_m * T) =
            (((algebraMap ℂ _ (t0 : ℂ) - ((k : ℂ) ^ 2) • s ^ 2) * s *
                algebraMap ℂ _ (2 : ℂ)⁻¹ -
              w₂ * algebraMap ℂ _ (2 * (k : ℂ))⁻¹ * T)) * den⁻¹ := by
          simp only [η₀_m, f_m, Algebra.smul_def, map_inv₀, map_mul, map_ofNat]
          field_simp [hw₁_ne, hden_ne, hkM, h2M]
        rw [halg]
        have hdeq : den = meroOf z₀ _ hden_an := by
          simp only [den, s, Algebra.smul_def]
          rw [← meroOf_pow hsin_an 2, ← meroOf_const z₀ ((k : ℂ) ^ 2),
            ← meroOf_mul (f := fun _ => (k : ℂ) ^ 2) (g := fun z => Complex.sin z ^ 2)
                analyticAt_const hsin2_an,
            ← meroOf_const z₀ ((e' : ℂ) ^ 2), ← meroOf_sub]
        rw [hdeq, ← meroOf_inv hden_an hden0]
        simp only [rhs_fn, s, w₂, T, Algebra.smul_def]
        rw [← meroOf_pow hsin_an 2, ← meroOf_const z₀ ((k : ℂ) ^ 2),
          ← meroOf_const z₀ (t0 : ℂ), ← meroOf_const z₀ (2 : ℂ)⁻¹,
          ← meroOf_const z₀ (2 * (k : ℂ))⁻¹,
          ← meroOf_mul, ← meroOf_sub, ← meroOf_mul, ← meroOf_mul,
          ← meroOf_mul, ← meroOf_mul, ← meroOf_sub, ← meroOf_mul]
      rw [hrhs_germ, show D_σ.der (meroOf z₀ Φ hΦan) = meroOf z₀ (deriv Φ) hΦan.deriv from
        meroDiff_of z₀ Φ hΦan]
      refine meroOf_eq_of_real_nhds hΦan.deriv hrhs_an ?_
      have hΦev : ∀ᶠ σ : ℝ in nhds σ₀, AnalyticAt ℂ Φ (σ : ℂ) :=
        Complex.continuous_ofReal.continuousAt.eventually hΦan.eventually_analyticAt
      filter_upwards [isOpen_Ioo.mem_nhds hσ₀, hΦev, hW₂_real, hTf_real,
          isOpen_Ioo.mem_nhds (show σ₀ ∈ Set.Ioo 0 (Real.pi / 2) from ⟨hσ₀_pos, hσ₀_lt⟩)]
        with σ hσ hΦσ hWσ hTσ hσ_pi
      have hdΦσ : deriv Φ (σ : ℂ) = (OMA.S_mo_272100.geodesicAreaIntegrand e' k σ : ℂ) :=
        real_deriv_agree (u' := fun t => (OMA.S_mo_272100.geodesicAreaIntegrand e' k t : ℂ))
          hσ hΦσ hΦeq (hdF₁ σ ⟨lt_of_le_of_lt hc₂ hσ.1, lt_of_lt_of_le hσ.2 hd₂⟩)
      rw [hdΦσ]
      have hsp : 0 < Real.sin σ := Real.sin_pos_of_pos_of_lt_pi hσ_pi.1 (by linarith [hσ_pi.2])
      have hks : 0 < k * Real.sin σ := mul_pos hk hsp
      have hkt : OMA.S_mo_272100.karneyT (k ^ 2 * Real.sin σ ^ 2) =
          k ^ 2 * Real.sin σ ^ 2 +
            Real.sqrt (1 + k ^ 2 * Real.sin σ ^ 2) / (k * Real.sin σ) *
              Real.arsinh (k * Real.sin σ) := by
        simp only [OMA.S_mo_272100.karneyT]
        have h1 : Real.sqrt (k ^ 2 * Real.sin σ ^ 2) = k * Real.sin σ := by
          rw [← mul_pow]; exact Real.sqrt_sq hks.le
        have h2 : (k ^ 2 * Real.sin σ ^ 2)⁻¹ + 1 =
            (1 + k ^ 2 * Real.sin σ ^ 2) / (k * Real.sin σ) ^ 2 := by
          field_simp [hks.ne']
        rw [h1, h2, Real.sqrt_div (by positivity), Real.sqrt_sq hks.le]
      have hgi : OMA.S_mo_272100.geodesicAreaIntegrand e' k σ =
          (((t0 - k ^ 2 * Real.sin σ ^ 2) * Real.sin σ * 2⁻¹ -
            Real.sqrt (1 + k ^ 2 * Real.sin σ ^ 2) * (2 * k)⁻¹ *
              Real.arsinh (k * Real.sin σ)) *
            (e' ^ 2 - k ^ 2 * Real.sin σ ^ 2)⁻¹) := by
        simp only [OMA.S_mo_272100.geodesicAreaIntegrand, hkt]
        change (t0 - _) / _ * _ = _
        field_simp [hk.ne', hsp.ne']; ring
      rw [hgi]
      simp only [rhs_fn, hWσ, hTσ, ← Complex.ofReal_sin]
      push_cast; rfl
    change w₁⁻¹ * D_σ.der (meroOf z₀ Φ hΦan) = _
    rw [hmul_eq, inv_mul_cancel_left₀ hw₁_ne]
  -- Step 5: Apply the EL-Liouville theorem and Karney non-integrability theorem
  exact karney_tower_contradiction hCM hk hke t0 hds hw₁_sq hw₁_ne hw₂_sq hw₂_ne hdT hden_ne
    hK₀ ht_s hΦm hΦ_ode
