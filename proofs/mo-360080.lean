import OMAStatements.S_mo_360080
import Mathlib

/-!
# Ring Epimorphism and Non-Surjectivity for Localization Times Quotient

For any commutative ring `R` and `a : R`, let `S := Localization.Away a` and
`Q := R ⧸ Ideal.span {a}`. We prove:
1. The diagonal homomorphism `f : R →+* S × Q` is an epimorphism in the category
   of commutative rings.
2. When `R` is a local ring and both `S` and `Q` are nontrivial, `f` is not surjective.
-/

open scoped Classical

private lemma ring_epi_prod_localization_quotient
    {R : Type*} [CommRing R] (a : R) :
    let S := Localization.Away a
    let Q := R ⧸ Ideal.span {a}
    let f : R →+* S × Q := (algebraMap R S).prod (Ideal.Quotient.mk (Ideal.span {a}))
    ∀ {T : Type*} [CommRing T] (u v : S × Q →+* T), u.comp f = v.comp f → u = v := by
  intro S Q f T _ u v huv
  have ha_unit : IsUnit (algebraMap R S a) :=
    IsLocalization.map_units S (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)
  obtain ⟨ua, hua⟩ := ha_unit
  let invA : S := ↑(ua⁻¹)
  have hmul : algebraMap R S a * invA = 1 := by
    dsimp [invA]
    rw [← hua]
    exact ua.mul_inv
  have hmul' : invA * algebraMap R S a = 1 := by
    rw [mul_comm]
    exact hmul
  let e₁ : S × Q := (1, 0)
  let x : S × Q := (invA, 0)
  let y : S × Q := f a
  have hy_eq : y = (algebraMap R S a, 0) := by
    apply Prod.ext
    · rfl
    · change Ideal.Quotient.mk (Ideal.span {a}) a = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton a)
  have hxy : x * y = e₁ := by
    rw [hy_eq]
    ext
    · exact hmul'
    · simp [e₁]
  have he₁x : e₁ * x = x := by
    ext <;> simp [e₁, x]
  have h1e₁y : (1 - e₁) * y = 0 := by
    rw [hy_eq]
    ext <;> simp [e₁]
  have huv_y : u y = v y := RingHom.congr_fun huv a
  have hue₁_mul : u e₁ * (1 - v e₁) = 0 := by
    calc
      u e₁ * (1 - v e₁) = u (x * y) * (1 - v e₁) := by rw [hxy]
      _ = u x * (u y * (1 - v e₁)) := by rw [map_mul, mul_assoc]
      _ = u x * (v y * (1 - v e₁)) := by rw [huv_y]
      _ = u x * (v ((1 - e₁) * y)) := by
        congr 1
        rw [map_mul, map_sub, map_one, mul_comm]
      _ = 0 := by rw [h1e₁y, map_zero, mul_zero]
  have hve₁_mul : v e₁ * (1 - u e₁) = 0 := by
    calc
      v e₁ * (1 - u e₁) = v (x * y) * (1 - u e₁) := by rw [hxy]
      _ = v x * (v y * (1 - u e₁)) := by rw [map_mul, mul_assoc]
      _ = v x * (u y * (1 - u e₁)) := by rw [← huv_y]
      _ = v x * (u ((1 - e₁) * y)) := by
        congr 1
        rw [map_mul, map_sub, map_one, mul_comm]
      _ = 0 := by rw [h1e₁y, map_zero, mul_zero]
  have hue₁ : u e₁ = v e₁ := by
    have h1 : u e₁ = u e₁ * v e₁ := by
      rw [← sub_eq_zero]
      calc
        u e₁ - u e₁ * v e₁ = u e₁ * (1 - v e₁) := by ring
        _ = 0 := hue₁_mul
    have h2 : v e₁ = v e₁ * u e₁ := by
      rw [← sub_eq_zero]
      calc
        v e₁ - v e₁ * u e₁ = v e₁ * (1 - u e₁) := by ring
        _ = 0 := hve₁_mul
    calc
      u e₁ = u e₁ * v e₁ := h1
      _ = v e₁ * u e₁ := mul_comm _ _
      _ = v e₁ := h2.symm
  have hux : u x = v x := by
    calc
      u x = u (e₁ * x) := by rw [he₁x]
      _ = u x * u e₁ := by rw [map_mul, mul_comm]
      _ = u x * v e₁ := by rw [hue₁]
      _ = u x * (v x * v y) := by rw [← hxy, map_mul]
      _ = (u x * v y) * v x := by ring
      _ = (u x * u y) * v x := by rw [huv_y]
      _ = u e₁ * v x := by rw [← map_mul, hxy]
      _ = v e₁ * v x := by rw [hue₁]
      _ = v (e₁ * x) := by rw [map_mul]
      _ = v x := by rw [he₁x]
  have hu_left : ∀ s : S, u (s, 0) = v (s, 0) := by
    intro s
    obtain ⟨⟨r, m⟩, hrs⟩ := IsLocalization.surj (Submonoid.powers a) s
    obtain ⟨k, hk⟩ := m.prop
    have hs : s = algebraMap R S r * invA ^ k := by
      have hrs' : s * algebraMap R S a ^ k = algebraMap R S r := by
        simpa [← map_pow, hk] using hrs
      calc
        s = s * (algebraMap R S a * invA) ^ k := by rw [hmul, one_pow, mul_one]
        _ = (s * algebraMap R S a ^ k) * invA ^ k := by rw [mul_pow, mul_assoc]
        _ = algebraMap R S r * invA ^ k := by rw [hrs']
    have hprod : (s, (0 : Q)) = f r * x ^ k * e₁ := by
      ext
      · simp [f, x, e₁, hs]
      · simp [e₁]
    rw [hprod]
    have huv_r : u (f r) = v (f r) := RingHom.congr_fun huv r
    simp only [map_mul, map_pow, huv_r, hux, hue₁]
  have hu_right : ∀ q : Q, u (0, q) = v (0, q) := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hprod : ((0 : S), Ideal.Quotient.mk (Ideal.span {a}) r) = f r * (1 - e₁) := by
      ext
      · simp [e₁]
      · simp [f, e₁]
    rw [hprod]
    have huv_r : u (f r) = v (f r) := RingHom.congr_fun huv r
    simp only [map_mul, map_sub, map_one, huv_r, hue₁]
  ext ⟨s, q⟩
  have hdecomp : (s, q) = (s, (0 : Q)) + ((0 : S), q) := by
    ext <;> simp
  rw [hdecomp, map_add, map_add, hu_left s, hu_right q]

private lemma not_surjective_prod_localization_quotient
    {R : Type*} [CommRing R] (a : R) [IsLocalRing R]
    [Nontrivial (Localization.Away a)] [Nontrivial (R ⧸ Ideal.span {a})] :
    ¬ Function.Surjective
      ((algebraMap R (Localization.Away a)).prod (Ideal.Quotient.mk (Ideal.span {a}))) := by
  intro hsurj
  obtain ⟨r, hr⟩ := hsurj ((1 : Localization.Away a), (0 : R ⧸ Ideal.span {a}))
  have hr1 : algebraMap R (Localization.Away a) r = 1 := congrArg Prod.fst hr
  have hr2 : Ideal.Quotient.mk (Ideal.span {a}) r = 0 := congrArg Prod.snd hr
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hr2
  obtain ⟨c, rfl⟩ := hr2
  have ha_nonunit : ¬ IsUnit a := by
    intro ⟨u, hu⟩
    have h10 : (1 : R ⧸ Ideal.span {a}) = 0 := by
      calc
        (1 : R ⧸ Ideal.span {a}) = Ideal.Quotient.mk (Ideal.span {a}) ((u : R) * ↑u⁻¹) := by
          rw [Units.mul_inv, map_one]
        _ = Ideal.Quotient.mk (Ideal.span {a}) a * Ideal.Quotient.mk (Ideal.span {a}) ↑u⁻¹ := by
          rw [hu, map_mul]
        _ = 0 := by
          have : Ideal.Quotient.mk (Ideal.span {a}) a = 0 := by
            rw [Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span (Set.mem_singleton a)
          rw [this, zero_mul]
    exact one_ne_zero h10
  have h1sub_unit : IsUnit (1 - a * c) := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show a * c + (1 - a * c) = 1 by ring) with
      h | h
    · exact False.elim (ha_nonunit (isUnit_of_mul_isUnit_left h))
    · exact h
  have heq : algebraMap R (Localization.Away a) (a * c) = algebraMap R (Localization.Away a) 1 := by
    simpa [map_one] using hr1
  obtain ⟨m, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers a) (Localization.Away a)).mp heq
  obtain ⟨k, hk⟩ := m.prop
  have hak : a ^ k * (1 - a * c) = 0 := by
    have hm' : a ^ k * (a * c) = a ^ k * 1 := by simpa [hk] using hm
    calc
      a ^ k * (1 - a * c) = a ^ k * 1 - a ^ k * (a * c) := by ring
      _ = 0 := sub_eq_zero.mpr hm'.symm
  obtain ⟨u, hu⟩ := h1sub_unit
  have hak0 : a ^ k = 0 := by
    calc
      a ^ k = (a ^ k * (1 - a * c)) * ↑u⁻¹ := by rw [mul_assoc, ← hu, Units.mul_inv, mul_one]
      _ = 0 := by rw [hak, zero_mul]
  have haS : IsUnit (algebraMap R (Localization.Away a) a) :=
    IsLocalization.map_units (Localization.Away a)
      (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)
  have haSk : IsUnit (algebraMap R (Localization.Away a) a ^ k) := haS.pow k
  have hzero : (algebraMap R (Localization.Away a) a) ^ k = 0 := by
    rw [← map_pow, hak0, map_zero]
  rw [hzero] at haSk
  exact not_isUnit_zero haSk

/-- The diagonal map `R →+* Localization.Away a × (R ⧸ Ideal.span {a})` is always a
commutative-ring epimorphism, and fails to be surjective whenever `R` is local and both
factors are nontrivial. -/
theorem OMA.solution : type_of% @OMA.S_mo_360080.main := by
  intro R _ a S Q f
  refine ⟨?_, ?_⟩
  · exact ring_epi_prod_localization_quotient a
  · intro _ _ _
    exact not_surjective_prod_localization_quotient a
