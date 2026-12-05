import OMAStatements.S_mo_411951
import Mathlib

-- Problem: Descent of codimension of a closed subscheme
-- Counterexample: A = rank 2 valuation ring of Hahn series over Q with value group Lex (Z x Z),
-- t of value (0,1): span t has height 2 in A, but height at most 1 in every Noetherian S (Krull).


namespace OMAX

abbrev Γ := Lex (ℤ × ℤ)
abbrev K := HahnSeries Γ ℚ
noncomputable abbrev v : AddValuation K (WithTop Γ) := HahnSeries.addVal Γ ℚ

lemma v_single (g : Γ) : v (HahnSeries.single g (1:ℚ)) = (g : WithTop Γ) := by
  simp

lemma v_coe {x : K} (hx : x ≠ 0) : ∃ g : Γ, v x = (g : WithTop Γ) :=
  WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hx) |>.imp fun _ h => h.symm

lemma lex_le (a b c d : ℤ) : (toLex (a, b) : Γ) ≤ toLex (c, d) ↔ a < c ∨ a = c ∧ b ≤ d :=
  Prod.Lex.toLex_le_toLex

lemma lex_lt (a b c d : ℤ) : (toLex (a, b) : Γ) < toLex (c, d) ↔ a < c ∨ a = c ∧ b < d :=
  Prod.Lex.toLex_lt_toLex

lemma lex_zero : (0 : Γ) = toLex (0, 0) := rfl

lemma lex_add (a b c d : ℤ) : (toLex (a, b) : Γ) + toLex (c, d) = toLex (a + c, b + d) := rfl

lemma lex_neg (a b : ℤ) : -(toLex (a, b) : Γ) = toLex (-a, -b) := rfl

noncomputable def A : ValuationSubring K where
  carrier := {x | 0 ≤ v x}
  add_mem' := by
    intro a b ha hb
    exact AddValuation.map_le_add v ha hb
  zero_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, AddValuation.map_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp
  neg_mem' := by
    intro a ha
    simpa [AddValuation.map_neg] using ha
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x = 0
    · left; simp [hx]
    simp only [Set.mem_setOf_eq, AddValuation.map_inv]
    obtain ⟨g, hg⟩ := v_coe hx
    rw [hg]
    rcases le_total 0 g with h | h
    · left; exact_mod_cast h
    · right
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg]
      exact_mod_cast neg_nonneg.mpr h

lemma mem_A (x : K) : x ∈ A ↔ 0 ≤ v x := Iff.rfl

noncomputable def tK : K := HahnSeries.single (toLex ((0:ℤ), (1:ℤ))) (1:ℚ)
noncomputable def sK : K := HahnSeries.single (toLex ((1:ℤ), (0:ℤ))) (1:ℚ)

lemma v_tK : v tK = ((toLex ((0:ℤ), (1:ℤ)) : Γ) : WithTop Γ) := v_single _
lemma v_sK : v sK = ((toLex ((1:ℤ), (0:ℤ)) : Γ) : WithTop Γ) := v_single _

lemma tK_ne : tK ≠ 0 := by
  intro h; have := v_tK; rw [h] at this; simp at this

lemma sK_ne : sK ≠ 0 := by
  intro h; have := v_sK; rw [h] at this; simp at this

noncomputable def t : A := ⟨tK, by
  rw [mem_A, v_tK, ← WithTop.coe_zero, WithTop.coe_le_coe, lex_zero, lex_le]; omega⟩

noncomputable def s : A := ⟨sK, by
  rw [mem_A, v_sK, ← WithTop.coe_zero, WithTop.coe_le_coe, lex_zero, lex_le]; omega⟩

noncomputable def Q : Ideal A where
  carrier := {x | ∀ n : ℤ, ((toLex ((0:ℤ), n) : Γ) : WithTop Γ) ≤ v (x : K)}
  add_mem' := by
    intro a b ha hb n
    simpa using AddValuation.map_le_add v (ha n) (hb n)
  zero_mem' := by intro n; simp
  smul_mem' := by
    intro c x hx n
    change _ ≤ v ((c : K) * (x : K))
    rw [AddValuation.map_mul]
    exact (hx n).trans (le_add_of_nonneg_left c.2)

lemma t_notin_Q : t ∉ Q := by
  intro h
  have h2 := h 2
  change _ ≤ v tK at h2
  rw [v_tK, WithTop.coe_le_coe, lex_le] at h2
  omega

lemma s_mem_Q : s ∈ Q := by
  intro n
  change _ ≤ v sK
  rw [v_sK, WithTop.coe_le_coe, lex_le]
  left; norm_num

instance Q_prime : Q.IsPrime where
  ne_top' := by
    intro h
    have h1 : (1 : A) ∈ Q := h ▸ Submodule.mem_top
    have := h1 1
    change _ ≤ v 1 at this
    rw [AddValuation.map_one, ← WithTop.coe_zero, lex_zero, WithTop.coe_le_coe, lex_le] at this
    omega
  mem_or_mem' := by
    intro x y hxy
    by_contra hc
    obtain ⟨hx, hy⟩ := not_or.mp hc
    have hx' : ¬ ∀ n : ℤ, ((toLex ((0:ℤ), n) : Γ) : WithTop Γ) ≤ v (x : K) := hx
    have hy' : ¬ ∀ n : ℤ, ((toLex ((0:ℤ), n) : Γ) : WithTop Γ) ≤ v (y : K) := hy
    simp only [not_forall, not_le] at hx' hy'
    obtain ⟨n, hn⟩ := hx'
    obtain ⟨m, hm⟩ := hy'
    have hxy' := hxy (n + m)
    change _ ≤ v ((x : K) * (y : K)) at hxy'
    rw [AddValuation.map_mul] at hxy'
    have hx0 : (x : K) ≠ 0 := by
      intro h0; rw [h0, AddValuation.map_zero] at hn; exact not_top_lt hn
    have hy0 : (y : K) ≠ 0 := by
      intro h0; rw [h0, AddValuation.map_zero] at hm; exact not_top_lt hm
    obtain ⟨g, hg⟩ := v_coe hx0
    obtain ⟨h, hh⟩ := v_coe hy0
    rw [hg, WithTop.coe_lt_coe] at hn
    rw [hh, WithTop.coe_lt_coe] at hm
    rw [hg, hh, ← WithTop.coe_add, WithTop.coe_le_coe] at hxy'
    have := add_lt_add hn hm
    rw [lex_add] at this
    simp at this
    exact absurd hxy' (not_le.mpr this)

lemma Q_le (P : Ideal A) [P.IsPrime] (ht : t ∈ P) : Q ≤ P := by
  intro x hx
  by_cases hx0 : (x : K) = 0
  · have : x = 0 := Subtype.ext hx0
    rw [this]; exact P.zero_mem
  obtain ⟨g, hg⟩ := v_coe hx0
  have hg1 : (toLex ((0:ℤ), (1:ℤ)) : Γ) ≤ g := by
    have := hx 1; rw [hg, WithTop.coe_le_coe] at this; exact this
  have hy : (x : K) * tK⁻¹ ∈ A := by
    rw [mem_A, AddValuation.map_mul, AddValuation.map_inv, v_tK, hg,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
    exact_mod_cast (sub_nonneg.mpr hg1 : (0:Γ) ≤ g - _).trans_eq (sub_eq_add_neg _ _)
  have : x = t * ⟨_, hy⟩ := by
    apply Subtype.ext
    change (x : K) = tK * ((x : K) * tK⁻¹)
    field_simp [tK_ne]
  rw [this]
  exact P.mul_mem_right _ ht

lemma t_not_unit : ¬ IsUnit t := by
  rintro ⟨u, hu⟩
  have h1 : ((u : A) : K) * ((u⁻¹ : Aˣ) : A) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]; rfl
  have h2 := congrArg v h1
  rw [AddValuation.map_mul, AddValuation.map_one, hu] at h2
  have h3 : v ((t : A) : K) ≤ v ((t : A) : K) + v (((u⁻¹ : Aˣ) : A) : K) :=
    le_add_of_nonneg_right ((u⁻¹ : Aˣ) : A).2
  rw [h2] at h3
  change v tK ≤ 0 at h3
  rw [v_tK, ← WithTop.coe_zero, lex_zero, WithTop.coe_le_coe, lex_le] at h3
  omega

lemma height_span_t : 2 ≤ (Ideal.span {t}).height := by
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun P hP => ?_
  have hPp : P.IsPrime := hP.1.1
  have htP : t ∈ P := hP.1.2 (Ideal.subset_span rfl)
  have hbot : (⊥ : Ideal A) < Q := by
    refine bot_lt_iff_ne_bot.mpr fun h => ?_
    have := s_mem_Q; rw [h, Ideal.mem_bot] at this
    exact sK_ne (congrArg Subtype.val this)
  have hQP : Q < P := lt_of_le_of_ne (Q_le P htP) fun h => t_notin_Q (h ▸ htP)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hQP
  rw [Ideal.height_bot] at h1
  calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
    _ ≤ Q.height + 1 := by gcongr
    _ ≤ P.height := h2

end OMAX

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411951.main) := by
  intro h
  let A₀ : Subalgebra ℤ OMAX.A := Algebra.adjoin ℤ {OMAX.t}
  have hA₀ : A₀.FG := ⟨{OMAX.t}, by simp [A₀]⟩
  let t0 : A₀ := ⟨OMAX.t, Algebra.subset_adjoin rfl⟩
  let I₀ : Ideal A₀ := Ideal.span {t0}
  have hI₀ : I₀.FG := ⟨{t0}, by simp [I₀]⟩
  have hmap : I₀.map A₀.val.toRingHom = Ideal.span {OMAX.t} := by
    simp only [I₀, Ideal.map_span, Set.image_singleton]; rfl
  have hne : I₀.map A₀.val.toRingHom ≠ ⊤ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_top]; exact OMAX.t_not_unit
  have hht : 2 ≤ (I₀.map A₀.val.toRingHom).height := by
    rw [hmap]; exact OMAX.height_span_t
  obtain ⟨S, hS, hFG, h2⟩ := h OMAX.A A₀ hA₀ I₀ hI₀ hne hht
  have : Algebra.FiniteType ℤ S := Subalgebra.fg_iff_finiteType S |>.mp hFG
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  set J := I₀.map (Subalgebra.inclusion hS).toRingHom with hJ
  have hJs : J = Ideal.span {Subalgebra.inclusion hS t0} := by
    simp only [hJ, I₀, Ideal.map_span, Set.image_singleton]; rfl
  have hJne : J ≠ ⊤ := by
    rw [hJs, Ne, Ideal.span_singleton_eq_top]
    intro hu
    exact OMAX.t_not_unit (hu.map S.val)
  have : J.IsPrincipal := by rw [hJs]; exact ⟨⟨_, rfl⟩⟩
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes hJne
  have h3 : J.height ≤ p.height := by
    rw [Ideal.height_eq_inf_minimalPrimes]; exact iInf₂_le p hp
  have h4 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes J p hp
  have h5 := h2.trans (h3.trans h4)
  norm_num at h5
