import OMAStatements.S_mo_411951
import Mathlib
namespace OMA.X_mo_411951
abbrev G := Lex (ℤ × ℤ)
abbrev K := HahnSeries G ℚ
noncomputable abbrev v : Valuation K (Multiplicative (WithTop G)ᵒᵈ) := HahnSeries.addVal G ℚ
noncomputable abbrev A : ValuationSubring K := v.valuationSubring

lemma mem_A (x : K) : x ∈ A ↔ 0 ≤ x.orderTop := by
  rw [Valuation.mem_valuationSubring_iff]
  change OrderDual.toDual (HahnSeries.addVal G ℚ x) ≤ OrderDual.toDual 0 ↔ _
  rw [OrderDual.toDual_le_toDual, HahnSeries.addVal_apply]

noncomputable def tK : K := HahnSeries.single (toLex ((0:ℤ),(1:ℤ))) 1
noncomputable def uK : K := HahnSeries.single (toLex ((0:ℤ),(-1:ℤ))) 1
noncomputable def sK : K := HahnSeries.single (toLex ((1:ℤ),(0:ℤ))) 1

lemma ot_t : tK.orderTop = ((toLex ((0:ℤ),(1:ℤ)) : G) : WithTop G) := HahnSeries.orderTop_single one_ne_zero
lemma ot_u : uK.orderTop = ((toLex ((0:ℤ),(-1:ℤ)) : G) : WithTop G) := HahnSeries.orderTop_single one_ne_zero
lemma ot_s : sK.orderTop = ((toLex ((1:ℤ),(0:ℤ)) : G) : WithTop G) := HahnSeries.orderTop_single one_ne_zero
lemma tu : tK * uK = 1 := by
  rw [tK, uK, HahnSeries.single_mul_single]; simp [← toLex_add]; rfl

def inP (x : K) : Prop := ∀ n : ℤ, ((toLex ((0:ℤ), n) : G) : WithTop G) < x.orderTop

lemma inP_mul {c f : K} (hc : 0 ≤ c.orderTop) (hf : inP f) : inP (c * f) := by
  intro n; rw [HahnSeries.orderTop_mul]
  exact lt_of_lt_of_le (hf n) (le_add_of_nonneg_left hc)

lemma not_inP {f : K} (hf : ¬ inP f) : ∃ a : ℤ, f.orderTop ≤ ((toLex ((0:ℤ), a) : G) : WithTop G) := by
  by_contra h; apply hf; intro n
  by_contra h2; exact h ⟨n, not_lt.1 h2⟩

noncomputable def p : Ideal A where
  carrier := {f | inP (f : K)}
  zero_mem' := by intro n; simp
  add_mem' := by
    intro f g hf hg n
    exact lt_of_lt_of_le (lt_min (hf n) (hg n)) HahnSeries.min_orderTop_le_orderTop_add
  smul_mem' := by
    intro c f hf
    exact inP_mul ((mem_A _).1 c.2) hf

lemma mem_p (f : A) : f ∈ p ↔ inP (f : K) := Iff.rfl

instance p_prime : p.IsPrime where
  ne_top' := by
    intro h
    have : (1 : A) ∈ p := h ▸ Submodule.mem_top
    have h0 := ((mem_p 1).1 this) 0
    simp at h0
    exact lt_irrefl _ h0
  mem_or_mem' := by
    intro f g hfg
    by_contra hc
    rw [not_or] at hc
    obtain ⟨a, ha⟩ := not_inP hc.1
    obtain ⟨b, hb⟩ := not_inP hc.2
    have h := ((mem_p _).1 hfg) (a + b)
    have : ((f * g : A) : K).orderTop ≤ ((toLex ((0:ℤ), a + b) : G) : WithTop G) := by
      rw [Subring.coe_mul, HahnSeries.orderTop_mul]
      have e : ((toLex ((0:ℤ), a + b) : G) : WithTop G) =
          ((toLex ((0:ℤ), a) : G) : WithTop G) + ((toLex ((0:ℤ), b) : G) : WithTop G) := by
        rw [← WithTop.coe_add, ← toLex_add]; simp
      rw [e]; exact add_le_add ha hb
    exact absurd h (not_lt.2 this)

noncomputable def tA : A := ⟨tK, (mem_A _).2 (by rw [ot_t]; exact WithTop.coe_nonneg.2 (by decide))⟩
noncomputable def sA : A := ⟨sK, (mem_A _).2 (by rw [ot_s]; exact WithTop.coe_nonneg.2 (by decide))⟩

lemma tA_not_p : tA ∉ p := by
  intro h; have := h 1; change _ < tK.orderTop at this; rw [ot_t] at this; exact lt_irrefl _ this

lemma sA_p : sA ∈ p := by
  intro n; change _ < sK.orderTop; rw [ot_s]; exact WithTop.coe_lt_coe.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl (by norm_num)))

lemma p_ne_bot : p ≠ ⊥ := by
  intro h; have := sA_p; rw [h, Ideal.mem_bot] at this
  have : sK = 0 := congrArg Subtype.val this
  simp [sK] at this

lemma p_le (J : Ideal A) (hJ : tA ∈ J) : p ≤ J := by
  intro f hf
  have hm : (f : K) * uK ∈ A := by
    rw [mem_A, HahnSeries.orderTop_mul, ot_u]
    have h1 := hf 1
    by_cases htop : (f : K).orderTop = ⊤
    · rw [htop]; simp
    · obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 htop
      rw [← hg] at h1 ⊢
      have h1' : (toLex ((0:ℤ),(1:ℤ)) : G) < g := WithTop.coe_lt_coe.1 h1
      rw [← WithTop.coe_add]; apply WithTop.coe_nonneg.2
      have e : (toLex ((0:ℤ),(-1:ℤ)) : G) = - toLex ((0:ℤ),(1:ℤ)) := rfl
      rw [e, ← sub_eq_add_neg, sub_nonneg]; exact h1'.le
  have : f = tA * ⟨_, hm⟩ := by
    apply Subtype.ext; change (f:K) = tK * ((f:K) * uK)
    rw [mul_left_comm, tu, mul_one]
  rw [this]; exact J.mul_mem_right _ hJ

lemma tA_not_unit : ¬ IsUnit tA := by
  rintro ⟨w, hw⟩
  have h1 : (tA : K) * ((w⁻¹ : Aˣ) : A) = 1 := by
    rw [← hw]; exact congrArg Subtype.val w.mul_inv
  have h2 : (((w⁻¹ : Aˣ) : A) : K) = uK := by
    have ht : tK ≠ 0 := by intro h; have := tu; rw [h, zero_mul] at this; exact zero_ne_one this
    apply mul_left_cancel₀ ht; rw [tu]; exact h1
  have h3 := (mem_A _).1 ((w⁻¹ : Aˣ) : A).2
  rw [h2, ot_u] at h3
  exact absurd (WithTop.coe_nonneg.1 h3) (by decide)

end OMA.X_mo_411951

open OMA.X_mo_411951 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411951.main) := by
  intro H
  let A₀ : Subalgebra ℤ A := Algebra.adjoin ℤ {tA}
  have hA₀ : A₀.FG := ⟨{tA}, by simp [A₀]⟩
  let t0 : A₀ := ⟨tA, Algebra.subset_adjoin rfl⟩
  have hI : (Ideal.span {t0}).FG := ⟨{t0}, by simp⟩
  have hmap : (Ideal.span {t0}).map A₀.val.toRingHom = Ideal.span {tA} := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  have hne : (Ideal.span {t0}).map A₀.val.toRingHom ≠ ⊤ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_top]; exact tA_not_unit
  have hht : 2 ≤ ((Ideal.span {t0}).map A₀.val.toRingHom).height := by
    rw [hmap, Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun J hJ => ?_
    have : J.IsPrime := hJ.1.1
    have htJ : tA ∈ J := hJ.1.2 (Ideal.mem_span_singleton_self _)
    have hpJ : p < J := lt_of_le_of_ne (p_le J htJ) (fun e => tA_not_p (e ▸ htJ))
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.2 p_ne_bot)
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hpJ
    rw [Ideal.height_bot] at h1
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ p.height + 1 := add_le_add h1 le_rfl
      _ ≤ J.height := h2
  obtain ⟨S, hS, hSfg, h2⟩ := H A A₀ hA₀ (Ideal.span {t0}) hI hne hht
  have : Algebra.FiniteType ℤ S := (Subalgebra.fg_iff_finiteType S).1 hSfg
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  rw [Ideal.map_span, Set.image_singleton] at h2
  have hu : ¬ IsUnit ((Subalgebra.inclusion hS).toRingHom t0) := by
    intro hu; apply tA_not_unit
    exact hu.map S.val
  have := Ideal.height_span_singleton_le_one hu
  have h21 : (2 : ℕ∞) ≤ 1 := h2.trans this
  exact absurd h21 (by norm_num)
