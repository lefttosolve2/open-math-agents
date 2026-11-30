import OMAStatements.S_mo_411951
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.GroupWithZero.Canonical

namespace Mo411951

private abbrev Γ := ℤ ×ₗ ℤ
private abbrev K := HahnSeries Γ ℚ

private noncomputable def v : Valuation K (Multiplicative (WithTop Γ)ᵒᵈ) :=
  (HahnSeries.addVal Γ ℚ).toValuation

private noncomputable abbrev A := v.integer

private lemma mem_A_iff (x : K) : x ∈ v.integer ↔ (0 : WithTop Γ) ≤ x.orderTop := by
  change v x ≤ 1 ↔ (0 : WithTop Γ) ≤ x.orderTop
  change (Multiplicative.ofAdd (OrderDual.toDual (HahnSeries.addVal Γ ℚ x))) ≤
      Multiplicative.ofAdd (OrderDual.toDual (0 : WithTop Γ)) ↔ _
  rw [HahnSeries.addVal_apply]
  exact Iff.rfl

private lemma zero_le_orderTop (x : A) : (0 : WithTop Γ) ≤ x.1.orderTop :=
  (mem_A_iff x.1).mp x.2

private noncomputable def tK : K := HahnSeries.single (toLex ((0 : ℤ), (1 : ℤ))) (1 : ℚ)
private noncomputable def tInvK : K := HahnSeries.single (toLex ((0 : ℤ), (-1 : ℤ))) (1 : ℚ)
private noncomputable def yK : K := HahnSeries.single (toLex ((1 : ℤ), (0 : ℤ))) (1 : ℚ)

private lemma tK_orderTop : tK.orderTop = ((toLex ((0 : ℤ), (1 : ℤ)) : Γ) : WithTop Γ) :=
  HahnSeries.orderTop_single one_ne_zero

private lemma tInvK_orderTop : tInvK.orderTop = ((toLex ((0 : ℤ), (-1 : ℤ)) : Γ) : WithTop Γ) :=
  HahnSeries.orderTop_single one_ne_zero

private lemma yK_orderTop : yK.orderTop = ((toLex ((1 : ℤ), (0 : ℤ)) : Γ) : WithTop Γ) :=
  HahnSeries.orderTop_single one_ne_zero

private lemma zero_le_tK : (0 : WithTop Γ) ≤ tK.orderTop := by
  rw [tK_orderTop]
  exact WithTop.coe_le_coe.mpr (Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, by norm_num⟩))

private lemma zero_le_yK : (0 : WithTop Γ) ≤ yK.orderTop := by
  rw [yK_orderTop]
  exact WithTop.coe_le_coe.mpr (Prod.Lex.le_iff.mpr (Or.inl (by norm_num)))

private noncomputable def t : A := ⟨tK, (mem_A_iff tK).mpr zero_le_tK⟩
private noncomputable def y : A := ⟨yK, (mem_A_iff yK).mpr zero_le_yK⟩

private def P : Ideal A where
  carrier := { f : A | ∀ n : ℤ, ((toLex ((0 : ℤ), n) : Γ) : WithTop Γ) < f.1.orderTop }
  add_mem' := fun {f g} hf hg n => by
    have hmin : min f.1.orderTop g.1.orderTop ≤ (f.1 + g.1).orderTop :=
      HahnSeries.min_orderTop_le_orderTop_add
    exact lt_of_lt_of_le (lt_min (hf n) (hg n)) hmin
  zero_mem' := fun n => by
    change ((toLex ((0 : ℤ), n) : Γ) : WithTop Γ) < (0 : K).orderTop
    rw [HahnSeries.orderTop_zero]
    exact WithTop.coe_lt_top _
  smul_mem' := fun a {f} hf n => by
    change ((toLex ((0 : ℤ), n) : Γ) : WithTop Γ) < (a.1 * f.1).orderTop
    rw [HahnSeries.orderTop_mul]
    have ha : (0 : WithTop Γ) ≤ a.1.orderTop := zero_le_orderTop a
    have h1 : ((toLex ((0 : ℤ), n) : Γ) : WithTop Γ) < (0 : WithTop Γ) + f.1.orderTop := by
      simpa using hf n
    exact lt_of_lt_of_le h1 (add_le_add ha le_rfl)

private lemma P_isPrime : P.IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : A) ∈ P := htop ▸ Submodule.mem_top
    have hlt := h1 0
    change ((toLex ((0 : ℤ), (0 : ℤ)) : Γ) : WithTop Γ) < (1 : K).orderTop at hlt
    rw [HahnSeries.orderTop_one] at hlt
    exact lt_irrefl _ hlt
  · intro f g hfg
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hf, hg⟩
    change ¬ ∀ n : ℤ, ((toLex ((0 : ℤ), n) : Γ) : WithTop Γ) < f.1.orderTop at hf
    change ¬ ∀ m : ℤ, ((toLex ((0 : ℤ), m) : Γ) : WithTop Γ) < g.1.orderTop at hg
    push Not at hf hg
    rcases hf with ⟨n, hn⟩
    rcases hg with ⟨m, hm⟩
    have hlt := hfg (n + m)
    change ((toLex ((0 : ℤ), n + m) : Γ) : WithTop Γ) < (f.1 * g.1).orderTop at hlt
    rw [HahnSeries.orderTop_mul] at hlt
    have hle : f.1.orderTop + g.1.orderTop ≤ ((toLex ((0 : ℤ), n + m) : Γ) : WithTop Γ) := by
      calc f.1.orderTop + g.1.orderTop
          ≤ ((toLex ((0 : ℤ), n) : Γ) : WithTop Γ) + ((toLex ((0 : ℤ), m) : Γ) : WithTop Γ) :=
            add_le_add hn hm
        _ = ((toLex ((0 : ℤ), n + m) : Γ) : WithTop Γ) := by
            rw [← WithTop.coe_add]
            rfl
    exact not_lt_of_ge hle hlt

private lemma bot_lt_P : (⊥ : Ideal A) < P := by
  refine lt_of_le_of_ne bot_le ?_
  intro heq
  have hyP : y ∈ P := by
    intro n
    change ((toLex ((0 : ℤ), n) : Γ) : WithTop Γ) < yK.orderTop
    rw [yK_orderTop]
    exact WithTop.coe_lt_coe.mpr (Prod.Lex.lt_iff.mpr (Or.inl (by norm_num)))
  rw [← heq] at hyP
  have hy0 : y = 0 := Ideal.mem_bot.mp hyP
  have hord : yK.orderTop = ⊤ := by
    have : yK = 0 := congrArg Subtype.val hy0
    rw [this, HahnSeries.orderTop_zero]
  rw [yK_orderTop] at hord
  exact WithTop.coe_ne_top hord

private lemma t_not_mem_P : t ∉ P := by
  intro htP
  have hlt := htP 1
  change ((toLex ((0 : ℤ), (1 : ℤ)) : Γ) : WithTop Γ) < tK.orderTop at hlt
  rw [tK_orderTop] at hlt
  exact lt_irrefl _ hlt

private lemma P_lt_of_t_mem {Q : Ideal A} (htQ : t ∈ Q) : P < Q := by
  have hle : P ≤ Q := by
    intro f hf
    let uK : K := f.1 * tInvK
    have hu_mem : uK ∈ v.integer := by
      rw [mem_A_iff]
      dsimp [uK]
      rw [HahnSeries.orderTop_mul, tInvK_orderTop]
      have hf1 : ((toLex ((0 : ℤ), (1 : ℤ)) : Γ) : WithTop Γ) < f.1.orderTop := hf 1
      have h0 : (0 : WithTop Γ) =
          ((toLex ((0 : ℤ), (1 : ℤ)) : Γ) : WithTop Γ) +
            ((toLex ((0 : ℤ), (-1 : ℤ)) : Γ) : WithTop Γ) := by
        rw [← WithTop.coe_add]
        rfl
      rw [h0]
      exact add_le_add hf1.le le_rfl
    let u : A := ⟨uK, hu_mem⟩
    have htu : t * u = f := by
      apply Subtype.ext
      change tK * (f.1 * tInvK) = f.1
      rw [mul_left_comm, mul_comm f.1]
      have h1 : tK * tInvK = 1 := by
        dsimp [tK, tInvK]
        rw [HahnSeries.single_mul_single, one_mul]
        have hzero : toLex ((0 : ℤ), (1 : ℤ)) + toLex ((0 : ℤ), (-1 : ℤ)) = (0 : Γ) := by
          apply ofLex.injective
          ext <;> simp
        rw [hzero]
        rfl
      rw [h1, one_mul]
    rw [← htu]
    exact Ideal.mul_mem_right u Q htQ
  exact lt_of_le_of_ne hle fun heq => t_not_mem_P (heq ▸ htQ)

private lemma not_isUnit_t : ¬ IsUnit t := by
  intro hu
  rcases isUnit_iff_exists_inv.mp hu with ⟨u, htu⟩
  have hord : (t.1 * u.1).orderTop = (1 : K).orderTop :=
    congrArg HahnSeries.orderTop (congrArg Subtype.val htu)
  rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_one] at hord
  change tK.orderTop + u.1.orderTop = 0 at hord
  rw [tK_orderTop] at hord
  have hu0 : (0 : WithTop Γ) ≤ u.1.orderTop := zero_le_orderTop u
  have hle : ((toLex ((0 : ℤ), (1 : ℤ)) : Γ) : WithTop Γ) ≤ (0 : WithTop Γ) := by
    calc ((toLex ((0 : ℤ), (1 : ℤ)) : Γ) : WithTop Γ)
        = ((toLex ((0 : ℤ), (1 : ℤ)) : Γ) : WithTop Γ) + 0 := by rw [add_zero]
      _ ≤ ((toLex ((0 : ℤ), (1 : ℤ)) : Γ) : WithTop Γ) + u.1.orderTop :=
          add_le_add le_rfl hu0
      _ = 0 := hord
  have hlt : (0 : WithTop Γ) < ((toLex ((0 : ℤ), (1 : ℤ)) : Γ) : WithTop Γ) :=
    WithTop.coe_lt_coe.mpr (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, by norm_num⟩))
  exact not_lt_of_ge hle hlt

private lemma span_t_ne_top : Ideal.span ({t} : Set A) ≠ ⊤ := by
  rw [Ne, Ideal.span_singleton_eq_top]
  exact not_isUnit_t

private lemma height_span_t : (2 : ℕ∞) ≤ (Ideal.span ({t} : Set A)).height := by
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf fun Q => le_iInf fun hQ => ?_
  have _ : Q.IsPrime := hQ.1.1
  have _ : P.IsPrime := P_isPrime
  have _ : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
  have htQ : t ∈ Q := hQ.1.2 (Ideal.subset_span rfl)
  have hPQ : P < Q := P_lt_of_t_mem htQ
  have h1 : (1 : ℕ∞) ≤ P.height := by
    have h := Ideal.height_add_one_le_of_lt_of_isPrime bot_lt_P
    exact le_trans (by simp) h
  have h2 : (2 : ℕ∞) ≤ Q.height := by
    have h := Ideal.height_add_one_le_of_lt_of_isPrime hPQ
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ P.height + 1 := add_le_add h1 le_rfl
      _ ≤ Q.height := h
  exact h2

private lemma counterexample : ¬ (type_of% @OMA.S_mo_411951.main) := by
  intro hmain
  let A₀ : Subalgebra ℤ A := Algebra.adjoin ℤ ({t} : Set A)
  have hA₀FG : A₀.FG := ⟨{t}, by simp [A₀]⟩
  let t₀ : A₀ := ⟨t, Algebra.subset_adjoin rfl⟩
  let I₀ : Ideal A₀ := Ideal.span ({t₀} : Set A₀)
  have hI₀FG : I₀.FG := ⟨{t₀}, by simp [I₀]⟩
  have hmapA : I₀.map A₀.val.toRingHom = Ideal.span ({t} : Set A) := by
    simp [I₀, Ideal.map_span, t₀]
  have hne : I₀.map A₀.val.toRingHom ≠ ⊤ := hmapA ▸ span_t_ne_top
  have hht : (2 : ℕ∞) ≤ (I₀.map A₀.val.toRingHom).height := hmapA ▸ height_span_t
  obtain ⟨S, hle, hSFG, hSht⟩ := hmain A A₀ hA₀FG I₀ hI₀FG hne hht
  have _ : IsNoetherianRing S := isNoetherianRing_of_fg hSFG
  let tS : S := Subalgebra.inclusion hle t₀
  have hmapS : I₀.map (Subalgebra.inclusion hle).toRingHom = Ideal.span ({tS} : Set S) := by
    simp [I₀, Ideal.map_span, tS]
  rw [hmapS] at hSht
  have hnotu : ¬ IsUnit tS := fun hu =>
    not_isUnit_t (hu.map S.val.toRingHom)
  have hle1 : (Ideal.span ({tS} : Set S)).height ≤ 1 :=
    Ideal.height_span_singleton_le_one hnotu
  have h21 : (2 : ℕ∞) ≤ 1 := le_trans hSht hle1
  exact absurd h21 (by decide)

end Mo411951

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411951.main) := Mo411951.counterexample
