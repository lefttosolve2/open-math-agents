import OMAReductions.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1_H2_R2
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.SetLike.Fintype
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Rank
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.End
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Order.Atoms
import Mathlib.GroupTheory.Transfer
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.IntervalCases


-- Proof of Erdos1160.erdos_1160.R1.H1.R1.H3.R1.H2.R2.H3
-- Credit: @wojcik-kacper


namespace Erdos1160Certificate.CubeHelper
open scoped commutatorElement
lemma pow_mul_of_commutator_center {G : Type*} [Group G]
    (hcomm : ∀ a b : G, ⁅a, b⁆ ∈ Subgroup.center G) (a b : G) :
    ∀ k : ℕ, (a * b) ^ k = a ^ k * b ^ k * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by
  have h1 : b * a = ⁅b, a⁆ * a * b := by
    rw [commutatorElement_def]
    group
  have hba_step : ∀ j : ℕ, b ^ j * a = ⁅b, a⁆ ^ j * a * b ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hcent : ⁅b, a⁆ ∈ Subgroup.center G := hcomm b a
      have hcomm_j : b * ⁅b, a⁆ ^ j = ⁅b, a⁆ ^ j * b :=
        Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hcent j) b
      calc b ^ (j + 1) * a
          = b * (b ^ j * a) := by rw [pow_succ', mul_assoc]
        _ = b * (⁅b, a⁆ ^ j * a * b ^ j) := by rw [ih]
        _ = (b * ⁅b, a⁆ ^ j) * a * b ^ j := by group
        _ = ⁅b, a⁆ ^ j * (b * a) * b ^ j := by rw [hcomm_j]; group
        _ = ⁅b, a⁆ ^ j * (⁅b, a⁆ * a * b) * b ^ j := by rw [h1]
        _ = (⁅b, a⁆ ^ j * ⁅b, a⁆) * a * (b * b ^ j) := by group
        _ = ⁅b, a⁆ ^ (j + 1) * a * b ^ (j + 1) := by rw [← pow_succ, ← pow_succ']
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hcent : ⁅b, a⁆ ∈ Subgroup.center G := hcomm b a
    have hdiv : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
      have hid : k * (k - 1) + 2 * k = (k + 1) * k := by
        cases k with
        | zero => simp
        | succ k => simp; ring
      rw [← hid, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    have hc_ab : ⁅b, a⁆ ^ (k * (k - 1) / 2) * (a * b) =
        (a * b) * ⁅b, a⁆ ^ (k * (k - 1) / 2) :=
      (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hcent (k * (k - 1) / 2)) (a * b)).symm
    have hca : a * ⁅b, a⁆ ^ k = ⁅b, a⁆ ^ k * a :=
      Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hcent k) a
    have hcb : ⁅b, a⁆ ^ k * b ^ (k + 1) = b ^ (k + 1) * ⁅b, a⁆ ^ k :=
      (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hcent k) (b ^ (k + 1))).symm
    have hcz : ⁅b, a⁆ ^ k * ⁅b, a⁆ ^ (k * (k - 1) / 2) =
        ⁅b, a⁆ ^ (k * (k - 1) / 2) * ⁅b, a⁆ ^ k :=
      Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hcent (k * (k - 1) / 2)) (⁅b, a⁆ ^ k)
    calc (a * b) ^ (k + 1)
        = (a * b) ^ k * (a * b) := by rw [pow_succ]
      _ = (a ^ k * b ^ k * ⁅b, a⁆ ^ (k * (k - 1) / 2)) * (a * b) := by rw [ih]
      _ = a ^ k * b ^ k * (⁅b, a⁆ ^ (k * (k - 1) / 2) * (a * b)) := by group
      _ = a ^ k * (b ^ k * a) * b * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by rw [hc_ab]; group
      _ = a ^ k * (⁅b, a⁆ ^ k * a * b ^ k) * b * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by rw [hba_step k]
      _ = a ^ k * (⁅b, a⁆ ^ k * a) * (b ^ k * b) * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by group
      _ = a ^ k * (a * ⁅b, a⁆ ^ k) * b ^ (k + 1) * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by
          rw [← hca, pow_succ b k]
      _ = a ^ (k + 1) * (⁅b, a⁆ ^ k * b ^ (k + 1)) * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by
          rw [pow_succ a k]; group
      _ = a ^ (k + 1) * b ^ (k + 1) * (⁅b, a⁆ ^ k * ⁅b, a⁆ ^ (k * (k - 1) / 2)) := by
          rw [hcb]; group
      _ = a ^ (k + 1) * b ^ (k + 1) * (⁅b, a⁆ ^ (k * (k - 1) / 2) * ⁅b, a⁆ ^ k) := by rw [hcz]
      _ = a ^ (k + 1) * b ^ (k + 1) * ⁅b, a⁆ ^ (k * (k - 1) / 2 + k) := by rw [← pow_add]
      _ = a ^ (k + 1) * b ^ (k + 1) * ⁅b, a⁆ ^ ((k + 1) * k / 2) := by rw [hdiv]

lemma abelian_prime_cube_ncard {p : ℕ} (hp : p.Prime) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = p ^ 3 ∧ ∀ a b : G, a * b = b * a}).ncard ≤ 3 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let M₁ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod (p ^ 3)))
  let M₂ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p))
  let M₃ : FiniteGrp.{0} :=
    FiniteGrp.of (Multiplicative (ZMod p) × Multiplicative (ZMod p) × Multiplicative (ZMod p))
  let c₁ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M₁
  let c₂ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M₂
  let c₃ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M₃
  have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = p ^ 3 ∧ ∀ a b : G, a * b = b * a} ⊆ {c₁, c₂, c₃} := by
    rintro _ ⟨G, ⟨hG, hab⟩, rfl⟩
    by_cases hcyc : IsCyclic G
    · left
      apply Quotient.sound
      have e : Multiplicative (ZMod (p ^ 3)) ≃* G := hG ▸ zmodCyclicMulEquiv hcyc
      exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e.symm
    right
    let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hab }
    let _ : Fintype G := Fintype.ofFinite G
    have hno_p3 : ∀ g : G, orderOf g ≠ p ^ 3 := by
      intro g hord
      apply hcyc
      rw [isCyclic_iff_exists_zpowers_eq_top]
      exact ⟨g, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hG])⟩
    by_cases hex_p2 : ∃ x : G, orderOf x = p ^ 2
    · left
      apply Quotient.sound
      obtain ⟨x, hx⟩ := hex_p2
      have hcardX : Nat.card (Subgroup.zpowers x) = p ^ 2 := by rw [Nat.card_zpowers, hx]
      have hXne_top : Subgroup.zpowers x ≠ ⊤ := by
        intro htop
        have heq : p ^ 2 = p ^ 3 := by rw [← hcardX, htop, Subgroup.card_top, hG]
        have hp_gt := hp.one_lt
        nlinarith [pow_two p, pow_succ p 2]
      obtain ⟨y₀, hy₀X⟩ : ∃ y₀ : G, y₀ ∉ Subgroup.zpowers x := by
        by_contra! hall
        exact hXne_top (by ext g; simp [hall g])
      have hy₀_ord : orderOf y₀ ∣ p ^ 3 := hG ▸ orderOf_dvd_natCard y₀
      have hq_card : Nat.card (G ⧸ Subgroup.zpowers x) = p := by
        have hm := (Subgroup.zpowers x).card_mul_index
        rw [hG, hcardX, show p ^ 3 = p ^ 2 * p by ring] at hm
        have hind : (Subgroup.zpowers x).index = p :=
          Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hm
        rwa [← Subgroup.index_eq_card]
      have hyp_mem : y₀ ^ p ∈ Subgroup.zpowers x := by
        rw [← QuotientGroup.eq_one_iff]
        let _ : Fintype (G ⧸ Subgroup.zpowers x) := Fintype.ofFinite _
        have h : (QuotientGroup.mk y₀ : G ⧸ Subgroup.zpowers x) ^ p = 1 := by
          rw [← hq_card, Nat.card_eq_fintype_card]
          exact pow_card_eq_one
        simpa using h
      let gX : Fin (p ^ 2) → Subgroup.zpowers x :=
        fun j => ⟨x ^ (j : ℕ), Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _⟩
      have hgX_bij : Function.Bijective gX := by
        let _ : Fintype (Subgroup.zpowers x) := Fintype.ofFinite _
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun j₁ j₂ hj => OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.fin_pow_injective
          hx (Subtype.ext_iff.mp hj), ?_⟩
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcardX]
      obtain ⟨k, hk_sub⟩ := hgX_bij.2 ⟨y₀ ^ p, hyp_mem⟩
      have hk : x ^ (k : ℕ) = y₀ ^ p := Subtype.ext_iff.mp hk_sub
      have hpk : p ∣ (k : ℕ) := by
        by_contra hnd
        have hcop : Nat.Coprime (p ^ 2) (k : ℕ) := (hp.coprime_iff_not_dvd.mpr hnd).pow_left 2
        have hxp : orderOf (x ^ (k : ℕ)) = p ^ 2 := by
          rw [orderOf_pow, hx, hcop, Nat.div_one]
        have hyp2 : (y₀ ^ p) ^ p ≠ 1 := by
          rw [← hk]
          intro h1
          have hdvd := orderOf_dvd_of_pow_eq_one h1
          rw [hxp] at hdvd
          have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
          have hp_gt := hp.one_lt
          nlinarith
        have hord_y : orderOf y₀ = p ^ 3 := by
          rcases (Nat.dvd_prime_pow hp).mp hy₀_ord with ⟨i, hi, he⟩
          have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases hi_cases with rfl | rfl | rfl | rfl
          · exfalso; apply hyp2; rw [show y₀ = 1 from orderOf_eq_one_iff.mp (by simpa using he), one_pow, one_pow]
          · exfalso; apply hyp2; have hy1 : y₀ ^ p = 1 := by rw [← pow_one p, ← he]; exact pow_orderOf_eq_one y₀
            rw [hy1, one_pow]
          · exfalso; apply hyp2; rw [← pow_mul, ← sq, ← he, pow_orderOf_eq_one]
          · exact he
        exact hno_p3 y₀ hord_y
      obtain ⟨c, hc_eq⟩ := hpk
      let y : G := y₀ * (x ^ c)⁻¹
      have hyX : y ∉ Subgroup.zpowers x := fun h => by
        have : y₀ ∈ Subgroup.zpowers x := by
          have := Subgroup.mul_mem _ h (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) c)
          simpa [y, mul_assoc] using this
        exact hy₀X this
      have hyp1 : y ^ p = 1 := by
        dsimp [y]
        rw [mul_pow, inv_pow, ← pow_mul, mul_comm c p, ← hc_eq, hk, mul_inv_cancel]
      have hy1 : y ≠ 1 := fun h => hyX (h ▸ Subgroup.one_mem _)
      have hy_ord : orderOf y = p := by
        rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hyp1) with h1 | hp'
        · exact False.elim (hy1 (orderOf_eq_one_iff.mp h1))
        · exact hp'
      have hcardY : Nat.card (Subgroup.zpowers y) = p := by rw [Nat.card_zpowers, hy_ord]
      have hinf : Subgroup.zpowers x ⊓ Subgroup.zpowers y = ⊥ := by
        have hdvd : Nat.card ↥(Subgroup.zpowers x ⊓ Subgroup.zpowers y) ∣ p :=
          hcardY ▸ Subgroup.card_dvd_of_le inf_le_right
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
        · exact Subgroup.eq_bot_of_card_eq _ h1
        · have heqY : Subgroup.zpowers x ⊓ Subgroup.zpowers y = Subgroup.zpowers y :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hp', hcardY])
          exact False.elim (hyX ((heqY ▸ inf_le_left) (Subgroup.mem_zpowers y)))
      have eX : Multiplicative (ZMod (p ^ 2)) ≃* Subgroup.zpowers x :=
        hcardX ▸ zmodCyclicMulEquiv inferInstance
      have eY : Multiplicative (ZMod p) ≃* Subgroup.zpowers y :=
        hcardY ▸ zmodCyclicMulEquiv inferInstance
      let φ : Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p) →* G :=
        ((Subgroup.zpowers x).subtype.comp eX.toMonoidHom).coprod
          ((Subgroup.zpowers y).subtype.comp eY.toMonoidHom)
      have hinj : Function.Injective φ := by
        rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
        rintro ⟨u, v⟩ huv
        rw [MonoidHom.mem_ker] at huv
        change (eX u : G) * (eY v : G) = 1 at huv
        have heq_inv : (eX u : G) = ((eY v : G))⁻¹ := eq_inv_of_mul_eq_one_left huv
        have hmem : (eX u : G) ∈ Subgroup.zpowers x ⊓ Subgroup.zpowers y :=
          ⟨(eX u).2, heq_inv ▸ Subgroup.inv_mem _ (eY v).2⟩
        rw [hinf, Subgroup.mem_bot] at hmem
        have hu1 : u = 1 := eX.injective (by ext; simpa using hmem)
        subst hu1
        simp only [map_one, Subgroup.coe_one, one_mul] at huv
        have hv1 : v = 1 := eY.injective (by ext; simpa using huv)
        subst hv1
        rfl
      have hbij : Function.Bijective φ := by
        let _ : Fintype (Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p)) :=
          Fintype.ofFinite _
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hinj, ?_⟩
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG,
          Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
          Nat.card_zmod, Nat.card_zmod]
        ring
      exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv (MulEquiv.ofBijective φ hbij).symm
    · right
      rw [Set.mem_singleton_iff]
      apply Quotient.sound
      push Not at hex_p2
      have hord_of_ne : ∀ g : G, g ≠ 1 → orderOf g = p := fun g hg => by
        have hd : orderOf g ∣ p ^ 3 := hG ▸ orderOf_dvd_natCard g
        rcases (Nat.dvd_prime_pow hp).mp hd with ⟨i, hi, he⟩
        have hle : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hle with rfl | rfl | rfl | rfl
        · exact False.elim (hg (orderOf_eq_one_iff.mp (by simpa using he)))
        · simpa using he
        · exact False.elim (hex_p2 g (by simpa using he))
        · exact False.elim (hno_p3 g he)
      have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
        (by rw [hG]; exact one_lt_pow₀ hp.one_lt (by decide))
      obtain ⟨a, ha1⟩ := exists_ne (1 : G)
      have ha_ord : orderOf a = p := hord_of_ne a ha1
      have hcardA : Nat.card (Subgroup.zpowers a) = p := by rw [Nat.card_zpowers, ha_ord]
      have hAne_top : Subgroup.zpowers a ≠ ⊤ := fun htop => by
        have hc : p = p ^ 3 := by
          calc p = Nat.card (Subgroup.zpowers a) := hcardA.symm
            _ = Nat.card (⊤ : Subgroup G) := by rw [htop]
            _ = p ^ 3 := by rw [Subgroup.card_top, hG]
        have hp_gt := hp.one_lt
        nlinarith [pow_two p, pow_succ p 2]
      obtain ⟨b, hbA⟩ : ∃ b : G, b ∉ Subgroup.zpowers a := by
        by_contra! hall; exact hAne_top (by ext g; simp [hall g])
      have hb1 : b ≠ 1 := fun h => hbA (h ▸ Subgroup.one_mem _)
      have hb_ord : orderOf b = p := hord_of_ne b hb1
      have hcardB : Nat.card (Subgroup.zpowers b) = p := by rw [Nat.card_zpowers, hb_ord]
      have hinfAB : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
        have hdvd : Nat.card ↥(Subgroup.zpowers a ⊓ Subgroup.zpowers b) ∣ p :=
          hcardB ▸ Subgroup.card_dvd_of_le inf_le_right
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
        · exact Subgroup.eq_bot_of_card_eq _ h1
        · have heqB : Subgroup.zpowers a ⊓ Subgroup.zpowers b = Subgroup.zpowers b :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hp', hcardB])
          exact False.elim (hbA ((heqB ▸ inf_le_left) (Subgroup.mem_zpowers b)))
      have eA : Multiplicative (ZMod p) ≃* Subgroup.zpowers a :=
        hcardA ▸ zmodCyclicMulEquiv inferInstance
      have eB : Multiplicative (ZMod p) ≃* Subgroup.zpowers b :=
        hcardB ▸ zmodCyclicMulEquiv inferInstance
      let φAB : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* G :=
        ((Subgroup.zpowers a).subtype.comp eA.toMonoidHom).coprod
          ((Subgroup.zpowers b).subtype.comp eB.toMonoidHom)
      have hinjAB : Function.Injective φAB := by
        rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
        rintro ⟨u, v⟩ huv
        rw [MonoidHom.mem_ker] at huv
        change (eA u : G) * (eB v : G) = 1 at huv
        have hmem : (eA u : G) ∈ Subgroup.zpowers a ⊓ Subgroup.zpowers b :=
          ⟨(eA u).2, eq_inv_of_mul_eq_one_left huv ▸ Subgroup.inv_mem _ (eB v).2⟩
        rw [hinfAB, Subgroup.mem_bot] at hmem
        have hu1 : u = 1 := eA.injective (by ext; simpa using hmem)
        subst hu1
        simp only [map_one, Subgroup.coe_one, one_mul] at huv
        have hv1 : v = 1 := eB.injective (by ext; simpa using huv)
        subst hv1
        rfl
      let H := φAB.range
      have hcardH : Nat.card H = p ^ 2 := by
        have hc := Nat.card_congr (MonoidHom.ofInjective hinjAB).toEquiv
        rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, ← sq] at hc
        exact hc.symm
      have hHne_top : H ≠ ⊤ := fun htop => by
        have hc : p ^ 2 = p ^ 3 := by
          calc p ^ 2 = Nat.card H := hcardH.symm
            _ = Nat.card (⊤ : Subgroup G) := by rw [htop]
            _ = p ^ 3 := by rw [Subgroup.card_top, hG]
        have hp_gt := hp.one_lt
        nlinarith [pow_two p, pow_succ p 2]
      obtain ⟨c, hcH⟩ : ∃ c : G, c ∉ H := by
        by_contra! hall; exact hHne_top (by ext g; simp [hall g])
      have hc1 : c ≠ 1 := fun h => hcH (h ▸ Subgroup.one_mem _)
      have hc_ord : orderOf c = p := hord_of_ne c hc1
      have hcardC : Nat.card (Subgroup.zpowers c) = p := by rw [Nat.card_zpowers, hc_ord]
      have hinfHC : H ⊓ Subgroup.zpowers c = ⊥ := by
        have hdvd : Nat.card ↥(H ⊓ Subgroup.zpowers c) ∣ p :=
          hcardC ▸ Subgroup.card_dvd_of_le inf_le_right
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
        · exact Subgroup.eq_bot_of_card_eq _ h1
        · have heqC : H ⊓ Subgroup.zpowers c = Subgroup.zpowers c :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hp', hcardC])
          exact False.elim (hcH ((heqC ▸ inf_le_left) (Subgroup.mem_zpowers c)))
      have eC : Multiplicative (ZMod p) ≃* Subgroup.zpowers c :=
        hcardC ▸ zmodCyclicMulEquiv inferInstance
      let φ : Multiplicative (ZMod p) × Multiplicative (ZMod p) × Multiplicative (ZMod p) →* G :=
        { toFun := fun z => φAB (z.1, z.2.1) * (eC z.2.2 : G)
          map_one' := by
            change φAB 1 * (eC 1 : G) = 1
            rw [map_one, map_one, Subgroup.coe_one, mul_one]
          map_mul' := fun z₁ z₂ => by
            simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
            change φAB (z₁.1 * z₂.1, z₁.2.1 * z₂.2.1) * ((eC z₁.2.2 : G) * (eC z₂.2.2 : G)) = _
            have hpm : φAB (z₁.1 * z₂.1, z₁.2.1 * z₂.2.1) = φAB (z₁.1, z₁.2.1) * φAB (z₂.1, z₂.2.1) := by
              rw [← φAB.map_mul]; rfl
            rw [hpm]
            ac_rfl }
      have hinj : Function.Injective φ := by
        rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
        rintro ⟨u, v, w⟩ huv
        rw [MonoidHom.mem_ker] at huv
        change φAB (u, v) * (eC w : G) = 1 at huv
        have hmem : φAB (u, v) ∈ H ⊓ Subgroup.zpowers c :=
          ⟨⟨(u, v), rfl⟩, eq_inv_of_mul_eq_one_left huv ▸ Subgroup.inv_mem _ (eC w).2⟩
        rw [hinfHC, Subgroup.mem_bot] at hmem
        have huv1 : (u, v) = (1, 1) := hinjAB (by change φAB (u, v) = φAB 1; rw [φAB.map_one]; exact hmem)
        rcases Prod.ext_iff.mp huv1 with ⟨rfl, rfl⟩
        have hw0 : φAB 1 * (eC w : G) = 1 := huv
        rw [map_one, one_mul] at hw0
        have hw1 : w = 1 := eC.injective (by ext; simpa using hw0)
        subst hw1
        rfl
      have hbij : Function.Bijective φ := by
        let _ : Fintype (Multiplicative (ZMod p) × Multiplicative (ZMod p) × Multiplicative (ZMod p)) :=
          Fintype.ofFinite _
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hinj, ?_⟩
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG,
          Nat.card_prod, Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        ring
      exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv (MulEquiv.ofBijective φ hbij).symm
  exact (Set.ncard_le_ncard hsub (Set.toFinite {c₁, c₂, c₃})).trans
    ((Set.ncard_insert_le c₁ {c₂, c₃}).trans
      (Nat.add_le_add_right ((Set.ncard_insert_le c₂ {c₃}).trans (by simp)) 1))

lemma nonabelian_p3_center_card {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = p ^ 3) (hnc : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (Subgroup.center G) = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow hG (by decide : 0 < 3)
  have hdvd : Nat.card (Subgroup.center G) ∣ p ^ 3 :=
    hG ▸ (Subgroup.center G).card_subgroup_dvd_card
  rw [hk] at hdvd
  have hk_le : k ≤ 3 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  have hk1 : k = 1 := by
    by_contra hk_ne
    rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
    · have hidx : Nat.card (G ⧸ Subgroup.center G) = p := by
        have hm := (Subgroup.center G).card_mul_index
        rw [hG, hk, show p ^ 3 = p ^ 2 * p by ring] at hm
        rw [← Subgroup.index_eq_card]
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hm
      let _ : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hidx
      let _ : CommGroup G := commGroupOfCyclicCenterQuotient
        (QuotientGroup.mk' (Subgroup.center G)) (QuotientGroup.ker_mk' _).le
      exact hnc mul_comm
    · have htop : Subgroup.center G = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [hk, hG])
      exact hnc fun a b => (Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top a) b).symm
  rw [hk, hk1, pow_one]

lemma nonabelian_p3_quotient_exp_p {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = p ^ 3) (hnc : ¬ ∀ a b : G, a * b = b * a) :
    (∀ g : G, g ^ p ∈ Subgroup.center G) ∧ (∀ a b : G, ⁅a, b⁆ ∈ Subgroup.center G) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcz : Nat.card (Subgroup.center G) = p := nonabelian_p3_center_card hp hG hnc
  have hqc : Nat.card (G ⧸ Subgroup.center G) = p ^ 2 := by
    have hm := (Subgroup.center G).card_mul_index
    rw [hG, hcz, show p ^ 3 = p * p ^ 2 by ring] at hm
    rw [← Subgroup.index_eq_card]
    exact Nat.eq_of_mul_eq_mul_left hp.pos hm
  have hq_notsub : ¬ IsCyclic (G ⧸ Subgroup.center G) := by
    intro hcyc
    let _ : CommGroup G := commGroupOfCyclicCenterQuotient
      (QuotientGroup.mk' (Subgroup.center G)) (QuotientGroup.ker_mk' _).le
    exact hnc mul_comm
  have hq_comm : IsMulCommutative (G ⧸ Subgroup.center G) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq hqc
  have hpow : ∀ q : G ⧸ Subgroup.center G, q ^ p = 1 := by
    intro q
    have hd : orderOf q ∣ p ^ 2 := hqc ▸ orderOf_dvd_natCard q
    rcases (Nat.dvd_prime_pow hp).mp hd with ⟨i, hi, he⟩
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · have hq1 : q = 1 := orderOf_eq_one_iff.mp (by simpa using he)
      rw [hq1, one_pow]
    · have hq_p : orderOf q = p := by simpa using he
      rw [← hq_p, pow_orderOf_eq_one]
    · exfalso
      apply hq_notsub
      rw [isCyclic_iff_exists_zpowers_eq_top]
      exact ⟨q, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, he, hqc])⟩
  refine ⟨fun g => ?_, fun a b => ?_⟩
  · rw [← QuotientGroup.eq_one_iff]
    exact hpow (QuotientGroup.mk g)
  · rw [← QuotientGroup.eq_one_iff]
    let q₁ : G ⧸ Subgroup.center G := QuotientGroup.mk a
    let q₂ : G ⧸ Subgroup.center G := QuotientGroup.mk b
    change ⁅q₁, q₂⁆ = 1
    rw [commutatorElement_def, hq_comm.is_comm.comm q₁ q₂]
    group

lemma nonabelian_p3_pow_hom {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = p ^ 3) (hnc : ¬ ∀ a b : G, a * b = b * a) :
    ∀ a b : G, (a * b) ^ p = a ^ p * b ^ p := by
  have hcz : Nat.card (Subgroup.center G) = p := nonabelian_p3_center_card hp hG hnc
  have hcomm := (nonabelian_p3_quotient_exp_p hp hG hnc).2
  intro a b
  rw [pow_mul_of_commutator_center hcomm]
  have hdvd2 : p ∣ p * (p - 1) / 2 := by
    obtain ⟨t, rfl⟩ := hodd
    refine ⟨t, ?_⟩
    have hid : (2 * t + 1) * (2 * t + 1 - 1) = (2 * t + 1) * t * 2 := by
      have ht : 2 * t + 1 - 1 = 2 * t := by omega
      rw [ht]; ring
    rw [hid, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  obtain ⟨m, hm⟩ := hdvd2
  have hzp : ⁅b, a⁆ ^ p = 1 := by
    let _ : Fintype (Subgroup.center G) := Fintype.ofFinite _
    have h1 : (⟨⁅b, a⁆, hcomm b a⟩ : Subgroup.center G) ^ p = 1 := by
      rw [← hcz, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    exact Subtype.ext_iff.mp h1
  rw [hm, pow_mul, hzp, one_pow, mul_one]

lemma nonabelian_p3_exp_p_witness {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = p ^ 3) (hnc : ¬ ∀ a b : G, a * b = b * a) (hexp : ∀ g : G, g ^ p = 1) :
    ∃ x y z : G, orderOf x = p ∧ orderOf y = p ∧ orderOf z = p ∧
      z ∈ Subgroup.center G ∧ y * x = x * y * z ∧
      Function.Bijective (fun w : Fin p × Fin p × Fin p =>
        x ^ (w.1 : ℕ) * y ^ (w.2.1 : ℕ) * z ^ (w.2.2 : ℕ)) := by
  have hcz := nonabelian_p3_center_card hp hG hnc
  have hcomm := (nonabelian_p3_quotient_exp_p hp hG hnc).2
  have hZne_top : Subgroup.center G ≠ ⊤ := fun htop =>
    hnc fun a b => (Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top a) b).symm
  obtain ⟨x, hxZ⟩ : ∃ x : G, x ∉ Subgroup.center G := by
    by_contra! hall; exact hZne_top (by ext g; simp [hall g])
  have hx1 : x ≠ 1 := fun h => hxZ (h ▸ Subgroup.one_mem _)
  have hx_ord : orderOf x = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hexp x)) with h1 | hp'
    · exact False.elim (hx1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  let H : Subgroup G := Subgroup.zpowers x ⊔ Subgroup.center G
  have hinfXZ : Subgroup.zpowers x ⊓ Subgroup.center G = ⊥ := by
    have hcardX : Nat.card (Subgroup.zpowers x) = p := by rw [Nat.card_zpowers, hx_ord]
    have hd : Nat.card ↥(Subgroup.zpowers x ⊓ Subgroup.center G) ∣ p :=
      hcardX ▸ Subgroup.card_dvd_of_le inf_le_left
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · have heq : Subgroup.zpowers x ⊓ Subgroup.center G = Subgroup.zpowers x :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp', hcardX])
      exact False.elim (hxZ ((heq ▸ inf_le_right) (Subgroup.mem_zpowers x)))
  have hcardH : Nat.card H = p ^ 2 := by
    let φ : Subgroup.zpowers x × Subgroup.center G →* G :=
      { toFun := fun z => (z.1 : G) * (z.2 : G)
        map_one' := by simp
        map_mul' := fun a b => by
          have ha2b1 : (a.2 : G) * (b.1 : G) = (b.1 : G) * (a.2 : G) :=
            (Subgroup.mem_center_iff.mp a.2.2 (b.1 : G)).symm
          change ((a.1 : G) * (b.1 : G)) * ((a.2 : G) * (b.2 : G)) =
            ((a.1 : G) * (a.2 : G)) * ((b.1 : G) * (b.2 : G))
          calc ((a.1 : G) * (b.1 : G)) * ((a.2 : G) * (b.2 : G))
              = (a.1 : G) * ((b.1 : G) * (a.2 : G)) * (b.2 : G) := by group
            _ = (a.1 : G) * ((a.2 : G) * (b.1 : G)) * (b.2 : G) := by rw [← ha2b1]
            _ = ((a.1 : G) * (a.2 : G)) * ((b.1 : G) * (b.2 : G)) := by group }
    have hrange : φ.range = H := le_antisymm
      (by rintro _ ⟨⟨u, v⟩, rfl⟩; exact H.mul_mem (Subgroup.mem_sup_left u.2) (Subgroup.mem_sup_right v.2))
      (sup_le (fun u hu => ⟨(⟨u, hu⟩, 1), by simp [φ]⟩)
        (fun v hv => ⟨(1, ⟨v, hv⟩), by simp [φ]⟩))
    have hinj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      rintro ⟨u, v⟩ huv
      rw [MonoidHom.mem_ker] at huv
      change (u : G) * (v : G) = 1 at huv
      have hmem : (u : G) ∈ Subgroup.zpowers x ⊓ Subgroup.center G :=
        ⟨u.2, eq_inv_of_mul_eq_one_left huv ▸ Subgroup.inv_mem _ v.2⟩
      rw [hinfXZ, Subgroup.mem_bot] at hmem
      have hu1 : u = 1 := Subtype.ext hmem
      subst hu1
      simp only [OneMemClass.coe_one, one_mul] at huv
      exact Prod.ext rfl (Subtype.ext huv)
    have hc := Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv
    rw [Nat.card_prod, Nat.card_zpowers, hx_ord, hcz, ← sq] at hc
    rw [← hrange]
    exact hc.symm
  have hHne_top : H ≠ ⊤ := fun htop => by
    have hc : p ^ 2 = p ^ 3 := by
      calc p ^ 2 = Nat.card H := hcardH.symm
        _ = Nat.card (⊤ : Subgroup G) := by rw [htop]
        _ = p ^ 3 := by rw [Subgroup.card_top, hG]
    have hp_gt := hp.one_lt
    nlinarith [pow_two p, pow_succ p 2]
  obtain ⟨y, hyH⟩ : ∃ y : G, y ∉ H := by
    by_contra! hall; exact hHne_top (by ext g; simp [hall g])
  have hy1 : y ≠ 1 := fun h => hyH (h ▸ Subgroup.one_mem _)
  have hy_ord : orderOf y = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hexp y)) with h1 | hp'
    · exact False.elim (hy1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  let z : G := ⁅y, x⁆
  have hzZ : z ∈ Subgroup.center G := hcomm y x
  have hyx : y * x = x * y * z := by
    have h1 : z * (x * y) = y * x := by dsimp [z]; rw [commutatorElement_def]; group
    calc y * x = z * (x * y) := h1.symm
      _ = x * y * z := (Subgroup.mem_center_iff.mp hzZ (x * y)).symm
  have hz1 : z ≠ 1 := by
    intro h1
    apply hxZ
    have hcomm_xy : x * y = y * x := by rw [hyx, h1, mul_one]
    have htop : H ⊔ Subgroup.zpowers y = ⊤ := by
      have hle_sup : Nat.card H ≤ Nat.card ↥(H ⊔ Subgroup.zpowers y) :=
        Subgroup.card_le_of_le le_sup_left
      have hne_sup : Nat.card H ≠ Nat.card ↥(H ⊔ Subgroup.zpowers y) := fun heq => by
        have hEq : H = H ⊔ Subgroup.zpowers y :=
          Subgroup.eq_of_le_of_card_ge le_sup_left (by rw [heq])
        have hle : Subgroup.zpowers y ≤ H := by rw [hEq]; exact le_sup_right
        exact hyH (hle (Subgroup.mem_zpowers y))
      have hdvd : Nat.card ↥(H ⊔ Subgroup.zpowers y) ∣ p ^ 3 :=
        hG ▸ (H ⊔ Subgroup.zpowers y).card_subgroup_dvd_card
      have hle_strict : p ^ 2 < Nat.card ↥(H ⊔ Subgroup.zpowers y) := by
        rw [← hcardH]
        exact lt_of_le_of_ne hle_sup hne_sup
      rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨i, hi, he⟩
      have hi3 : i = 3 := by
        by_contra hi_ne
        have hpow_le : p ^ i ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos (by omega)
        omega
      exact Subgroup.eq_top_of_card_eq _ (by rw [he, hi3, hG])
    rw [Subgroup.mem_center_iff]
    intro g
    have hmem : g ∈ Subgroup.centralizer {x} := by
      have hsub_top : (⊤ : Subgroup G) ≤ Subgroup.centralizer {x} := by
        rw [← htop]
        refine sup_le (sup_le ?_ ?_) ?_
        · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
          intro a ha; rw [Set.mem_singleton_iff.mp ha]
        · intro c hc a ha
          rw [Set.mem_singleton_iff.mp ha]
          exact Subgroup.mem_center_iff.mp hc x
        · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
          intro a ha; rw [Set.mem_singleton_iff.mp ha]; exact hcomm_xy
      exact hsub_top (Subgroup.mem_top g)
    exact (Subgroup.mem_centralizer_iff.mp hmem x rfl).symm
  have hz_ord : orderOf z = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hexp z)) with h1 | hp'
    · exact False.elim (hz1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  have hinj : Function.Injective (fun w : Fin p × Fin p × Fin p =>
      x ^ (w.1 : ℕ) * y ^ (w.2.1 : ℕ) * z ^ (w.2.2 : ℕ)) := by
    intro w₁ w₂ heq
    dsimp only at heq
    have hcy : Subgroup.zpowers y ⊓ H = ⊥ := by
      have hcardY : Nat.card (Subgroup.zpowers y) = p := by rw [Nat.card_zpowers, hy_ord]
      have hd : Nat.card ↥(Subgroup.zpowers y ⊓ H) ∣ p :=
        hcardY ▸ Subgroup.card_dvd_of_le inf_le_left
      rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
      · exact Subgroup.eq_bot_of_card_eq _ h1
      · have heqY : Subgroup.zpowers y ⊓ H = Subgroup.zpowers y :=
          Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp', hcardY])
        exact False.elim (hyH ((heqY ▸ inf_le_right) (Subgroup.mem_zpowers y)))
    have hb : y ^ (w₁.2.1 : ℕ) * (y ^ (w₂.2.1 : ℕ))⁻¹ ∈ H := by
      have hmem_z : z ^ (w₂.2.2 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹ ∈ H :=
        Subgroup.mem_sup_right (Subgroup.mul_mem _ (Subgroup.pow_mem _ hzZ _)
          (Subgroup.inv_mem _ (Subgroup.pow_mem _ hzZ _)))
      have hmem_x : (x ^ (w₁.1 : ℕ))⁻¹ * x ^ (w₂.1 : ℕ) ∈ H :=
        Subgroup.mem_sup_left (Subgroup.mul_mem _
          (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))
          (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))
      have hcz1 : y ^ (w₂.2.1 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹ =
          (z ^ (w₁.2.2 : ℕ))⁻¹ * y ^ (w₂.2.1 : ℕ) :=
        Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (Subgroup.pow_mem _ hzZ _)) _
      have hcz2 : y ^ (w₂.2.1 : ℕ) * z ^ (w₂.2.2 : ℕ) =
          z ^ (w₂.2.2 : ℕ) * y ^ (w₂.2.1 : ℕ) :=
        Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hzZ _) _
      have hrel : y ^ (w₁.2.1 : ℕ) * (y ^ (w₂.2.1 : ℕ))⁻¹ =
          ((x ^ (w₁.1 : ℕ))⁻¹ * x ^ (w₂.1 : ℕ)) *
          (z ^ (w₂.2.2 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹) := by
        calc y ^ (w₁.2.1 : ℕ) * (y ^ (w₂.2.1 : ℕ))⁻¹
            = (x ^ (w₁.1 : ℕ))⁻¹ * (x ^ (w₁.1 : ℕ) * y ^ (w₁.2.1 : ℕ) * z ^ (w₁.2.2 : ℕ)) *
                (z ^ (w₁.2.2 : ℕ))⁻¹ * (y ^ (w₂.2.1 : ℕ))⁻¹ := by group
          _ = (x ^ (w₁.1 : ℕ))⁻¹ * (x ^ (w₂.1 : ℕ) * y ^ (w₂.2.1 : ℕ) * z ^ (w₂.2.2 : ℕ)) *
                (z ^ (w₁.2.2 : ℕ))⁻¹ * (y ^ (w₂.2.1 : ℕ))⁻¹ := by rw [heq]
          _ = ((x ^ (w₁.1 : ℕ))⁻¹ * x ^ (w₂.1 : ℕ)) *
                ((y ^ (w₂.2.1 : ℕ) * z ^ (w₂.2.2 : ℕ)) * (z ^ (w₁.2.2 : ℕ))⁻¹ *
                  (y ^ (w₂.2.1 : ℕ))⁻¹) := by group
          _ = ((x ^ (w₁.1 : ℕ))⁻¹ * x ^ (w₂.1 : ℕ)) *
                (z ^ (w₂.2.2 : ℕ) * (y ^ (w₂.2.1 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹) *
                  (y ^ (w₂.2.1 : ℕ))⁻¹) := by rw [hcz2]; group
          _ = ((x ^ (w₁.1 : ℕ))⁻¹ * x ^ (w₂.1 : ℕ)) *
                (z ^ (w₂.2.2 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹) := by rw [hcz1]; group
      rw [hrel]
      exact H.mul_mem hmem_x hmem_z
    have hy_eq : y ^ (w₁.2.1 : ℕ) = y ^ (w₂.2.1 : ℕ) := by
      have hmemY : y ^ (w₁.2.1 : ℕ) * (y ^ (w₂.2.1 : ℕ))⁻¹ ∈ Subgroup.zpowers y ⊓ H :=
        ⟨Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _)
          (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _)), hb⟩
      rw [hcy, Subgroup.mem_bot] at hmemY
      calc y ^ (w₁.2.1 : ℕ)
          = (y ^ (w₁.2.1 : ℕ) * (y ^ (w₂.2.1 : ℕ))⁻¹) * y ^ (w₂.2.1 : ℕ) := by group
        _ = y ^ (w₂.2.1 : ℕ) := by rw [hmemY, one_mul]
    have hw21 : w₁.2.1 = w₂.2.1 :=
      OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.fin_pow_injective hy_ord hy_eq
    rw [hw21] at heq
    have hxa : (x ^ (w₂.1 : ℕ))⁻¹ * x ^ (w₁.1 : ℕ) ∈ Subgroup.zpowers x ⊓ Subgroup.center G := by
      refine ⟨Subgroup.mul_mem _
        (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _), ?_⟩
      have hmem_zz : z ^ (w₂.2.2 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹ ∈ Subgroup.center G :=
        Subgroup.mul_mem _ (Subgroup.pow_mem _ hzZ _) (Subgroup.inv_mem _ (Subgroup.pow_mem _ hzZ _))
      have hcz1 : y ^ (w₂.2.1 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹ =
          (z ^ (w₁.2.2 : ℕ))⁻¹ * y ^ (w₂.2.1 : ℕ) :=
        Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (Subgroup.pow_mem _ hzZ _)) _
      have hcz2 : y ^ (w₂.2.1 : ℕ) * z ^ (w₂.2.2 : ℕ) =
          z ^ (w₂.2.2 : ℕ) * y ^ (w₂.2.1 : ℕ) :=
        Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hzZ _) _
      have hrel_x : (x ^ (w₂.1 : ℕ))⁻¹ * x ^ (w₁.1 : ℕ) =
          z ^ (w₂.2.2 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹ := by
        calc (x ^ (w₂.1 : ℕ))⁻¹ * x ^ (w₁.1 : ℕ)
            = (x ^ (w₂.1 : ℕ))⁻¹ * (x ^ (w₁.1 : ℕ) * y ^ (w₂.2.1 : ℕ) * z ^ (w₁.2.2 : ℕ)) *
                (z ^ (w₁.2.2 : ℕ))⁻¹ * (y ^ (w₂.2.1 : ℕ))⁻¹ := by group
          _ = (x ^ (w₂.1 : ℕ))⁻¹ * (x ^ (w₂.1 : ℕ) * y ^ (w₂.2.1 : ℕ) * z ^ (w₂.2.2 : ℕ)) *
                (z ^ (w₁.2.2 : ℕ))⁻¹ * (y ^ (w₂.2.1 : ℕ))⁻¹ := by rw [heq]
          _ = (y ^ (w₂.2.1 : ℕ) * z ^ (w₂.2.2 : ℕ)) * (z ^ (w₁.2.2 : ℕ))⁻¹ *
                (y ^ (w₂.2.1 : ℕ))⁻¹ := by group
          _ = z ^ (w₂.2.2 : ℕ) * (y ^ (w₂.2.1 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹) *
                (y ^ (w₂.2.1 : ℕ))⁻¹ := by rw [hcz2]; group
          _ = z ^ (w₂.2.2 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹ := by rw [hcz1]; group
      rwa [hrel_x]
    rw [hinfXZ, Subgroup.mem_bot] at hxa
    have hx_eq : x ^ (w₁.1 : ℕ) = x ^ (w₂.1 : ℕ) := by
      calc x ^ (w₁.1 : ℕ)
          = x ^ (w₂.1 : ℕ) * ((x ^ (w₂.1 : ℕ))⁻¹ * x ^ (w₁.1 : ℕ)) := by group
        _ = x ^ (w₂.1 : ℕ) := by rw [hxa, mul_one]
    have hw1 : w₁.1 = w₂.1 :=
      OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.fin_pow_injective hx_ord hx_eq
    rw [hw1] at heq
    have hz_eq : z ^ (w₁.2.2 : ℕ) = z ^ (w₂.2.2 : ℕ) := mul_left_cancel heq
    have hw22 : w₁.2.2 = w₂.2.2 :=
      OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.fin_pow_injective hz_ord hz_eq
    exact Prod.ext hw1 (Prod.ext hw21 hw22)
  have hbij : Function.Bijective (fun w : Fin p × Fin p × Fin p =>
      x ^ (w.1 : ℕ) * y ^ (w.2.1 : ℕ) * z ^ (w.2.2 : ℕ)) := by
    let _ : Fintype G := Fintype.ofFinite G
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, hG]
    ring
  exact ⟨x, y, z, hx_ord, hy_ord, hz_ord, hzZ, hyx, hbij⟩

lemma heisen_swap {G : Type*} [Group G] {x y z : G}
    (hzZ : z ∈ Subgroup.center G) (hyx : y * x = x * y * z) :
    ∀ b a : ℕ, y ^ b * x ^ a = x ^ a * y ^ b * z ^ (b * a) := by
  have h1 : ∀ a : ℕ, y * x ^ a = x ^ a * y * z ^ a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      have hcz : z ^ a * x = x * z ^ a := (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hzZ a) x).symm
      calc y * x ^ (a + 1)
          = (y * x ^ a) * x := by rw [pow_succ, ← mul_assoc]
        _ = (x ^ a * y * z ^ a) * x := by rw [ih]
        _ = x ^ a * (y * x) * z ^ a := by rw [mul_assoc (x ^ a * y), hcz]; group
        _ = x ^ a * (x * y * z) * z ^ a := by rw [hyx]
        _ = x ^ (a + 1) * y * z ^ (a + 1) := by
            rw [pow_succ x a, pow_succ' z a]; group
  intro b
  induction b with
  | zero => intro a; simp
  | succ b ih =>
    intro a
    have hcy : z ^ (b * a) * y = y * z ^ (b * a) :=
      (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hzZ (b * a)) y).symm
    have hcz2 : z ^ (b * a) * z ^ a = z ^ ((b + 1) * a) := by
      rw [← pow_add]; congr 1; ring
    calc y ^ (b + 1) * x ^ a
        = y ^ b * (y * x ^ a) := by rw [pow_succ, mul_assoc]
      _ = y ^ b * (x ^ a * y * z ^ a) := by rw [h1 a]
      _ = (y ^ b * x ^ a) * y * z ^ a := by group
      _ = (x ^ a * y ^ b * z ^ (b * a)) * y * z ^ a := by rw [ih a]
      _ = x ^ a * (y ^ b * y) * (z ^ (b * a) * z ^ a) := by
          calc (x ^ a * y ^ b * z ^ (b * a)) * y * z ^ a
              = x ^ a * y ^ b * (z ^ (b * a) * y) * z ^ a := by group
            _ = x ^ a * y ^ b * (y * z ^ (b * a)) * z ^ a := by rw [hcy]
            _ = x ^ a * (y ^ b * y) * (z ^ (b * a) * z ^ a) := by group
      _ = x ^ a * y ^ (b + 1) * z ^ ((b + 1) * a) := by
          rw [pow_succ y b, hcz2]

lemma heisen_mul {p : ℕ} {G : Type*} [Group G] {x y z : G}
    (hzZ : z ∈ Subgroup.center G) (hyx : y * x = x * y * z)
    (w₁ w₂ : Fin p × Fin p × Fin p) :
    (x ^ (w₁.1 : ℕ) * y ^ (w₁.2.1 : ℕ) * z ^ (w₁.2.2 : ℕ)) *
      (x ^ (w₂.1 : ℕ) * y ^ (w₂.2.1 : ℕ) * z ^ (w₂.2.2 : ℕ)) =
      x ^ ((w₁.1 : ℕ) + (w₂.1 : ℕ)) * y ^ ((w₁.2.1 : ℕ) + (w₂.2.1 : ℕ)) *
        z ^ ((w₁.2.2 : ℕ) + (w₂.2.2 : ℕ) + (w₁.2.1 : ℕ) * (w₂.1 : ℕ)) := by
  have hc₁ : (x ^ (w₂.1 : ℕ) * y ^ (w₂.2.1 : ℕ)) * z ^ (w₁.2.2 : ℕ) =
      z ^ (w₁.2.2 : ℕ) * (x ^ (w₂.1 : ℕ) * y ^ (w₂.2.1 : ℕ)) :=
    Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hzZ (w₁.2.2 : ℕ))
      (x ^ (w₂.1 : ℕ) * y ^ (w₂.2.1 : ℕ))
  have hc₂ : y ^ (w₂.2.1 : ℕ) * z ^ ((w₁.2.1 : ℕ) * (w₂.1 : ℕ)) =
      z ^ ((w₁.2.1 : ℕ) * (w₂.1 : ℕ)) * y ^ (w₂.2.1 : ℕ) :=
    Subgroup.mem_center_iff.mp
      (Subgroup.pow_mem _ hzZ ((w₁.2.1 : ℕ) * (w₂.1 : ℕ))) (y ^ (w₂.2.1 : ℕ))
  calc (x ^ (w₁.1 : ℕ) * y ^ (w₁.2.1 : ℕ) * z ^ (w₁.2.2 : ℕ)) *
        (x ^ (w₂.1 : ℕ) * y ^ (w₂.2.1 : ℕ) * z ^ (w₂.2.2 : ℕ))
      = x ^ (w₁.1 : ℕ) * (y ^ (w₁.2.1 : ℕ) * (z ^ (w₁.2.2 : ℕ) * (x ^ (w₂.1 : ℕ) * y ^ (w₂.2.1 : ℕ)))) *
          z ^ (w₂.2.2 : ℕ) := by group
    _ = x ^ (w₁.1 : ℕ) * ((y ^ (w₁.2.1 : ℕ) * x ^ (w₂.1 : ℕ)) * y ^ (w₂.2.1 : ℕ)) *
          (z ^ (w₁.2.2 : ℕ) * z ^ (w₂.2.2 : ℕ)) := by rw [← hc₁]; group
    _ = x ^ (w₁.1 : ℕ) * ((x ^ (w₂.1 : ℕ) * y ^ (w₁.2.1 : ℕ) * z ^ ((w₁.2.1 : ℕ) * (w₂.1 : ℕ))) *
          y ^ (w₂.2.1 : ℕ)) * (z ^ (w₁.2.2 : ℕ) * z ^ (w₂.2.2 : ℕ)) := by
          rw [heisen_swap hzZ hyx (w₁.2.1 : ℕ) (w₂.1 : ℕ)]
    _ = (x ^ (w₁.1 : ℕ) * x ^ (w₂.1 : ℕ)) * (y ^ (w₁.2.1 : ℕ) * (z ^ ((w₁.2.1 : ℕ) * (w₂.1 : ℕ)) *
          y ^ (w₂.2.1 : ℕ))) * (z ^ (w₁.2.2 : ℕ) * z ^ (w₂.2.2 : ℕ)) := by group
    _ = (x ^ (w₁.1 : ℕ) * x ^ (w₂.1 : ℕ)) * (y ^ (w₁.2.1 : ℕ) * y ^ (w₂.2.1 : ℕ)) *
          (z ^ (w₁.2.2 : ℕ) * z ^ (w₂.2.2 : ℕ) * z ^ ((w₁.2.1 : ℕ) * (w₂.1 : ℕ))) := by
          rw [← hc₂]; group
    _ = x ^ ((w₁.1 : ℕ) + (w₂.1 : ℕ)) * y ^ ((w₁.2.1 : ℕ) + (w₂.2.1 : ℕ)) *
          z ^ ((w₁.2.2 : ℕ) + (w₂.2.2 : ℕ) + (w₁.2.1 : ℕ) * (w₂.1 : ℕ)) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]

lemma nonabelian_p3_exp_p_equiv {p : ℕ} (hp : p.Prime)
    {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (hG₁ : Nat.card G₁ = p ^ 3) (hnc₁ : ¬ ∀ a b : G₁, a * b = b * a)
    (hexp₁ : ∀ g : G₁, g ^ p = 1)
    (hG₂ : Nat.card G₂ = p ^ 3) (hnc₂ : ¬ ∀ a b : G₂, a * b = b * a)
    (hexp₂ : ∀ g : G₂, g ^ p = 1) :
    Nonempty (G₁ ≃* G₂) := by
  obtain ⟨x₁, y₁, z₁, hx₁, hy₁, hz₁, hzZ₁, hyx₁, hb₁⟩ :=
    nonabelian_p3_exp_p_witness hp hG₁ hnc₁ hexp₁
  obtain ⟨x₂, y₂, z₂, hx₂, hy₂, hz₂, hzZ₂, hyx₂, hb₂⟩ :=
    nonabelian_p3_exp_p_witness hp hG₂ hnc₂ hexp₂
  let f₁ : Fin p × Fin p × Fin p → G₁ := fun w => x₁ ^ (w.1 : ℕ) * y₁ ^ (w.2.1 : ℕ) * z₁ ^ (w.2.2 : ℕ)
  let f₂ : Fin p × Fin p × Fin p → G₂ := fun w => x₂ ^ (w.1 : ℕ) * y₂ ^ (w.2.1 : ℕ) * z₂ ^ (w.2.2 : ℕ)
  let e₁ : Fin p × Fin p × Fin p ≃ G₁ := Equiv.ofBijective f₁ hb₁
  let e₂ : Fin p × Fin p × Fin p ≃ G₂ := Equiv.ofBijective f₂ hb₂
  let ψ : G₁ ≃ G₂ := e₁.symm.trans e₂
  have hψ_fin : ∀ w : Fin p × Fin p × Fin p, ψ (f₁ w) = f₂ w := fun w => by
    change e₂ (e₁.symm (e₁ w)) = f₂ w
    rw [e₁.symm_apply_apply]
    rfl
  have hψ_nat : ∀ a b c : ℕ, ψ (x₁ ^ a * y₁ ^ b * z₁ ^ c) = x₂ ^ a * y₂ ^ b * z₂ ^ c := fun a b c => by
    let w : Fin p × Fin p × Fin p :=
      (⟨a % p, Nat.mod_lt a hp.pos⟩, ⟨b % p, Nat.mod_lt b hp.pos⟩, ⟨c % p, Nat.mod_lt c hp.pos⟩)
    have h₁ : x₁ ^ a * y₁ ^ b * z₁ ^ c = f₁ w := by
      dsimp [f₁, w]
      rw [OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.pow_eq_pow_mod_orderOf x₁ a,
        OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.pow_eq_pow_mod_orderOf y₁ b,
        OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.pow_eq_pow_mod_orderOf z₁ c, hx₁, hy₁, hz₁]
    have h₂ : x₂ ^ a * y₂ ^ b * z₂ ^ c = f₂ w := by
      dsimp [f₂, w]
      rw [OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.pow_eq_pow_mod_orderOf x₂ a,
        OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.pow_eq_pow_mod_orderOf y₂ b,
        OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.pow_eq_pow_mod_orderOf z₂ c, hx₂, hy₂, hz₂]
    rw [h₁, h₂, hψ_fin]
  refine ⟨MulEquiv.mk ψ (fun g h => by
    obtain ⟨w₁, rfl⟩ := hb₁.2 g
    obtain ⟨w₂, rfl⟩ := hb₁.2 h
    change ψ (f₁ w₁ * f₁ w₂) = ψ (f₁ w₁) * ψ (f₁ w₂)
    rw [hψ_fin w₁, hψ_fin w₂]
    dsimp only [f₁, f₂]
    rw [heisen_mul hzZ₁ hyx₁ w₁ w₂, heisen_mul hzZ₂ hyx₂ w₁ w₂, hψ_nat])⟩

lemma nonabelian_p3_exp_p2_witness {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = p ^ 3)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (hnot : ¬ ∀ g : G, g ^ p = 1) :
    ∃ x y : G, orderOf y = p ∧ orderOf x = p ^ 2 ∧
      Subgroup.zpowers y ⊓ Subgroup.zpowers x = ⊥ ∧ y * x = x ^ (1 + p) * y := by
  have : Fact p.Prime := ⟨hp⟩
  have hcz := nonabelian_p3_center_card hp hG hnc
  have hq := nonabelian_p3_quotient_exp_p hp hG hnc
  have hhom := nonabelian_p3_pow_hom hp hodd hG hnc
  obtain ⟨x, hx⟩ : ∃ x : G, x ^ p ≠ 1 := by simpa only [not_forall] using hnot
  have hxpZ : x ^ p ∈ Subgroup.center G := hq.1 x
  have hxp_ord : orderOf (x ^ p) = p := by
    have hxp_p : (x ^ p) ^ p = 1 := by
      let _ : Fintype (Subgroup.center G) := Fintype.ofFinite _
      let zc : Subgroup.center G := ⟨x ^ p, hxpZ⟩
      have h1 : zc ^ Nat.card (Subgroup.center G) = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      rw [hcz] at h1
      exact Subtype.ext_iff.mp h1
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hxp_p) with h1 | hp'
    · exact False.elim (hx (orderOf_eq_one_iff.mp h1))
    · exact hp'
  have hx_ord : orderOf x = p ^ 2 := by
    have hd : orderOf x ∣ p ^ 3 := hG ▸ orderOf_dvd_natCard x
    rcases (Nat.dvd_prime_pow hp).mp hd with ⟨i, hi, he⟩
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi_cases with rfl | rfl | rfl | rfl
    · exfalso; apply hx; rw [show x = 1 from orderOf_eq_one_iff.mp (by simpa using he), one_pow]
    · exfalso; apply hx; rw [← pow_orderOf_eq_one x, he, pow_one]
    · exact he
    · exfalso; apply hnc
      have htop : Subgroup.zpowers x = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, he, hG])
      have _ : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, htop⟩
      let _ := IsCyclic.commGroup (α := G)
      exact fun a b => mul_comm a b
  have hZ_eq : Subgroup.center G = Subgroup.zpowers (x ^ p) :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxpZ)
      (by rw [Nat.card_zpowers, hxp_ord, hcz])).symm
  let φ : G →* Subgroup.center G :=
    { toFun := fun g => ⟨g ^ p, hq.1 g⟩
      map_one' := Subtype.ext (one_pow p)
      map_mul' := fun a b => Subtype.ext (hhom a b) }
  have hrange_top : φ.range = ⊤ := by
    have hne : φ.range ≠ ⊥ := fun hb => by
      have hm : φ x ∈ φ.range := ⟨x, rfl⟩
      rw [hb, Subgroup.mem_bot] at hm
      exact hx (Subtype.ext_iff.mp hm)
    have hd : Nat.card φ.range ∣ p := hcz ▸ φ.range.card_subgroup_dvd_card
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
    · exact False.elim (hne (Subgroup.eq_bot_of_card_eq _ h1))
    · exact Subgroup.eq_top_of_card_eq _ (by rw [hp', hcz])
  have hcard_ker : Nat.card φ.ker = p ^ 2 := by
    have he : Nat.card (G ⧸ φ.ker) = Nat.card φ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [hrange_top, Subgroup.card_top, hcz, ← Subgroup.index_eq_card] at he
    have hm := φ.ker.card_mul_index
    rw [he, hG, show p ^ 3 = p ^ 2 * p by ring] at hm
    exact Nat.eq_of_mul_eq_mul_right hp.pos hm
  have hcardX : Nat.card (Subgroup.zpowers x) = p ^ 2 := by rw [Nat.card_zpowers, hx_ord]
  have hker_ne : φ.ker ≠ Subgroup.zpowers x := fun heq => by
    have hxker : x ∈ φ.ker := heq ▸ Subgroup.mem_zpowers x
    exact hx (Subtype.ext_iff.mp (MonoidHom.mem_ker.mp hxker))
  obtain ⟨y₀, hy₀_ker, hy₀X⟩ : ∃ y₀ : G, y₀ ∈ φ.ker ∧ y₀ ∉ Subgroup.zpowers x := by
    by_contra! hall
    have hle : φ.ker ≤ Subgroup.zpowers x := fun g hg => hall g hg
    exact hker_ne (Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_ker, hcardX]))
  have hy₀p : y₀ ^ p = 1 := Subtype.ext_iff.mp (MonoidHom.mem_ker.mp hy₀_ker)
  have hy₀1 : y₀ ≠ 1 := fun h => hy₀X (h ▸ Subgroup.one_mem _)
  have hy₀_ord : orderOf y₀ = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hy₀p) with h1 | hp'
    · exact False.elim (hy₀1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  have hcomm_mem : ⁅y₀, x⁆ ∈ Subgroup.zpowers (x ^ p) := hZ_eq ▸ hq.2 y₀ x
  have hcomm_ne : ⁅y₀, x⁆ ≠ 1 := by
    intro h1
    apply hnc
    have hcomm_xy : y₀ * x = x * y₀ := by
      have h : ⁅y₀, x⁆ * (x * y₀) = y₀ * x := by rw [commutatorElement_def]; group
      rw [h1, one_mul] at h
      exact h.symm
    have htop : Subgroup.zpowers x ⊔ Subgroup.zpowers y₀ = ⊤ := by
      have hle_sup : Nat.card (Subgroup.zpowers x) ≤ Nat.card ↥(Subgroup.zpowers x ⊔ Subgroup.zpowers y₀) :=
        Subgroup.card_le_of_le le_sup_left
      have hne_sup : Nat.card (Subgroup.zpowers x) ≠ Nat.card ↥(Subgroup.zpowers x ⊔ Subgroup.zpowers y₀) :=
        fun heq => by
          have hEq : Subgroup.zpowers x = Subgroup.zpowers x ⊔ Subgroup.zpowers y₀ :=
            Subgroup.eq_of_le_of_card_ge le_sup_left (by rw [heq])
          have hle : Subgroup.zpowers y₀ ≤ Subgroup.zpowers x := by rw [hEq]; exact le_sup_right
          exact hy₀X (hle (Subgroup.mem_zpowers y₀))
      have hd : Nat.card ↥(Subgroup.zpowers x ⊔ Subgroup.zpowers y₀) ∣ p ^ 3 :=
        hG ▸ (Subgroup.zpowers x ⊔ Subgroup.zpowers y₀).card_subgroup_dvd_card
      have hgt : p ^ 2 < Nat.card ↥(Subgroup.zpowers x ⊔ Subgroup.zpowers y₀) := by
        rw [← hcardX]; exact lt_of_le_of_ne hle_sup hne_sup
      rcases (Nat.dvd_prime_pow hp).mp hd with ⟨i, hi, he⟩
      have hi3 : i = 3 := by
        by_contra hi_ne
        have hpow_le : p ^ i ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos (by omega)
        omega
      exact Subgroup.eq_top_of_card_eq _ (by rw [he, hi3, hG])
    have hxc : x ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have hmem : g ∈ Subgroup.centralizer {x} := by
        have hsub_top : (⊤ : Subgroup G) ≤ Subgroup.centralizer {x} := by
          rw [← htop]
          refine sup_le ?_ ?_
          · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
            intro a ha; rw [Set.mem_singleton_iff.mp ha]
          · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
            intro a ha; rw [Set.mem_singleton_iff.mp ha]; exact hcomm_xy.symm
        exact hsub_top (Subgroup.mem_top g)
      exact (Subgroup.mem_centralizer_iff.mp hmem x rfl).symm
    have hyc : y₀ ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have hmem : g ∈ Subgroup.centralizer {y₀} := by
        have hsub_top : (⊤ : Subgroup G) ≤ Subgroup.centralizer {y₀} := by
          rw [← htop]
          refine sup_le ?_ ?_
          · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
            intro a ha; rw [Set.mem_singleton_iff.mp ha]; exact hcomm_xy
          · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
            intro a ha; rw [Set.mem_singleton_iff.mp ha]
        exact hsub_top (Subgroup.mem_top g)
      exact (Subgroup.mem_centralizer_iff.mp hmem y₀ rfl).symm
    have hZtop : (⊤ : Subgroup G) ≤ Subgroup.center G := by
      rw [← htop]
      exact sup_le (Subgroup.zpowers_le.mpr hxc) (Subgroup.zpowers_le.mpr hyc)
    exact fun a b => Subgroup.mem_center_iff.mp (hZtop (Subgroup.mem_top b)) a
  let gP : Fin p → Subgroup.zpowers (x ^ p) :=
    fun j => ⟨(x ^ p) ^ (j : ℕ), Subgroup.pow_mem _ (Subgroup.mem_zpowers (x ^ p)) _⟩
  have hgP_bij : Function.Bijective gP := by
    let _ : Fintype (Subgroup.zpowers (x ^ p)) := Fintype.ofFinite _
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ hj => OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.fin_pow_injective
      hxp_ord (Subtype.ext_iff.mp hj), ?_⟩
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_zpowers, hxp_ord]
  obtain ⟨c, hc⟩ := hgP_bij.2 ⟨⁅y₀, x⁆, hcomm_mem⟩
  have hc_eq : (x ^ p) ^ (c : ℕ) = ⁅y₀, x⁆ := Subtype.ext_iff.mp hc
  have hc0 : (c : ℕ) ≠ 0 := fun hz => by
    apply hcomm_ne
    rw [← hc_eq, hz, pow_zero]
  have hcz_ne : ((c : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ (c : ℕ) := (ZMod.natCast_eq_zero_iff (c : ℕ) p).mp hz
    have hle : p ≤ (c : ℕ) := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hd
    exact absurd hle (not_le.mpr c.isLt)
  let k : ℕ := (((c : ℕ) : ZMod p)⁻¹).val
  have hkp : k < p := ZMod.val_lt _
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hz | hpos
    · exfalso
      have hkzero : (((c : ℕ) : ZMod p)⁻¹) = 0 := by
        rw [← ZMod.natCast_zmod_val (((c : ℕ) : ZMod p)⁻¹)]
        change (k : ZMod p) = 0
        rw [hz, Nat.cast_zero]
      exact inv_ne_zero hcz_ne hkzero
    · exact hpos
  have hkc_mod : (k * (c : ℕ)) % p = 1 := by
    have hz : ((k * (c : ℕ) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast
      dsimp [k]
      rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hcz_ne]
    have hm := (ZMod.natCast_eq_natCast_iff (k * (c : ℕ)) 1 p).mp hz
    dsimp [Nat.ModEq] at hm
    rwa [Nat.mod_eq_of_lt hp.one_lt] at hm
  let y : G := y₀ ^ k
  have hy1 : y ≠ 1 := by
    intro h1
    have hd : p ∣ k := hy₀_ord ▸ orderOf_dvd_of_pow_eq_one h1
    exact absurd (Nat.le_of_dvd hk0 hd) (not_le.mpr hkp)
  have hy_ord : orderOf y = p := by
    have hd : orderOf y ∣ p := orderOf_dvd_of_pow_eq_one (by
      dsimp [y]; rw [← pow_mul, Nat.mul_comm, pow_mul, hy₀p, one_pow])
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
    · exact False.elim (hy1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  have hzY : Subgroup.zpowers y = Subgroup.zpowers y₀ :=
    Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers y₀) k))
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hy_ord, hy₀_ord])
  have hinf : Subgroup.zpowers y ⊓ Subgroup.zpowers x = ⊥ := by
    rw [hzY]
    have hcardY₀ : Nat.card (Subgroup.zpowers y₀) = p := by rw [Nat.card_zpowers, hy₀_ord]
    have hd : Nat.card ↥(Subgroup.zpowers y₀ ⊓ Subgroup.zpowers x) ∣ p :=
      hcardY₀ ▸ Subgroup.card_dvd_of_le inf_le_left
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · have heqY : Subgroup.zpowers y₀ ⊓ Subgroup.zpowers x = Subgroup.zpowers y₀ :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp', hcardY₀])
      exact False.elim (hy₀X ((heqY ▸ inf_le_right) (Subgroup.mem_zpowers y₀)))
  have hy₀x : y₀ * x = x ^ (1 + (c : ℕ) * p) * y₀ := by
    have h : ⁅y₀, x⁆ * x * y₀ = y₀ * x := by rw [commutatorElement_def]; group
    rw [← h, ← hc_eq, ← pow_mul, show p * (c : ℕ) = (c : ℕ) * p by ring]
    rw [show x ^ ((c : ℕ) * p) * x * y₀ = (x ^ ((c : ℕ) * p) * x) * y₀ by group]
    rw [← pow_succ, add_comm ((c : ℕ) * p) 1]
  have hy₀jx : ∀ j : ℕ, y₀ ^ j * x = x ^ (1 + j * (c : ℕ) * p) * y₀ ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hcent : x ^ (j * (c : ℕ) * p) ∈ Subgroup.center G := by
        rw [show j * (c : ℕ) * p = p * (j * (c : ℕ)) by ring, pow_mul]
        exact Subgroup.pow_mem _ hxpZ _
      have hsplit : x ^ (1 + j * (c : ℕ) * p) = x * x ^ (j * (c : ℕ) * p) := by
        rw [pow_add, pow_one]
      have heq_exp : 1 + (c : ℕ) * p + j * (c : ℕ) * p = 1 + (j + 1) * (c : ℕ) * p := by ring
      calc y₀ ^ (j + 1) * x
          = y₀ * (y₀ ^ j * x) := by rw [pow_succ', mul_assoc]
        _ = y₀ * ((x * x ^ (j * (c : ℕ) * p)) * y₀ ^ j) := by rw [ih, hsplit]
        _ = (y₀ * x) * x ^ (j * (c : ℕ) * p) * y₀ ^ j := by group
        _ = (x ^ (1 + (c : ℕ) * p) * y₀) * x ^ (j * (c : ℕ) * p) * y₀ ^ j := by rw [hy₀x]
        _ = x ^ (1 + (c : ℕ) * p) * (y₀ * x ^ (j * (c : ℕ) * p)) * y₀ ^ j := by group
        _ = x ^ (1 + (c : ℕ) * p) * (x ^ (j * (c : ℕ) * p) * y₀) * y₀ ^ j := by
            rw [Subgroup.mem_center_iff.mp hcent y₀]
        _ = (x ^ (1 + (c : ℕ) * p) * x ^ (j * (c : ℕ) * p)) * (y₀ * y₀ ^ j) := by group
        _ = x ^ (1 + (c : ℕ) * p + j * (c : ℕ) * p) * y₀ ^ (j + 1) := by
            rw [← pow_add, ← pow_succ']
        _ = x ^ (1 + (j + 1) * (c : ℕ) * p) * y₀ ^ (j + 1) := by rw [heq_exp]
  have hyx : y * x = x ^ (1 + p) * y := by
    dsimp [y]
    rw [hy₀jx k]
    have hdiv : k * (c : ℕ) = p * (k * (c : ℕ) / p) + 1 := by
      have hm := (Nat.div_add_mod (k * (c : ℕ)) p).symm
      rw [hkc_mod] at hm
      exact hm
    have hexp_eq : 1 + k * (c : ℕ) * p = 1 + p + p ^ 2 * (k * (c : ℕ) / p) := by
      conv_lhs => rw [hdiv]
      ring
    have hxp2 : x ^ (p ^ 2) = 1 := hx_ord ▸ pow_orderOf_eq_one x
    rw [hexp_eq, pow_add, pow_mul, hxp2, one_pow, mul_one]
  exact ⟨x, y, hy_ord, hx_ord, hinf, hyx⟩

lemma nonabelian_p3_exp_p2_equiv {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (hG₁ : Nat.card G₁ = p ^ 3) (hnc₁ : ¬ ∀ a b : G₁, a * b = b * a)
    (hnot_p₁ : ¬ ∀ g : G₁, g ^ p = 1)
    (hG₂ : Nat.card G₂ = p ^ 3) (hnc₂ : ¬ ∀ a b : G₂, a * b = b * a)
    (hnot_p₂ : ¬ ∀ g : G₂, g ^ p = 1) :
    Nonempty (G₁ ≃* G₂) := by
  obtain ⟨x₁, y₁, hy₁, hx₁, hinf₁, hrel₁⟩ := nonabelian_p3_exp_p2_witness hp hodd hG₁ hnc₁ hnot_p₁
  obtain ⟨x₂, y₂, hy₂, hx₂, hinf₂, hrel₂⟩ := nonabelian_p3_exp_p2_witness hp hodd hG₂ hnc₂ hnot_p₂
  exact OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.mulEquiv_of_same_rel hp.pos (pow_pos hp.pos 2)
    (by rw [hG₁]; ring) hy₁ hx₁ hinf₁ hrel₁ (by rw [hG₂]; ring) hy₂ hx₂ hinf₂ hrel₂

lemma g_prime_cube_le_five {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Erdos1160.g (p ^ 3) ≤ 5 := by
  classical
  let S_ab : Set FiniteGrp.{0} :=
    {G : FiniteGrp.{0} | Nat.card G = p ^ 3 ∧ ∀ a b : G, a * b = b * a}
  let S_non_p : Set FiniteGrp.{0} :=
    {G : FiniteGrp.{0} | Nat.card G = p ^ 3 ∧ (¬ ∀ a b : G, a * b = b * a) ∧ ∀ g : G, g ^ p = 1}
  let S_non_p2 : Set FiniteGrp.{0} :=
    {G : FiniteGrp.{0} | Nat.card G = p ^ 3 ∧ (¬ ∀ a b : G, a * b = b * a) ∧ ¬ ∀ g : G, g ^ p = 1}
  have hunion : {G : FiniteGrp.{0} | Nat.card G = p ^ 3} = S_ab ∪ (S_non_p ∪ S_non_p2) := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_union, S_ab, S_non_p, S_non_p2]
    by_cases hab : ∀ a b : G, a * b = b * a
    · tauto
    · by_cases hexp : ∀ g : G, g ^ p = 1 <;> tauto
  have h1 : (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_ab).ncard ≤ 3 :=
    abelian_prime_cube_ncard hp
  have h2 :
      (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non_p).ncard ≤ 1 := by
    by_cases hne : S_non_p.Nonempty
    · obtain ⟨G₀, hG₀⟩ := hne
      let c₀ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G₀
      have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non_p ⊆ {c₀} := by
        rintro _ ⟨G, hG, rfl⟩
        rw [Set.mem_singleton_iff]
        apply Quotient.sound
        obtain ⟨e⟩ := nonabelian_p3_exp_p_equiv hp hG.1 hG.2.1 hG.2.2 hG₀.1 hG₀.2.1 hG₀.2.2
        exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton c₀)).trans (by simp)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Set.ncard_empty]
      omega
  have h3 :
      (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non_p2).ncard ≤ 1 := by
    by_cases hne : S_non_p2.Nonempty
    · obtain ⟨G₀, hG₀⟩ := hne
      let c₀ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G₀
      have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non_p2 ⊆ {c₀} := by
        rintro _ ⟨G, hG, rfl⟩
        rw [Set.mem_singleton_iff]
        apply Quotient.sound
        obtain ⟨e⟩ := nonabelian_p3_exp_p2_equiv hp hodd hG.1 hG.2.1 hG.2.2 hG₀.1 hG₀.2.1 hG₀.2.2
        exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton c₀)).trans (by simp)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Set.ncard_empty]
      omega
  change (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = p ^ 3}).ncard ≤ 5
  rw [hunion, Set.image_union, Set.image_union]
  have hu1 := Set.ncard_union_le
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_ab)
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non_p ∪
      Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non_p2)
  have hu2 := Set.ncard_union_le
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non_p)
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non_p2)
  omega

end Erdos1160Certificate.CubeHelper
-- Source module FrattiniGenerators
namespace Erdos1160Certificate.FrattiniGenerators

open Subgroup

variable {G : Type*} [Group G] [Finite G]

/-- Any tuple whose image generates the Frattini quotient generates the group itself. -/
theorem lift_generating_tuple {ι : Type*} (x : ι → G)
    (h : Subgroup.closure (Set.range (fun i => QuotientGroup.mk' (frattini G) (x i))) = ⊤) :
    Subgroup.closure (Set.range x) = ⊤ := by
  let q := QuotientGroup.mk' (frattini G)
  have hh : (Subgroup.closure (Set.range x)).map q = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact h
  apply frattini_nongenerating
  have he := congrArg (Subgroup.comap q) hh
  simpa [Subgroup.comap_map_eq, q] using he

private theorem conditions_at_maximal {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (M : Subgroup G) (hm : IsCoatom M) :
    (∀ g : G, g^p ∈ M) ∧ (∀ x y : G, (x*y)/(y*x) ∈ M) := by
  let : Group.IsNilpotent G := hG.isNilpotent
  let : M.Normal := NormalizerCondition.normal_of_coatom M
    (Group.normalizerCondition_of_isNilpotent (G:=G)) hm
  let q := QuotientGroup.mk' M
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective M
  let : Nontrivial (G ⧸ M) := not_subsingleton_iff_nontrivial.mp
    (fun h => hm.1 (QuotientGroup.subgroup_eq_top_of_subsingleton M h))
  let : IsSimpleGroup (G ⧸ M) := {
    eq_bot_or_eq_top_of_normal := by
      intro S _
      have hle : M ≤ S.comap q := QuotientGroup.le_comap_mk' M S
      by_cases h : S.comap q = M
      · left
        apply Subgroup.comap_injective hq
        simpa only [MonoidHom.comap_bot, QuotientGroup.ker_mk', q] using h
      · right
        apply Subgroup.comap_injective hq
        simpa only [Subgroup.comap_top] using (hm.ne_iff_eq_top hle).mp h }
  have hP := hG.to_quotient M
  let : Group.IsNilpotent (G ⧸ M) := hP.isNilpotent
  have hp : (Nat.card (G ⧸ M)).Prime := IsSimpleGroup.prime_card
  obtain ⟨k,hk⟩ := hP.exists_card_dvd_pow
  have hcard : Nat.card (G ⧸ M) = p :=
    (Nat.prime_dvd_prime_iff_eq hp Fact.out).mp (hp.dvd_of_dvd_pow hk)
  constructor
  · intro g
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_pow, ← hcard, pow_card_eq_one']
  · intro x y
    apply QuotientGroup.eq_iff_div_mem.mp
    simp only [QuotientGroup.mk_mul]
    exact IsMulCommutative.is_comm.comm _ _

theorem elementary_quotient {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    (∀ x : G ⧸ frattini G, x^p = 1) ∧
      (∀ x y : G ⧸ frattini G, x*y = y*x) := by
  have contain (z : G) (h : ∀ M : Subgroup G, IsCoatom M → z ∈ M) : z ∈ frattini G := by
    simpa only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_ofPred_eq] using h
  constructor
  · intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact contain _ (fun M hm => (conditions_at_maximal hG M hm).1 g)
  · intro x y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    apply QuotientGroup.eq_iff_div_mem.mpr
    exact contain _ (fun M hm => (conditions_at_maximal hG M hm).2 a b)

end Erdos1160Certificate.FrattiniGenerators

-- Source module FrattiniLinear
namespace Erdos1160Certificate.FrattiniLinear

/-- Over the prime residue ring every additive map is already linear. -/
def addAutEquivLinear (p : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :
    (V ≃+ V) ≃ (V ≃ₗ[ZMod p] V) where
  toFun e := {e with map_smul' := ZMod.map_smul e}
  invFun e := e.toAddEquiv
  left_inv e := by ext x; rfl
  right_inv e := by ext x; rfl

private theorem vector_structure (p : ℕ) [Fact p.Prime] (V : Type*)
    [AddCommGroup V] [Finite V] [Module (ZMod p) V] :
    ∃ d : ℕ, Nonempty (V ≃+ (Fin d → ZMod p)) ∧ Nat.card V = p^d ∧
      Nat.card (V ≃+ V) = ∏ i : Fin d, (p^d-p^i.val) := by
  classical
  let d := Module.finrank (ZMod p) V
  let b := Module.finBasis (ZMod p) V
  let e := b.equivFun
  have cardV : Nat.card V = p^d := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have gl : (V ≃+ V) ≃ Matrix.GeneralLinearGroup (Fin d) (ZMod p) :=
    (addAutEquivLinear p V).trans <|
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) V).symm.toEquiv.trans
        (Matrix.GeneralLinearGroup.toLin' b).symm.toEquiv)
  refine ⟨d, ⟨e.toAddEquiv⟩, cardV, ?_⟩
  rw [Nat.card_congr gl]
  simpa only [ZMod.card] using Matrix.card_GL_field (𝔽:=ZMod p) d

/-- An elementary abelian group admits additive coordinates, and its full
automorphism count is the order of the general linear group. -/
theorem elementary_structure {p : ℕ} [Fact p.Prime] (Q : Type*) [Group Q] [Finite Q]
    (hpow : ∀ x : Q, x^p = 1) (hcomm : ∀ x y : Q, x*y = y*x) :
    ∃ d : ℕ, Nonempty (Q ≃* Multiplicative (Fin d → ZMod p)) ∧
      Nat.card Q = p^d ∧ Nat.card (MulAut Q) =
        ∏ i : Fin d, (p ^ d - p ^ i.val) := by
  let : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hcomm }
  let : Module (ZMod p) (Additive Q) :=
    AddCommGroup.zmodModule (fun x => hpow x.toMul)
  obtain ⟨d, ⟨e⟩, hcard, haut⟩ := vector_structure p (Additive Q)
  refine ⟨d, ⟨(MulEquiv.toAdditiveLeft).symm e⟩, hcard, ?_⟩
  exact (Nat.card_congr (MulEquiv.toAdditive (G:=Q) (H:=Q))).trans haut

theorem frattini_structure {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) :
    ∃ d : ℕ, Nonempty ((G ⧸ frattini G) ≃* Multiplicative (Fin d → ZMod p)) ∧
      Nat.card (G ⧸ frattini G) = p^d ∧ Nat.card (MulAut (G ⧸ frattini G)) =
        ∏ i : Fin d, (p ^ d - p ^ i.val) := by
  obtain ⟨hp,hcomm⟩ := FrattiniGenerators.elementary_quotient hG
  exact elementary_structure (G ⧸ frattini G) hp hcomm

end Erdos1160Certificate.FrattiniLinear

-- Source module RankLift
namespace Erdos1160Certificate.RankLift

open Subgroup

variable {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]

/-- Generating modulo any subgroup contained in the Frattini subgroup suffices. -/
theorem closure_top_of_quotient {ι : Type*} (hK : K ≤ frattini G) (x : ι → G)
    (h : closure (Set.range fun i => QuotientGroup.mk' K (x i)) = ⊤) :
    closure (Set.range x) = ⊤ := by
  let q := QuotientGroup.mk' K
  have hmap : (closure (Set.range x)).map q = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact h
  have hsup := congrArg (Subgroup.comap q) hmap
  have hfull : closure (Set.range x) ⊔ K = ⊤ := by
    simpa [q, Subgroup.comap_map_eq] using hsup
  apply frattini_nongenerating
  exact top_unique (hfull ▸ sup_le_sup_left hK _)

/-- Starting with a specified free presentation of the quotient, choose
lifts of those same generators. The free map is onto G, and projecting it
recovers the original presentation map as a homomorphism. -/
theorem lift_free_surjection {d : ℕ} (hK : K ≤ frattini G)
    (f : FreeGroup (Fin d) →* G ⧸ K) (hf : Function.Surjective f) :
    ∃ x : Fin d → G, Function.Surjective (FreeGroup.lift x) ∧
      (QuotientGroup.mk' K).comp (FreeGroup.lift x) = f := by
  let q := QuotientGroup.mk' K
  choose x hx using fun i : Fin d => QuotientGroup.mk'_surjective K (f (FreeGroup.of i))
  have same : q.comp (FreeGroup.lift x) = f := by
    apply FreeGroup.ext_hom
    intro i
    simpa [q] using hx i
  refine ⟨x, ?_, same⟩
  apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
  apply closure_top_of_quotient K hK
  have hgf : (fun i => q (x i)) = (fun i => f (FreeGroup.of i)) := funext hx
  change closure (Set.range (fun i => q (x i))) = ⊤
  rw [hgf, ←FreeGroup.range_lift_eq_closure]
  have he : FreeGroup.lift (fun i => f (FreeGroup.of i)) = f := by
    apply FreeGroup.ext_hom
    simp
  rw [he]
  exact MonoidHom.range_eq_top.mpr hf

/-- The same conclusion for a prescribed quotient model Q and epimorphism π. -/
theorem lift_free_surjection_of_epi {Q : Type*} [Group Q] {d : ℕ} (π : G →* Q)
    (hπ : Function.Surjective π) (hK : π.ker ≤ frattini G)
    (f : FreeGroup (Fin d) →* Q) (hf : Function.Surjective f) :
    ∃ x : Fin d → G, Function.Surjective (FreeGroup.lift x) ∧
      π.comp (FreeGroup.lift x) = f := by
  choose x hx using fun i : Fin d => hπ (f (FreeGroup.of i))
  have same : π.comp (FreeGroup.lift x) = f := by
    apply FreeGroup.ext_hom
    intro i
    simpa using hx i
  refine ⟨x, MonoidHom.range_eq_top.mp ?_, same⟩
  apply frattini_nongenerating
  have hfull : (FreeGroup.lift x).range.map π = ⊤ := by
    rw [MonoidHom.map_range, same]
    exact MonoidHom.range_eq_top.mpr hf
  have he := congrArg (Subgroup.comap π) hfull
  have hr : (FreeGroup.lift x).range ⊔ π.ker = ⊤ := by
    simpa only [Subgroup.comap_map_eq, Subgroup.comap_top] using he
  exact top_unique (hr ▸ sup_le_sup_left hK _)

theorem rank_quotient_eq (hK : K ≤ frattini G) : Group.rank (G ⧸ K) = Group.rank G := by
  classical
  let q := QuotientGroup.mk' K
  apply le_antisymm (Group.rank_le_of_surjective q (QuotientGroup.mk'_surjective K))
  obtain ⟨S,hs,hgen⟩ := Group.rank_spec (G ⧸ K)
  choose x hx using fun a : S => QuotientGroup.mk'_surjective K a.val
  have image : Set.range (fun a : S => q (x a)) = S := by
    have ee : (fun a : S => q (x a)) = (fun a : S => a.val) := funext hx
    rw [ee]
    exact Subtype.range_coe
  have htop := closure_top_of_quotient K hK x (image ▸ hgen)
  let T := Finset.univ.image x
  have ht : (T : Set G) = Set.range x := by simp [T]
  have hle := Group.rank_le (S:=T) (ht ▸ htop)
  exact hle.trans (by simpa [T,hs] using Finset.card_image_le (s:=(Finset.univ : Finset S)) (f:=x))

end Erdos1160Certificate.RankLift

-- Source module FrattiniRankInvariance
namespace Erdos1160Certificate.RankLift
open Subgroup
variable {G : Type*} [Group G] (K : Subgroup G) [K.Normal]

theorem frattini_comap_of_le (hK : K ≤ frattini G) :
    (frattini (G ⧸ K)).comap (QuotientGroup.mk' K) = frattini G := by
  let q := QuotientGroup.mk' K
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective K
  apply le_antisymm _ (frattini_le_comap_frattini_of_surjective hq)
  intro g hg
  simp only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_ofPred_eq]
  intro M hm
  have hker : q.ker ≤ M := by
    rw [show q.ker = K from QuotientGroup.ker_mk' K]
    exact hK.trans (frattini_le_coatom hm)
  have restore := Subgroup.comap_map_eq_self hker
  have coat : IsCoatom (M.map q) := by
    constructor
    · intro h
      have he := congrArg (Subgroup.comap q) h
      rw [restore,Subgroup.comap_top] at he
      exact hm.1 he
    · intro L hL
      have lt : M < L.comap q := by
        rwa [←restore, Subgroup.comap_lt_comap_of_surjective hq]
      apply Subgroup.comap_injective hq
      rw [Subgroup.comap_top]
      exact hm.2 _ lt
  have hmem : g ∈ (M.map q).comap q := frattini_le_coatom coat hg
  rwa [restore] at hmem

theorem frattini_map_of_le (hK : K ≤ frattini G) :
    (frattini G).map (QuotientGroup.mk' K) = frattini (G ⧸ K) := by
  nth_rewrite 1 [←frattini_comap_of_le K hK]
  exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) _

/-- Quotienting by a normal subgroup inside Φ leaves the Frattini quotient
unchanged as a group, thus also its dimension over the prime field. -/
noncomputable def frattini_quotient_congr (hK : K ≤ frattini G) :
    ((G ⧸ K) ⧸ frattini (G ⧸ K)) ≃* (G ⧸ frattini G) :=
  (QuotientGroup.quotientMulEquivOfEq (frattini_map_of_le K hK).symm).trans
    (QuotientGroup.quotientQuotientEquivQuotient K (frattini G) hK)

end Erdos1160Certificate.RankLift

-- Source module OfficialCountBridge
namespace Erdos1160Certificate.OfficialCount

open CategoryTheory

-- These three lemmas are from the merged reduction Erdos1160.erdos_1160.R2
-- by @wojcik-kacper and establish finiteness without any external assumptions.
lemma finiteGrp_iso_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) : Nonempty (G ≅ H) :=
  ⟨{ hom := FiniteGrp.ofHom e.toMonoidHom
     inv := FiniteGrp.ofHom e.symm.toMonoidHom
     hom_inv_id := by ext x; exact e.symm_apply_apply x
     inv_hom_id := by ext x; exact e.apply_symm_apply x }⟩

lemma mulEquiv_of_finiteGrp_iso {G H : FiniteGrp.{0}} (e : G ≅ H) : Nonempty (G ≃* H) :=
  ⟨{ toFun := e.hom.hom.hom
     invFun := e.inv.hom.hom
     left_inv := fun x => congrArg (fun f : G ⟶ G => f.hom.hom x) e.hom_inv_id
     right_inv := fun x => congrArg (fun f : H ⟶ H => f.hom.hom x) e.inv_hom_id
     map_mul' := e.hom.hom.hom.map_mul }⟩

lemma finite_groups_of_order (k : ℕ) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = k}).Finite := by
  classical
  let mkQ : (Fin k → Fin k → Fin k) → Set (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) :=
    fun m => if h : ∃ g : Group (Fin k), g.mul = m then
      {Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) (@FiniteGrp.of (Fin k) h.choose _)}
    else ∅
  have hfin : (⋃ m : Fin k → Fin k → Fin k, mkQ m).Finite :=
    Set.finite_iUnion fun m => by
      dsimp only [mkQ]
      split_ifs
      · exact Set.finite_singleton _
      · exact Set.finite_empty
  refine hfin.subset ?_
  rintro _ ⟨G, hG, rfl⟩
  have e : G ≃ Fin k := Finite.equivFinOfCardEq hG
  let gFin : Group (Fin k) := e.symm.group
  have hex : ∃ g : Group (Fin k), g.mul = gFin.mul := ⟨gFin, rfl⟩
  refine Set.mem_iUnion.mpr ⟨gFin.mul, ?_⟩
  dsimp only [mkQ]
  rw [dif_pos hex, Set.mem_singleton_iff]
  apply Quotient.sound
  have iso : G ≃* @FiniteGrp.of (Fin k) hex.choose _ :=
    { toEquiv := e
      map_mul' := fun x y => by
        change e (x * y) = hex.choose.mul (e x) (e y)
        rw [hex.choose_spec]
        change e (x * y) = e (e.symm (e x) * e.symm (e y))
        simp }
  exact finiteGrp_iso_of_mulEquiv iso

abbrev IsoClass := Quotient (isIsomorphicSetoid FiniteGrp.{0})

def classOf (G : FiniteGrp.{0}) : IsoClass := Quotient.mk _ G

def classesOfOrder (n : ℕ) : Set IsoClass := classOf '' {G | Nat.card G = n}

def familyClasses {ι : Type*} (F : ι → FiniteGrp.{0}) : Set IsoClass :=
  Set.range fun i => classOf (F i)

theorem family_count_le {ι : Type*} (F : ι → FiniteGrp.{0}) (n : ℕ)
    (hcard : ∀ i, Nat.card (F i) = n) :
    (familyClasses F).ncard ≤ (classesOfOrder n).ncard := by
  apply Set.ncard_le_ncard _ (finite_groups_of_order n)
  rintro _ ⟨i, rfl⟩
  exact ⟨F i, hcard i, rfl⟩

noncomputable def classEnumeration {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) :
    (familyClasses F) ≃ Fin (familyClasses F).ncard := by
  letI : Finite (familyClasses F) := Set.finite_range _
  exact Finite.equivFinOfCardEq rfl

noncomputable def label {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i : ι) :
    Fin (familyClasses F).ncard := classEnumeration F ⟨classOf (F i), i, rfl⟩

theorem label_eq_iff {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i j : ι) :
    label F i = label F j ↔ Nonempty (F i ≅ F j) := by
  constructor
  · intro h
    have hs := (classEnumeration F).injective h
    exact Quotient.exact (congrArg Subtype.val hs)
  · intro h
    apply (classEnumeration F).congr_arg
    apply Subtype.ext
    exact Quotient.sound h

noncomputable def representative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0})
    (c : Fin (familyClasses F).ncard) : ι :=
  ((classEnumeration F).symm c).property.choose

@[simp] theorem label_representative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0})
    (c : Fin (familyClasses F).ncard) : label F (representative F c) = c := by
  have h := ((classEnumeration F).symm c).property.choose_spec
  apply (classEnumeration F).symm.injective
  rw [label, Equiv.symm_apply_apply]
  apply Subtype.ext
  exact h

theorem representative_injective {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) :
    Function.Injective (representative F) :=
  Function.LeftInverse.injective (label_representative F)

noncomputable def toRepresentative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i : ι) :
    F i ≃* F (representative F (label F i)) :=
  (mulEquiv_of_finiteGrp_iso ((label_eq_iff F _ _).1 (label_representative F _).symm).some).some

end Erdos1160Certificate.OfficialCount

-- Source module RankStrata
namespace Erdos1160Certificate.RankStrata
open Subgroup CategoryTheory

variable {G : Type*} [Group G] [Finite G] {p a d : ℕ} [hp : Fact p.Prime]

/-- The Frattini quotient rank is recorded by its cardinality over the prime field. -/
def InStratum (p d : ℕ) (G : Type*) [Group G] : Prop := Nat.card (G ⧸ frattini G) = p^d

theorem quotient_rank_le (hG : Nat.card G = p^a) (hQ : InStratum p d G) : d ≤ a := by
  have h := (frattini G).card_eq_card_quotient_mul_card_subgroup
  change Nat.card (G ⧸ frattini G) = p^d at hQ
  rw [hG,hQ] at h
  have le := Nat.le_mul_of_pos_right (p^d) (Nat.card_pos (α := frattini G))
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (h ▸ le)

theorem pos_rank (hG : Nat.card G = p^a) (ha : 0<a) (hQ : InStratum p d G) : 0<d := by
  by_contra! hd
  have d0 : d=0 := by omega
  subst d
  have h1 : Nat.card (G ⧸ frattini G) = 1 := by simpa [InStratum] using hQ
  have hin : Subsingleton (G ⧸ frattini G) := (Nat.card_eq_one_iff_unique.mp h1).1
  have htop := QuotientGroup.subgroup_eq_top_of_subsingleton (frattini G) hin
  have htriv : (⊥ : Subgroup G) = ⊤ := frattini_nongenerating (by simpa using htop)
  have hcard := congrArg (fun H : Subgroup G => Nat.card H) htriv
  simp only [Subgroup.card_bot,Subgroup.card_top,hG] at hcard
  have hgt : 1 < p^a := one_lt_pow₀ hp.out.one_lt ha.ne'
  omega

theorem exists_stratum (hG : Nat.card G = p^a) (ha : 0<a) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ a ∧ InStratum p d G := by
  obtain ⟨d,_,hQ,_⟩ := FrattiniLinear.frattini_structure (IsPGroup.of_card hG)
  exact ⟨d,pos_rank hG ha hQ,quotient_rank_le hG hQ,hQ⟩

theorem full_rank_bot (hG : Nat.card G = p^a) (hQ : InStratum p a G) : frattini G = ⊥ := by
  have h := (frattini G).card_eq_card_quotient_mul_card_subgroup
  change Nat.card (G ⧸ frattini G) = p^a at hQ
  rw [hG,hQ] at h
  apply Subgroup.card_eq_one.mp
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.out.pos) (by simpa using h.symm)

theorem strict_rank_nontrivial (hG : Nat.card G = p^a) (hQ : InStratum p d G)
    (h : d<a) : frattini G ≠ ⊥ := by
  intro he
  have hprod := (frattini G).card_eq_card_quotient_mul_card_subgroup
  change Nat.card (G ⧸ frattini G) = p^d at hQ
  rw [hG,hQ,he,Subgroup.card_bot,mul_one] at hprod
  exact h.ne ((Nat.pow_right_inj hp.out.one_lt).1 hprod.symm)

theorem full_rank_model (hG : Nat.card G = p^a) (hQ : InStratum p a G) :
    Nonempty (G ≃* Multiplicative (Fin a → ZMod p)) := by
  obtain ⟨d,⟨e⟩,cq,_⟩ := FrattiniLinear.frattini_structure (IsPGroup.of_card hG)
  have da := (Nat.pow_right_inj hp.out.one_lt).1 (cq.symm.trans hQ)
  subst d
  have bot := full_rank_bot hG hQ
  exact ⟨((QuotientGroup.quotientMulEquivOfEq bot).trans (QuotientGroup.quotientBot)).symm.trans e⟩

theorem rank_one_cyclic (hQ : InStratum p 1 G) : IsCyclic G := by
  let q := QuotientGroup.mk' (frattini G)
  have hcard : Nat.card (G ⧸ frattini G) = p := by simpa [InStratum] using hQ
  let : IsCyclic (G ⧸ frattini G) := isCyclic_of_prime_card hcard
  obtain ⟨z,hz⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (G ⧸ frattini G))
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (frattini G) z
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨x, frattini_nongenerating ?_⟩
  have hmap : (Subgroup.zpowers x).map q = ⊤ := (q.map_zpowers x).trans hz
  have he := congrArg (Subgroup.comap q) hmap
  simpa only [Subgroup.comap_map_eq,q,QuotientGroup.ker_mk',Subgroup.comap_top] using he

theorem quotient_in_stratum (K : Subgroup G) [K.Normal] (hK : K ≤ frattini G)
    (hr : InStratum p d G) : InStratum p d (G ⧸ K) :=
  (Nat.card_congr (RankLift.frattini_quotient_congr K hK).toEquiv).trans hr

end Erdos1160Certificate.RankStrata

-- Source module CubePowers
namespace Erdos1160Certificate.Cube

variable {G : Type*} [Group G]

/-- Reordering two elements whose commutator is central. -/
theorem move_pow (x y c : G) (h : y*x=c*(x*y)) (hc : c ∈ Subgroup.center G) (n : ℕ) :
    y^n*x = c^n*(x*y^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      y^(n+1)*x = y*(y^n*x) := by rw [pow_succ',mul_assoc]
      _ = y*(c^n*(x*y^n)) := by rw [ih]
      _ = c^n*((y*x)*y^n) := by
        rw [← mul_assoc y (c^n) _, Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem hc n) y]
        simp only [mul_assoc]
      _ = c^(n+1)*(x*y^(n+1)) := by rw [h,pow_succ c,pow_succ' y]; simp only [mul_assoc]

theorem class_two_power (x y c : G) (h : y*x=c*(x*y)) (hc : c ∈ Subgroup.center G) (n : ℕ) :
    (x*y)^n = c^(n.choose 2) * (x^n*y^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have cen := Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem hc n) (x^n)
    have calc1 : (x^n*y^n)*(x*y) = c^n * (x^(n+1)*y^(n+1)) := by
      calc
        _ = x^n*(y^n*x)*y := by simp only [mul_assoc]
        _ = x^n*(c^n*(x*y^n))*y := by rw [move_pow x y c h hc]
        _ = c^n*(x^(n+1)*y^(n+1)) := by rw [← mul_assoc (x^n) (c^n) _,cen]; simp only [pow_succ,mul_assoc]
    calc
      (x*y)^(n+1) = c^(n.choose 2) * ((x^n*y^n)*(x*y)) := by rw [pow_succ,ih,mul_assoc]
      _ = c^(n.choose 2 + n) * (x^(n+1)*y^(n+1)) := by rw [calc1,pow_add c (n.choose 2) n,mul_assoc]
      _ = _ := by rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm (n.choose 2) n]

theorem odd_dvd_choose_two {p : ℕ} (h : Odd p) : p ∣ p.choose 2 := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_assoc _ (dvd_mul_right _ _)]
  exact dvd_mul_right _ _

variable (K : Subgroup G) [K.Normal] {p : ℕ}

/-- If the quotient and its central kernel both have exponent p, and the
quotient is abelian, the p-th power is a homomorphism for odd p. -/
def powerMap (hp : Odd p) (central : K ≤ Subgroup.center G)
    (killed : ∀ c : K, c^p=1)
    (qpow : ∀ z : G ⧸ K, z^p=1) (comm : ∀ a b : G ⧸ K, a*b=b*a) : G →* K where
  toFun x := ⟨x^p, (QuotientGroup.eq_one_iff (N:=K) _).mp
    ((QuotientGroup.mk_pow K x p).trans (qpow (QuotientGroup.mk x)))⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' x y := by
    apply Subtype.ext
    let c := y*x*(x*y)⁻¹
    have ck : c ∈ K := by
      apply (QuotientGroup.eq_one_iff (N:=K) _).mp
      change (QuotientGroup.mk' K) (y*x*(x*y)⁻¹) = 1
      simp only [map_mul,map_inv,comm ((QuotientGroup.mk' K) y) ((QuotientGroup.mk' K) x), mul_inv_cancel]
    have cyc : c^p=1 := congrArg Subtype.val (killed ⟨c,ck⟩)
    have r : y*x = c*(x*y) := by simp [c,mul_assoc]
    have cpow := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one cyc).trans (odd_dvd_choose_two hp))
    change (x*y)^p = x^p*y^p
    rw [class_two_power x y c r (central ck), cpow,one_mul]

end Erdos1160Certificate.Cube

-- Source module CubePair
namespace Erdos1160Certificate.Cube
open scoped commutatorElement
variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

/-- The subgroup criterion for a generating pair. -/
def Generates (x y : G) : Prop := ∀ L : Subgroup G, x ∈ L → y ∈ L → L=⊤

theorem generates_swap {x y : G} (g : Generates x y) : Generates y x :=
  fun K hy hx => g K hx hy

/-- Shearing one generator by an arbitrary integer power of the other
preserves generation, without any normality assumption. -/
theorem generates_shear {x y : G} (g : Generates x y) (k : ℤ) :
    Generates x (x^k*y) := by
  intro L hx hy
  apply g L hx
  have h := L.mul_mem (L.inv_mem (L.zpow_mem hx k)) hy
  simpa using h

theorem pow_eq_on_prime_subgroup {K : Subgroup G} (ck : Nat.card K=p)
    {x y : G} (hx : x ∈ K) (hy : y ∈ K) (hn : x ≠ 1) :
    ∃ n : ℤ, x^n=y := by
  let a : K := ⟨x,hx⟩
  have ha : a ≠ 1 := fun e => hn (congrArg Subtype.val e)
  obtain ⟨n,h⟩ := Subgroup.mem_zpowers_iff.mp
    (mem_zpowers_of_prime_card (g':=(⟨y,hy⟩:K)) ck ha)
  exact ⟨n,congrArg Subtype.val h⟩

/-- If some generator has nonzero p-th power, one can shear the other
generator until its p-th power is trivial. -/
theorem normalized_powers (K : Subgroup G) [K.Normal] (ck : Nat.card K=p)
    (c : K ≤ Subgroup.center G) (odd : Odd p)
    (qpow : ∀ z : G ⧸ K, z^p=1) (comm : ∀ a b : G ⧸ K, a*b=b*a)
    (x y : G) (gen : Generates x y) :
    ∃ a b : G, Generates a b ∧ b^p=1 ∧ (x^p≠1 ∨ y^p≠1 → a^p≠1) := by
  let pw := powerMap K odd c (fun z => by rw [← ck]; exact pow_card_eq_one') qpow comm
  have shear (v w : G) (gv : Generates v w) (hv : v^p≠1) :
      ∃ u : G, Generates v u ∧ u^p=1 := by
    have hm1 : v^p ∈ K := (pw v).property
    have hm2 : (w^p)⁻¹ ∈ K := K.inv_mem (pw w).property
    obtain ⟨n, hn⟩ := pow_eq_on_prime_subgroup ck hm1 hm2 hv
    refine ⟨v^n*w, generates_shear gv n, ?_⟩
    have h := congrArg Subtype.val (pw.map_mul (v^n) w)
    rw [map_zpow] at h
    change (v^n*w)^p=(v^p)^n*w^p at h
    rw [h,hn,inv_mul_cancel]
  by_cases hx : x^p=1
  · by_cases hy : y^p=1
    · exact ⟨x,y,gen,hy,by simp [hx,hy]⟩
    · obtain ⟨b, hb, hk⟩ := shear y x (generates_swap gen) hy
      exact ⟨y,b,hb,hk,fun _ => hy⟩
  · obtain ⟨b,hb,hk⟩ := shear x y gen hx
    exact ⟨x,b,hb,hk,fun _ => hx⟩

theorem comm_zpow_right (a b : G) (h : ⁅a,b⁆ ∈ Subgroup.center G) (n : ℤ) :
    ⁅a,b^n⁆ = ⁅a,b⁆^n := by
  have hc : Commute ⁅a,b⁆ b := (Subgroup.mem_center_iff.mp h b).symm
  have hcon : MulAut.conj a b = ⁅a,b⁆ * b := by simp [MulAut.conj_apply,commutatorElement_def,mul_assoc]
  calc
    _ = MulAut.conj a (b^n) * (b^n)⁻¹ := rfl
    _ = (⁅a,b⁆^n*b^n)*(b^n)⁻¹ := by rw [map_zpow,hcon,hc.mul_zpow]
    _ = _ := by simp

theorem gen_zpow_second {a b : G} (gen : Generates a b) (hb : b^p=1) (n : ℤ)
    (hn : b^n ≠ 1) : Generates a (b^n) := by
  have bne : b≠1 := by intro e; simp [e] at hn
  have horder : orderOf b=p := ((Nat.dvd_prime (Fact.out : p.Prime)).mp
    (orderOf_dvd_of_pow_eq_one hb)).resolve_left (fun h => bne (orderOf_eq_one_iff.mp h))
  have card := (Nat.card_zpowers b).trans horder
  obtain ⟨k, hk⟩ := pow_eq_on_prime_subgroup card
    ((Subgroup.zpowers b).zpow_mem (Subgroup.mem_zpowers _) n) (Subgroup.mem_zpowers _) hn
  intro L ha hbn
  apply gen L ha
  exact hk ▸ L.zpow_mem hbn k

/-- The three possible nonzero defect patterns after changing a generating
pair and the generator of the central kernel. -/
theorem normal_forms (K : Subgroup G) [K.Normal] (ck : Nat.card K=p)
    (c : K ≤ Subgroup.center G) (odd : Odd p)
    (qp : ∀ z : G ⧸ K, z^p=1) (qc : ∀ a b : G ⧸ K, a*b=b*a)
    (x y : G) (gen : Generates x y)
    (nonzero : ∀ a b : G, Generates a b → a^p=1 → b^p=1 → ⁅a,b⁆ ≠ 1) :
    ∃ a b : G, Generates a b ∧ b^p=1 ∧
      ((a^p=1 ∧ ⁅a,b⁆≠1) ∨ (a^p≠1 ∧ (⁅a,b⁆=1 ∨ ⁅a,b⁆=a^p))) := by
  obtain ⟨a,b,g,hb,_⟩ := normalized_powers K ck c odd qp qc x y gen
  by_cases ha : a^p=1
  · exact ⟨a,b,g,hb,Or.inl ⟨ha,nonzero a b g ha hb⟩⟩
  by_cases hcomm : ⁅a,b⁆=1
  · exact ⟨a,b,g,hb,Or.inr ⟨ha,Or.inl hcomm⟩⟩
  have cmem : ⁅a,b⁆ ∈ K := by
    apply (QuotientGroup.eq_one_iff (N:=K) _).mp
    change QuotientGroup.mk' K ⁅a,b⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact qc _ _
  have ap : a^p ∈ K := (QuotientGroup.eq_one_iff (N:=K) _).mp
    ((QuotientGroup.mk_pow K a p).trans (qp _))
  obtain ⟨n, hn⟩ := pow_eq_on_prime_subgroup ck cmem ap hcomm
  have hc : ⁅a,b^n⁆=a^p := (comm_zpow_right a b (c cmem) n).trans hn
  have bne : b^n≠1 := by intro e; rw [e,commutatorElement_def] at hc; simp at hc; exact ha hc.symm
  refine ⟨a,b^n,gen_zpow_second g hb n bne,?_,Or.inr ⟨ha,Or.inr hc⟩⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast, hb, one_zpow]

end Erdos1160Certificate.Cube

-- Source module Presentations
namespace Erdos1160Certificate.Upper

def HasPresentation (G : Type) [Group G] (d R : ℕ) : Prop :=
  ∃ f : FreeGroup (Fin d) →* G, Function.Surjective f ∧
    ∃ rel : Fin R → FreeGroup (Fin d), Subgroup.normalClosure (Set.range rel)=f.ker

theorem presentation_equiv {G J : Type} [Group G] [Group J] {d R : ℕ}
    (e : G ≃* J) (h : HasPresentation G d R) : HasPresentation J d R := by
  obtain ⟨f,hf,rel,hrel⟩ := h
  refine ⟨e.toMonoidHom.comp f,e.surjective.comp hf,rel,?_⟩
  rw [hrel]
  ext x
  change f x=1 ↔ e (f x)=1
  simp

end Erdos1160Certificate.Upper

-- Source module CentralDefect
namespace Erdos1160Certificate.CentralDefect

/-- Two surjective evaluations of the same generators are isomorphic if their
central defects agree on normal generators of the common quotient relations. -/
theorem same_defects {F A B C : Type*} [Group F] [Group A] [Group B] [Group C]
    (f : F →* A) (g : F →* B) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (u : C →* A) (v : C →* B) (hu : Function.Injective u) (hv : Function.Injective v)
    (cu : ∀ c, u c ∈ Subgroup.center A) (cv : ∀ c, v c ∈ Subgroup.center B)
    (R : Set F) (ka : f.ker ≤ Subgroup.normalClosure R) (kb : g.ker ≤ Subgroup.normalClosure R)
    (agree : ∀ x ∈ R, ∃ c, u c=f x ∧ v c=g x) : Nonempty (A ≃* B) := by
  let diag := (u.prod v).range
  have center : diag ≤ Subgroup.center (A × B) := by
    rintro _ ⟨c,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro ab
    exact Prod.ext (Subgroup.mem_center_iff.mp (cu c) ab.1)
      (Subgroup.mem_center_iff.mp (cv c) ab.2)
  let _ : diag.Normal := ⟨fun n hn x => by
    rw [Subgroup.mem_center_iff.mp (center hn) x, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩
  have le : Subgroup.normalClosure R ≤ diag.comap (f.prod g) := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    obtain ⟨c,ha,hb⟩ := agree x hx
    exact ⟨c,Prod.ext ha hb⟩
  have eq : f.ker=g.ker := by
    apply le_antisymm
    · intro x hx
      obtain ⟨c,he⟩ := le (ka hx)
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      change u c=f x at ha
      change v c=g x at hb
      have hone : c=1 := hu ((ha.trans hx).trans (map_one u).symm)
      simpa [hone] using hb.symm
    · intro x hx
      obtain ⟨c,he⟩ := le (kb hx)
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      change u c=f x at ha
      change v c=g x at hb
      have hone : c=1 := hv ((hb.trans hx).trans (map_one v).symm)
      simpa [hone] using ha.symm
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq eq).trans (QuotientGroup.quotientKerEquivOfSurjective g hg))⟩

end Erdos1160Certificate.CentralDefect

-- Source module CentralDefectCount
namespace Erdos1160Certificate.CentralDefect
open OfficialCount

structure Realization (F C : Type) [Group F] [Group C] (R : Set F) where
  grp : FiniteGrp.{0}
  eval : F →* grp
  eval_surj : Function.Surjective eval
  incl : C →* grp
  incl_inj : Function.Injective incl
  central : ∀ c, incl c ∈ Subgroup.center grp
  ker_le : eval.ker ≤ Subgroup.normalClosure R
  defects : R → C
  defect_spec : ∀ w, incl (defects w) = eval w.val

/-- At most |C|^|R| unmarked group types occur in a fixed central
presentation family. This counts isomorphism classes, not chosen generators. -/
theorem central_subset_count (F C : Type) [Group F] [Group C] [Finite C]
    (R : Set F) [Finite R]
    (S : Set IsoClass) (hs : S ⊆ Set.range (fun X : Realization F C R => classOf X.grp)) :
    S.ncard ≤
      (Nat.card C)^(Nat.card R) := by
  classical
  by_cases h : Nonempty (Realization F C R)
  · let decode (v : R → C) := if hv : ∃ X : Realization F C R, X.defects=v then
        classOf hv.choose.grp else classOf h.some.grp
    have sub : Set.range (fun X : Realization F C R => classOf X.grp) ⊆
        decode '' Set.univ := by
      rintro _ ⟨A,rfl⟩
      have hv : ∃ X : Realization F C R, X.defects=A.defects := ⟨A,rfl⟩
      refine ⟨A.defects,Set.mem_univ _,?_⟩
      simp only [decode,dif_pos hv]
      apply Quotient.sound
      apply finiteGrp_iso_of_mulEquiv
      apply Classical.choice
      apply same_defects hv.choose.eval A.eval hv.choose.eval_surj A.eval_surj
        hv.choose.incl A.incl hv.choose.incl_inj A.incl_inj hv.choose.central A.central
        R hv.choose.ker_le A.ker_le
      intro w hw
      let s : R := ⟨w,hw⟩
      exact ⟨A.defects s, (congrArg hv.choose.incl (congrFun hv.choose_spec s).symm).trans (hv.choose.defect_spec s), A.defect_spec s⟩
    have hsize : (decode '' Set.univ).ncard ≤ (Set.univ : Set (R → C)).ncard := Set.ncard_image_le
    exact (Set.ncard_le_ncard (hs.trans sub) (Set.finite_univ.image _)).trans (by simpa only [Set.ncard_univ,Nat.card_fun] using hsize)
  · have hem : Set.range (fun X : Realization F C R => classOf X.grp) = ∅ := by
      ext x
      exact ⟨fun ⟨X,_⟩ => (h ⟨X⟩).elim,fun hx => hx.elim⟩
    rw [hem] at hs
    simp [Set.eq_empty_iff_forall_notMem.mpr (fun _ hx => hs hx)]

theorem central_count (F C : Type) [Group F] [Group C] [Finite C]
    (R : Set F) [Finite R] :
    (Set.range (fun X : Realization F C R => classOf X.grp)).ncard ≤
      (Nat.card C)^(Nat.card R) :=
  central_subset_count F C R _ (fun _ hx => hx)

end Erdos1160Certificate.CentralDefect

-- Source module CentralKernelStep
namespace Erdos1160Certificate.CentralKernel

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- Every nontrivial normal subgroup of a finite p-group meets its center
nontrivially: use the conjugation action on the normal subgroup. -/
theorem inf_center_ne_bot (hG : IsPGroup p G) (M : Subgroup G) [M.Normal] (hm : M ≠ ⊥) :
    M ⊓ Subgroup.center G ≠ ⊥ := by
  have nt := M.nontrivial_iff_ne_bot.mpr hm
  obtain ⟨e, he, ce⟩ := (hG.to_subgroup M).nontrivial_iff_card.mp nt
  have hd : p ∣ Nat.card M := ce ▸ dvd_pow_self _ he.ne'
  let : MulAction G M := MulAction.compHom M (MulAut.conjNormal (H := M))
  have fix1 : (1 : M) ∈ MulAction.fixedPoints G M := by
    intro g
    change (MulAut.conjNormal g : MulAut M) 1 = 1
    exact map_one _
  obtain ⟨x,hx,hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hd fix1
  have cent : x.val ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    have eq := congrArg Subtype.val (hx g)
    change g*x.val*g⁻¹=x.val at eq
    calc g*x.val = g*x.val*g⁻¹*g := by simp
         _ = x.val*g := congrArg (· * g) eq
  have xm : x.val ∈ M ⊓ Subgroup.center G := ⟨x.property,cent⟩
  intro eq
  rw [eq] at xm
  exact hne (Subtype.ext (Subgroup.mem_bot.mp xm).symm)

/-- The prime-order kernel can be chosen inside any specified nontrivial
normal subgroup (in particular inside a nontrivial Frattini subgroup). -/
theorem inside_normal {a : ℕ} (hg : Nat.card G = p^(a+1))
    (M : Subgroup G) [M.Normal] (hm : M ≠ ⊥) :
    ∃ K : Subgroup G, ∃ _ : K.Normal, K ≤ M ∧ K ≤ Subgroup.center G ∧
      Nat.card K=p ∧ Nat.card (G ⧸ K)=p^a := by
  let W := M ⊓ Subgroup.center G
  have pg : IsPGroup p G := IsPGroup.of_card hg
  obtain ⟨v, hv, cv⟩ := (pg.to_subgroup W).nontrivial_iff_card.mp
    (W.nontrivial_iff_ne_bot.mpr (inf_center_ne_bot pg M hm))
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G:=W) p (cv ▸ dvd_pow_self _ hv.ne')
  let K := Subgroup.zpowers z.val
  have hW : K ≤ W := Subgroup.zpowers_le.mpr z.property
  have central : K ≤ Subgroup.center G := le_trans hW inf_le_right
  let kn : K.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.mp (central hn) g, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩
  have ck : Nat.card K = p := (Nat.card_zpowers z.val).trans
    ((orderOf_injective W.subtype W.subtype_injective z).trans hz)
  refine ⟨K,kn, le_trans hW inf_le_left, central, ck, ?_⟩
  have eq := K.card_eq_card_quotient_mul_card_subgroup
  rw [ck, hg, pow_succ] at eq
  exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos eq.symm

theorem prime_kernel {a : ℕ} (hg : Nat.card G = p^(a+1)) :
    ∃ K : Subgroup G, ∃ _ : K.Normal, K ≤ Subgroup.center G ∧ Nat.card K=p ∧
      Nat.card (G ⧸ K)=p^a := by
  have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hg]; exact Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt)
  obtain ⟨K, kn, _, hc, ck, cq⟩ := inside_normal hg (⊤ : Subgroup G) top_ne_bot
  exact ⟨K, kn, hc, ck, cq⟩

omit [Finite G] in
/-- In a lift generated by the chosen generator lifts, some defining
relation of the quotient evaluates to a generator of the prime kernel.
F may in particular be the free group on the chosen generators. -/
theorem generating_defect {F : Type*} [Group F] (f : F →* G) (surj : Function.Surjective f)
    (K : Subgroup G) [K.Normal] (ck : Nat.card K = p) (relations : Set F)
    (presentation : Subgroup.normalClosure relations = ((QuotientGroup.mk' K).comp f).ker) :
    ∃ w ∈ relations, ∃ hw : f w ∈ K, Subgroup.zpowers (⟨f w, hw⟩ : K) = ⊤ := by
  have mem (w : F) (hw : w ∈ relations) : f w ∈ K := by
    have h := Subgroup.subset_normalClosure hw
    rw [presentation] at h
    exact (QuotientGroup.eq_one_iff (N:=K) (f w)).mp h
  have nonzero : ∃ w ∈ relations, f w ≠ 1 := by
    by_contra! every
    have le : Subgroup.normalClosure relations ≤ f.ker :=
      Subgroup.normalClosure_le_normal (fun w hw => every w hw)
    have bot : K = ⊥ := by
      apply (Subgroup.eq_bot_iff_forall K).mpr
      intro x hx
      obtain ⟨w,rfl⟩ := surj x
      apply le
      rw [presentation]
      exact (QuotientGroup.eq_one_iff (N:=K) (f w)).mpr hx
    have hp : p=1 := by simpa only [bot, Subgroup.card_bot] using ck.symm
    exact (Fact.out : p.Prime).ne_one hp
  obtain ⟨w, hw, hn⟩ := nonzero
  exact ⟨w, hw, mem w hw, zpowers_eq_top_of_prime_card ck (fun he => hn (congrArg Subtype.val he))⟩

end Erdos1160Certificate.CentralKernel

-- Source module CentralRelatorLift
namespace Erdos1160Certificate.CentralKernel
open scoped commutatorElement

variable {F G : Type*} [Group F] [Group G] {p : ℕ}

/-- If a central generator in the proposed presentation has the prescribed
prime order downstairs, it introduces no excess kernel. -/
theorem reduced_kernel (f : F →* G) (K : Subgroup G) [K.Normal]
    (old : Set F) (pres : Subgroup.normalClosure old = ((QuotientGroup.mk' K).comp f).ker)
    (N : Subgroup F) [N.Normal] (nf : N ≤ f.ker)
    (w : F) (ord : orderOf (f w) = p)
    (hc : QuotientGroup.mk' N w ∈ Subgroup.center (F ⧸ N))
    (hp : (QuotientGroup.mk' N w)^p = 1)
    (hr : ∀ v ∈ old, QuotientGroup.mk' N v ∈ Subgroup.zpowers (QuotientGroup.mk' N w)) :
    N = f.ker := by
  let q := QuotientGroup.mk' N
  let S := Subgroup.zpowers (q w)
  have central : S ≤ Subgroup.center _ := Subgroup.zpowers_le.mpr hc
  let sn : S.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.mp (central hn) g, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩
  have old_le : Subgroup.normalClosure old ≤ S.comap q :=
    Subgroup.normalClosure_le_normal (fun x h => hr x h)
  apply le_antisymm nf
  intro x hx
  have hf : f x = 1 := hx
  have hol : x ∈ Subgroup.normalClosure old := by
    rw [pres]
    change QuotientGroup.mk (f x) = 1
    simp [hf]
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (old_le hol)
  let g := QuotientGroup.lift N f nf
  have defl (a : F) : g (q a) = f a := rfl
  have hd : (p : ℤ) ∣ i := by
    rw [← ord]
    apply orderOf_dvd_iff_zpow_eq_one.mpr
    simpa only [map_zpow, defl, hf] using congrArg g hi
  apply (QuotientGroup.eq_one_iff (N := N) x).mp
  change q x = 1
  rw [← hi]
  apply orderOf_dvd_iff_zpow_eq_one.mp
  exact (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hp)).trans hd

variable {d R : ℕ}

/-- Replace a list of R+1 relators by R adjusted relators, d centrality
relators and one order relator, without changing the generating alphabet. -/
def liftRelations (gen : Fin d → F) (rel : Fin (R+1) → F)
    (s : Fin (R+1)) (ex : Fin (R+1) → ℤ) (p : ℕ) :
    ((Fin R ⊕ Fin d) ⊕ Unit) → F
  | .inl (.inl j) => rel (s.succAbove j) / (rel s)^(ex (s.succAbove j))
  | .inl (.inr i) => ⁅rel s, gen i⁆
  | .inr _ => (rel s)^p

theorem lift_relations_present (f : F →* G) (K : Subgroup G) [K.Normal]
    (gen : Fin d → F) (hg : Subgroup.closure (Set.range gen) = ⊤)
    (rel : Fin (R+1) → F) (pres : Subgroup.normalClosure (Set.range rel) = ((QuotientGroup.mk' K).comp f).ker)
    (s : Fin (R+1)) (ex : Fin (R+1) → ℤ)
    (hc : f (rel s) ∈ Subgroup.center G) (ord : orderOf (f (rel s)) = p)
    (ev : ∀ i, f (rel i) = f (rel s)^(ex i)) :
    Subgroup.normalClosure (Set.range (liftRelations gen rel s ex p)) = f.ker := by
  let rr := liftRelations gen rel s ex p
  let N := Subgroup.normalClosure (Set.range rr)
  let q := QuotientGroup.mk' N
  have nf : N ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j,rfl⟩
    change f (rr j) = 1
    rcases j with (j | i) | u
    · change f (_/_) = 1
      rw [map_div, map_zpow, div_eq_one]; exact ev _
    · change f ⁅rel s,gen i⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact (Subgroup.mem_center_iff.mp hc (f (gen i))).symm
    · change f ((rel s)^p) = 1
      rw [map_pow, ← ord]; exact pow_orderOf_eq_one _
  have kills (i) : q (rr i) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self i))
  have cent : q (rel s) ∈ Subgroup.center (F ⧸ N) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N y
    let C := Subgroup.centralizer ({q (rel s)} : Set (F ⧸ N))
    have hC : Subgroup.closure (Set.range gen) ≤ C.comap q := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ (rfl : _ = _)
      have h := kills (.inl (.inr i))
      change q ⁅rel s, gen i⁆ = 1 at h
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at h
      exact h
    rw [hg] at hC
    exact (Subgroup.mem_centralizer_iff.mp (hC (Subgroup.mem_top a)) _ (Set.mem_singleton _)).symm
  apply reduced_kernel f K (Set.range rel) pres N nf (rel s) ord cent
  · simpa only [rr, liftRelations, map_pow] using kills (.inr ())
  · rintro _ ⟨i,rfl⟩
    by_cases h : i = s
    · subst i; exact Subgroup.mem_zpowers _
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
      have h := kills (.inl (.inl j))
      change q (rel _ / rel s ^ _) = 1 at h
      rw [map_div, map_zpow, div_eq_one] at h
      exact ⟨_, h.symm⟩

/-- A presentation of the quotient with R+1 relators on d generators
lifts to one with R+1+d relators on these same generators. All defect
exponents and the index of a nonzero defect are obtained internally. -/
theorem central_relator_count [Fact p.Prime] (f : F →* G) (surj : Function.Surjective f)
    (K : Subgroup G) [K.Normal] (central : K ≤ Subgroup.center G) (ck : Nat.card K = p)
    (gen : Fin d → F) (hg : Subgroup.closure (Set.range gen) = ⊤)
    (rel : Fin (R+1) → F)
    (pres : Subgroup.normalClosure (Set.range rel) = ((QuotientGroup.mk' K).comp f).ker) :
    ∃ newRel : Fin (R+1+d) → F, Subgroup.normalClosure (Set.range newRel) = f.ker := by
  classical
  obtain ⟨_, ⟨s,rfl⟩, hs, hz⟩ := generating_defect f surj K ck (Set.range rel) pres
  let z : K := ⟨f (rel s), hs⟩
  have ord : orderOf (f (rel s)) = p := calc
    _ = orderOf z := Subgroup.orderOf_coe z
    _ = Nat.card (Subgroup.zpowers z) := (Nat.card_zpowers z).symm
    _ = p := by rw [show Subgroup.zpowers z = ⊤ from hz, Subgroup.card_top, ck]
  have exp_exists (i : Fin (R+1)) : ∃ e : ℤ, f (rel i) = f (rel s)^e := by
    have rmem := Subgroup.subset_normalClosure (Set.mem_range_self (f:=rel) i)
    rw [pres] at rmem
    have mem : f (rel i) ∈ K := (QuotientGroup.eq_one_iff _).mp rmem
    have belong : (⟨f (rel i), mem⟩ : K) ∈ Subgroup.zpowers z := hz ▸ Subgroup.mem_top _
    obtain ⟨e,he⟩ := Subgroup.mem_zpowers_iff.mp belong
    exact ⟨e,(congrArg Subtype.val he).symm⟩
  choose ex hex using exp_exists
  let e : Fin (R+1+d) ≃ (Fin R ⊕ Fin d) ⊕ Unit := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨liftRelations gen rel s ex p ∘ e, ?_⟩
  rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
  exact lift_relations_present f K gen hg rel pres s ex (central hs) ord hex

end Erdos1160Certificate.CentralKernel

-- Source module PrimeFibers
namespace Erdos1160Certificate.Upper
open OfficialCount CentralDefect

/-- A fixed quotient type, with surjective maps allowing all identifications
of the quotient and the central prime kernel. -/
def centralFrattiniOver (Q : Type) [Group Q] (p : ℕ) : Set IsoClass :=
  classOf '' {X : FiniteGrp.{0} | ∃ π : X →* Q, Function.Surjective π ∧
    Nat.card π.ker=p ∧ π.ker ≤ Subgroup.center X ∧ π.ker ≤ frattini X}

theorem central_presented_fiber {Q : Type} [Group Q] {p d R : ℕ} (hp : p.Prime)
    (pres : HasPresentation Q d R) :
    (centralFrattiniOver Q p).ncard ≤ p^R := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨f,hf,rel,hrel⟩ := pres
  let C := Multiplicative (ZMod p)
  have hc : Nat.card C=p := by
    rw [Nat.card_eq_fintype_card]; exact (Fintype.card_multiplicative (ZMod p)).trans (ZMod.card _)
  let _ : Finite (Set.range rel) := (Set.finite_range rel).to_subtype
  have hsub : centralFrattiniOver Q p ⊆
      Set.range (fun A : Realization (FreeGroup (Fin d)) C (Set.range rel) => classOf A.grp) := by
    rintro _ ⟨X,⟨π,hπ,hpker,hcen,hfrat⟩,rfl⟩
    obtain ⟨x,hx,hcomm⟩ := RankLift.lift_free_surjection_of_epi π hπ hfrat f hf
    let F := FreeGroup.lift x
    let e : C ≃* π.ker := mulEquivOfPrimeCardEq hc hpker
    have hmem (w : Set.range rel) : F w.val ∈ π.ker := by
      change (π.comp F) w.val = 1
      rw [hcomm]
      change w.val ∈ f.ker
      rw [← hrel]
      exact Subgroup.subset_normalClosure w.property
    let A : Realization (FreeGroup (Fin d)) C (Set.range rel) :=
      { grp := X, eval := F, eval_surj := hx, incl := π.ker.subtype.comp e.toMonoidHom,
        incl_inj := Subtype.val_injective.comp e.injective,
        central := fun c => hcen (e c).property,
        ker_le := by
          rw [hrel,←hcomm]
          intro y hy
          change π (F y)=1
          rw [show F y=1 from hy,map_one]
        defects := fun w => e.symm ⟨_,hmem w⟩
        defect_spec := fun w => congrArg Subtype.val (e.apply_symm_apply ⟨_,hmem w⟩) }
    exact ⟨A,rfl⟩
  apply (central_subset_count (FreeGroup (Fin d)) C (Set.range rel) _ hsub).trans
  rw [hc]
  exact Nat.pow_le_pow_right hp.pos (by simpa using (Finite.card_range_le rel))

end Erdos1160Certificate.Upper

-- Source module CyclicCoordinates
namespace Erdos1160Certificate.CyclicCoordinates

variable {G : Type*} [Group G] {l : ℕ} [NeZero l]
variable (π : G →* Multiplicative (ZMod l)) (x : G)
variable (hx : π x = Multiplicative.ofAdd (1 : ZMod l))

omit [NeZero l] in
include hx in
theorem lift_power_image (i : ℕ) : π (x^i) = Multiplicative.ofAdd (i : ZMod l) := by
  rw [map_pow, hx, ← ofAdd_nsmul, nsmul_one]

def residue (g : G) : Fin l := ⟨(π g).toAdd.val, (π g).toAdd.val_lt⟩

include hx in
theorem image_residue (g : G) : π (x^(residue π g).val) = π g := by
  rw [lift_power_image π x hx]
  exact congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val (π g).toAdd)

include hx in
theorem residue_normal (h : π.ker) (i : Fin l) :
    residue π ((h : G) * x^i.val) = i := by
  apply Fin.ext
  change (π ((h : G) * x^i.val)).toAdd.val = i.val
  rw [map_mul, show π (h : G) = 1 from h.property, one_mul, lift_power_image π x hx]
  exact ZMod.val_natCast_of_lt i.isLt

def kernelPart (g : G) : π.ker :=
  ⟨g * (x^(residue π g).val)⁻¹, by
    change π (g * (x^(residue π g).val)⁻¹) = 1
    rw [map_mul, map_inv, image_residue π x hx, mul_inv_cancel]⟩

def coordinates : π.ker × Fin l ≃ G where
  toFun a := (a.1 : G) * x^a.2.val
  invFun g := (kernelPart π x hx g, residue π g)
  left_inv := by
    rintro ⟨h,i⟩
    apply Prod.ext
    · apply Subtype.ext
      change (h.val * x^i.val) * (x^(residue π (h.val * x^i.val)).val)⁻¹ = h.val
      rw [residue_normal π x hx]
      simp
    · exact residue_normal π x hx h i
  right_inv := by
    intro g
    change (g * (x^(residue π g).val)⁻¹) * x^(residue π g).val = g
    simp

@[simp] theorem coordinates_apply (h : π.ker) (i : Fin l) :
    coordinates π x hx (h,i) = (h : G) * x^i.val := rfl

/-- Surjectivity supplies the lifted generator required to construct the coordinates. -/
theorem exists_coordinates (hπ : Function.Surjective π) :
    ∃ x : G, ∃ e : π.ker × Fin l ≃ G, π x = Multiplicative.ofAdd (1 : ZMod l) ∧
        ∀ h i, e (h,i) = (h : G) * x^i.val := by
  obtain ⟨x,hx⟩ := hπ (Multiplicative.ofAdd 1)
  exact ⟨x, coordinates π x hx, hx, coordinates_apply π x hx⟩

end Erdos1160Certificate.CyclicCoordinates

-- Source module CyclicLift
namespace Erdos1160Certificate.CyclicLift

variable {H G : Type*} [Group H] [Group G]
variable (e : H →* G) (x : G) (act : H ≃* H)
variable (commute : ∀ h, x * e h = e (act h) * x)

include commute

theorem commute_pow (i : ℕ) (k : H) :
    x^i * e k = e (act^[i] k) * x^i := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_assoc, commute, ← mul_assoc, ih, mul_assoc, Function.iterate_succ_apply]

/-- The carry when adding two quotient indices is determined by the power of the lift.
This formula needs neither a split extension nor commutativity of H. -/
theorem normal_product (l : ℕ) (z : H) (power : x^l = e z)
    (h k : H) (i j : ℕ) :
    (e h * x^i) * (e k * x^j) =
      e (h * act^[i] k * z^((i+j)/l)) * x^((i+j)%l) := by
  have carry : x^(i+j) = (e z)^((i+j)/l) * x^((i+j)%l) := by
    rw [← power, ← pow_mul, ←pow_add]
    exact congrArg (fun k : ℕ => x^k) (by simpa [Nat.add_comm] using (Nat.mod_add_div (i+j) l).symm : i+j=l*((i+j)/l)+(i+j)%l)
  calc
    _ = e h * (x^i * e k) * x^j := by simp only [mul_assoc]
    _ = e (h * act^[i] k) * x^(i+j) := by
      rw [commute_pow e x act commute, e.map_mul, pow_add]
      simp only [mul_assoc]
    _ = _ := by simp only [carry,e.map_mul,e.map_pow,mul_assoc]

/-- Once the coset normal forms are bijective, equal action and carry data
determine the group up to multiplicative equivalence. -/
def same_data_equiv {G' : Type*} [Group G'] {l : ℕ} (hl : 0<l)
    (z : H) (power : x^l=e z) (enc : H × Fin l ≃ G)
    (hen : ∀ h i, enc (h,i) = e h*x^i.val)
    (e' : H →* G') (y : G') (comm' : ∀ h, y*e' h=e' (act h)*y) (power' : y^l=e' z)
    (enc' : H × Fin l ≃ G') (hen' : ∀ h i, enc' (h,i) = e' h*y^i.val) : G ≃* G' where
  toEquiv := enc.symm.trans enc'
  map_mul' := by
    intro g₁ g₂
    obtain ⟨⟨h,i⟩,rfl⟩ := enc.surjective g₁
    obtain ⟨⟨k,j⟩,rfl⟩ := enc.surjective g₂
    let c := h * act^[i.val] k * z^((i.val+j.val)/l)
    let s : Fin l := ⟨(i.val+j.val)%l,Nat.mod_lt _ hl⟩
    have prod1 : enc (h,i)*enc (k,j)=enc (c,s) := by
      simpa only [hen,c,s] using normal_product e x act commute l z power h k i.val j.val
    have prod2 : enc' (h,i)*enc' (k,j)=enc' (c,s) := by
      simpa only [hen',c,s] using normal_product e' y act comm' l z power' h k i.val j.val
    change enc' (enc.symm (enc (h,i)*enc (k,j))) = enc' (enc.symm (enc (h,i))) * enc' (enc.symm (enc (k,j)))
    simpa only [prod1,Equiv.symm_apply_apply] using prod2.symm

end Erdos1160Certificate.CyclicLift

-- Source module LiftTwist
namespace Erdos1160Certificate.CyclicLift

variable {H G G' : Type*} [Group H] [Group G] [Group G']

/-- The fixed part of the center under a prescribed lift action. -/
def fixedCenter (act : H ≃* H) : Subgroup H where
  carrier := {c | c ∈ Subgroup.center H ∧ act c = c}
  one_mem' := ⟨(Subgroup.center H).one_mem, act.map_one⟩
  mul_mem' := fun ha hb => ⟨(Subgroup.center H).mul_mem ha.1 hb.1,
    by rw [act.map_mul, ha.2, hb.2]⟩
  inv_mem' := fun ha => ⟨(Subgroup.center H).inv_mem ha.1,
    by rw [act.map_inv, ha.2]⟩

/-- The power in the kernel is fixed by the lift action and induces its
iterated conjugation, independently of which ambient group realizes it. -/
theorem power_properties (e : H →* G) (inj : Function.Injective e)
    (x : G) (act : H ≃* H) (action : ∀ h, x * e h = e (act h) * x)
    (l : ℕ) (z : H) (power : x^l = e z) :
    act z = z ∧ ∀ h, z * h = act^[l] h * z := by
  constructor
  · apply inj
    apply mul_right_cancel (b := x)
    calc
      e (act z) * x = x * e z := (action z).symm
      _ = e z * x := by rw [← power]; exact (Commute.refl x).pow_right l
  · intro h
    apply inj
    simpa only [map_mul, ← power] using commute_pow e x act action l h

/-- Carry terms for the same action differ by a fixed central element, even
when measured in different extensions with a common identified kernel H. -/
theorem power_ratio_fixedCenter (e : H →* G) (ei : Function.Injective e)
    (e' : H →* G') (ei' : Function.Injective e')
    (x : G) (y : G') (act : H ≃* H)
    (ax : ∀ h, x * e h = e (act h) * x) (ay : ∀ h, y * e' h = e' (act h) * y)
    (l : ℕ) (z z' : H) (px : x^l = e z) (py : y^l = e' z') :
    z⁻¹ * z' ∈ fixedCenter act := by
  obtain ⟨hz, inner⟩ := power_properties e ei x act ax l z px
  obtain ⟨hz', inner'⟩ := power_properties e' ei' y act ay l z' py
  refine ⟨Subgroup.mem_center_iff.mpr ?_, by rw [map_mul, map_inv, hz, hz']⟩
  intro h
  have hmove : z * h * z⁻¹ = act^[l] h := by rw [inner]; simp
  calc
    h * (z⁻¹ * z') = z⁻¹ * (z * h * z⁻¹) * z' := by simp [mul_assoc]
    _ = z⁻¹ * (act^[l] h * z') := by rw [hmove, mul_assoc]
    _ = (z⁻¹ * z') * h := by rw [← inner']; simp only [mul_assoc]

/-- Twisting a lift by a fixed central kernel element preserves its action
and multiplies its carry by the l-th power of that element. -/
theorem twist_preserves_action_power (e : H →* G) (x : G) (act : H ≃* H)
    (ax : ∀ h, x * e h = e (act h) * x)
    (l : ℕ) (z : H) (px : x^l = e z) (c : H) (hc : c ∈ fixedCenter act) :
    (∀ h, (e c * x) * e h = e (act h) * (e c * x)) ∧
    (e c * x)^l = e (c^l * z) := by
  have central : ∀ h, h*c=c*h := Subgroup.mem_center_iff.mp hc.1
  have fixed : act c = c := hc.2
  have commute : Commute (e c) x := by
    change e c * x = x * e c
    simpa only [fixed] using (ax c).symm
  constructor
  · intro h
    calc
      (e c * x) * e h = e c * (e (act h) * x) := by rw [mul_assoc, ax]
      _ = e (c * act h) * x := by rw [map_mul, mul_assoc]
      _ = e (act h) * (e c * x) := by rw [← central, map_mul, mul_assoc]
  · rw [commute.mul_pow, px, map_mul, map_pow]

end Erdos1160Certificate.CyclicLift

-- Source module PowerChoices
namespace Erdos1160Certificate.Upper

/-- For a finite abelian group C, possible power corrections modulo pth powers
are bounded by the p-part of any nonzero multiple of |C|. -/
theorem power_classes_le {C : Type*} [CommGroup C] [Finite C]
    (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hCn : Nat.card C ∣ n) :
    Nat.card (C ⧸ (powMonoidHom (α := C) p).range) ≤ p^(n.factorization p) := by
  let N := (powMonoidHom (α := C) p).range
  have hall : IsPGroup p (C ⧸ N) := by
    apply isPGroup_iff_pow_pow_eq_one.mpr
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨1, ?_⟩
    rw [pow_one]
    change ((QuotientGroup.mk' N) x)^p = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := hall.exists_card_eq
  have hd : p^a ∣ n := ha ▸ N.card_quotient_dvd_card.trans hCn
  change Nat.card (C ⧸ N) ≤ _
  rw [ha]
  exact Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization hn).mp hd)

end Erdos1160Certificate.Upper

-- Source module CarryClassification
namespace Erdos1160Certificate.Upper
open CyclicLift CyclicCoordinates
variable {H : Type} [Group H] {l : ℕ} [NeZero l]

/-- A cyclic extension, with its kernel identified with H and its lift
normalized to act by the specified automorphism. -/
structure Marked (H : Type) [Group H] (l : ℕ) (α : H ≃* H) where
  grp : FiniteGrp.{0}
  proj : grp →* Multiplicative (ZMod l)
  ident : H ≃* proj.ker
  lift : grp
  generator : proj lift = Multiplicative.ofAdd 1
  action : ∀ h, lift * (ident h : grp) = (ident (α h) : grp) * lift
  carry : H
  power : lift^l = (ident carry : grp)

namespace Marked
variable {α : H ≃* H} (A B : Marked H l α)

def incl : H →* A.grp := A.proj.ker.subtype.comp A.ident.toMonoidHom

omit [NeZero l] in
theorem incl_injective : Function.Injective A.incl := Subtype.val_injective.comp A.ident.injective

def coords : H × Fin l ≃ A.grp :=
  (A.ident.toEquiv.prodCongr (Equiv.refl _)).trans (coordinates A.proj A.lift A.generator)

theorem coords_apply (h : H) (i : Fin l) : A.coords (h,i) = A.incl h * A.lift^i.val := rfl

def equivOfCarry (h : A.carry=B.carry) : A.grp ≃* B.grp :=
  same_data_equiv A.incl A.lift α A.action (NeZero.pos l) A.carry A.power A.coords A.coords_apply
    B.incl B.lift B.action (h.symm ▸ B.power) B.coords B.coords_apply

def twist (c : fixedCenter α) : Marked H l α where
  grp := A.grp
  proj := A.proj
  ident := A.ident
  lift := A.incl c * A.lift
  generator := by rw [map_mul]; change A.proj (A.ident c).val * _ = _; rw [(A.ident c).property,one_mul,A.generator]
  action := (twist_preserves_action_power A.incl A.lift α A.action l A.carry A.power c c.property).1
  carry := (c.val)^l * A.carry
  power := (twist_preserves_action_power A.incl A.lift α A.action l A.carry A.power c c.property).2

def ratio (R : Marked H l α) : fixedCenter α :=
  ⟨R.carry⁻¹*A.carry,power_ratio_fixedCenter R.incl R.incl_injective A.incl A.incl_injective
    R.lift A.lift α R.action A.action l R.carry A.carry R.power A.power⟩

instance fixedCenterComm (α : H ≃* H) : CommGroup (fixedCenter α) where
  __ := (inferInstance : Group (fixedCenter α))
  mul_comm x y := Subtype.ext (Subgroup.mem_center_iff.mp y.property.1 x.val)

abbrev CarryQuot (l : ℕ) (α : H ≃* H) := fixedCenter α ⧸ (powMonoidHom (α := fixedCenter α) l).range

def tag (R : Marked H l α) : CarryQuot l α := QuotientGroup.mk (A.ratio R)

theorem equiv_of_tag (R : Marked H l α) (h : A.tag R = B.tag R) : Nonempty (A.grp ≃* B.grp) := by
  have hmem : (A.ratio R)⁻¹ * (B.ratio R) ∈ (powMonoidHom (α := fixedCenter α) l).range :=
    by simpa only [div_eq_mul_inv,mul_comm] using QuotientGroup.eq_iff_div_mem.mp h.symm
  obtain ⟨c,hc⟩ := hmem
  have hv := congrArg Subtype.val hc
  change (c.val)^l = (R.carry⁻¹*A.carry)⁻¹*(R.carry⁻¹*B.carry) at hv
  have hz : (A.twist c).carry = B.carry := by
    change c.val^l * A.carry = _
    rw [(Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ c.property.1 l) A.carry).symm,hv]
    group
  exact ⟨(A.twist c).equivOfCarry B hz⟩

/-- Bound the number of actual isomorphism classes admitting the fixed
action, allowing the ambient groups and chosen lifts to vary. -/
theorem fixed_action_count [Finite H] (hp : l.Prime) :
    (Set.range (fun A : Marked H l α => OfficialCount.classOf A.grp)).ncard ≤
      l ^ (Nat.card H).factorization l := by
  classical
  by_cases ne : Nonempty (Marked H l α)
  · let R := ne.some
    let dec : CarryQuot l α → OfficialCount.IsoClass := fun t =>
      if hw : ∃ A : Marked H l α, A.tag R=t then OfficialCount.classOf hw.choose.grp
      else OfficialCount.classOf R.grp
    have sub : Set.range (fun A : Marked H l α => OfficialCount.classOf A.grp) ⊆
        dec '' Set.univ := by
      rintro _ ⟨A,rfl⟩
      refine ⟨A.tag R,Set.mem_univ _,?_⟩
      have h : ∃ T : Marked H l α, T.tag R=A.tag R := ⟨A,rfl⟩
      simp only [dec,dif_pos h]
      apply Quotient.sound
      exact OfficialCount.finiteGrp_iso_of_mulEquiv
        ((h.choose).equiv_of_tag A R h.choose_spec).some
    have hu : (dec '' Set.univ).ncard ≤ (Set.univ : Set (CarryQuot l α)).ncard :=
      Set.ncard_image_le
    have bound := power_classes_le (C:=fixedCenter α) l (Nat.card H) hp
      Nat.card_pos.ne' (fixedCenter α).card_subgroup_dvd_card
    exact (Set.ncard_le_ncard sub ((Set.finite_univ).image dec)).trans
      (hu.trans (by simpa only [Set.ncard_univ] using bound))
  · have emp : Set.range (fun A : Marked H l α => OfficialCount.classOf A.grp) = ∅ := by
      ext x
      exact ⟨fun ⟨A,_⟩ => (ne ⟨A⟩).elim,fun h => h.elim⟩
    simp [emp]

end Marked
end Erdos1160Certificate.Upper

-- Source module LiftAction
namespace Erdos1160Certificate.LiftAction

variable {G : Type*} [Group G]

def inner (K : Type*) [Group K] : Subgroup (MulAut K) := (MulAut.conj : K →* MulAut K).range

instance inner_normal (K : Type*) [Group K] : (inner K).Normal where
  conj_mem a ha b := by
    obtain ⟨k, rfl⟩ := ha
    refine ⟨b k, ?_⟩
    ext y
    change (b k) * y * (b k)⁻¹ = b (k * (b.symm y) * k⁻¹)
    simp

variable (H : Subgroup G) [H.Normal]

def action (x : G) : MulAut H := MulAut.conjNormal x

theorem commute (x : G) (h : H) : x * h.val = ((action H x h : H) : G) * x := by
  simp [action, MulAut.conjNormal_apply, mul_assoc]

theorem action_pow_inner (x : G) (l : ℕ) (hx : x^l ∈ H) :
    action H x ^ l = MulAut.conj (⟨x^l,hx⟩ : H) := by
  change MulAut.conjNormal x ^ l = _
  rw [← map_pow]
  exact MulAut.conjNormal_val (H := H) (h := ⟨x^l,hx⟩)

theorem lift_power_fixed (x : G) (l : ℕ) (hx : x^l ∈ H) :
    action H x (⟨x^l,hx⟩ : H) = ⟨x^l,hx⟩ := by
  apply Subtype.ext
  change x*x^l*x⁻¹=x^l
  rw [← pow_succ', pow_succ, mul_inv_cancel_right]

theorem mem_of_coset_pow (x : G) (l : ℕ) (hl : (x : G ⧸ H)^l=1) : x^l ∈ H :=
  (QuotientGroup.eq_one_iff _).mp ((QuotientGroup.mk_pow H x l).trans hl)

/-- The conjugation map restricted to the kernel factors through the quotient
after projecting to the outer automorphisms. -/
def outerAction : G ⧸ H →* (MulAut H ⧸ inner H) :=
  QuotientGroup.lift H ((QuotientGroup.mk' (inner H)).comp MulAut.conjNormal) (by
    intro x hx
    change ((action H x : MulAut H) : MulAut H ⧸ inner H) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨⟨x,hx⟩, MulAut.conjNormal_val.symm⟩)

@[simp] theorem outerAction_mk (x : G) :
    outerAction H (x : G ⧸ H) = (action H x : MulAut H ⧸ inner H) := rfl

theorem outer_order_dvd (x : G) (l : ℕ) (hl : (x : G ⧸ H)^l = 1) :
    orderOf ((action H x : MulAut H) : MulAut H ⧸ inner H) ∣ l := by
  apply orderOf_dvd_of_pow_eq_one
  rw [← outerAction_mk, ← map_pow, hl, map_one]

/-- Choosing an actual automorphism representative of the same outer action
can always be realized by changing the lift inside its original coset. -/
theorem adjust_lift (x : G) (alpha : MulAut H)
    (ho : (alpha : MulAut H ⧸ inner H) = (action H x : MulAut H ⧸ inner H)) :
    ∃ y : G, (y : G ⧸ H) = (x : G ⧸ H) ∧ action H y = alpha := by
  obtain ⟨h, hinner⟩ := (QuotientGroup.eq_iff_div_mem.mp ho : alpha / action H x ∈ inner H)
  refine ⟨(h:G)*x, ?_, ?_⟩
  · rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr h.property, one_mul]
  · change MulAut.conjNormal ((h:G)*x) = alpha
    rw [map_mul, MulAut.conjNormal_val, hinner]
    exact div_mul_cancel _ _

end Erdos1160Certificate.LiftAction

-- Source module MarkedNormalize
namespace Erdos1160Certificate.Upper.Marked
open Erdos1160Certificate.CyclicCoordinates
open Erdos1160Certificate.LiftAction

variable {H : Type} [Group H] {l : ℕ} [NeZero l] {α β : MulAut H}

/-- Change the kernel identification from h ↦ e(h) to h ↦ e(t⁻¹h).
The lift is unchanged and the marked action is conjugated by t. -/
def reidentify (A : Marked H l α) (t : MulAut H) : Marked H l (t * α * t⁻¹) where
  grp := A.grp
  proj := A.proj
  ident := t.symm.trans A.ident
  lift := A.lift
  generator := A.generator
  action h := by
    change A.lift * (A.ident (t.symm h) : A.grp) =
      (A.ident (t.symm (t (α (t.symm h)))) : A.grp) * A.lift
    simpa only [MulEquiv.symm_apply_apply] using A.action (t.symm h)
  carry := t A.carry
  power := by
    change A.lift^l = (A.ident (t.symm (t A.carry)) : A.grp)
    simpa only [MulEquiv.symm_apply_apply] using A.power

omit [NeZero l] in
theorem shifted_generator (A : Marked H l α) (h : H) :
    A.proj (A.incl h * A.lift) = Multiplicative.ofAdd 1 := by
  rw [map_mul]
  change A.proj (A.ident h).val * _ = _
  rw [(A.ident h).property, one_mul, A.generator]

def shiftedPower (A : Marked H l α) (h : H) : A.proj.ker :=
  ⟨(A.incl h * A.lift)^l, by
    change A.proj ((A.incl h * A.lift)^l) = 1
    rw [lift_power_image _ _ (shifted_generator A h)]
    simp⟩

/-- Left-translate the lift by an arbitrary kernel element; the projection
still gives the quotient generator, so its l-th power lies in the kernel. -/
def shift (A : Marked H l α) (h : H) : Marked H l (MulAut.conj h * α) where
  grp := A.grp
  proj := A.proj
  ident := A.ident
  lift := A.incl h * A.lift
  generator := shifted_generator A h
  action k := by
    change (A.incl h * A.lift) * A.incl k = A.incl (h * α k * h⁻¹) * (A.incl h * A.lift)
    have ha : A.lift * A.incl k = A.incl (α k) * A.lift := A.action k
    rw [mul_assoc, ha]
    simp [map_mul, mul_assoc]
  carry := A.ident.symm (shiftedPower A h)
  power := by
    rw [MulEquiv.apply_symm_apply]
    rfl

omit [NeZero l] in
/-- Conjugate quotient classes can be brought to the same action by first
changing the identification of H and then changing the lift. -/
theorem normalize_outer (A : Marked H l α)
    (hc : IsConj (α : MulAut H ⧸ inner H) (β : MulAut H ⧸ inner H)) :
    ∃ B : Marked H l β, B.grp = A.grp := by
  obtain ⟨u, hu⟩ := isConj_iff.mp hc
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective u
  let γ := t * α * t⁻¹
  have hγ : (γ : MulAut H ⧸ inner H) = β := by
    change QuotientGroup.mk (t*α*t⁻¹) = QuotientGroup.mk β
    simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hu
  have eqin : β / γ ∈ inner H := QuotientGroup.eq_iff_div_mem.mp hγ.symm
  obtain ⟨h, eqh⟩ := eqin
  have eq : MulAut.conj h * γ = β := by rw [eqh, div_mul_cancel]
  subst β
  exact ⟨(A.reidentify t).shift h, rfl⟩

end Erdos1160Certificate.Upper.Marked

-- Source module MarkedFromQuotient
namespace Erdos1160Certificate.Upper

variable {H : Type} [Group H] {p : ℕ} [NeZero p] (G : FiniteGrp.{0})
    (π : G →* Multiplicative (ZMod p)) (ident : H ≃* π.ker)
    (x : G) (hx : π x = Multiplicative.ofAdd 1)

/-- Conjugation by the lift, expressed in the coordinates of the chosen kernel group. -/
def liftedAut : MulAut H := MulAut.congr ident.symm (LiftAction.action π.ker x)

omit [NeZero p] in
include hx in
theorem liftPowerInKernel : x ^ p ∈ π.ker := by
  change π (x ^ p) = 1
  rw [CyclicCoordinates.lift_power_image π x hx, ZMod.natCast_self]
  rfl

def markLift : Marked H p (liftedAut G π ident x) where
  grp := G
  proj := π
  ident := ident
  lift := x
  generator := hx
  action := by
    intro h
    have hc := LiftAction.commute π.ker x (ident h)
    simpa [liftedAut, MulAut.congr] using hc
  carry := ident.symm ⟨x^p, liftPowerInKernel G π x hx⟩
  power := by rw [MulEquiv.apply_symm_apply]

omit [NeZero p] in
include hx in
theorem lifted_outer_pow :
    ((liftedAut G π ident x : MulAut H) : MulAut H ⧸ LiftAction.inner H)^p = 1 := by
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  let z : π.ker := ⟨x^p,liftPowerInKernel G π x hx⟩
  refine ⟨ident.symm z, ?_⟩
  unfold liftedAut
  rw [← map_pow, LiftAction.action_pow_inner π.ker x p z.property]
  ext h
  simp [MulAut.congr, MulAut.conj_apply, z]

omit [NeZero p] in
include ident in
theorem exists_marked (surj : Function.Surjective π) :
    ∃ α : MulAut H, ∃ A : Marked H p α, A.grp = G ∧
      ((α : MulAut H ⧸ LiftAction.inner H)^p = 1) := by
  obtain ⟨y,hy⟩ := surj (Multiplicative.ofAdd 1)
  exact ⟨liftedAut G π ident y, markLift G π ident y hy, rfl,
    lifted_outer_pow G π ident y hy⟩

end Erdos1160Certificate.Upper

-- Source module OuterChoices
namespace Erdos1160Certificate.OuterChoices

open scoped Pointwise
open Subgroup

variable {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]

/-- Every class of p-torsion elements meets a single, arbitrarily chosen Sylow subgroup. -/
theorem class_has_rep (P : Sylow p K) {x : K} (hx : x ^ p = 1) :
    ∃ y ∈ (P : Set K), ConjClasses.mk y = ConjClasses.mk x := by
  have hpc : IsPGroup p (zpowers x) := IsPGroup.of_card_dvd_pow (n:=1) (by
    simpa only [Nat.card_zpowers, pow_one] using orderOf_dvd_of_pow_eq_one hx)
  obtain ⟨Q,hQ⟩ := hpc.exists_le_sylow
  obtain ⟨a,ha⟩ := MulAction.exists_smul_eq K Q P
  refine ⟨MulAut.conj a x, ?_, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
  · rw [← ha, Sylow.coe_smul]
    exact ⟨x,hQ (mem_zpowers x),rfl⟩
  · exact (isConj_iff.mpr ⟨a,rfl⟩).symm

/-- The number of types of outer actions of order dividing p is bounded
by the p-part of the group order. Here K may in particular be Out(H). -/
theorem class_count (K : Type*) [Group K] [Finite K] (p : ℕ) [Fact p.Prime] :
    (ConjClasses.mk '' {x : K | x^p=1}).ncard ≤ p^(Nat.card K).factorization p := by
  classical
  let P : Sylow p K := default
  have hsub : ConjClasses.mk '' {x : K | x ^ p = 1} ⊆ ConjClasses.mk '' (P : Set K) := by
    rintro c ⟨x,hx,rfl⟩
    exact class_has_rep P hx
  calc
    _ ≤ (ConjClasses.mk '' (P : Set K)).ncard :=
      Set.ncard_le_ncard hsub ((Set.toFinite (P : Set K)).image _)
    _ ≤ (P : Set K).ncard := Set.ncard_image_le
    _ = Nat.card P := Nat.card_coe_set_eq _ |>.symm
    _ = _ := P.card_eq_multiplicity

end Erdos1160Certificate.OuterChoices

-- Source module ExtensionUpper
namespace Erdos1160Certificate.Upper
open OfficialCount LiftAction

/-- Isomorphism classes of finite groups with the specified kernel type and cyclic quotient. -/
def extensionsOf (H : Type) [Group H] (p : ℕ) : Set IsoClass :=
  classOf '' { X : FiniteGrp.{0} | ∃ π : X →* Multiplicative (ZMod p),
    Function.Surjective π ∧ Nonempty (H ≃* π.ker) }

/-- A prime cyclic extension costs at most the p-part of Out(H) times
the p-part of H. The count is over actual FiniteGrp isomorphism classes. -/
theorem cyclic_extension_upper (H : Type) [Group H] [Finite H] (p : ℕ) (hp : p.Prime) :
    (extensionsOf H p).ncard ≤
      p ^ (Nat.card (MulAut H ⧸ inner H)).factorization p *
      p ^ (Nat.card H).factorization p := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let Out := MulAut H ⧸ inner H
  let S : Sylow p Out := default
  let rep (s : S) : MulAut H := (QuotientGroup.mk_surjective (s.val : Out)).choose
  have rep_spec (s : S) : (rep s : Out)=s.val := (QuotientGroup.mk_surjective (s.val : Out)).choose_spec
  let bucket (s : S) := Set.range (fun A : Marked H p (rep s) => classOf A.grp)
  have cover : extensionsOf H p ⊆ ⋃ s : S, bucket s := by
    rintro _ ⟨X,⟨π,hπ,⟨e⟩⟩,rfl⟩
    obtain ⟨α,A,hA,ha⟩ := exists_marked X π e hπ
    obtain ⟨y,hy,he⟩ := OuterChoices.class_has_rep S ha
    let s : S := ⟨y,hy⟩
    have hcon : IsConj (α : Out) ((rep s : MulAut H) : Out) := by
      rw [rep_spec]
      exact ConjClasses.mk_eq_mk_iff_isConj.mp he.symm
    obtain ⟨B,hB⟩ := A.normalize_outer hcon
    exact Set.mem_iUnion.mpr ⟨s,B,congrArg classOf (hB.trans hA)⟩
  have fin (s : S) : (bucket s).Finite := by
    apply (finite_groups_of_order (Nat.card H*p)).subset
    rintro _ ⟨A,rfl⟩
    refine ⟨A.grp,?_,rfl⟩
    simpa [Nat.card_prod] using (Nat.card_congr A.coords).symm
  let _ := Fintype.ofFinite S
  calc
    _ ≤ (⋃ s : S, bucket s).ncard := Set.ncard_le_ncard cover (Set.finite_iUnion fin)
    _ ≤ ∑ s : S, (bucket s).ncard := Set.ncard_iUnion_le_of_fintype bucket
    _ ≤ ∑ _s : S, p^(Nat.card H).factorization p :=
      Finset.sum_le_sum fun s _ => Marked.fixed_action_count (H:=H) (α:=rep s) hp
    _ = _ := by simp [← Nat.card_eq_fintype_card, S.card_eq_multiplicity, Out]

end Erdos1160Certificate.Upper

-- Source module SolvableRepresentatives
namespace Erdos1160Certificate.Upper
open OfficialCount

/-- The exact set counted on the left of the odd-order comparison. -/
def solvableClasses (h : ℕ) : Set IsoClass :=
  classOf '' {G : FiniteGrp.{0} | Nat.card G = h ∧ Group.IsSolvable G}

theorem finite_solvableClasses (h : ℕ) : (solvableClasses h).Finite := by
  apply (finite_groups_of_order h).subset
  rintro q ⟨G,⟨hc,_⟩,rfl⟩
  exact ⟨G,hc,rfl⟩

instance instFiniteSolvableClasses (h : ℕ) : Finite (solvableClasses h) :=
  (finite_solvableClasses h).to_subtype

/-- One actual finite group for each solvable isomorphism class of order h. -/
noncomputable def solvableRep {h : ℕ} (q : solvableClasses h) : FiniteGrp.{0} :=
  q.property.choose

theorem solvableRep_spec {h : ℕ} (q : solvableClasses h) :
    (Nat.card (solvableRep q) = h ∧ Group.IsSolvable (solvableRep q)) ∧
      classOf (solvableRep q) = q.val := q.property.choose_spec

theorem class_eq_iff {J L : FiniteGrp.{0}} :
    classOf J = classOf L ↔ Nonempty (J ≃* L) := by
  constructor
  · intro h
    obtain ⟨e⟩ := (Quotient.exact h : Nonempty (J ≅ L))
    exact mulEquiv_of_finiteGrp_iso e
  · rintro ⟨e⟩
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv e)

theorem replace_kernel {P : Type} [Group P] (X J : FiniteGrp.{0}) (π : X →* P) :
    classOf J = classOf (FiniteGrp.of π.ker) ↔ Nonempty (J ≃* π.ker) :=
  class_eq_iff (J:=J) (L:=FiniteGrp.of π.ker)

theorem extensionsOf_congr {J L : FiniteGrp.{0}} (h : classOf J = classOf L) (p : ℕ) :
    extensionsOf J p = extensionsOf L p := by
  obtain ⟨e⟩ := class_eq_iff.mp h
  ext q
  constructor
  · rintro ⟨X, ⟨π, hp, ⟨g⟩⟩, rfl⟩
    exact ⟨X,⟨π,hp,⟨e.symm.trans g⟩⟩,rfl⟩
  · rintro ⟨X, ⟨π, hp, ⟨g⟩⟩, rfl⟩
    exact ⟨X,⟨π,hp,⟨e.trans g⟩⟩,rfl⟩

theorem kernel_card_mul {p : ℕ} (X : FiniteGrp.{0})
    (π : X →* Multiplicative (ZMod p)) (hsurj : Function.Surjective π) :
    Nat.card π.ker * p = Nat.card X := by
  have e : π.range ≃ Multiplicative (ZMod p) := Equiv.ofBijective (fun z => z.val)
    ⟨Subtype.val_injective, fun y => ⟨⟨y, hsurj y⟩, rfl⟩⟩
  have he : Nat.card π.range = p :=
    (Nat.card_congr e).trans (Nat.card_zmod p)
  simpa only [Subgroup.index_ker, he] using π.ker.card_mul_index

/-- Sends a group with a prime cyclic quotient to the correct finite union
bucket, without fixing an enumeration or presentation of the kernel. -/
theorem mem_extension_union {p h : ℕ} (X : FiniteGrp.{0})
    (π : X →* Multiplicative (ZMod p)) (hsurj : Function.Surjective π)
    (hcard : Nat.card π.ker = h) (hsol : Group.IsSolvable π.ker) :
    classOf X ∈ ⋃ q : solvableClasses h, extensionsOf (solvableRep q) p := by
  let Y := FiniteGrp.of π.ker
  let q : solvableClasses h := ⟨classOf Y, Y, ⟨hcard,hsol⟩, rfl⟩
  apply Set.mem_iUnion.mpr
  refine ⟨q, X, ⟨π, hsurj, ?_⟩, rfl⟩
  exact (replace_kernel X (solvableRep q) π).mp (solvableRep_spec q).2

end Erdos1160Certificate.Upper

-- Source module RankCountStep
namespace Erdos1160Certificate.Upper
open OfficialCount

def rankClasses (p a d : ℕ) : Set IsoClass :=
  classOf '' {G : FiniteGrp.{0} |
    Nat.card G=p^a ∧ Nat.card (G ⧸ frattini G)=p^d}

theorem rankClasses_finite (p a d : ℕ) : (rankClasses p a d).Finite := by
  apply (finite_groups_of_order (p^a)).subset
  rintro _ ⟨X,⟨hc,_⟩,rfl⟩
  exact ⟨X,hc,rfl⟩

noncomputable def rankRep {p a d : ℕ} (c : rankClasses p a d) : FiniteGrp.{0} :=
  c.property.choose

theorem rankRep_spec {p a d : ℕ} (c : rankClasses p a d) :
    (Nat.card (rankRep c)=p^a ∧ Nat.card (rankRep c ⧸ frattini (rankRep c))=p^d) ∧
      classOf (rankRep c)=c.val := c.property.choose_spec

theorem centralFrattiniOver_finite (Q : FiniteGrp.{0}) (p : ℕ) :
    (centralFrattiniOver Q p).Finite := by
  apply (finite_groups_of_order (Nat.card Q*p)).subset
  rintro _ ⟨X,⟨π,hπ,hk,_,_⟩,rfl⟩
  have eq := π.ker.card_eq_card_quotient_mul_card_subgroup
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv
  exact ⟨X, (show Nat.card X = Nat.card Q * p from by rw [eq,hq,hk]), rfl⟩

theorem nontrivial_frattini_of_rank_lt {p a d : ℕ} (hp : p.Prime) (hd : d < a)
    (X : FiniteGrp.{0}) (hc : Nat.card X = p^a) (hq : Nat.card (X ⧸ frattini X) = p^d) :
    frattini X ≠ ⊥ := by
  intro h
  have e := (QuotientGroup.quotientMulEquivOfEq h).trans (QuotientGroup.quotientBot (G:=X))
  have eq := Nat.card_congr e.toEquiv
  rw [hc,hq] at eq
  exact hd.ne (Nat.pow_right_injective hp.two_le eq)

theorem rank_classes_cover {p a d : ℕ} (hp : p.Prime) (hd : d < a+1) :
    rankClasses p (a+1) d ⊆
      ⋃ q : rankClasses p a d, centralFrattiniOver (rankRep q) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  rintro _ ⟨X,⟨hX,hF⟩,rfl⟩
  have hn := nontrivial_frattini_of_rank_lt hp hd X hX hF
  obtain ⟨K,hkn,hKF,hKC,ck,cq⟩ := CentralKernel.inside_normal hX (frattini X) hn
  let _ : K.Normal := hkn
  let Y := FiniteGrp.of (X ⧸ K)
  have hy : Nat.card (Y ⧸ frattini Y) = p^d :=
    (Nat.card_congr (RankLift.frattini_quotient_congr K hKF).toEquiv).trans hF
  let q : rankClasses p a d := ⟨classOf Y,Y,⟨cq,hy⟩,rfl⟩
  obtain ⟨e⟩ := class_eq_iff.mp ((rankRep_spec q).2 : classOf (rankRep q)=classOf Y)
  let π : X →* rankRep q := e.symm.toMonoidHom.comp (QuotientGroup.mk' K)
  have hker : π.ker = K := by
    ext x
    change e.symm ((QuotientGroup.mk' K) x) = 1 ↔ _
    exact (map_eq_one_iff e.symm e.symm.injective).trans (QuotientGroup.eq_one_iff x)
  apply Set.mem_iUnion.mpr
  exact ⟨q,X,⟨π,e.symm.surjective.comp (QuotientGroup.mk'_surjective K),
    hker ▸ ck,hker ▸ hKC,hker ▸ hKF⟩,rfl⟩

theorem rank_count_step {p a d R : ℕ} (hp : p.Prime) (hd : d < a+1)
    (pres : ∀ G : FiniteGrp.{0}, Nat.card G = p^a →
      Nat.card (G ⧸ frattini G)=p^d → HasPresentation G d R) :
    (rankClasses p (a+1) d).ncard ≤ (rankClasses p a d).ncard * p^R := by
  classical
  let _ : Finite (rankClasses p a d) := (rankClasses_finite p a d).to_subtype
  let _ := Fintype.ofFinite (rankClasses p a d)
  let fibers (q : rankClasses p a d) := centralFrattiniOver (rankRep q) p
  calc
    _ ≤ (⋃ q, fibers q).ncard := Set.ncard_le_ncard (rank_classes_cover hp hd)
      (Set.finite_iUnion (fun q => centralFrattiniOver_finite (rankRep q) p))
    _ ≤ ∑ q, (fibers q).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _ : rankClasses p a d, p^R := Finset.sum_le_sum fun q _ =>
      central_presented_fiber hp (pres (rankRep q) (rankRep_spec q).1.1 (rankRep_spec q).1.2)
    _ = _ := by simp [← Nat.card_eq_fintype_card]

end Erdos1160Certificate.Upper

-- Source module RankPartition
namespace Erdos1160Certificate.Upper
open OfficialCount RankStrata

theorem rank_one_count {p : ℕ} [Fact p.Prime] (a : ℕ) :
    (rankClasses p a 1).ncard ≤ 1 := by
  apply (Set.ncard_le_one (rankClasses_finite _ _ _)).2
  rintro _ ⟨G,⟨cg,rg⟩,rfl⟩ _ ⟨H,⟨ch,rh⟩,rfl⟩
  let : IsCyclic G := rank_one_cyclic rg
  let : IsCyclic H := rank_one_cyclic rh
  exact Quotient.sound (finiteGrp_iso_of_mulEquiv (mulEquivOfCyclicCardEq (cg.trans ch.symm)))

theorem rank_full_count {p : ℕ} [Fact p.Prime] (a : ℕ) :
    (rankClasses p a a).ncard ≤ 1 := by
  apply (Set.ncard_le_one (rankClasses_finite _ _ _)).2
  rintro _ ⟨G,⟨cg,rg⟩,rfl⟩ _ ⟨H,⟨ch,rh⟩,rfl⟩
  obtain ⟨e⟩ := full_rank_model (G:=G) cg rg
  obtain ⟨f⟩ := full_rank_model (G:=H) ch rh
  exact Quotient.sound (finiteGrp_iso_of_mulEquiv (e.trans f.symm))

theorem all_classes_le_rank_sum {p a : ℕ} [Fact p.Prime] (ha : 0<a) :
    (classesOfOrder (p^a)).ncard ≤ ∑ d ∈ Finset.Icc 1 a, (rankClasses p a d).ncard := by
  classical
  let D := Finset.Icc 1 a
  let F (d : D) := rankClasses p a d.val
  have hs : classesOfOrder (p^a) ⊆ ⋃ d, F d := by
    rintro _ ⟨G,cg,rfl⟩
    obtain ⟨d,h1,h2,hq⟩ := exists_stratum (G:=G) cg ha
    exact Set.mem_iUnion.mpr ⟨⟨d,Finset.mem_Icc.mpr ⟨h1,h2⟩⟩,G,⟨cg,hq⟩,rfl⟩
  calc
    _ ≤ (⋃ d, F d).ncard := Set.ncard_le_ncard hs (Set.finite_iUnion fun _ => rankClasses_finite _ _ _)
    _ ≤ ∑ d : D, (F d).ncard := Set.ncard_iUnion_le_of_fintype F
    _ = _ := Finset.sum_coe_sort D (fun d => (rankClasses p a d).ncard)

end Erdos1160Certificate.Upper

-- Source module FrattiniAutomorphisms
namespace Erdos1160Certificate.FrattiniAutomorphisms

variable {P Q : Type*} [Group P] [Group Q] {d : ℕ}

/-- The image of a generating tuple modulo the Frattini subgroup still
controls every choice of lifts. -/
theorem lifts_generate [Finite P] (π : P →* Q) (hk : π.ker ≤ frattini P)
    (b : Fin d → Q) (gb : Subgroup.closure (Set.range b) = ⊤)
    (x : Fin d → P) (hx : ∀ i, π (x i) = b i) :
    Subgroup.closure (Set.range x) = ⊤ := by
  let K := Subgroup.closure (Set.range x)
  have im : π '' Set.range x = Set.range b := by
    ext y
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,(hx i).symm⟩
    · rintro ⟨i,rfl⟩; exact ⟨x i,⟨i,rfl⟩,hx i⟩
  have hmap : K.map π = ⊤ := by rw [← gb, ← im, ← MonoidHom.map_closure]
  have hker : K ⊔ π.ker = ⊤ := by rw [← Subgroup.comap_map_eq, hmap, Subgroup.comap_top]
  apply frattini_nongenerating
  exact top_unique (calc ⊤ = K ⊔ π.ker := hker.symm
                         _ ≤ K ⊔ frattini P := sup_le_sup_left hk K)

/-- Group of automorphisms acting trivially after projection. -/
def kernelAut (π : P →* Q) : Subgroup (MulAut P) where
  carrier := {a | ∀ x, π (a x) = π x}
  one_mem' _ := rfl
  mul_mem' ha hb x := (ha _).trans (hb x)
  inv_mem' {a} ha x := by simpa only [MulAut.inv_apply, MulEquiv.apply_symm_apply] using (ha (a.symm x)).symm

def Lifts (π : P →* Q) (b : Fin d → Q) := (i : Fin d) → {x : P // π x = b i}

instance (π : P →* Q) (b : Fin d → Q) : MulAction (kernelAut π) (Lifts π b) where
  smul a f i := ⟨a.val (f i).val, (a.property _).trans (f i).property⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem trivial_stabilizer [Finite P] (π : P →* Q) (hk : π.ker ≤ frattini P)
    (b : Fin d → Q) (gb : Subgroup.closure (Set.range b) = ⊤)
    (f : Lifts π b) : MulAction.stabilizer (kernelAut π) f = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro a ha
  have hfix := MulAction.mem_stabilizer_iff.mp ha
  let x : Fin d → P := fun i => (f i).val
  have heq : a.val.toMonoidHom = MonoidHom.id P := by
    apply MonoidHom.eq_of_eqOn_dense (lifts_generate π hk b gb x (fun i => (f i).property))
    rintro _ ⟨i,rfl⟩
    exact congrArg (fun g : Lifts π b => (g i).val) hfix
  apply Subtype.ext
  exact MulEquiv.ext fun z => DFunLike.congr_fun heq z

/-- A nonempty fiber is a translated copy of the kernel. -/
def fiberEquiv (π : P →* Q) (y : Q) (x : P) (h : π x = y) :
    {z : P // π z = y} ≃ π.ker where
  toFun z := ⟨z.val*x⁻¹, by change π (z.val*x⁻¹)=1; simp [z.property, h]⟩
  invFun k := ⟨k.val*x, by rw [map_mul, k.property, one_mul, h]⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)

theorem kernelAut_card_dvd [Finite P] (π : P →* Q) (surj : Function.Surjective π)
    (hk : π.ker ≤ frattini P)
    (b : Fin d → Q) (gb : Subgroup.closure (Set.range b) = ⊤) :
    Nat.card (kernelAut π) ∣ Nat.card π.ker ^ d := by
  classical
  have hfree := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd (trivial_stabilizer π hk b gb))
  have htotal : Nat.card (Lifts π b) = Nat.card π.ker ^ d := by
    unfold Lifts
    calc
      _ = Nat.card (Fin d → π.ker) := Nat.card_congr (Equiv.piCongrRight fun i =>
        fiberEquiv π (b i) (surj (b i)).choose (surj (b i)).choose_spec)
      _ = _ := by simp only [Nat.card_fun, Nat.card_fin]
  rw [htotal, Nat.card_prod] at hfree
  exact Dvd.intro_left _ hfree.symm

/-- Natural action on the characteristic quotient. -/
def onQuot (K : Subgroup P) [K.Characteristic] : MulAut P →* MulAut (P ⧸ K) where
  toFun a := QuotientGroup.congr K K a (Subgroup.characteristic_iff_map_eq.mp inferInstance a)
  map_one' := by
    ext x
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  map_mul' a b := by
    ext x
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    rfl

theorem ker_onQuot (K : Subgroup P) [K.Characteristic] :
    (onQuot K).ker = kernelAut (QuotientGroup.mk' K) := by
  ext a
  constructor
  · intro ha x
    have he : onQuot K a = 1 := ha
    exact DFunLike.congr_fun he (QuotientGroup.mk x)
  · intro h
    change onQuot K a = 1
    ext x
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    exact h u

/-- General Hall bound: the prime-to-kernel contribution can come only
from the quotient automorphisms. -/
theorem automorphism_card_dvd [Finite P] (K : Subgroup P) [K.Characteristic]
    (hk : K ≤ frattini P)
    (b : Fin d → P ⧸ K) (gb : Subgroup.closure (Set.range b) = ⊤) :
    Nat.card (MulAut P) ∣ (Nat.card K)^d * Nat.card (MulAut (P ⧸ K)) := by
  let θ := onQuot K
  have hker : Nat.card θ.ker ∣ (Nat.card K)^d := by
    change Nat.card (onQuot K).ker ∣ _
    rw [ker_onQuot]
    have h := kernelAut_card_dvd (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
      (by rwa [QuotientGroup.ker_mk']) b gb
    simpa only [QuotientGroup.ker_mk'] using h
  have hr := θ.range.card_subgroup_dvd_card
  have eq := θ.ker.card_mul_index
  rw [Subgroup.index_ker] at eq
  rw [← eq]
  exact Nat.mul_dvd_mul hker hr

end Erdos1160Certificate.FrattiniAutomorphisms

-- Source module GLValuation
namespace Erdos1160Certificate.Upper

open Finset

noncomputable def glOrder (q d : ℕ) := Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod q))

theorem gl_order_product (q d : ℕ) [Fact q.Prime] :
    glOrder q d = ∏ i : Fin d, (q^d - q^i.val) := by
  simpa [glOrder, ZMod.card] using Matrix.card_GL_field (𝔽 := ZMod q) d

theorem gl_order_zero (q : ℕ) [Fact q.Prime] : glOrder q 0 = 1 := by
  simp [gl_order_product]

theorem gl_order_next (q d : ℕ) [Fact q.Prime] :
    glOrder q (d+1) = (q^(d+1)-1) * (glOrder q d * q^d) := by
  rw [gl_order_product, Fin.prod_univ_succ, gl_order_product]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ]
  congr 1
  simp_rw [pow_succ, ← Nat.sub_mul]
  simp [Finset.prod_mul_distrib]

theorem gl_valuation_next (q d p : ℕ) [hq : Fact q.Prime] :
    (glOrder q (d+1)).factorization p =
      (q^(d+1)-1).factorization p + (glOrder q d).factorization p + (q^d).factorization p := by
  have h1 : q^(d+1)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hq.out.one_lt (Nat.succ_ne_zero d))
  have h2 : glOrder q d ≠ 0 := by unfold glOrder; exact Nat.card_pos.ne'
  have h3 : q^d ≠ 0 := pow_ne_zero _ hq.out.ne_zero
  rw [gl_order_next, Nat.factorization_mul h1 (mul_ne_zero h2 h3), Nat.factorization_mul h2 h3]
  simp only [Finsupp.add_apply, Nat.add_assoc]

theorem gl_valuation_distinct (p q d : ℕ) [hq : Fact q.Prime] (hne : p ≠ q) :
    (glOrder q d).factorization p = ∑ i ∈ range d, (q^(i+1)-1).factorization p := by
  induction d with
  | zero => simp [gl_order_zero]
  | succ d ih =>
    rw [gl_valuation_next, Finset.sum_range_succ, ih, hq.out.factorization_pow]
    simp [hne.symm, Nat.add_comm]

theorem gl_valuation_same (q d : ℕ) [hq : Fact q.Prime] :
    (glOrder q d).factorization q = d*(d-1)/2 := by
  rw [← Finset.sum_range_id]
  induction d with
  | zero => simp [gl_order_zero]
  | succ d ih =>
    have hpow : q ∣ q^(d+1) := dvd_pow_self q (Nat.succ_ne_zero d)
    have hnot : ¬ q ∣ q^(d+1)-1 := by
      rw [Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hq.out.pos) hpow]
      exact hq.out.not_dvd_one
    rw [gl_valuation_next, Nat.factorization_eq_zero_of_not_dvd hnot,
      hq.out.factorization_pow, Finsupp.single_eq_same, zero_add, ih, Finset.sum_range_succ]

end Erdos1160Certificate.Upper

-- Source module AutValuation
namespace Erdos1160Certificate.Upper

/-- The order of this block upper triangular subgroup divides the order of the full matrix group.
The recurrence proof also works at dimension zero. -/
theorem gl_block_order_dvd (q : ℕ) [Fact q.Prime] {d a : ℕ} (hda : d ≤ a) :
    glOrder q d * q^(d*(a-d)) ∣ glOrder q a := by
  induction a, hda using Nat.le_induction with
  | base => simp
  | succ a hda ih =>
    have hadd : a+1-d = (a-d)+1 := by omega
    rw [hadd, Nat.mul_add, Nat.mul_one, pow_add, ← Nat.mul_assoc, gl_order_next]
    exact (Nat.mul_dvd_mul ih (Nat.pow_dvd_pow q hda)).trans (dvd_mul_left _ _)

theorem gl_order_dvd_of_le (q : ℕ) [Fact q.Prime] {d a : ℕ} (hda : d ≤ a) :
    glOrder q d ∣ glOrder q a :=
  (dvd_mul_right _ _).trans (gl_block_order_dvd q hda)

theorem gl_valuation_mono (q p : ℕ) [Fact q.Prime] :
    Monotone (fun d => (glOrder q d).factorization p) := by
  intro d a h
  exact (Nat.factorization_le_iff_dvd (show glOrder q d ≠ 0 from Nat.card_pos.ne')
    (show glOrder q a ≠ 0 from Nat.card_pos.ne')).2 (gl_order_dvd_of_le q h) p

/-- The generator-lift divisibility suffices to bound the entire automorphism order by divisibility,
including its defining-prime part, by GL in the full logarithmic order dimension. -/
theorem aut_dvd_gl_full (P : Type*) [Group P] (q : ℕ) [Fact q.Prime] {d a : ℕ}
    (hda : d ≤ a) (h : Nat.card (MulAut P) ∣ glOrder q d * q^(d*(a-d))) :
    Nat.card (MulAut P) ∣ glOrder q a := h.trans (gl_block_order_dvd q hda)

theorem aut_valuation_of_generator_lifts (P : Type*) [Group P] [Finite P]
    (q p : ℕ) [Fact q.Prime] {d a : ℕ} (hda : d ≤ a)
    (h : Nat.card (MulAut P) ∣ glOrder q d * q^(d*(a-d))) :
    (Nat.card (MulAut P)).factorization p ≤
      if p = q then a*(a-1)/2 else ∑ i ∈ Finset.range a, (q^(i+1)-1).factorization p := by
  have hle := (Nat.factorization_le_iff_dvd
    (show Nat.card (MulAut P) ≠ 0 from Nat.card_pos.ne')
    (show glOrder q a ≠ 0 from Nat.card_pos.ne')).2 (aut_dvd_gl_full P q hda h) p
  split_ifs with he
  · subst p
    rwa [gl_valuation_same] at hle
  · rwa [gl_valuation_distinct _ _ _ he] at hle

end Erdos1160Certificate.Upper

-- Source module PGroupAutomorphism
namespace Erdos1160Certificate.Upper

def coordinateUnit (p d : ℕ) (i : Fin d) : Multiplicative (Fin d → ZMod p) :=
  Multiplicative.ofAdd (Pi.single i 1)

theorem coordinateUnits_generate (p d : ℕ) [Fact p.Prime] :
    Subgroup.closure (Set.range (coordinateUnit p d)) = ⊤ := by
  classical
  apply top_unique
  intro x _
  have repr : x = ∏ i : Fin d, (coordinateUnit p d i)^(x.toAdd i).val := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    funext j
    rw [Finset.sum_apply]
    simp only [toAdd_pow, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · simp [coordinateUnit]
    · intro i _ h
      simp [coordinateUnit, Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  rw [repr]
  apply Subgroup.prod_mem
  intro i _
  apply Subgroup.pow_mem
  apply Subgroup.subset_closure
  exact Set.mem_range_self i

theorem pgroup_aut_aux {p a d : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = p^a)
    (e : (P ⧸ frattini P) ≃* Multiplicative (Fin d → ZMod p))
    (cq : Nat.card (P ⧸ frattini P) = p^d)
    (au : Nat.card (MulAut (P ⧸ frattini P)) = ∏ i : Fin d, (p^d-p^i.val)) :
    Nat.card (MulAut P) ∣ glOrder p a := by
  have pg : IsPGroup p P := IsPGroup.of_card hP
  obtain ⟨c, hc⟩ := (pg.to_subgroup (frattini P)).exists_card_eq
  have size := (frattini P).card_eq_card_quotient_mul_card_subgroup
  rw [hP,cq,hc,← pow_add] at size
  have hd : a=d+c := Nat.pow_right_injective (Fact.out : p.Prime).two_le size
  let f := e.symm.toMonoidHom
  let b := f ∘ coordinateUnit p d
  have gen : Subgroup.closure (Set.range b) = ⊤ := by
    change Subgroup.closure (Set.range (f ∘ coordinateUnit p d)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, coordinateUnits_generate, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr e.symm.surjective
  have hu := FrattiniAutomorphisms.automorphism_card_dvd (frattini P) le_rfl b gen
  rw [hc, au, ← gl_order_product, ← pow_mul, Nat.mul_comm c d, Nat.mul_comm] at hu
  apply aut_dvd_gl_full P p (d := d) (a := a) (by omega)
  simpa only [show a-d=c by omega] using hu

/-- The full automorphism group of a finite group of prime-power order
has order dividing that of the general linear group in the order exponent. -/
theorem pgroup_aut_card_dvd_gl {p a : ℕ} [Fact p.Prime] (P : Type*) [Group P] [Finite P]
    (hP : Nat.card P = p^a) : Nat.card (MulAut P) ∣ glOrder p a := by
  obtain ⟨d, ⟨e⟩, cq, au⟩ := FrattiniLinear.frattini_structure (IsPGroup.of_card hP)
  exact pgroup_aut_aux hP e cq au

theorem pgroup_aut_valuation_le {q a : ℕ} [Fact q.Prime] (P : Type*) [Group P] [Finite P]
    (hP : Nat.card P = q^a) (p : ℕ) :
    (Nat.card (MulAut P)).factorization p ≤
      if p = q then a*(a-1)/2 else ∑ i ∈ Finset.range a, (q^(i+1)-1).factorization p := by
  have h := (Nat.factorization_le_iff_dvd (show Nat.card (MulAut P) ≠ 0 from Nat.card_pos.ne')
    (show glOrder q a ≠ 0 from Nat.card_pos.ne')).2 (pgroup_aut_card_dvd_gl P hP) p
  split_ifs with hp
  · subst p
    rwa [gl_valuation_same] at h
  · rwa [gl_valuation_distinct _ _ _ hp] at h

end Erdos1160Certificate.Upper

-- Source module TriangularSlots
namespace Erdos1160Certificate

abbrev TriSlot (d : ℕ) := {p : Fin d × Fin d // p.1 ≤ p.2}

/-- Sorting unordered pairs counts each diagonal entry once. -/
theorem card_triSlot (d : ℕ) : Fintype.card (TriSlot d) = d*(d+1)/2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin d)), Sym2.card,
      Fintype.card_fin, Nat.choose_two_right]
  simp [Nat.mul_comm]

/-- Partition the triangular coefficients into basis slots and free slots. -/
noncomputable def triangularSlotEquiv (d r s : ℕ) (h : r+s=d*(d+1)/2) :
    (Fin r ⊕ Fin s) ≃ TriSlot d :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_sum, Fintype.card_fin, card_triSlot] using h)

end Erdos1160Certificate

-- Source module SquareRecovery
namespace Erdos1160Certificate.SquareRecovery

/-- Vectors over F₂, represented by their coordinate functions. -/
abbrev Vec (n : Nat) := Fin n → Bool

def plus {n : Nat} (x y : Vec n) : Vec n := fun t => x t ^^ y t

def basis {d : Nat} (i : Fin d) : Vec d := fun u => decide (u = i)

def xorSum {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | a :: as => f a ^^ xorSum f as

private theorem shuffle (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem sum_plus {α : Type} (xs : List α) (f g : α → Bool) :
    xorSum (fun a => f a ^^ g a) xs = (xorSum f xs ^^ xorSum g xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [xorSum, ih] using (shuffle (f x) (g x) (xorSum f xs) (xorSum g xs))

private theorem sum_if_eq {α : Type} [DecidableEq α] (xs : List α)
    (x : α) (f : α → Bool) (h : xs.Nodup) :
    xorSum (fun u => if u = x then f u else false) xs =
      if x ∈ xs then f x else false := by
  induction xs with
  | nil => simp [xorSum]
  | cons a xs ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp h
    by_cases he : a = x
    · subst a
      simp only [xorSum, ih hs, if_neg ha, Bool.xor_false, List.mem_cons, true_or, if_true]
    · simp only [xorSum, ih hs, if_neg he, Bool.false_xor, List.mem_cons, Ne.symm he, false_or]

def gate (b v : Bool) : Bool := if b then v else false

def pairing {d r : Nat} (c : Fin d → Fin d → Vec r) (x y : Vec d) : Vec r :=
  fun s => xorSum (fun i => gate (x i)
    (xorSum (fun j => gate (y j) (if i ≤ j then c i j s else false))
      (List.finRange d))) (List.finRange d)

theorem pairing_basis {d r : Nat} (c : Fin d → Fin d → Vec r) (i j : Fin d) :
    pairing c (basis i) (basis j) = (fun s => if i ≤ j then c i j s else false) := by
  funext s
  simp only [pairing, gate, basis, decide_eq_true_eq]
  rw [sum_if_eq _ _ _ (List.nodup_finRange _)]
  simp only [List.mem_finRange, if_true]
  rw [sum_if_eq _ _ _ (List.nodup_finRange _)]
  simp

private theorem gate_left (a b v : Bool) :
    gate (a ^^ b) v = (gate a v ^^ gate b v) := by
  cases a <;> cases b <;> cases v <;> decide

private theorem gate_right (a v w : Bool) :
    gate a (v ^^ w) = (gate a v ^^ gate a w) := by
  cases a <;> cases v <;> cases w <;> decide

theorem pairing_left {d r : Nat} (c : Fin d → Fin d → Vec r) (x y z : Vec d) :
    pairing c (plus x y) z = plus (pairing c x z) (pairing c y z) := by
  funext s
  simp only [pairing, plus, gate_left, sum_plus]

theorem pairing_right {d r : Nat} (c : Fin d → Fin d → Vec r) (x y z : Vec d) :
    pairing c x (plus y z) = plus (pairing c x y) (pairing c x z) := by
  funext s
  simp only [pairing, plus, gate_left, sum_plus, gate_right]

/-- The central coordinate of the square of any lift of x. -/
def squareMap {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) : Vec r :=
  pairing c x x

def mul {d r : Nat} (c : Fin d → Fin d → Vec r)
    (g h : Vec d × Vec r) : Vec d × Vec r :=
  (plus g.1 h.1, plus (plus g.2 h.2) (pairing c g.1 h.1))

theorem lift_square {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) (w : Vec r) :
    mul c (x,w) (x,w) = (fun _ => false, squareMap c x) := by
  apply Prod.ext
  · funext s; simp [mul, plus]
  · funext s; simp [mul, plus, squareMap]

theorem diagonal {d r : Nat} (c : Fin d → Fin d → Vec r) (i : Fin d) :
    squareMap c (basis i) = c i i := by
  funext s
  simp [squareMap, pairing_basis]

theorem offDiagonal {d r : Nat} (c : Fin d → Fin d → Vec r)
    (i j : Fin d) (h : i < j) :
    plus (plus (squareMap c (plus (basis i) (basis j))) (squareMap c (basis i)))
      (squareMap c (basis j)) = c i j := by
  funext s
  have hij : i ≤ j := Fin.le_of_lt h
  have hji : ¬j ≤ i := by omega
  simp only [squareMap, pairing_left, pairing_right, pairing_basis, plus,
    Fin.le_refl, hij, hji, if_true, if_false]
  cases c i i s <;> cases c i j s <;> cases c j j s <;> rfl

/-- Equality of square maps determines every used coefficient. -/
theorem coefficients_of_square {d r : Nat} {c c' : Fin d → Fin d → Vec r}
    (h : squareMap c = squareMap c') {i j : Fin d} (hij : i ≤ j) :
    c i j = c' i j := by
  by_cases he : i = j
  · subst j
    rw [← diagonal c i, ← diagonal c' i, h]
  · have lt : i < j := by omega
    rw [← offDiagonal c i j lt, ← offDiagonal c' i j lt, h]

end Erdos1160Certificate.SquareRecovery

-- Source module NormalizedOrbit
namespace Erdos1160Certificate.SquareRecovery

def zeroVec (r : Nat) : Vec r := fun _ => false

def Additive {r s : Nat} (B : Vec r → Vec s) : Prop :=
  ∀ x y, B (plus x y) = plus (B x) (B y)

theorem zero_of_additive {r s : Nat} {B : Vec r → Vec s} (h : Additive B) :
    B (zeroVec r) = zeroVec s := by
  have hx := h (zeroVec r) (zeroVec r)
  change B (zeroVec r) = _ at hx
  funext i
  simpa [plus, zeroVec] using congrFun hx i

/-- Keep the specified coordinates. -/
def mask {r : Nat} (xs : List (Fin r)) (x : Vec r) : Vec r :=
  fun i => if i ∈ xs then x i else false

theorem mask_cons {r : Nat} {xs : List (Fin r)} {i : Fin r}
    (h : i ∉ xs) (x : Vec r) : mask (i::xs) x =
      plus (if x i then basis i else zeroVec r) (mask xs x) := by
  funext j
  by_cases e : j = i
  · subst j
    cases hx : x i <;> simp [mask, plus, basis, zeroVec, hx, h]
  · cases x i <;> simp [mask, plus, basis, zeroVec, e]

theorem additive_eq_of_basis {r s : Nat} {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h : ∀ i, B (basis i) = B' (basis i)) : B = B' := by
  have agree (xs : List (Fin r)) (hx : xs.Nodup) (x : Vec r) :
      B (mask xs x) = B' (mask xs x) := by
    induction xs with
    | nil =>
      change B (zeroVec r) = B' (zeroVec r)
      rw [zero_of_additive hb, zero_of_additive hb']
    | cons i xs ih =>
      obtain ⟨hi, ht⟩ := List.nodup_cons.mp hx
      rw [mask_cons hi, hb, hb', ih ht]
      cases x i <;> simp [h, zero_of_additive hb, zero_of_additive hb']
  funext x
  have hm : mask (List.finRange r) x = x := by
    funext i; simp [mask]
  simpa only [hm] using agree (List.finRange r) (List.nodup_finRange r) x

/-- Probe a square map on the diagonal, or polarize it off the diagonal. -/
def probe {d r : Nat} (q : Vec d → Vec r) (i j : Fin d) : Vec r :=
  if i = j then q (basis i)
  else plus (plus (q (plus (basis i) (basis j))) (q (basis i))) (q (basis j))

theorem probe_square {d r : Nat} (c : Fin d → Fin d → Vec r) {i j : Fin d} (h : i ≤ j) :
    probe (squareMap c) i j = c i j := by
  by_cases e : i = j
  · subst j; simpa [probe] using diagonal c i
  · simpa [probe, e] using offDiagonal c i j (by omega)

theorem probe_comp {d r s : Nat} (q : Vec d → Vec r) {B : Vec r → Vec s}
    (h : Additive B) (i j : Fin d) : probe (B ∘ q) i j = B (probe q i j) := by
  by_cases e : i = j
  · simp [probe, e]
  · simp only [probe, if_neg e, Function.comp_apply]
    rw [h, h]

/-- The chosen slots have the fixed, ordered standard-basis coefficients. -/
def Normalized {d r : Nat} (slot : Fin r → Fin d × Fin d)
    (c : Fin d → Fin d → Vec r) : Prop :=
  ∀ z, c (slot z).1 (slot z).2 = basis z

/-- Both maps go FROM their normalized square data TO the same representative.
The common quotient change A identifies the two transported square maps.
No invertibility assumption on A is needed for this uniqueness lemma. -/
theorem target_change_unique {d r e s : Nat}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    {c c' : Fin d → Fin d → Vec r}
    (hc : Normalized slot c) (hc' : Normalized slot c')
    (A : Vec d → Vec e) (q : Vec e → Vec s) {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h1 : ∀ x, B (squareMap c x) = q (A x))
    (h2 : ∀ x, B' (squareMap c' x) = q (A x)) : B = B' := by
  have heq : B ∘ squareMap c = B' ∘ squareMap c' :=
    funext fun x => (h1 x).trans (h2 x).symm
  apply additive_eq_of_basis hb hb'
  intro z
  have h := congrArg (fun u => probe u (slot z).1 (slot z).2) heq
  simpa only [probe_comp _ hb, probe_comp _ hb', probe_square _ (hs z), hc z, hc' z] using h

/-- Injectivity of either common target change yields equality of all entries
on and above the diagonal. Lower-triangle entries are unused by the form. -/
theorem normalized_coefficients_unique {d r e s : Nat}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    {c c' : Fin d → Fin d → Vec r}
    (hc : Normalized slot c) (hc' : Normalized slot c')
    (A : Vec d → Vec e) (q : Vec e → Vec s) {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h1 : ∀ x, B (squareMap c x) = q (A x))
    (h2 : ∀ x, B' (squareMap c' x) = q (A x))
    (inj : ∀ x y, B x = B y → x = y) (i j : Fin d) (hij : i ≤ j) :
    c i j = c' i j := by
  have eqB := target_change_unique hs hc hc' A q hb hb' h1 h2
  subst B'
  apply coefficients_of_square _ hij
  exact funext fun x => inj _ _ ((h1 x).trans (h2 x).symm)

end Erdos1160Certificate.SquareRecovery

-- Source module BinaryGroup
namespace Erdos1160

/-- A bilinear map between binary vector spaces in bit-vector coordinates. -/
structure BinaryForm (d r : Nat) where
  eval : BitVec d → BitVec d → BitVec r
  left_add : ∀ x y z, eval (x ^^^ y) z = eval x z ^^^ eval y z
  right_add : ∀ x y z, eval x (y ^^^ z) = eval x y ^^^ eval x z

namespace BinaryForm
variable {d r : Nat} (B : BinaryForm d r)
abbrev Carrier (d r : Nat) := BitVec d × BitVec r

@[simp] theorem left_zero (z : BitVec d) : B.eval (0#d) z = 0 := by
  simpa using B.left_add 0 0 z
@[simp] theorem right_zero (x : BitVec d) : B.eval x (0#d) = 0 := by
  simpa using B.right_add x 0 0

def mul (a b : Carrier d r) : Carrier d r :=
  (a.1 ^^^ b.1, (a.2 ^^^ b.2) ^^^ B.eval a.1 b.1)

def inv (a : Carrier d r) : Carrier d r := (a.1, a.2 ^^^ B.eval a.1 a.1)

theorem mul_assoc (a b c : Carrier d r) :
    B.mul (B.mul a b) c = B.mul a (B.mul b c) := by
  apply Prod.ext
  · exact BitVec.xor_assoc _ _ _
  · simp only [mul, B.left_add, B.right_add]
    ac_rfl

@[simp] theorem one_mul (a : Carrier d r) : B.mul (0,0) a = a := by
  simp [mul]
@[simp] theorem mul_one (a : Carrier d r) : B.mul a (0,0) = a := by
  simp [mul]
@[simp] theorem inv_mul (a : Carrier d r) : B.mul (B.inv a) a = (0,0) := by
  apply Prod.ext
  · exact BitVec.xor_self
  · change ((a.2 ^^^ B.eval a.1 a.1) ^^^ a.2) ^^^ B.eval a.1 a.1 = 0
    calc
      _ = (a.2 ^^^ a.2) ^^^ (B.eval a.1 a.1 ^^^ B.eval a.1 a.1) := by ac_rfl
      _ = 0 := by simp
@[simp] theorem mul_inv (a : Carrier d r) : B.mul a (B.inv a) = (0,0) := by
  simp [inv,mul,← BitVec.xor_assoc]
theorem square (a : Carrier d r) : B.mul a a = (0,B.eval a.1 a.1) := by
  simp [mul]
theorem central (w : BitVec r) (a : Carrier d r) :
    B.mul (0,w) a = B.mul a (0,w) := by simp [mul,BitVec.xor_comm]

/-- Closure of the identity under right multiplication by a square. -/
inductive SquareProduct : Carrier d r → Prop
  | one : SquareProduct (0,0)
  | step {x} (hx : SquareProduct x) (y : Carrier d r) :
      SquareProduct (B.mul x (B.mul y y))

theorem squareProduct_fst {x : Carrier d r} (hx : B.SquareProduct x) : x.1 = 0 := by
  induction hx with
  | one => rfl
  | step hx y ih => simp [mul,ih]

/-- Every multiplicative identity-preserving map transports products of squares. -/
theorem map_squareProduct {d' r' : Nat} (C : BinaryForm d' r')
    (f : Carrier d r → Carrier d' r') (hf1 : f (0,0) = (0,0))
    (hfm : ∀ a b, f (B.mul a b) = C.mul (f a) (f b))
    {x : Carrier d r} (hx : B.SquareProduct x) : C.SquareProduct (f x) := by
  induction hx with
  | one => rw [hf1]; exact .one
  | step hx y ih => rw [hfm,hfm]; exact .step ih (f y)

end BinaryForm
end Erdos1160

-- Source module BinaryIso
namespace Erdos1160.BinaryForm
variable {d r e s : Nat} {B : BinaryForm d r} {C : BinaryForm e s}

structure ProductMap (B : BinaryForm d r) (C : BinaryForm e s) where
  toFun : Carrier d r → Carrier e s
  one : toFun (0,0) = (0,0)
  mul : ∀ a b, toFun (B.mul a b) = C.mul (toFun a) (toFun b)

namespace ProductMap
variable (f : ProductMap B C)
def base (x : BitVec d) : BitVec e := (f.toFun (x,0)).1
def fiber (w : BitVec r) : BitVec s := (f.toFun (0,w)).2

theorem on_fiber (h : ∀ w, B.SquareProduct (0,w)) (w : BitVec r) :
    f.toFun (0,w) = (0,f.fiber w) := by
  apply Prod.ext
  · exact C.squareProduct_fst (B.map_squareProduct C f.toFun f.one f.mul (h w))
  · rfl

theorem first_coord (h : ∀ w, B.SquareProduct (0,w)) (x : BitVec d) (w : BitVec r) :
    (f.toFun (x,w)).1 = f.base x := by
  have split : B.mul (x,0) (0,w) = (x,w) := by simp [BinaryForm.mul]
  rw [← split,f.mul,f.on_fiber h]
  simp [BinaryForm.mul,base]

theorem base_add (h : ∀ w, B.SquareProduct (0,w)) (x y : BitVec d) :
    f.base (x ^^^ y) = f.base x ^^^ f.base y := by
  have eq := congrArg Prod.fst (f.mul (x,0) (y,0))
  simpa only [BinaryForm.mul, BitVec.zero_xor, f.first_coord h] using eq

theorem fiber_add (h : ∀ w, B.SquareProduct (0,w)) (u v : BitVec r) :
    f.fiber (u ^^^ v) = f.fiber u ^^^ f.fiber v := by
  have eq := congrArg Prod.snd (f.mul (0,u) (0,v))
  rw [f.on_fiber h u, f.on_fiber h v] at eq
  simpa [BinaryForm.mul,fiber] using eq

theorem square_relation (x : BitVec d) :
    f.fiber (B.eval x x) = C.eval (f.base x) (f.base x) := by
  have eq := congrArg Prod.snd (f.mul (x,0) (x,0))
  simpa only [B.square,C.square,base,fiber] using eq

theorem base_leftInverse (g : ProductMap C B)
    (hg : ∀ w, C.SquareProduct (0,w)) (hi : ∀ z, g.toFun (f.toFun z) = z)
    (x : BitVec d) : g.base (f.base x) = x := by
  have eq := congrArg Prod.fst (hi (x,0))
  exact (g.first_coord hg (f.toFun (x,0)).1 (f.toFun (x,0)).2).symm.trans eq

theorem fiber_leftInverse (g : ProductMap C B)
    (hb : ∀ w, B.SquareProduct (0,w)) (hi : ∀ z, g.toFun (f.toFun z) = z)
    (w : BitVec r) : g.fiber (f.fiber w) = w := by
  have eq := congrArg Prod.snd (hi (0,w))
  rw [f.on_fiber hb] at eq
  exact eq

end ProductMap
end Erdos1160.BinaryForm

-- Source module TriangularForm
namespace Erdos1160Certificate.TriangularForm

open Erdos1160 SquareRecovery

def unpack {n : Nat} (w : BitVec n) : Vec n := fun i => w.getLsbD i.val

def pack {n : Nat} (v : Vec n) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn v)).cast List.length_ofFn

@[simp] theorem unpack_pack {n : Nat} (v : Vec n) : unpack (pack v) = v := by
  funext i
  have hi : i.val < (List.ofFn v).length := by simp
  simp only [unpack, pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]

@[simp] theorem pack_unpack {n : Nat} (w : BitVec n) : pack (unpack w) = w := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  exact congrFun (unpack_pack (unpack w)) ⟨i,hi⟩

@[simp] theorem unpack_xor {n : Nat} (x y : BitVec n) :
    unpack (x ^^^ y) = plus (unpack x) (unpack y) := by
  funext i; simp [unpack, plus]

@[simp] theorem pack_plus {n : Nat} (v w : Vec n) :
    pack (plus v w) = pack v ^^^ pack w := by
  rw [← pack_unpack (pack v ^^^ pack w)]
  simp only [unpack_xor, unpack_pack]

/-- The coefficient construction realizes the bilinear form used in the
twisted group product, with the triangular convention on i and j. -/
def form {d r : Nat} (c : Fin d → Fin d → Vec r) : BinaryForm d r where
  eval x y := pack (pairing c (unpack x) (unpack y))
  left_add x y z := by simp [pairing_left]
  right_add x y z := by simp [pairing_right]

theorem square_eval {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) :
    (form c).eval (pack x) (pack x) = pack (squareMap c x) := by
  simp [form, squareMap]

theorem recover_coefficient {d r : Nat} {c c' : Fin d → Fin d → Vec r}
    (h : ∀ x : BitVec d, (form c).eval x x = (form c').eval x x)
    {i j : Fin d} (hij : i ≤ j) : c i j = c' i j := by
  apply coefficients_of_square _ hij
  funext x
  have e := congrArg unpack (h (pack x))
  simpa only [square_eval, unpack_pack] using e

theorem recover_from_group_squares {d r : Nat} {c c' : Fin d → Fin d → Vec r}
    (h : ∀ x : BitVec d,
      (form c).mul (x,0) (x,0) = (form c').mul (x,0) (x,0))
    {i j : Fin d} (hij : i ≤ j) : c i j = c' i j := by
  apply recover_coefficient _ hij
  intro x
  simpa only [BinaryForm.square] using congrArg Prod.snd (h x)

end Erdos1160Certificate.TriangularForm

-- Source module BasisTag
namespace Erdos1160Certificate.BasisTag

open SquareRecovery TriangularForm

private theorem posWidth {d e : Nat} (k : Fin (d*e)) : 0 < e := by
  cases e with
  | zero => simpa using k.isLt
  | succ n => omega

def row {d e : Nat} (k : Fin (d*e)) : Fin d :=
  ⟨k.val/e, (Nat.div_lt_iff_lt_mul (posWidth k)).mpr k.isLt⟩

def col {d e : Nat} (k : Fin (d*e)) : Fin e :=
  ⟨k.val%e, Nat.mod_lt _ (posWidth k)⟩

def cell {d e : Nat} (i : Fin d) (j : Fin e) : Fin (d*e) :=
  ⟨i.val*e + j.val, calc
    i.val*e + j.val < i.val*e + e := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*e := (Nat.succ_mul _ _).symm
    _ ≤ d*e := Nat.mul_le_mul_right _ i.isLt⟩

@[simp] theorem row_cell {d e : Nat} (i : Fin d) (j : Fin e) :
    row (cell i j) = i := by
  apply Fin.ext
  change (i.val*e+j.val)/e = i.val
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt, Nat.add_zero]

@[simp] theorem col_cell {d e : Nat} (i : Fin d) (j : Fin e) :
    col (cell i j) = j := Fin.ext (Nat.mul_add_mod_of_lt j.isLt)

/-- One stored bit for each coordinate of each basis image. -/
def tag {d e : Nat} (f : Vec d → Vec e) : BitVec (d*e) :=
  pack (fun k => f (basis (row k)) (col k))

@[simp] theorem decode_cell {d e : Nat} (f : Vec d → Vec e) (i : Fin d) (j : Fin e) :
    unpack (tag f) (cell i j) = f (basis i) j := by
  simp [tag]

theorem basis_images_of_tag {d e : Nat} {f g : Vec d → Vec e}
    (h : tag f = tag g) (i : Fin d) : f (basis i) = g (basis i) := by
  funext j
  simpa only [decode_cell] using congrArg (fun w => unpack w (cell i j)) h

theorem additive_tag_injective {d e : Nat} {f g : Vec d → Vec e}
    (hf : Additive f) (hg : Additive g) (h : tag f = tag g) : f = g :=
  additive_eq_of_basis hf hg (basis_images_of_tag h)

/-- The bit-vector version consumes the quotient-change function directly. -/
def wordTag {d e : Nat} (f : BitVec d → BitVec e) : BitVec (d*e) :=
  tag (fun x => unpack (f (pack x)))

theorem word_basis_of_tag {d e : Nat} {f g : BitVec d → BitVec e}
    (h : wordTag f = wordTag g) (i : Fin d) :
    f (pack (basis i)) = g (pack (basis i)) := by
  have hi := basis_images_of_tag (f:=fun x => unpack (f (pack x)))
    (g:=fun x => unpack (g (pack x))) h i
  simpa only [pack_unpack] using congrArg pack hi

theorem word_tag_injective {d e : Nat} {f g : BitVec d → BitVec e}
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y) (h : wordTag f = wordTag g) : f = g := by
  have eq := additive_tag_injective
    (f:=fun x => unpack (f (pack x))) (g:=fun x => unpack (g (pack x)))
    (fun x y => by simp [hf]) (fun x y => by simp [hg]) h
  funext w
  have out := congrArg pack (congrFun eq (unpack w))
  simpa only [pack_unpack] using out

end Erdos1160Certificate.BasisTag

-- Source module SquareSubgroup
namespace Erdos1160.BinaryForm
variable {d r : Nat} (B : BinaryForm d r)

/-- The additive span of all values of the quadratic square map. -/
inductive SquareSpan : BitVec r → Prop
  | zero : SquareSpan 0
  | addValue {w} (hw : SquareSpan w) (x : BitVec d) :
      SquareSpan (w ^^^ B.eval x x)

theorem span_iff_product (w : BitVec r) : B.SquareSpan w ↔ B.SquareProduct (0,w) := by
  constructor
  · intro h
    induction h with
    | zero => exact .one
    | addValue hw x ih =>
      simpa [B.square,BinaryForm.mul] using SquareProduct.step ih (x,0)
  · intro h
    have gen : ∀ z, B.SquareProduct z → B.SquareSpan z.2 := by
      intro z hz
      induction hz with
      | one => exact .zero
      | step hx y ih =>
        rw [B.square]
        simpa [BinaryForm.mul] using SquareSpan.addValue ih y.1
    exact gen _ h

theorem span_add {x y} (hx : B.SquareSpan x) (hy : B.SquareSpan y) :
    B.SquareSpan (x ^^^ y) := by
  induction hy with
  | zero => simpa using hx
  | addValue h z ih => simpa only [BitVec.xor_assoc] using SquareSpan.addValue ih z

theorem span_value (x : BitVec d) : B.SquareSpan (B.eval x x) := by
  simpa using SquareSpan.addValue (B:=B) .zero x

theorem span_polarization (x y : BitVec d) :
    B.SquareSpan ((B.eval (x ^^^ y) (x ^^^ y) ^^^ B.eval x x) ^^^ B.eval y y) :=
  B.span_add (B.span_add (B.span_value _) (B.span_value _)) (B.span_value _)

theorem product_iff_zero_first (hspan : ∀ w, B.SquareSpan w) (z : Carrier d r) :
    B.SquareProduct z ↔ z.1=0 := by
  constructor
  · exact B.squareProduct_fst
  · obtain ⟨x,w⟩ := z
    intro h
    change x=0 at h
    subst x
    exact (B.span_iff_product w).mp (hspan w)

def prefixValue (w : BitVec r) : Nat → BitVec r
  | 0 => 0
  | k+1 => if w.getLsbD k then prefixValue w k ^^^ BitVec.twoPow r k else prefixValue w k

private theorem prefix_bit (w : BitVec r) (k j : Nat) (hk : k ≤ r) :
    (prefixValue w k).getLsbD j = (if j<k then w.getLsbD j else false) := by
  induction k with
  | zero => simp [prefixValue]
  | succ k ih =>
    have h := ih (by omega)
    have hkr : k<r := by omega
    by_cases eq : k=j
    · subst j
      have h0 : (prefixValue w k).getLsbD k = false := by simpa only [Nat.lt_irrefl, if_false] using h
      rw [prefixValue]
      cases hb : w.getLsbD k <;> simp only [Bool.false_eq_true, if_false, if_true,
        BitVec.getLsbD_xor, BitVec.getLsbD_twoPow, h0, hkr, decide_true, Bool.and_self,
        Bool.false_xor, Nat.lt_succ_self]
    · have hlt : (j<k+1) = (j<k) := propext (by omega)
      cases hb : w.getLsbD k <;> simp [prefixValue,h,hb,eq,hlt,BitVec.getLsbD_twoPow]

theorem span_all_of_basis (h : ∀ j : Fin r, B.SquareSpan (BitVec.twoPow r j.val))
    (w : BitVec r) : B.SquareSpan w := by
  have inside (k : Nat) (hk : k ≤ r) : B.SquareSpan (prefixValue w k) := by
    induction k with
    | zero => exact .zero
    | succ k ih =>
      simp only [prefixValue]
      split
      · exact B.span_add (ih (by omega)) (h ⟨k,by omega⟩)
      · exact ih (by omega)
  have he : prefixValue w r = w := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simpa [hj] using prefix_bit w r j (Nat.le_refl r)
  exact he ▸ inside r (Nat.le_refl r)

end Erdos1160.BinaryForm

-- Source module NormalizedSquares
namespace Erdos1160Certificate.TriangularForm
open Erdos1160 SquareRecovery

theorem pack_basis {r} (j : Fin r) : pack (basis j) = BitVec.twoPow r j.val := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrFun (unpack_pack (basis j)) ⟨i,hi⟩
  change (pack (basis j)).getLsbD i = decide ((⟨i,hi⟩ : Fin r) = j) at e
  rw [e,BitVec.getLsbD_twoPow]
  simp [j.isLt,Fin.ext_iff,eq_comm]

theorem coefficientInSpan {d r} (c : Fin d → Fin d → Vec r) (i j : Fin d)
    (h : i ≤ j) : (form c).SquareSpan (pack (c i j)) := by
  if eq : i=j then
    subst j
    rw [← diagonal c i,←square_eval]
    exact (form c).span_value _
  else
    have hlt : i<j := by omega
    rw [←offDiagonal c i j hlt,pack_plus,pack_plus,←square_eval,←square_eval,←square_eval,pack_plus]
    exact (form c).span_polarization _ _

theorem normalized_squares {d r} {c : Fin d → Fin d → Vec r}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    (hc : Normalized slot c) (w : BitVec r) : (form c).SquareProduct (0,w) := by
  apply ((form c).span_iff_product w).mp
  apply (form c).span_all_of_basis
  intro j
  rw [←pack_basis, ← hc j]
  exact coefficientInSpan c _ _ (hs j)

end Erdos1160Certificate.TriangularForm

-- Source module GroupOrbit
namespace Erdos1160Certificate.TriangularForm
open Erdos1160 SquareRecovery
variable {d r e s : Nat}

def change {u v : Nat} (f : BitVec u → BitVec v) (x : Vec u) : Vec v :=
  unpack (f (pack x))

theorem change_additive {u v : Nat} (f : BitVec u → BitVec v)
    (h : ∀ x y, f (x ^^^ y) = f x ^^^ f y) : Additive (change f) := by
  intro x y
  simp [change, h]

/-- For two normalized group codes mapped isomorphically to one reference
group, giving the same base map on the d coordinate vectors is sufficient
to identify all used coefficients. -/
theorem coefficients_of_equal_base_tag {c c' : Fin d → Fin d → Vec r}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    (hc : Normalized slot c) (hc' : Normalized slot c')
    {C : BinaryForm e s} (f : (form c).ProductMap C) (g : (form c').ProductMap C)
    (hf : ∀ x y, f.toFun x = f.toFun y → x = y)
    (tag : ∀ i, f.base (pack (basis i)) = g.base (pack (basis i)))
    (i j : Fin d) (hij : i ≤ j) : c i j = c' i j := by
  have hsc := normalized_squares hs hc
  have hsg := normalized_squares hs hc'
  have eqA : change f.base = change g.base := by
    apply additive_eq_of_basis (change_additive _ (f.base_add hsc)) (change_additive _ (g.base_add hsg))
    intro k
    exact congrArg unpack (tag k)
  let q := fun y : Vec e => unpack (C.eval (pack y) (pack y))
  have rel {c₁ : Fin d → Fin d → Vec r} (F : (form c₁).ProductMap C) (x : Vec d) :
      change F.fiber (squareMap c₁ x) = q (change F.base x) := by
    have h := congrArg unpack (F.square_relation (pack x))
    simpa only [square_eval,change,q,pack_unpack] using h
  apply normalized_coefficients_unique hs hc hc' (change f.base) q
      (change_additive _ (f.fiber_add hsc)) (change_additive _ (g.fiber_add hsg))
      (rel f) (fun x => eqA ▸ rel g x) _ i j hij
  intro x y h
  have he : f.fiber (pack x) = f.fiber (pack y) := by
    simpa [change] using congrArg pack h
  have hpair : f.toFun (0,pack x) = f.toFun (0,pack y) := by
    rw [f.on_fiber hsc, f.on_fiber hsc, he]
  have ht := congrArg (fun z : BinaryForm.Carrier d r => unpack z.2) (hf _ _ hpair)
  simpa using ht

end Erdos1160Certificate.TriangularForm

-- Source module CountingBridge
namespace BinaryCounting

/-- Coordinates of a binary r-by-(r+s) matrix with a fixed identity block.
The free columns are packed into the bit vector in column-major order. -/
def entry {r s : Nat} (w : BitVec (s*r)) (row : Fin r) :
    (Fin r ⊕ Fin s) → Bool
  | .inl i => decide (row = i)
  | .inr j => w.getLsbD (j.val*r + row.val)

theorem identity_block {r s : Nat} (w : BitVec (s*r)) (i j : Fin r) :
    entry w i (.inl j) = decide (i = j) := rfl

theorem recover_word {r s : Nat} {u v : BitVec (s*r)}
    (same : ∀ i j, entry u i j = entry v i j) : u = v := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro t ht
  have hr : 0 < r := by
    cases r with
    | zero => simp at ht
    | succ r => omega
  let i : Fin r := ⟨t % r, Nat.mod_lt _ hr⟩
  let j : Fin s := ⟨t / r, (Nat.div_lt_iff_lt_mul hr).mpr ht⟩
  have hid : j.val * r + i.val = t := by
    simpa [i, j, Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div t r)
  simpa [entry, hid] using same i (.inr j)

/-- A finite cover by classes with at most slots possible decodings per
class can contain at most classes*slots different codes. -/
theorem covering_count (codes classes slots : Nat) (decode : Nat → Nat → Nat)
    (cover : ∀ x < codes, ∃ i < classes, ∃ j < slots, decode i j = x) :
    codes ≤ classes*slots := by
  let occupants := fun i => (List.range slots).map (decode i)
  have hlen (xs : List Nat) : (xs.flatMap occupants).length = xs.length*slots := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp [List.flatMap_cons, occupants, ih, Nat.succ_mul, Nat.add_comm]
  have incl : List.range codes ⊆ (List.range classes).flatMap occupants := by
    intro x hx
    obtain ⟨i, hi, j, hj, rfl⟩ := cover x (List.mem_range.mp hx)
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
  simpa [hlen] using (List.nodup_range.length_le_of_subset incl)

/-- If a normal form for a class and a d-by-d change of coordinates
reconstruct every normalized coefficient matrix, then the classes are
numerous enough to support all the free coefficients. -/
theorem normalized_code_orbit_bound (r s d classes : Nat)
    (restore : Nat → BitVec (d*d) → BitVec (s*r))
    (h : ∀ w : BitVec (s*r), ∃ c < classes, ∃ change : BitVec (d*d),
       ∀ i j, entry (restore c change) i j = entry w i j) :
    2^(s*r) ≤ classes*2^(d*d) := by
  apply covering_count _ _ _ (fun c n => (restore c (BitVec.ofNat (d*d) n)).toNat)
  intro x hx
  obtain ⟨c,hc,change,hchange⟩ := h (BitVec.ofNat (s*r) x)
  refine ⟨c, hc, change.toNat, change.isLt, ?_⟩
  simpa [Nat.mod_eq_of_lt hx] using congrArg BitVec.toNat (recover_word hchange)

theorem class_count_lower (r s d classes : Nat)
    (restore : Nat → BitVec (d*d) → BitVec (s*r))
    (h : ∀ w : BitVec (s*r), ∃ c < classes, ∃ change : BitVec (d*d),
       ∀ i j, entry (restore c change) i j = entry w i j) :
    2^(s*r - d*d) ≤ classes := by
  by_cases hdim : d*d ≤ s*r
  · apply (Nat.mul_le_mul_right_iff (Nat.two_pow_pos (d*d))).mp
    rw [← Nat.pow_add, Nat.sub_add_cancel hdim]
    exact normalized_code_orbit_bound r s d classes restore h
  · obtain ⟨c, hc, _⟩ := h 0
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.pow_zero]
    omega

/-- Reconstruction need not be explicit. It suffices to assign each code a class and
a basis word such that two codes with both tags equal agree in every coefficient. -/
theorem class_count_of_unique_tag (r s d classes : Nat)
    (label : BitVec (s*r) → Fin classes)
    (tag : BitVec (s*r) → BitVec (d*d))
    (unique : ∀ u v, label u = label v → tag u = tag v →
      ∀ i j, entry u i j = entry v i j) :
    2^(s*r - d*d) ≤ classes := by
  classical
  let restore := fun (c : Nat) (a : BitVec (d*d)) =>
    if h : ∃ w, (label w).val=c ∧ tag w=a then Classical.choose h else 0
  apply class_count_lower r s d classes restore
  intro w
  refine ⟨(label w).val, (label w).isLt, tag w, ?_⟩
  have existsWord : ∃ x, (label x).val = (label w).val ∧ tag x = tag w := ⟨w, rfl, rfl⟩
  dsimp only [restore]
  rw [dif_pos existsWord]
  obtain ⟨hlabel, htag⟩ := Classical.choose_spec existsWord
  exact unique _ _ (Fin.ext hlabel) htag

end BinaryCounting

-- Source module BinaryMathlib
namespace Erdos1160.BinaryForm

/-- The group carrier remembers which binary form twists its multiplication. -/
def GroupCarrier {d r : Nat} (_ : BinaryForm d r) := Carrier d r

instance groupCarrierGroup {d r : Nat} (B : BinaryForm d r) : Group (GroupCarrier B) where
  mul := B.mul
  mul_assoc := B.mul_assoc
  one := (0, 0)
  one_mul := B.one_mul
  mul_one := B.mul_one
  inv := B.inv
  inv_mul_cancel := B.inv_mul

end Erdos1160.BinaryForm

-- Source module MulEquivBridge
namespace Erdos1160.BinaryForm

variable {d r e s : ℕ} {B : BinaryForm d r} {C : BinaryForm e s}

/-- The coordinate map obtained by forgetting the inverse of a group isomorphism. -/
def productMapOfMulEquiv (f : B.GroupCarrier ≃* C.GroupCarrier) : ProductMap B C where
  toFun := f
  one := f.map_one
  mul := f.map_mul

@[simp] theorem inverse_productMap_apply (f : B.GroupCarrier ≃* C.GroupCarrier)
    (x : Carrier d r) :
    (productMapOfMulEquiv f.symm).toFun ((productMapOfMulEquiv f).toFun x) = x :=
  f.symm_apply_apply x

@[simp] theorem productMap_inverse_apply (f : B.GroupCarrier ≃* C.GroupCarrier)
    (x : Carrier e s) :
    (productMapOfMulEquiv f).toFun ((productMapOfMulEquiv f.symm).toFun x) = x :=
  f.apply_symm_apply x

theorem equiv_base_leftInverse (f : B.GroupCarrier ≃* C.GroupCarrier)
    (hC : ∀ w, C.SquareProduct (0,w)) :
    Function.LeftInverse (productMapOfMulEquiv f.symm).base (productMapOfMulEquiv f).base :=
  (productMapOfMulEquiv f).base_leftInverse (productMapOfMulEquiv f.symm) hC
    (inverse_productMap_apply f)

theorem equiv_fiber_leftInverse (f : B.GroupCarrier ≃* C.GroupCarrier)
    (hB : ∀ w, B.SquareProduct (0,w)) :
    Function.LeftInverse (productMapOfMulEquiv f.symm).fiber (productMapOfMulEquiv f).fiber :=
  (productMapOfMulEquiv f).fiber_leftInverse (productMapOfMulEquiv f.symm) hB
    (inverse_productMap_apply f)

end Erdos1160.BinaryForm

-- Source module CodeFamily
namespace Erdos1160Certificate.CodeFamily
open Erdos1160 SquareRecovery TriangularForm

abbrev Positions (d : ℕ) := {u : Fin d × Fin d // u.1 ≤ u.2}
abbrev Layout (d r t : ℕ) := (Fin r ⊕ Fin t) ≃ Positions d

variable {d r t : ℕ} (layout : Layout d r t)

def coefficients (word : BitVec (t*r)) (i j : Fin d) : Vec r :=
  fun k => if h : i ≤ j then BinaryCounting.entry word k (layout.symm ⟨(i,j),h⟩) else false

theorem at_position (w : BitVec (t*r)) (col : Fin r ⊕ Fin t) (k : Fin r) :
    coefficients layout w (layout col).val.1 (layout col).val.2 k = BinaryCounting.entry w k col := by
  unfold coefficients
  rw [dif_pos (layout col).property]
  have h : (⟨((layout col).val.1,(layout col).val.2),(layout col).property⟩ : Positions d) =
      layout col := rfl
  simp only [h,Equiv.symm_apply_apply]

def slot (k : Fin r) := (layout (.inl k)).val

theorem normalized (w : BitVec (t*r)) : Normalized (slot layout) (coefficients layout w) := by
  intro z
  funext k
  exact at_position layout w (.inl z) k

theorem recover_entries {u v : BitVec (t*r)}
    (h : ∀ i j : Fin d, i≤j → coefficients layout u i j = coefficients layout v i j)
    (row : Fin r) (col : Fin r ⊕ Fin t) :
    BinaryCounting.entry u row col = BinaryCounting.entry v row col := by
  rw [← at_position layout u col row,← at_position layout v col row]
  exact congrFun (h _ _ (layout col).property) row

theorem words_of_equivalences {u v : BitVec (t*r)} {C : BinaryForm d r}
    (f : (form (coefficients layout u)).GroupCarrier ≃* C.GroupCarrier)
    (g : (form (coefficients layout v)).GroupCarrier ≃* C.GroupCarrier)
    (hbase : ∀ i, (BinaryForm.productMapOfMulEquiv f).base (pack (basis i)) =
                   (BinaryForm.productMapOfMulEquiv g).base (pack (basis i))) :
    u=v := by
  apply BinaryCounting.recover_word
  apply recover_entries layout
  exact coefficients_of_equal_base_tag (fun z => (layout (.inl z)).property)
    (normalized layout u) (normalized layout v)
    (BinaryForm.productMapOfMulEquiv f) (BinaryForm.productMapOfMulEquiv g) f.injective hbase

/-- Any cover of the normalized family by these isomorphism-class
representatives needs at least the stated number of representatives. -/
theorem representative_count (classes : ℕ) (rep : Fin classes → BinaryForm d r)
    (label : BitVec (t*r) → Fin classes)
    (iso : ∀ w, (form (coefficients layout w)).GroupCarrier ≃* (rep (label w)).GroupCarrier) :
    2^(t*r-d*d) ≤ classes := by
  let tag := fun w => BasisTag.wordTag (BinaryForm.productMapOfMulEquiv (iso w)).base
  apply BinaryCounting.class_count_of_unique_tag r t d classes label tag
  intro u v hl ht
  have compare {k l : Fin classes} (he : k=l)
      (f : (form (coefficients layout u)).GroupCarrier ≃* (rep k).GroupCarrier)
      (g : (form (coefficients layout v)).GroupCarrier ≃* (rep l).GroupCarrier)
      (eqtag : BasisTag.wordTag (BinaryForm.productMapOfMulEquiv f).base =
               BasisTag.wordTag (BinaryForm.productMapOfMulEquiv g).base) : u=v := by
    subst l
    exact words_of_equivalences layout f g (BasisTag.word_basis_of_tag eqtag)
  have hv := compare hl (iso u) (iso v) ht
  subst v
  intro _ _
  rfl

end Erdos1160Certificate.CodeFamily

-- Source module SquareMapLower
namespace Erdos1160Certificate
open Erdos1160 TriangularForm CodeFamily OfficialCount

private def bitsEquivFin (n : ℕ) : BitVec n ≃ Fin (2^n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private local instance bitsFinite (n : ℕ) : Finite (BitVec n) :=
  Finite.of_equiv (Fin (2^n)) (bitsEquivFin n).symm

private local instance groupFinite {d r : ℕ} (B : BinaryForm d r) :
    Finite B.GroupCarrier := by
  change Finite (BitVec d × BitVec r)
  infer_instance

private theorem groupCard {d r : ℕ} (B : BinaryForm d r) : Nat.card B.GroupCarrier = 2^(d+r) := by
  change Nat.card (BitVec d × BitVec r) = _
  rw [Nat.card_prod, Nat.card_congr (bitsEquivFin d), Nat.card_congr (bitsEquivFin r)]
  simp [Nat.pow_add]

/-- The right hand side is the explicit definition of the official finite-group count. -/
theorem normalized_square_lower (d r t : ℕ) (h : r+t=d*(d+1)/2) :
    2^(t*r-d*d) ≤ (classesOfOrder (2^(d+r))).ncard := by
  classical
  let layout := triangularSlotEquiv d r t h
  let family := fun w : BitVec (t*r) => form (coefficients layout w)
  let F := fun w : BitVec (t*r) => FiniteGrp.of (family w).GroupCarrier
  have orbitBound : 2^(t*r-d*d) ≤ (familyClasses F).ncard := by
    apply representative_count layout _ (fun j => family (representative F j)) (label F)
    intro w
    exact toRepresentative F w
  exact orbitBound.trans (family_count_le F _ (fun w => groupCard (family w)))

end Erdos1160Certificate

-- Source module HallAt
namespace Erdos1160Certificate.Hall

def HallAt {G : Type*} [Group G] (p : ℕ) (K : Subgroup G) : Prop :=
    Nat.Coprime p (Nat.card K) ∧ ∃ e : ℕ, K.index = p^e

end Erdos1160Certificate.Hall

-- Source module SylowRestrictions
namespace Erdos1160Certificate.SylowRestrictions
open Erdos1160Certificate.LiftAction

variable {H I : Type*} [Group H]

/-- Automorphisms preserving each component of a tuple, with the indices fixed. -/
def tupleStabilizer (S : I → Subgroup H) : Subgroup (MulAut H) where
  carrier := {a | ∀ i x, a x ∈ S i ↔ x ∈ S i}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' {a b} ha hb i x := (ha i (b x)).trans (hb i x)
  inv_mem' {a} ha i x := by simpa only [MulAut.inv_apply, MulEquiv.apply_symm_apply] using (ha i (a.symm x)).symm

def restriction (S : I → Subgroup H) (a : tupleStabilizer S) (i : I) : MulAut (S i) where
  toFun x := ⟨a.val x, (a.property i x).mpr x.property⟩
  invFun x := ⟨a.val.symm x, (a.property i _).mp (by simp)⟩
  left_inv x := Subtype.ext (a.val.symm_apply_apply x)
  right_inv x := Subtype.ext (a.val.apply_symm_apply x)
  map_mul' x y := Subtype.ext (a.val.map_mul x y)

/-- Restrict each automorphism to the chosen tuple of subgroups. -/
def restrictionHom (S : I → Subgroup H) : tupleStabilizer S →* ((i : I) → MulAut (S i)) where
  toFun := restriction S
  map_one' := by funext i; ext x; rfl
  map_mul' a b := by funext i; ext x; rfl

theorem restriction_injective (S : I → Subgroup H)
    (gen : Subgroup.closure (⋃ i, (S i : Set H)) = ⊤) :
    Function.Injective (restrictionHom S) := by
  intro a b h
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  have hem : a.val.toMonoidHom = b.val.toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense gen
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    exact congrArg (fun f : (j : I) → MulAut (S j) => ((f i ⟨y,hi⟩ : S i) : H)) h
  exact DFunLike.congr_fun hem x

def outerProjection (S : I → Subgroup H) : tupleStabilizer S →* (MulAut H ⧸ inner H) :=
  (QuotientGroup.mk' (inner H)).comp (tupleStabilizer S).subtype

/-- The Hall basis hypothesis is stated as simultaneous inner conjugacy
of all component images. -/
def InnerTransitive (S : I → Subgroup H) : Prop :=
  ∀ a : MulAut H, ∃ h : H, ∀ i, (S i).map a.toMonoidHom = (S i).map (MulAut.conj h).toMonoidHom

theorem projection_surjective (S : I → Subgroup H) (hall : InnerTransitive S) :
    Function.Surjective (outerProjection S) := by
  intro x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨h, hh⟩ := hall a
  let b := (MulAut.conj h)⁻¹ * a
  have hb : b ∈ tupleStabilizer S := by
    intro i y
    have heq : a y ∈ (S i).map a.toMonoidHom ↔ a y ∈ (S i).map (MulAut.conj h).toMonoidHom :=
      Iff.of_eq (congrArg (fun T : Subgroup H => a y ∈ T) (hh i))
    simpa only [b, MulAut.mul_apply, MulAut.inv_apply, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply] using heq.symm
  refine ⟨⟨b,hb⟩,?_⟩
  change QuotientGroup.mk ((MulAut.conj h)⁻¹*a) = QuotientGroup.mk a
  have h1 : (QuotientGroup.mk (MulAut.conj h) : MulAut H ⧸ inner H) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨h,rfl⟩
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, inv_one, one_mul]

/-- All outer automorphisms have tuple-preserving representatives. Lagrange
on the restriction map and on the quotient yields divisibility of orders. -/
theorem outer_card_dvd [Fintype I] (S : I → Subgroup H)
    (gen : Subgroup.closure (⋃ i, (S i : Set H)) = ⊤) (hall : InnerTransitive S) :
    Nat.card (MulAut H ⧸ inner H) ∣ ∏ i : I, Nat.card (MulAut (S i)) := by
  have h1 := Subgroup.card_dvd_of_surjective (outerProjection S) (projection_surjective S hall)
  have h2 := Subgroup.card_dvd_of_injective (restrictionHom S) (restriction_injective S gen)
  simpa only [Nat.card_pi] using h1.trans h2

/-- Representatives of the full Sylow orders generate a finite group; this
step does not require compatibility between the representatives. -/
theorem generating_of_primeParts [Finite H] (S : I → Subgroup H)
    (full : ∀ p : ℕ, p.Prime → p ∣ Nat.card H →
      ∃ i, p^(Nat.card H).factorization p ∣ Nat.card (S i)) :
    Subgroup.closure (⋃ i, (S i : Set H)) = ⊤ := by
  let K := Subgroup.closure (⋃ i, (S i : Set H))
  apply K.card_eq_iff_eq_top.mp
  apply Nat.dvd_antisymm K.card_subgroup_dvd_card
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  by_cases hk : k = 0
  · simp [hk]
  obtain ⟨i, hi⟩ := full p hp ((dvd_pow_self p hk).trans hd)
  have incl : S i ≤ K := fun x hx => Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i,hx⟩)
  exact (Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hd)).trans
    (hi.trans (Subgroup.card_dvd_of_le incl))

/-- The remaining Hall-system input for the actual Sylow tuple is
simultaneous inner conjugacy of its automorphism images. -/
theorem sylow_outer_card_dvd [Finite H]
    (S : (i : (Nat.card H).primeFactors) → Sylow i.val H)
    (hall : InnerTransitive (fun i => (S i).toSubgroup)) :
    Nat.card (MulAut H ⧸ inner H) ∣ ∏ i, Nat.card (MulAut ((S i).toSubgroup)) := by
  apply outer_card_dvd _ _ hall
  apply generating_of_primeParts
  intro p hp hd
  let i : (Nat.card H).primeFactors := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.card_pos.ne'⟩⟩
  have : Fact i.val.Prime := ⟨hp⟩
  exact ⟨i, (S i).card_eq_multiplicity ▸ dvd_rfl⟩

end Erdos1160Certificate.SylowRestrictions

-- Source module HallCRT
namespace Erdos1160Certificate.SylowRestrictions

variable {G I : Type*} [Group G] [Finite G] [Fintype I]

/-- Pairwise coprime indices multiply even for nonnormal subgroups. -/
theorem coprime_index_intersection (K : I → Subgroup G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index) :
    (⨅ i, K i).index = ∏ i, (K i).index := by
  classical
  apply le_antisymm (Subgroup.index_iInf_le K)
  apply Nat.le_of_dvd (show 0 < (⨅ i, K i).index from Nat.card_pos)
  rw [← Finset.lcm_eq_prod (s := Finset.univ) (f := fun i => (K i).index)
    (fun i _ j _ hij => hc hij)]
  exact Finset.lcm_dvd fun i _ => Subgroup.index_dvd_of_le (iInf_le K i)

/-- Every tuple of left cosets has a shared representative, without normality. -/
theorem simultaneous_coset_representative (K : I → Subgroup G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index) (s : I → G) :
    ∃ g : G, ∀ i, (s i)⁻¹ * g ∈ K i := by
  classical
  let E := Subgroup.quotientiInfEmbedding K
  have heq : Nat.card (G ⧸ ⨅ i, K i) = Nat.card ((i : I) → G ⧸ K i) := by
    rw [Nat.card_pi]; exact coprime_index_intersection K hc
  have h := (Nat.bijective_iff_injective_and_card E).2 ⟨E.injective, heq⟩
  obtain ⟨z,hz⟩ := h.surjective (fun i => (QuotientGroup.mk (s i) : G ⧸ K i))
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
  refine ⟨g, fun i => QuotientGroup.eq.mp ?_⟩
  exact (congrFun hz i).symm

theorem inner_of_coprime_indices (K : I → Subgroup G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (individual : ∀ a : MulAut G, ∀ i, ∃ g : G,
      (K i).map a.toMonoidHom = (K i).map (MulAut.conj g).toMonoidHom) :
    InnerTransitive K := by
  intro a
  choose s hs using individual a
  obtain ⟨g,hg⟩ := simultaneous_coset_representative K hc s
  refine ⟨g,fun i => ?_⟩
  rw [hs i]
  let u := (s i)⁻¹ * g
  have hfix := Subgroup.mem_normalizer_iff_map_conj_eq.mp
    (Subgroup.le_normalizer (hg i))
  have hg' : s i*u=g := by simp [u]
  have hcomp : (MulAut.conj (s i * u)).toMonoidHom =
      (MulAut.conj (s i)).toMonoidHom.comp (MulAut.conj u).toMonoidHom := by
    ext y; simp [MulAut.conj_apply, mul_assoc]
  rw [← hg', hcomp, ← Subgroup.map_map, show (K i).map (MulAut.conj u).toMonoidHom = _ from hfix]


/-- Intersect all complements other than the one labelled by the desired prime. -/
def rest (K : I → Subgroup G) (i : I) : Subgroup G := ⨅ j : {j : I // j ≠ i}, K j.val

theorem rest_card (K : I → Subgroup G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (full : Nat.card G = ∏ i, (K i).index) (i : I) :
    Nat.card (rest K i) = (K i).index := by
  classical
  have h := (rest K i).card_mul_index
  have hrest : (rest K i).index = ∏ j ∈ Finset.univ.erase i, (K j).index := by
    change (⨅ j : {j : I // j ≠ i}, K j.val).index = _
    rw [coprime_index_intersection (fun j : {j : I // j ≠ i} => K j.val)
      (fun j k hjk => hc (Subtype.coe_ne_coe.mpr hjk))]
    exact (Finset.prod_subtype (Finset.univ.erase i) (fun j => by simp) (fun j => (K j).index)).symm
  have hprod : (K i).index * (rest K i).index = Nat.card G := by
    rw [hrest, full]
    exact Finset.mul_prod_erase Finset.univ (fun j => (K j).index) (Finset.mem_univ i)
  exact Nat.eq_of_mul_eq_mul_right (show 0 < (rest K i).index from Nat.card_pos) (h.trans hprod.symm)

omit [Finite G] [Fintype I] in
theorem inner_rest (K : I → Subgroup G) (hK : InnerTransitive K) : InnerTransitive (rest K) := by
  intro a
  obtain ⟨g,hg⟩ := hK a
  refine ⟨g,fun i => ?_⟩
  ext x
  simp only [rest,Subgroup.mem_map_equiv,Subgroup.mem_iInf]
  apply forall_congr'
  intro j
  have h := SetLike.ext_iff.mp (hg j.val) x
  simpa only [Subgroup.mem_map_equiv] using h

/-- Ordinary per-prime Hall complement existence/conjugacy suffices to produce a single
simultaneously inner-transitive family of full-order Sylow components. -/
theorem sylows_from_individual_complements (K : (Nat.card G).primeFactors → Subgroup G)
    (hi : ∀ i, (K i).index = i.val ^ (Nat.card G).factorization i.val)
    (individual : ∀ a : MulAut G, ∀ i, ∃ g : G,
      (K i).map a.toMonoidHom = (K i).map (MulAut.conj g).toMonoidHom) :
    ∃ S : (i : (Nat.card G).primeFactors) → Sylow i.val G,
      InnerTransitive (fun i => (S i).toSubgroup) := by
  classical
  have hc : Pairwise fun i j => (K i).index.Coprime (K j).index := by
    intro i j h
    rw [hi i,hi j]
    exact Nat.pairwise_coprime_pow_primeFactors_factorization (n := Nat.card G) h
  have full : Nat.card G = ∏ i, (K i).index := by
    simp only [hi]
    exact Nat.prod_primeFactors_coe_pow_factorization Nat.card_pos.ne'
  let S (i : (Nat.card G).primeFactors) : Sylow i.val G :=
    let : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    Sylow.ofCard (rest K i) ((rest_card K hc full i).trans (hi i))
  exact ⟨S,inner_rest K (inner_of_coprime_indices K hc individual)⟩

end Erdos1160Certificate.SylowRestrictions

-- Source module SylowPair
namespace Erdos1160Certificate.SylowRestrictions
open Subgroup

variable {H : Type*} [Group H] [Finite H] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

def pairTuple (P : Sylow p H) (Q : Sylow q H) : Bool → Subgroup H
  | false => P
  | true => Q

/-- Independent conjugators for two complementary Sylows can be chosen equal. -/
theorem pair_inner (P : Sylow p H) (Q : Sylow q H)
    (hcomp : IsComplement' (P : Subgroup H) (Q : Subgroup H)) :
    InnerTransitive (pairTuple P Q) := by
  intro a
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq H P (P.mapSurjective (f:=a.toMonoidHom) a.surjective)
  obtain ⟨h,hh⟩ := MulAction.exists_smul_eq H Q (Q.mapSurjective (f:=a.toMonoidHom) a.surjective)
  obtain ⟨⟨u,v⟩, huv⟩ := hcomp.2 (g⁻¹*h)
  change (u:H)*(v:H)=g⁻¹*h at huv
  have equ : g*(u:H) = h*((v:H)⁻¹) := by
    calc
      _ = g*((u:H)*(v:H))*(v:H)⁻¹ := by group
      _ = _ := by rw [huv]; group
  refine ⟨g*(u:H),?_⟩
  intro i
  cases i with
  | false =>
    have hu : (u:H) • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer u.property)
    have he : (g*(u:H)) • P = P.mapSurjective (f:=a.toMonoidHom) a.surjective := by rw [mul_smul,hu,hg]
    exact congrArg Sylow.toSubgroup he.symm
  | true =>
    have hv : ((v:H)⁻¹) • Q = Q := Sylow.smul_eq_iff_mem_normalizer.mpr
      (Subgroup.le_normalizer (Q.inv_mem v.property))
    have he : (g*(u:H)) • Q = Q.mapSurjective (f:=a.toMonoidHom) a.surjective := by rw [equ,mul_smul,hv,hh]
    exact congrArg Sylow.toSubgroup he.symm

omit [Finite H] [Fact p.Prime] [Fact q.Prime] in
theorem pair_generates (P : Sylow p H) (Q : Sylow q H)
    (hcomp : IsComplement' (P : Subgroup H) (Q : Subgroup H)) :
    closure (⋃ i, (pairTuple P Q i : Set H)) = ⊤ := by
  apply eq_top_iff.mpr
  intro g _
  obtain ⟨⟨u,v⟩,rfl⟩ := hcomp.2 g
  exact mul_mem (subset_closure (Set.mem_iUnion.mpr ⟨false,u.property⟩))
    (subset_closure (Set.mem_iUnion.mpr ⟨true,v.property⟩))

theorem pair_outer_dvd (P : Sylow p H) (Q : Sylow q H)
    (hc : Nat.card P * Nat.card Q = Nat.card H) (hcop : Nat.Coprime (Nat.card P) (Nat.card Q)) :
    Nat.card (MulAut H ⧸ LiftAction.inner H) ∣ Nat.card (MulAut P) * Nat.card (MulAut Q) := by
  have comp := isComplement'_of_coprime hc hcop
  have h := outer_card_dvd (pairTuple P Q) (pair_generates P Q comp) (pair_inner P Q comp)
  rw [Fintype.prod_bool] at h
  rw [mul_comm]
  exact h

end Erdos1160Certificate.SylowRestrictions

-- Source module OuterArithmetic
namespace Erdos1160Certificate.Upper
open SylowRestrictions

def localVal (p q e : ℕ) := if p=q then e*(e-1)/2 else
    ∑ i ∈ Finset.range e, (q^(i+1)-1).factorization p

theorem gl_localVal (p q e : ℕ) [Fact q.Prime] :
    (glOrder q e).factorization p = localVal p q e := by
  by_cases he : p=q
  · subst p
    simpa [localVal] using gl_valuation_same q e
  · simpa [localVal,he] using gl_valuation_distinct p q e he

theorem valuation_of_gl_product {k : ℕ} (hk : k ≠ 0) {I : Type*} [Fintype I]
    (prime dim : I → ℕ) (hp : ∀ i, (prime i).Prime)
    (hd : k ∣ ∏ i, glOrder (prime i) (dim i)) (s : ℕ) :
    k.factorization s ≤ ∑ i, localVal s (prime i) (dim i) := by
  have hn (i : I) : glOrder (prime i) (dim i) ≠ 0 := by
    let _ : Fact (prime i).Prime := ⟨hp i⟩
    exact Nat.card_pos.ne'
  have h := (Nat.factorization_le_iff_dvd hk (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i))).mpr hd s
  rw [Nat.factorization_prod_apply (fun i _ => hn i)] at h
  apply h.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  let _ : Fact (prime i).Prime := ⟨hp i⟩
  exact gl_localVal s (prime i) (dim i)

end Erdos1160Certificate.Upper

-- Source module PairOrders
namespace Erdos1160Certificate.Upper
open SylowRestrictions

theorem two_prime_multiplicities {n p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (h : n=p^a*q^b) :
    n.factorization p=a ∧ n.factorization q=b := by
  subst n
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)]
  simp [hp.factorization_pow, hq.factorization_pow, hne, Ne.symm hne]

theorem two_prime_outer_aut_dvd (H : Type*) [Group H] [Finite H] {p q : ℕ}
    [hp : Fact p.Prime] [hq : Fact q.Prime] (hne : p≠q) (a b : ℕ)
    (card : Nat.card H=p^a*q^b) (P : Sylow p H) (Q : Sylow q H) :
    Nat.card (MulAut H ⧸ LiftAction.inner H) ∣ Nat.card (MulAut P)*Nat.card (MulAut Q) := by
  have hval := two_prime_multiplicities hp.out hq.out hne card
  have hcP : Nat.card P=p^a := P.card_eq_multiplicity.trans (congrArg _ hval.1)
  have hcQ : Nat.card Q=q^b := Q.card_eq_multiplicity.trans (congrArg _ hval.2)
  apply pair_outer_dvd P Q
  · rw [hcP,hcQ,card]
  · rw [hcP,hcQ]
    exact ((Nat.coprime_primes hp.out hq.out).mpr hne).pow_left _ |>.pow_right _

end Erdos1160Certificate.Upper

-- Source module OuterGL
namespace Erdos1160Certificate.Upper
open SylowRestrictions Hall

variable (H : Type*) [Group H] [Finite H]

theorem outer_bound_of_tuple (S : (i : (Nat.card H).primeFactors) → Sylow i.val H)
    (h : InnerTransitive (fun i => (S i).toSubgroup)) (p : ℕ) :
    (Nat.card (MulAut H ⧸ LiftAction.inner H)).factorization p ≤
      ∑ i : (Nat.card H).primeFactors, localVal p i.val ((Nat.card H).factorization i.val) := by
  apply valuation_of_gl_product Nat.card_pos.ne' _ _ (fun i => Nat.prime_of_mem_primeFactors i.property)
  apply (sylow_outer_card_dvd S h).trans
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  let _ : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  exact pgroup_aut_card_dvd_gl (S i) (S i).card_eq_multiplicity

/-- The complete numerical bound in the two-prime case; no Hall tuple
hypothesis appears in this theorem. -/
theorem two_prime_outer_valuation {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hne : p≠q) (a b : ℕ) (card : Nat.card H=p^a*q^b) (s : ℕ) :
    (Nat.card (MulAut H ⧸ LiftAction.inner H)).factorization s ≤ localVal s p a + localVal s q b := by
  let P : Sylow p H := default
  let Q : Sylow q H := default
  have hv := two_prime_multiplicities hp.out hq.out hne card
  have hp' := pgroup_aut_card_dvd_gl P (P.card_eq_multiplicity.trans (congrArg _ hv.1))
  have hq' := pgroup_aut_card_dvd_gl Q (Q.card_eq_multiplicity.trans (congrArg _ hv.2))
  have h := (two_prime_outer_aut_dvd H hne a b card P Q).trans (Nat.mul_dvd_mul hp' hq')
  have hpz : glOrder p a ≠ 0 := Nat.card_pos.ne'
  have hqz : glOrder q b ≠ 0 := Nat.card_pos.ne'
  have hle := (Nat.factorization_le_iff_dvd Nat.card_pos.ne' (mul_ne_zero hpz hqz)).2 h s
  simpa only [Nat.factorization_mul hpz hqz, Finsupp.add_apply, gl_localVal] using hle

end Erdos1160Certificate.Upper

-- Source module HallTransport
namespace Erdos1160Certificate.Hall

variable {G G' : Type*} [Group G] [Group G'] {p : ℕ}

theorem hall_map_surj {S : Subgroup G} (hp : p.Prime) (hS : HallAt p S)
    (f : G →* G') (hf : Function.Surjective f) : HallAt p (S.map f) := by
  refine ⟨hS.1.coprime_dvd_right (S.card_map_dvd f),?_⟩
  obtain ⟨e,he⟩ := hS.2
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp (he ▸ S.index_map_dvd hf)
  exact ⟨k,hk⟩

theorem conj_map_commute (f : G →* G') (S : Subgroup G) (g : G) :
    (S.map (MulAut.conj g).toMonoidHom).map f =
      (S.map f).map (MulAut.conj (f g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

theorem conj_map_comp (S : Subgroup G) (x y : G) :
    (S.map (MulAut.conj x).toMonoidHom).map (MulAut.conj y).toMonoidHom =
      S.map (MulAut.conj (y*x)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext z
  simp [MulAut.conj_apply,mul_assoc]

end Erdos1160Certificate.Hall

-- Source module HallInductionBlock
namespace Erdos1160Certificate.HallInduction

/-- Take the last nontrivial member of the derived series. -/
theorem abelian_normal (G : Type*) [Group G] [Nontrivial G] [Group.IsSolvable G] :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ IsMulCommutative A := by
  classical
  have h : ∃ n : ℕ, derivedSeries G n = ⊥ := Group.IsSolvable.solvable
  have h0 : Nat.find h ≠ 0 := by
    intro he
    have eq := Nat.find_spec h
    rw [he,derivedSeries_zero] at eq
    exact top_ne_bot eq
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨derivedSeries G k, derivedSeries_normal G k, Nat.find_min h (by omega), ?_⟩
  apply Subgroup.commutator_self_eq_bot_iff.mp
  have eq := Nat.find_spec h
  rwa [hk, derivedSeries_succ] at eq

variable {G : Type*} [Group G]

/-- In an abelian normal subgroup, the elements killed by p form a
subgroup that is itself normal in the entire ambient group. -/
def abelianTorsion (p : ℕ) (A : Subgroup G) [IsMulCommutative A] : Subgroup G where
  carrier := {x | x ∈ A ∧ x^p=1}
  one_mem' := ⟨A.one_mem, one_pow _⟩
  mul_mem' {x y} hx hy := by
    have hxy : Commute x y := congrArg Subtype.val
      (IsMulCommutative.is_comm.comm (⟨x,hx.1⟩ : A) (⟨y,hy.1⟩ : A))
    exact ⟨A.mul_mem hx.1 hy.1, by rw [hxy.mul_pow, hx.2, hy.2, one_mul]⟩
  inv_mem' hx := ⟨A.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩

instance (p : ℕ) (A : Subgroup G) [IsMulCommutative A] [an : A.Normal] :
    (abelianTorsion p A).Normal where
  conj_mem x hx g := by
    refine ⟨an.conj_mem x hx.1 g, ?_⟩
    change (MulAut.conj g x)^p = 1
    rw [← map_pow, hx.2, map_one]

theorem torsion_comm (p : ℕ) (A : Subgroup G) [IsMulCommutative A] :
    IsMulCommutative (abelianTorsion p A) := by
  constructor
  constructor
  intro x y
  apply Subtype.ext
  exact congrArg (fun z : A => z.val)
    (IsMulCommutative.is_comm.comm (⟨x.val,x.property.1⟩ : A) (⟨y.val,y.property.1⟩ : A))

/-- A nontrivial finite solvable group has a nontrivial abelian normal
subgroup which is either a p-group of exponent dividing p or has order
coprime to p. -/
theorem normal_block (G : Type*) [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G]
    (p : ℕ) [Fact p.Prime] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧
      ((IsPGroup p N ∧ ∀ x : N, x^p=1) ∨ p.Coprime (Nat.card N)) := by
  classical
  obtain ⟨A, hAn, hA, hAc⟩ := abelian_normal G
  let : A.Normal := hAn
  let : IsMulCommutative A := hAc
  by_cases hd : p ∣ Nat.card A
  · let N := abelianTorsion p A
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G:=A) p hd
    have xp : x.val ^ p = 1 := by
      simpa only [Subgroup.coe_pow, Subgroup.coe_one, hx] using
        congrArg Subtype.val (pow_orderOf_eq_one x)
    have xm : x.val ∈ N := ⟨x.property, xp⟩
    have hN : N ≠ ⊥ := by
      intro eq
      rw [eq] at xm
      have h1 : x = 1 := Subtype.ext (Subgroup.mem_bot.mp xm)
      rw [h1, orderOf_one] at hx
      exact (Fact.out : p.Prime).ne_one hx.symm
    have killed : ∀ z : N, z^p = 1 := fun z => Subtype.ext z.property.2
    have pg : IsPGroup p N := fun z => ⟨1, by simpa only [pow_one] using killed z⟩
    exact ⟨N, inferInstanceAs (abelianTorsion p A).Normal, hN, torsion_comm p A,
      Or.inl ⟨pg,killed⟩⟩
  · exact ⟨A,hAn,hA,hAc, Or.inr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hd)⟩

end Erdos1160Certificate.HallInduction

-- Source module AbelianHallComplements
namespace Erdos1160Certificate.Hall
open Subgroup MulAction MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]

def complementPoint (K : Subgroup G) (h : IsComplement' N K) : N.QuotientDiff :=
  Quotient.mk'' (⟨K,h.symm⟩ : N.LeftTransversal)

theorem complement_stabilizes (K : Subgroup G) (h : IsComplement' N K) :
    K ≤ stabilizer G (complementPoint N K h) := by
  intro x hx
  change Quotient.mk'' (op x⁻¹ • (⟨K,h.symm⟩ : N.LeftTransversal)) =
    Quotient.mk'' (⟨K,h.symm⟩ : N.LeftTransversal)
  apply congrArg Quotient.mk''
  apply Subtype.ext
  change op x⁻¹ • (K : Set G) = K
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact K.mul_mem hz (K.inv_mem hx)
  · intro hy
    exact ⟨y*x,K.mul_mem hy hx,by change (y*x)*x⁻¹=y; group⟩

theorem complement_stabilizer (K : Subgroup G) (h : IsComplement' N K)
    (cop : Nat.Coprime (Nat.card N) N.index) :
    K = stabilizer G (complementPoint N K h) := by
  apply Subgroup.eq_of_le_of_card_ge (complement_stabilizes N K h)
  have hs := Subgroup.isComplement'_stabilizer_of_coprime (α:=complementPoint N K h) cop
  rw [← hs.symm.index_eq_card, ← h.symm.index_eq_card]

/-- Conjugacy of any two complements of a finite normal abelian Hall subgroup.
The conjugator is an element of that Hall subgroup. -/
theorem complement_conjugate (K L : Subgroup G) (hK : IsComplement' N K)
    (hL : IsComplement' N L) (cop : Nat.Coprime (Nat.card N) N.index) :
    ∃ n : N, K.map (MulAut.conj (n:G)).toMonoidHom = L := by
  obtain ⟨n,hn⟩ := Subgroup.exists_smul_eq cop (complementPoint N K hK) (complementPoint N L hL)
  refine ⟨n,?_⟩
  have he := stabilizer_smul_eq_stabilizer_map_conj (n:G) (complementPoint N K hK)
  change (n:G) • complementPoint N K hK = complementPoint N L hL at hn
  rw [hn, ← complement_stabilizer N K hK cop, ← complement_stabilizer N L hL cop] at he
  exact he.symm

end Erdos1160Certificate.Hall

-- Source module HallPBlockLift
namespace Erdos1160Certificate.Hall

open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ}
variable (N : Subgroup G) [N.Normal]

omit [Finite G] in
/-- The kernel in the preimage of B has index equal to the order of B. -/
theorem restricted_kernel_index (B : Subgroup (G ⧸ N)) :
    (N.subgroupOf (B.comap (QuotientGroup.mk' N))).index = Nat.card B := by
  let q := QuotientGroup.mk' N
  change N.relIndex (B.comap q) = _
  have h := Subgroup.relIndex_ker (B.comap q) q
  simpa only [q,QuotientGroup.ker_mk',Subgroup.map_comap_eq_self_of_surjective
    (QuotientGroup.mk'_surjective N)] using h

omit [Finite G] in
/-- A subgroup of order coprime to the kernel maps injectively. -/
theorem coprime_quotient_map_card (K : Subgroup G) (hcop : (Nat.card N).Coprime (Nat.card K)) :
    Nat.card (K.map (QuotientGroup.mk' N)) = Nat.card K := by
  let q := QuotientGroup.mk' N
  apply Eq.symm
  apply Nat.card_congr (Equiv.ofBijective (q.subgroupMap K) ⟨?_,q.subgroupMap_surjective K⟩)
  apply (q.subgroupMap K).ker_eq_bot_iff.mp
  rw [Subgroup.ker_subgroupMap, QuotientGroup.ker_mk', Subgroup.subgroupOf_eq_bot]
  exact Subgroup.disjoint_of_coprime_natCard hcop

theorem p_kernel_exists {t : ℕ} (hN : Nat.card N = p^t)
    (B : Subgroup (G ⧸ N)) (hB : HallAt p B) :
    ∃ K : Subgroup G, HallAt p K ∧ K.map (QuotientGroup.mk' N) = B := by
  classical
  let q := QuotientGroup.mk' N
  let A := B.comap q
  let J := N.subgroupOf A
  have hNA : N ≤ A := QuotientGroup.le_comap_mk' N B
  have hcJ : Nat.card J = p^t := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNA).toEquiv).trans hN
  have hiJ : J.index = Nat.card B := restricted_kernel_index N B
  have hcop : (Nat.card J).Coprime J.index := by rw [hcJ,hiJ]; exact hB.1.pow_left t
  obtain ⟨U,hU⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  let K := U.map A.subtype
  have hKA : K ≤ A := by rintro y ⟨u,_,rfl⟩; exact u.property
  have hkB : Nat.card K = Nat.card B :=
    (Subgroup.card_subtype A U).trans (hU.symm.index_eq_card.symm.trans hiJ)
  have hKp : p.Coprime (Nat.card K) := hkB ▸ hB.1
  refine ⟨K,⟨hKp,?_⟩,?_⟩
  · obtain ⟨e,he⟩ := hB.2
    refine ⟨t+e,?_⟩
    have hr : K.relIndex A = U.index := by
      change ((U.map A.subtype).comap A.subtype).index = U.index
      rw [Subgroup.comap_map_eq_self_of_injective A.subtype_injective]
    rw [← Subgroup.relIndex_mul_index hKA, hr, hU.index_eq_card, hcJ,
      show A.index = B.index from B.index_comap_of_surjective (QuotientGroup.mk'_surjective N),
      he,pow_add]
  · apply Subgroup.eq_of_le_of_card_ge (Subgroup.map_le_iff_le_comap.mpr hKA)
    rw [coprime_quotient_map_card N K (hN ▸ hKp.pow_left t),hkB]


/-- With common quotient image, two Hall p-complements complement the same
normal abelian subgroup of the preimage; the conjugator lifts to G. -/
theorem p_kernel_conjugate [IsMulCommutative N] {t : ℕ} (hN : Nat.card N = p^t)
    (K L : Subgroup G) (hK : HallAt p K) (hL : HallAt p L)
    (heq : K.map (QuotientGroup.mk' N) = L.map (QuotientGroup.mk' N)) :
    ∃ g : G, K.map (MulAut.conj g).toMonoidHom = L := by
  let q := QuotientGroup.mk' N
  let B := K.map q
  let A := B.comap q
  let J := N.subgroupOf A
  have hNA : N ≤ A := QuotientGroup.le_comap_mk' N B
  have hcJ : Nat.card J = p^t := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNA).toEquiv).trans hN
  have hiJ : J.index = Nat.card B := restricted_kernel_index N B
  have hKB : Nat.card B = Nat.card K :=
    coprime_quotient_map_card N K (hN ▸ hK.1.pow_left t)
  have hcop : (Nat.card J).Coprime J.index := by rw [hcJ,hiJ,hKB]; exact hK.1.pow_left t
  have inside (U : Subgroup G) (hu : U.map q = B) : U ≤ A :=
    Subgroup.map_le_iff_le_comap.mp hu.le
  have hinsideK := inside K rfl
  have hinsideL := inside L heq.symm
  have isCompl (U : Subgroup G) (hu : U.map q = B) (h : HallAt p U) :
      IsComplement' J (U.subgroupOf A) := by
    have hcardU : Nat.card (U.subgroupOf A) = J.index := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inside U hu)).toEquiv,hiJ,← hu]
      exact (coprime_quotient_map_card N U (hN ▸ h.1.pow_left t)).symm
    apply Subgroup.isComplement'_of_coprime
    · rw [hcardU, J.card_mul_index]
    · rwa [hcardU]
  obtain ⟨y,hy⟩ := complement_conjugate J (K.subgroupOf A) (L.subgroupOf A)
    (isCompl K rfl hK) (isCompl L heq.symm hL) hcop
  refine ⟨A.subtype y.val,?_⟩
  have hm := congrArg (fun R : Subgroup A => R.map A.subtype) hy
  change ((K.subgroupOf A).map (MulAut.conj y.val).toMonoidHom).map A.subtype =
    (L.subgroupOf A).map A.subtype at hm
  simpa only [conj_map_commute,Subgroup.map_subgroupOf_eq_of_le hinsideK,
    Subgroup.map_subgroupOf_eq_of_le hinsideL] using hm

end Erdos1160Certificate.Hall

-- Source module HallCoprimeLift
namespace Erdos1160Certificate.Hall
open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ} (N : Subgroup G) [N.Normal]

omit [Finite G] in
private theorem card_rel {A B : Subgroup G} (h : A ≤ B) :
    Nat.card A * A.relIndex B = Nat.card B := by
  simpa only [Subgroup.relIndex_bot_left] using
    Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) A B bot_le h

theorem kernel_le_hall (hN : p.Coprime (Nat.card N)) {H : Subgroup G} (hH : HallAt p H) :
    N ≤ H := by
  obtain ⟨_,e,he⟩ := hH
  let S := H ⊔ N
  have d₁ : H.relIndex S ∣ p^e := he ▸ Subgroup.relIndex_dvd_index_of_le (H:=H) (K:=S) le_sup_left
  have d₂ : H.relIndex S ∣ Nat.card N := by
    have ha := card_rel (A:=H) (B:=S) le_sup_left
    have hb := card_rel (A:=N) (B:=S) le_sup_right
    change Nat.card N * N.relIndex (H ⊔ N) = Nat.card S at hb
    rw [Subgroup.relIndex_sup_right] at hb
    obtain ⟨u,hu⟩ := N.relIndex_dvd_card H
    have hn : N.relIndex H ≠ 0 := by
      intro h; rw [h, Nat.zero_mul] at hu
      exact Nat.card_pos.ne' hu
    refine ⟨u, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
    calc
      N.relIndex H * Nat.card N = Nat.card S := (Nat.mul_comm ..).trans hb
      _ = Nat.card H * H.relIndex S := ha.symm
      _ = N.relIndex H * (H.relIndex S * u) := by rw [hu]; ac_rfl
  have one := Nat.eq_one_of_dvd_coprimes (hN.pow_left e) d₁ d₂
  exact le_sup_right.trans (Subgroup.relIndex_eq_one.mp one)

theorem hall_map (hN : p.Coprime (Nat.card N)) {H : Subgroup G} (hH : HallAt p H) :
    HallAt p (H.map (QuotientGroup.mk' N)) := by
  refine ⟨hH.1.coprime_dvd_right (H.card_map_dvd _), ?_⟩
  obtain ⟨e,he⟩ := hH.2
  refine ⟨e, ?_⟩
  rw [Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective N), he]
  simpa using kernel_le_hall N hN hH

omit [Finite G] in
theorem hall_comap (hN : p.Coprime (Nat.card N)) {L : Subgroup (G ⧸ N)}
    (hL : HallAt p L) : HallAt p (L.comap (QuotientGroup.mk' N)) := by
  let q := QuotientGroup.mk' N
  let K := L.comap q
  have hle : N ≤ K := QuotientGroup.le_comap_mk' N L
  have count := card_rel hle
  have hi : N.relIndex K = Nat.card L := by
    have h := Subgroup.relIndex_ker (K:=K) q
    simpa only [q, QuotientGroup.ker_mk', K,
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)] using h
  rw [hi] at count
  refine ⟨?_, ?_⟩
  · change p.Coprime (Nat.card K)
    rw [← count]
    exact hN.mul_right hL.1
  · obtain ⟨e,he⟩ := hL.2
    refine ⟨e,?_⟩
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N),he]

theorem lift_hall_conjugacy (hN : p.Coprime (Nat.card N)) {K L : Subgroup G}
    (hK : HallAt p K) (hL : HallAt p L)
    (hc : ∃ a : G ⧸ N, (K.map (QuotientGroup.mk' N)).map (MulAut.conj a).toMonoidHom =
      L.map (QuotientGroup.mk' N)) :
    ∃ g : G, K.map (MulAut.conj g).toMonoidHom = L := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N a
  let q := QuotientGroup.mk' N
  let c := (MulAut.conj g).toMonoidHom
  have hcomp : q.comp c = (MulAut.conj (q g)).toMonoidHom.comp q := by
    ext x; simp [q,c,MulAut.conj_apply]
  have hNK : N ≤ K.map c := by
    have h := Subgroup.map_mono (f:=c) (kernel_le_hall N hN hK)
    have hnorm : N.map c = N := Subgroup.Normal.map_conj_eq _ _
    exact hnorm ▸ h
  refine ⟨g, ?_⟩
  change K.map c = L
  apply Subgroup.map_injective_of_ker_le q
  · rw [show q.ker=N from QuotientGroup.ker_mk' N]; exact hNK
  · rw [show q.ker=N from QuotientGroup.ker_mk' N]; exact kernel_le_hall N hN hL
  rw [Subgroup.map_map, hcomp, ←Subgroup.map_map]
  exact ha

end Erdos1160Certificate.Hall

-- Source module HallSynthesis
namespace Erdos1160Certificate.Hall

variable {G : Type*} [Group G]

def HallConclusion (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∃ K : Subgroup G, HallAt p K ∧ ∀ L : Subgroup G, HallAt p L →
    ∃ g : G, K.map (MulAut.conj g).toMonoidHom = L

theorem hall_step [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (typ : IsPGroup p N ∨ p.Coprime (Nat.card N))
    (ih : HallConclusion (G ⧸ N) p) : HallConclusion G p := by
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  obtain ⟨B,hB,hcon⟩ := ih
  rcases typ with hpN | hcN
  · obtain ⟨t,ht⟩ := hpN.exists_card_eq
    obtain ⟨K,hK,hKB⟩ := p_kernel_exists N ht B hB
    refine ⟨K,hK,?_⟩
    intro L hL
    obtain ⟨a,ha⟩ := hcon (L.map q) (hall_map_surj hp.out hL q hq)
    obtain ⟨g,rfl⟩ := hq a
    let S := K.map (MulAut.conj g).toMonoidHom
    have hS : HallAt p S := hall_map_surj hp.out hK _ (MulAut.conj g).surjective
    have eq : S.map q = L.map q := by
      change (K.map (MulAut.conj g).toMonoidHom).map q = L.map q
      rw [conj_map_commute,hKB]; exact ha
    obtain ⟨z,hz⟩ := p_kernel_conjugate N ht S L hS hL eq
    exact ⟨z*g,(conj_map_comp K g z).symm.trans hz⟩
  · let K := B.comap q
    have hK : HallAt p K := hall_comap N hcN hB
    refine ⟨K,hK,?_⟩
    intro L hL
    apply lift_hall_conjugacy N hcN hK hL
    change ∃ a, ((B.comap q).map q).map (MulAut.conj a).toMonoidHom = _
    rw [Subgroup.map_comap_eq_self_of_surjective hq]
    exact hcon (L.map q) (hall_map_surj hp.out hL q hq)

theorem hall_existence_conjugacy (G : Type u) [Group G] [Finite G]
    [Group.IsSolvable G] (p : ℕ) [Fact p.Prime] : HallConclusion G p := by
  classical
  suffices h : ∀ n, ∀ (X : Type u) [Group X] [Finite X] [Group.IsSolvable X],
      Nat.card X = n → HallConclusion X p from h _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ _ _ hc
    cases subsingleton_or_nontrivial X with
    | inl hs =>
      let _ : Subsingleton X := hs
      refine ⟨⊤,⟨by simp,0,by simp⟩,?_⟩
      intro L _
      exact ⟨1,Subsingleton.elim _ _⟩
    | inr ht =>
      let _ : Nontrivial X := ht
      obtain ⟨N,hN,hnb,hab,hcases⟩ := HallInduction.normal_block X p
      let _ : N.Normal := hN
      let _ : IsMulCommutative N := hab
      have smaller : Nat.card (X ⧸ N)<n := by
        rw [←hc,Subgroup.card_eq_card_quotient_mul_card_subgroup N]
        exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr hnb)
      exact hall_step N (hcases.imp_left And.left) (ih _ smaller _ rfl)

end Erdos1160Certificate.Hall

-- Source module OuterAll
namespace Erdos1160Certificate.Upper
open Hall SylowRestrictions

theorem hall_exact_index {H : Type*} [Group H] [Finite H] {p : ℕ}
    (hp : p.Prime) (K : Subgroup H) (hK : HallAt p K) :
    K.index = p^(Nat.card H).factorization p := by
  obtain ⟨hc,e,he⟩ := hK
  have hn : ¬p ∣ Nat.card K := hp.coprime_iff_not_dvd.mp hc
  have v : (Nat.card H).factorization p=e := by
    rw [←K.card_mul_index, he, Nat.factorization_mul Nat.card_pos.ne' (pow_ne_zero _ hp.ne_zero),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, Nat.factorization_pow_self hp, zero_add]
  rw [v,he]

theorem outer_valuation (H : Type*) [Group H] [Finite H] [Group.IsSolvable H] (p : ℕ) :
    (Nat.card (MulAut H ⧸ LiftAction.inner H)).factorization p ≤
      ∑ i : (Nat.card H).primeFactors, localVal p i.val ((Nat.card H).factorization i.val) := by
  classical
  have hall (i : (Nat.card H).primeFactors) : HallConclusion H i.val := by
    let _ : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    exact hall_existence_conjugacy H i.val
  let K := fun i => (hall i).choose
  have hK i : HallAt i.val (K i) := (hall i).choose_spec.1
  obtain ⟨S,hS⟩ := sylows_from_individual_complements K
    (fun i => hall_exact_index (Nat.prime_of_mem_primeFactors i.property) _ (hK i))
    (by
      intro a i
      have ha := hall_map_surj (Nat.prime_of_mem_primeFactors i.property) (hK i)
        a.toMonoidHom a.surjective
      obtain ⟨g,hg⟩ := (hall i).choose_spec.2 _ ha
      exact ⟨g,hg.symm⟩)
  exact outer_bound_of_tuple H S hS p

end Erdos1160Certificate.Upper

-- Source module ExtensionSum
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem extensions_finite (H : Type) [Group H] [Finite H] (p : ℕ) [NeZero p] :
    (extensionsOf H p).Finite := by
  apply (finite_groups_of_order (Nat.card H*p)).subset
  rintro _ ⟨X,⟨π,hπ,⟨e⟩⟩,rfl⟩
  obtain ⟨α,A,rfl,_⟩ := exists_marked X π e hπ
  exact ⟨A.grp,(by simpa [Nat.card_prod] using (Nat.card_congr A.coords).symm),rfl⟩

/-- Sum over the eligible kernel types without assuming disjointness of the
resulting extension families. -/
theorem cover_by_kernels {ι : Type*} [Fintype ι] (family : ι → FiniteGrp.{0})
    (p : ℕ) (hp : p.Prime) (S : Set IsoClass)
    (hcover : S ⊆ ⋃ i, extensionsOf (family i) p) :
    S.ncard ≤ ∑ i, p^((Nat.card (MulAut (family i) ⧸ LiftAction.inner (family i))).factorization p) *
      p^((Nat.card (family i)).factorization p) := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  exact (Set.ncard_le_ncard hcover (Set.finite_iUnion (fun i => extensions_finite (family i) p))).trans
    ((Set.ncard_iUnion_le_of_fintype _).trans (Finset.sum_le_sum (fun i _ => cyclic_extension_upper (family i) p hp)))

end Erdos1160Certificate.Upper

-- Source module SolvableRecurrence
namespace Erdos1160Certificate.Upper
open OfficialCount

/-- One step of the recurrence, prior to substituting an estimate on outer
automorphisms. Kernel isomorphism types are counted only once per prime. -/
theorem recurrence_from_cover (n : ℕ) (cost : ℕ → ℕ)
    (cover : solvableClasses n ⊆ ⋃ (p : n.primeFactors), ⋃ j : solvableClasses (n/p.val),
      extensionsOf (solvableRep j) p.val)
    (bound : ∀ p : n.primeFactors, ∀ j : solvableClasses (n/p.val),
      p.val^((Nat.card (MulAut (solvableRep j) ⧸ LiftAction.inner (solvableRep j))).factorization p.val) *
      p.val^((Nat.card (solvableRep j)).factorization p.val) ≤ cost p.val) :
    (solvableClasses n).ncard ≤
      ∑ p : n.primeFactors, (solvableClasses (n/p.val)).ncard * cost p.val := by
  classical
  let slice (p : n.primeFactors) :=
    ⋃ j : solvableClasses (n/p.val), extensionsOf (solvableRep j) p.val
  have finiteSlice (p : n.primeFactors) : (slice p).Finite := by
    let _ : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
    exact Set.finite_iUnion fun j => extensions_finite (solvableRep j) p.val
  have sliceBound (p : n.primeFactors) :
      (slice p).ncard ≤ (solvableClasses (n/p.val)).ncard * cost p.val := by
    let _ := Fintype.ofFinite (solvableClasses (n/p.val))
    have h := cover_by_kernels (fun j : solvableClasses (n/p.val) => solvableRep j) p.val
        (Nat.prime_of_mem_primeFactors p.property) (slice p) (fun _ h => h)
    apply h.trans
    calc
      _ ≤ ∑ _j : solvableClasses (n/p.val), cost p.val := Finset.sum_le_sum fun j _ => bound p j
      _ = _ := by simp [←Nat.card_eq_fintype_card]
  exact (Set.ncard_le_ncard cover (Set.finite_iUnion finiteSlice)).trans
    ((Set.ncard_iUnion_le_of_fintype slice).trans (Finset.sum_le_sum fun p _ => sliceBound p))

end Erdos1160Certificate.Upper

-- Source module SolvablePrimeQuotient
namespace Erdos1160Certificate.Upper

/-- A maximal proper subgroup of a finite abelian group has prime cyclic quotient. -/
theorem abelian_prime_quotient (A : Type*) [CommGroup A] [Finite A] [Nontrivial A] :
    ∃ p : ℕ, p.Prime ∧ ∃ π : A →* Multiplicative (ZMod p), Function.Surjective π := by
  classical
  obtain ⟨N,hN,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup A)).resolve_left bot_ne_top
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  let : Nontrivial (A ⧸ N) :=
    not_subsingleton_iff_nontrivial.mp fun h => hN.1 (QuotientGroup.subgroup_eq_top_of_subsingleton N h)
  let : IsSimpleGroup (A ⧸ N) := {
    eq_bot_or_eq_top_of_normal := by
      intro S _
      have hle : N ≤ S.comap q := QuotientGroup.le_comap_mk' N S
      by_cases h : S.comap q = N
      · left
        apply Subgroup.comap_injective hq
        simpa only [MonoidHom.comap_bot, QuotientGroup.ker_mk', q] using h
      · right
        apply Subgroup.comap_injective hq
        simpa only [Subgroup.comap_top] using (hN.ne_iff_eq_top hle).mp h }
  let p := Nat.card (A ⧸ N)
  have hp : p.Prime := IsSimpleGroup.prime_card
  let e := (zmodCyclicMulEquiv (G := A ⧸ N) inferInstance).symm
  exact ⟨p, hp, e.toMonoidHom.comp q, e.surjective.comp hq⟩

/-- A nontrivial finite solvable group admits a cyclic quotient of prime order dividing its order. -/
theorem solvable_prime_quotient (G : Type*) [Group G] [Finite G] [Nontrivial G]
    [Group.IsSolvable G] :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧
      ∃ π : G →* Multiplicative (ZMod p), Function.Surjective π := by
  classical
  let ab : G →* Abelianization G := Abelianization.of
  have hab : Function.Surjective ab := QuotientGroup.mk'_surjective (commutator G)
  let : Finite (Abelianization G) := Finite.of_surjective ab hab
  let : Nontrivial (Abelianization G) :=
    not_subsingleton_iff_nontrivial.mp fun h =>
      (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
        (QuotientGroup.subgroup_eq_top_of_subsingleton (commutator G) h)
  obtain ⟨p,hp,ψ,hψ⟩ := abelian_prime_quotient (Abelianization G)
  let π := ψ.comp ab
  have hπ : Function.Surjective π := hψ.comp hab
  have hd := Subgroup.card_dvd_of_surjective π hπ
  let : NeZero p := ⟨hp.ne_zero⟩
  change Nat.card (ZMod p) ∣ Nat.card G at hd
  rw [Nat.card_eq_fintype_card, ZMod.card] at hd
  exact ⟨p,hp,hd,π,hπ⟩

end Erdos1160Certificate.Upper

-- Source module PrimeStep
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem all_prime_kernels_cover (n : ℕ) (hn : 1<n) :
    solvableClasses n ⊆ ⋃ (p : n.primeFactors), ⋃ j : solvableClasses (n/p.val),
      extensionsOf (solvableRep j) p.val := by
  rintro _ ⟨X,⟨hX,hsol⟩,rfl⟩
  let _ : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (hX.symm ▸ hn)
  let _ : Group.IsSolvable X := hsol
  obtain ⟨p,hp,hdiv,π,hπ⟩ := solvable_prime_quotient X
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hX ▸ hdiv,by omega⟩
  apply Set.mem_iUnion.mpr
  refine ⟨⟨p,hmem⟩,?_⟩
  apply mem_extension_union X π hπ _ inferInstance
  have he : Nat.card π.ker*p = n := (kernel_card_mul X π hπ).trans hX
  change Nat.card π.ker = n / p
  rw [←he,Nat.mul_div_cancel _ hp.pos]

theorem prime_step (n : ℕ) (hn : 1<n) (cost : ℕ → ℕ)
    (bound : ∀ p : n.primeFactors, ∀ j : solvableClasses (n/p.val),
      p.val^((Nat.card (MulAut (solvableRep j) ⧸ LiftAction.inner (solvableRep j))).factorization p.val) *
      p.val^((Nat.card (solvableRep j)).factorization p.val) ≤ cost p.val) :
    (solvableClasses n).ncard ≤
      ∑ p : n.primeFactors, (solvableClasses (n/p.val)).ncard * cost p.val :=
  recurrence_from_cover n cost (all_prime_kernels_cover n hn) bound

end Erdos1160Certificate.Upper

-- Source module NumericalStep
namespace Erdos1160Certificate.Upper

def liftExponent (h p : ℕ) : ℕ :=
  (∑ q : h.primeFactors, localVal p q.val (h.factorization q.val)) + h.factorization p

theorem numerical_step (n : ℕ) (hn : 1<n) :
    (solvableClasses n).ncard ≤ ∑ p : n.primeFactors,
      (solvableClasses (n/p.val)).ncard * p.val^(liftExponent (n/p.val) p.val) := by
  apply prime_step n hn (fun p => p^(liftExponent (n/p) p))
  intro p j
  let h := n/p.val
  let H := solvableRep j
  have hcard : Nat.card H = h := (solvableRep_spec j).1.1
  let _ : Group.IsSolvable H := (solvableRep_spec j).1.2
  have estimate := outer_valuation H p.val
  rw [←pow_add]
  apply Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors p.property).pos
  change _ ≤ liftExponent h p.val
  rw [←hcard]
  exact Nat.add_le_add_right estimate _

end Erdos1160Certificate.Upper

-- Source module LeastPrimeStep
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem least_prime_quotient (X : FiniteGrp.{0}) (p : ℕ) (hp : p.Prime)
    (hm : (Nat.card X).minFac=p) (hv : (Nat.card X).factorization p=1) :
    ∃ π : X →* Multiplicative (ZMod p), Function.Surjective π := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let P : Sylow p X := default
  have hc : Nat.card P=p := by rw [P.card_eq_multiplicity,hv,pow_one]
  have cyc := isCyclic_of_prime_card hc
  have nor := cyc.normalizer_le_centralizer hm
  let T := MonoidHom.transferSylow P nor
  have onto : Function.Surjective T := by
    have hh : Function.Bijective (T.domRestrict (P : Subgroup X)) :=
      (MonoidHom.transferSylow_domRestrict_eq_pow P nor).symm ▸ (P.2.powEquiv' P.not_dvd_index).bijective
    intro y
    obtain ⟨x,hx⟩ := hh.surjective y
    exact ⟨x.val,hx⟩
  have hc' : Nat.card (Multiplicative (ZMod p))=p := by
    rw [Nat.card_eq_fintype_card,Fintype.card_multiplicative,ZMod.card]
  let e : P ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hc hc'
  exact ⟨e.toMonoidHom.comp T,e.surjective.comp onto⟩

/-- If the least prime occurs once, Burnside transfer forces its branch
alone to cover all groups in the solvable recurrence. -/
theorem forced_least_step (n p : ℕ) (hp : p.Prime)
    (hm : n.minFac=p) (hv : n.factorization p=1) :
    (solvableClasses n).ncard ≤ (solvableClasses (n/p)).ncard * p^(liftExponent (n/p) p) := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := Fintype.ofFinite (solvableClasses (n/p))
  have cover : solvableClasses n ⊆ ⋃ j : solvableClasses (n/p), extensionsOf (solvableRep j) p := by
    rintro _ ⟨X,⟨hX,hs⟩,rfl⟩
    let _ : Group.IsSolvable X := hs
    obtain ⟨π,hπ⟩ := least_prime_quotient X p hp (hX.symm ▸ hm) (hX.symm ▸ hv)
    apply mem_extension_union X π hπ _ inferInstance
    have he := (kernel_card_mul X π hπ).trans hX
    rw [←he,Nat.mul_div_cancel _ hp.pos]
  apply (cover_by_kernels (fun j : solvableClasses (n/p) => solvableRep j) p hp _ cover).trans
  calc
    _ ≤ ∑ _j : solvableClasses (n/p), p^(liftExponent (n/p) p) := by
      apply Finset.sum_le_sum
      intro j _
      let H := solvableRep j
      have hc : Nat.card H=n/p := (solvableRep_spec j).1.1
      let _ : Group.IsSolvable H := (solvableRep_spec j).1.2
      rw [←pow_add]
      apply Nat.pow_le_pow_right hp.pos
      have hs : (Nat.card (MulAut H ⧸ LiftAction.inner H)).factorization p +
          (Nat.card H).factorization p ≤ liftExponent (Nat.card H) p :=
        Nat.add_le_add_right (outer_valuation H p) _
      exact hs.trans_eq (congrArg (fun k => liftExponent k p) hc)
    _ = _ := by simp [← Nat.card_eq_fintype_card]

end Erdos1160Certificate.Upper

-- Source module FactorOrderings
namespace Erdos1160Certificate.Upper

/-- Number of ordered strings with exactly the prime multiplicities of n. -/
def factorOrderings (n : ℕ) : ℕ := Nat.multinomial n.primeFactors n.factorization

private theorem weighted_predecessor (s : Finset ℕ) (p : ℕ) (hp : p ∈ s)
    (f g : ℕ → ℕ) (hpv : f p = g p + 1)
    (heq : ∀ q ∈ s.erase p, f q = g q) :
    (∑ q ∈ s, f q) * Nat.multinomial s g = f p * Nat.multinomial s f := by
  let e := s.erase p
  let t := ∑ q ∈ e, g q
  let k := g p
  let M := Nat.multinomial e g
  have hs : insert p e = s := Finset.insert_erase hp
  have hep : p ∉ e := Finset.notMem_erase p s
  have hf : (∑ q ∈ e, f q) = t := Finset.sum_congr rfl heq
  have hm : Nat.multinomial e f = M := Nat.multinomial_congr heq
  have fg : (∑ q ∈ s, f q) = k+t+1 := by
    rw [←hs, Finset.sum_insert hep, hpv, hf]
    dsimp only [k]
    omega
  have pred : Nat.multinomial s g = (k+t).choose k * M := by
    rw [←hs,Nat.multinomial_insert hep]
  have curr : Nat.multinomial s f = (k+t+1).choose (k+1) * M := by
    rw [←hs,Nat.multinomial_insert hep,hpv,hf,hm]
    dsimp only [k]
    rw [show g p+1+t = g p+t+1 by omega]
  rw [fg,pred,curr,hpv]
  dsimp only [k]
  rw [←Nat.mul_assoc, Nat.add_one_mul_choose_eq]
  ac_rfl

theorem weighted_factorOrderings_pred {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (∑ q ∈ n.primeFactors, n.factorization q) * factorOrderings (n/p) =
      n.factorization p * factorOrderings n := by
  obtain ⟨hprime,hdiv,hn⟩ := Nat.mem_primeFactors.mp hp
  have first : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv) hprime.pos
  have hs : (n/p).factorization.support ⊆ n.primeFactors :=
    Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdiv) hn
  have hd : n.factorization = (n/p).factorization + Finsupp.single p 1 := by
    calc
      n.factorization = ((n/p)*p).factorization := by rw [Nat.div_mul_cancel hdiv]
      _ = _ := by rw [Nat.factorization_mul first.ne' hprime.ne_zero,hprime.factorization]
  change _ * (n/p).factorization.multinomial = _
  rw [Finsupp.multinomial_eq_of_support_subset hs]
  apply weighted_predecessor _ _ hp
  · simp [hd]
  · intro q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    simp [hd, hqp]

theorem sum_factorOrderings_pred {n : ℕ} (hn : 1 < n) :
    (∑ p ∈ n.primeFactors, factorOrderings (n / p)) = factorOrderings n := by
  let s := ∑ p ∈ n.primeFactors, n.factorization p
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr hn
  have hpos : 0 < s := by
    have h1 : p ∈ n.factorization.support := hp
    have h2 := Finsupp.mem_support_iff.mp h1
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero h2) (Finset.single_le_sum (fun q _ => Nat.zero_le (n.factorization q)) hp)
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [Finset.mul_sum]
  calc
    _ = ∑ p ∈ n.primeFactors, n.factorization p * factorOrderings n :=
      Finset.sum_congr rfl fun p hp => weighted_factorOrderings_pred hp
    _ = _ := (Finset.sum_mul ..).symm

end Erdos1160Certificate.Upper

-- Source module SolvableUnit
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem solvable_one_le : (solvableClasses 1).ncard ≤ 1 := by
  classical
  let T := FiniteGrp.of (Multiplicative (ZMod 1))
  let _ : Subsingleton T := (inferInstance : Subsingleton (Multiplicative (ZMod 1)))
  have cover : solvableClasses 1 ⊆ {classOf T} := by
    rintro _ ⟨X,⟨hc,_⟩,rfl⟩
    have _ : Subsingleton X := Finite.card_le_one_iff_subsingleton.mp hc.le
    let e : X ≃* T :=
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => (one_mul _).symm }
    exact class_eq_iff.mpr ⟨e⟩
  simpa using Set.ncard_le_ncard cover (Set.finite_singleton _)

end Erdos1160Certificate.Upper

-- Source module IterateUpper
namespace Erdos1160Certificate.Upper

/-- Separate the number of prime orderings from the weight of their extensions. -/
theorem iterate_upper (W : ℕ → ℕ) (hw : 1 ≤ W 1)
    (hstep : ∀ n p : ℕ, p ∈ n.primeFactors →
      W (n/p) * p^(liftExponent (n/p) p) ≤ W n)
    (n : ℕ) (hn : 0<n) : (solvableClasses n).ncard ≤ factorOrderings n * W n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases eq : n=1
    · subst n
      simpa [factorOrderings,Nat.multinomial] using solvable_one_le.trans hw
    · have h1 : 1<n := by omega
      apply (numerical_step n h1).trans
      calc
        _ ≤ ∑ p : n.primeFactors, factorOrderings (n/p.val)*W n := by
          apply Finset.sum_le_sum
          intro p _
          have hdiv := Nat.dvd_of_mem_primeFactors p.property
          have hp := Nat.prime_of_mem_primeFactors p.property
          have hsmall := Nat.div_lt_self hn hp.one_lt
          have hpos := Nat.div_pos (Nat.le_of_dvd hn hdiv) hp.pos
          exact (Nat.mul_le_mul_right _ (ih _ hsmall hpos)).trans
            (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hstep _ _ p.property))
        _ = factorOrderings n * W n := by
          rw [←Finset.sum_mul]
          congr 1
          calc
            _ = ∑ p ∈ n.primeFactors, factorOrderings (n/p) := Finset.sum_coe_sort n.primeFactors (fun p => factorOrderings (n/p))
            _ = _ := sum_factorOrderings_pred h1

end Erdos1160Certificate.Upper

-- Source module FactorWeights
namespace Erdos1160Certificate.Upper

open Finset

def cubicMass (a : ℕ) := (a^3-a)/6

def crossMass (n p q : ℕ) := ∑ i ∈ range (n.factorization q), (q^(i+1)-1).factorization p

def crossTotal (n q : ℕ) := ∑ t ∈ n.primeFactors.erase q, crossMass n q t

def primeWeight (n q : ℕ) := cubicMass (n.factorization q) + n.factorization q * crossTotal n q

def factorWeights (n : ℕ) := ∏ q ∈ n.primeFactors, q^(primeWeight n q)

theorem cubic_step (a : ℕ) : cubicMass a + a*(a-1)/2 + a ≤ cubicMass (a+1) := by
  have hpoly : (a+1)^3-(a+1) = (a^3-a) + 3*(a*(a-1)) + 6*a := by
    cases a with
    | zero => decide
    | succ k =>
      have h1 : k+1 ≤ (k+1)^3 := by nlinarith only [Nat.zero_le (k^2), Nat.zero_le (k^3)]
      have h2 : k+1+1 ≤ (k+1+1)^3 := by nlinarith only [Nat.zero_le (k^2), Nat.zero_le (k^3)]
      have h3 := Nat.sub_add_cancel h1
      have h4 := Nat.sub_add_cancel h2
      simp only [Nat.add_sub_cancel]
      nlinarith only [h3,h4]
  unfold cubicMass
  apply (Nat.le_div_iff_mul_le (by decide : 0<6)).2
  rw [hpoly]
  have h1 := Nat.div_mul_le_self (a^3-a) 6
  have h2 := Nat.div_mul_le_self (a*(a-1)) 2
  omega

theorem cubic_mono : Monotone cubicMass :=
  monotone_nat_of_le_succ fun n => by have := cubic_step n; omega

theorem cross_mono {h n : ℕ} (hd : h ∣ n) (hn : n ≠ 0) (hh : h ≠ 0) (p q : ℕ) :
    crossMass h p q ≤ crossMass n p q := by
  apply sum_le_sum_of_subset (range_mono ?_)
  exact (Nat.factorization_le_iff_dvd hh hn).2 hd q

theorem crossTotal_mono {h n : ℕ} (hd : h ∣ n) (hn : n ≠ 0) (hh : h ≠ 0) (p : ℕ) :
    crossTotal h p ≤ crossTotal n p :=
  (sum_le_sum fun q _ => cross_mono hd hn hh p q).trans
    (sum_le_sum_of_subset (erase_subset_erase p (Nat.primeFactors_mono hd hn)))

theorem primeWeight_mono {h n : ℕ} (hd : h ∣ n) (hn : n ≠ 0) (hh : h ≠ 0) (p : ℕ) :
    primeWeight h p ≤ primeWeight n p :=
  let le := (Nat.factorization_le_iff_dvd hh hn).2 hd p
  Nat.add_le_add (cubic_mono le) (Nat.mul_le_mul le (crossTotal_mono hd hn hh p))

theorem liftExponent_le (h p : ℕ) :
    liftExponent h p ≤ crossTotal h p +
      h.factorization p * (h.factorization p - 1) / 2 + h.factorization p := by
  unfold liftExponent crossTotal
  rw [sum_coe_sort h.primeFactors (fun q => localVal p q (h.factorization q))]
  apply Nat.add_le_add_right
  by_cases hp : p ∈ h.primeFactors
  · rw [← sum_erase_add _ _ hp, localVal, if_pos rfl]
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro q hq
    simp [localVal,crossMass,(ne_of_mem_erase hq).symm]
  · rw [Finset.erase_eq_of_notMem hp]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply sum_le_sum
    intro q hq
    have hn : p ≠ q := fun h => hp (h ▸ hq)
    simp [localVal,crossMass,hn]

theorem weight_gain (h p : ℕ) (hh : h ≠ 0) (hp : p.Prime) :
    primeWeight h p + liftExponent h p ≤ primeWeight (h*p) p := by
  have hgrow : (h*p).factorization p = h.factorization p + 1 := by
    simp [Nat.factorization_mul hh hp.ne_zero, hp.factorization_self]
  have hcross := crossTotal_mono (dvd_mul_right h p) (mul_ne_zero hh hp.ne_zero) hh p
  have hc := cubic_step (h.factorization p)
  have he := liftExponent_le h p
  unfold primeWeight
  rw [hgrow,Nat.add_mul,Nat.one_mul]
  have hmul := Nat.mul_le_mul_left (h.factorization p) hcross
  omega

theorem factorWeights_mul_prime (h p : ℕ) (hh : h ≠ 0) (hp : p.Prime) :
    factorWeights h * p^(liftExponent h p) ≤ factorWeights (h*p) := by
  let T := (h*p).primeFactors
  have hn := mul_ne_zero hh hp.ne_zero
  have hsub : h.primeFactors ⊆ T := Nat.primeFactors_mono (dvd_mul_right h p) hn
  have hpT : p ∈ T := Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_left _ _, hn⟩
  have hex : factorWeights h = ∏ q ∈ T, q^(primeWeight h q) := by
    apply Finset.prod_subset hsub
    intro q hq hx
    have prime := Nat.prime_of_mem_primeFactors hq
    have hzero : h.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun H => hx (Nat.mem_primeFactors.mpr ⟨prime,H,hh⟩))
    simp [primeWeight,cubicMass,hzero]
  rw [hex, ← Finset.prod_erase_mul T _ hpT, Nat.mul_assoc, ← pow_add]
  change _ ≤ ∏ q ∈ T, q^(primeWeight (h*p) q)
  rw [← Finset.prod_erase_mul T (fun q => q^(primeWeight (h*p) q)) hpT]
  apply Nat.mul_le_mul
  · apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos
      (primeWeight_mono (dvd_mul_right h p) hn hh q)
  · exact Nat.pow_le_pow_right hp.pos (weight_gain h p hh hp)

theorem factorWeights_div_step {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    factorWeights (n/p) * p^(liftExponent (n/p) p) ≤ factorWeights n := by
  have hm := Nat.mem_primeFactors.mp hp
  simpa only [Nat.div_mul_cancel hm.2.1] using factorWeights_mul_prime (n/p) p
    ((Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hm.2.1) hm.1.pos).ne') hm.1

end Erdos1160Certificate.Upper

-- Source module SolvableProductBound
namespace Erdos1160Certificate.Upper

/-- The general upper bound appearing in the first hypothesis of the
reduction, before its catalogue and central-quotient refinements. -/
theorem explicit_product_bound (n : ℕ) (hn : n≠0) :
    (solvableClasses n).ncard ≤ factorOrderings n * factorWeights n := by
  apply iterate_upper factorWeights _ _ n (Nat.pos_of_ne_zero hn)
  · simp [factorWeights]
  · intro k p hp
    exact factorWeights_div_step (Nat.mem_primeFactors.mp hp).2.2 hp

end Erdos1160Certificate.Upper

-- Source module SemiprimeActions
namespace Erdos1160Certificate.Semiprime
open CategoryTheory OfficialCount
open scoped SemidirectProduct

abbrev Cp (p : ℕ) := Multiplicative (ZMod p)

theorem card_cp (p : ℕ) [NeZero p] : Nat.card (Cp p) = p := by
  change Nat.card (ZMod p) = p; simp

theorem cyclicAut (q : ℕ) [hq : Fact q.Prime] : IsCyclic (MulAut (Cp q)) := by
  let : IsCyclic (Cp q) := isCyclic_of_prime_card (card_cp q)
  have eq := card_cp q
  have hcyc : IsCyclic (ZMod (Nat.card (Cp q)))ˣ := by rw [eq]; infer_instance
  exact isCyclic_of_injective (IsCyclic.mulAutMulEquiv (Cp q)).toMonoidHom
    (IsCyclic.mulAutMulEquiv (Cp q)).injective

theorem injective_of_ne_one {A B : Type*} [Group A] [Group B]
    (hA : (Nat.card A).Prime) (f : A →* B) (hf : f ≠ 1) : Function.Injective f := by
  let : Fact (Nat.card A).Prime := ⟨hA⟩
  apply f.ker_eq_bot_iff.mp
  exact (f.ker.eq_bot_or_eq_top_of_prime_card).resolve_right fun h =>
    hf (MonoidHom.ker_eq_top_iff.mp h)

/-- All faithful actions have the same range: at most p elements of a cyclic group
are killed by p, and an injective action from C_p contributes exactly p. -/
theorem range_powers {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] [IsCyclic B]
    {p : ℕ} (hA : Nat.card A = p) (hp : 0<p) (f : A →* B) (hi : Function.Injective f) :
    (f.range : Set B) = {b | b^p=1} := by
  classical
  let _ := Fintype.ofFinite B
  have hc : (f.range : Set B).ncard = p := by
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr (MonoidHom.ofInjective hi).toEquiv).symm.trans hA
  apply Set.eq_of_subset_of_ncard_le _ _ (Set.toFinite _)
  · rintro _ ⟨x,rfl⟩
    change (f x)^p=1
    rw [← map_pow, ← hA, pow_card_eq_one', map_one]
  · rw [hc, Set.ncard_eq_toFinset_card']
    simpa using IsCyclic.card_pow_eq_one_le (α:=B) hp

theorem two_action_types {p q : ℕ} [hp : Fact p.Prime] [Fact q.Prime]
    (f g : Cp p →* MulAut (Cp q)) (same : f=1 ↔ g=1) :
    Nonempty (SemidirectProduct (Cp q) (Cp p) f ≃* SemidirectProduct (Cp q) (Cp p) g) := by
  classical
  by_cases hf : f=1
  · obtain rfl := hf
    obtain rfl := same.mp rfl
    exact ⟨MulEquiv.refl _⟩
  let : IsCyclic (MulAut (Cp q)) := cyclicAut q
  have c := card_cp p
  have prime : (Nat.card (Cp p)).Prime := by rw [c]; exact hp.out
  have fi := injective_of_ne_one prime f hf
  have gi := injective_of_ne_one prime g (fun h => hf (same.mpr h))
  have hr : f.range = g.range := SetLike.coe_injective <|
    (range_powers c hp.out.pos f fi).trans (range_powers c hp.out.pos g gi).symm
  let e : Cp p ≃* Cp p := (MonoidHom.ofInjective fi).trans
    ((MulEquiv.subgroupCongr hr).trans (MonoidHom.ofInjective gi).symm)
  refine ⟨SemidirectProduct.congr (MulEquiv.refl _) e ?_⟩
  intro v
  have hh : g (e v) = f v := by
    change g ((MonoidHom.ofInjective gi).symm _) = _
    rw [MonoidHom.apply_ofInjective_symm]
    rfl
  rw [hh]
  rfl

end Erdos1160Certificate.Semiprime

-- Source module LinearLower
namespace Erdos1160Certificate.LinearLower

open OfficialCount CategoryTheory

abbrev Model (m : ℕ) (i : Fin m) :=
  Multiplicative (ZMod (2 ^ (i.val + 1)) × (Fin (m - (i.val + 1)) → ZMod 2))

def family (m : ℕ) (i : Fin m) : FiniteGrp.{0} := FiniteGrp.of (Model m i)

theorem model_order (m : ℕ) (i : Fin m) : Nat.card (family m i) = 2 ^ m := by
  change Nat.card (Model m i) = _
  rw [Nat.card_eq_fintype_card]
  unfold Model
  rw [Fintype.card_multiplicative]
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ZMod.card, ← pow_add]
  congr 1
  omega

/-- Exponents killing all elements are exactly the multiples of the cyclic factor's order. -/
theorem annihilates_iff (m : ℕ) (i : Fin m) (t : ℕ) :
    (∀ x : Model m i, x ^ t = 1) ↔ 2 ^ (i.val + 1) ∣ t := by
  constructor
  · intro h
    let x : Model m i := Multiplicative.ofAdd (1,0)
    have hx := congrArg (fun z : Model m i => z.toAdd.1) (h x)
    change t • (1 : ZMod (2 ^ (i.val+1))) = 0 at hx
    apply (ZMod.natCast_eq_zero_iff _ _).1
    simpa only [nsmul_eq_mul, mul_one] using hx
  · intro ht x
    have hc := (ZMod.natCast_eq_zero_iff _ _).2 ht
    have ht2 : 2 ∣ t := dvd_trans (by rw [pow_succ]; exact dvd_mul_left _ _) ht
    have h2 := (ZMod.natCast_eq_zero_iff _ _).2 ht2
    apply Multiplicative.toAdd.injective
    change t • x.toAdd = 0
    apply Prod.ext
    · change t • x.toAdd.1 = 0
      rw [nsmul_eq_mul, hc, zero_mul]
    · funext j
      change t • x.toAdd.2 j = 0
      rw [nsmul_eq_mul, h2, zero_mul]

theorem exponents_dvd {m : ℕ} {i j : Fin m} (e : family m i ≃* family m j) :
    2^(j.val+1) ∣ 2^(i.val+1) := by
  apply (annihilates_iff m j _).1
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  have hx := (annihilates_iff m i _).2 (dvd_refl (2^(i.val+1))) x
  exact (map_pow e x _).symm.trans ((congrArg e hx).trans (map_one e))

theorem family_label_injective (m : ℕ) : Function.Injective (label (family m)) := by
  intro i j hij
  obtain ⟨e⟩ := (label_eq_iff _ _ _).1 hij
  obtain ⟨f⟩ := mulEquiv_of_finiteGrp_iso e
  have hpow := Nat.dvd_antisymm (exponents_dvd f.symm) (exponents_dvd f)
  exact Fin.ext (by have := (Nat.pow_right_inj (by decide : 1<2)).1 hpow; omega)

theorem linear_lower (m : ℕ) : m ≤ (classesOfOrder (2^m)).ncard := by
  have h := Fintype.card_le_of_injective _ (family_label_injective m)
  simp only [Fintype.card_fin] at h
  exact h.trans (family_count_le (family m) _ (model_order m))

end Erdos1160Certificate.LinearLower

-- Source module SquareMax
namespace Erdos1160Certificate

open OfficialCount

/-- The range includes invalid square-space ranks. For those the truncated
exponent is zero, and the zero-center construction supplies one group. -/
theorem square_sup_lower (m : ℕ) :
    2 ^ ((Finset.range (m + 1)).sup fun d =>
      let r := m - d
      r * (d * (d + 1) / 2 - r) - d ^ 2) ≤
      (classesOfOrder (2^m)).ncard := by
  let f := fun d : ℕ => (m-d) * (d*(d+1)/2-(m-d)) - d^2
  change 2 ^ (Finset.range (m+1)).sup f ≤ _
  obtain ⟨d, hd, heq⟩ := Finset.exists_mem_eq_sup (Finset.range (m+1))
    ⟨0, Finset.mem_range.mpr (by omega)⟩ f
  rw [heq]
  have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  let r := m-d
  let D := d*(d+1)/2
  change 2^(r*(D-r)-d^2) ≤ _
  by_cases hr : r ≤ D
  · have a := normalized_square_lower d r (D-r) (by change r+(D-r)=D; omega)
    have hdr : d + r = m := by dsimp [r]; omega
    simpa only [hdr, Nat.mul_comm (D-r) r, Nat.pow_two] using a
  · have hzero : D-r=0 := Nat.sub_eq_zero_of_le (by omega)
    simpa only [hzero, Nat.mul_zero, Nat.zero_sub, Nat.pow_zero] using
      (show 1 ≤ (classesOfOrder (2^m)).ncard from by
        simpa using normalized_square_lower m 0 (m*(m+1)/2) (by simp))

/-- Combines the range supremum with any independent rank-based group count
in exactly the form specified by the reduction's H2. -/
theorem square_max_lower (m : ℕ) (hrank : m ≤ (classesOfOrder (2^m)).ncard) :
    (let exponent := (Finset.range (m + 1)).sup fun d =>
      let r := m - d
      r * (d * (d + 1) / 2 - r) - d ^ 2
     max m (2 ^ exponent)) ≤ (classesOfOrder (2^m)).ncard :=
  max_le hrank (square_sup_lower m)

end Erdos1160Certificate

-- Source module CompleteLower
namespace Erdos1160Certificate

/-- The submitted lower-bound hypothesis expanded at the definition of
Erdos1160.g, which counts isomorphism classes in Mathlib's FiniteGrp. -/
theorem complete_lower :
    let lower := fun (m : ℕ) =>
      let exponent := (Finset.range (m+1)).sup fun d =>
        let r := m-d
        r*(d*(d+1)/2-r)-d^2
      max m (2^exponent)
    ∀ m : ℕ, 4 ≤ m → lower m ≤
      (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 2^m}).ncard := by
  dsimp only
  intro m _
  exact square_max_lower m (LinearLower.linear_lower m)

end Erdos1160Certificate

-- Source module OrderNineActions
namespace Erdos1160Certificate.Semiprime
open OfficialCount

/-- All actions on the 7-kernel can be compared by their additive mod-six encoding. -/
noncomputable def autSevenEquiv : MulAut (Cp 7) ≃* Cp 6 := by
  let : Fact (7:ℕ).Prime := ⟨by decide⟩
  have hc : Nat.card (MulAut (Cp 7)) = 6 := by
    let : IsCyclic (Cp 7) := isCyclic_of_prime_card (card_cp 7)
    rw [IsCyclic.card_mulAut,card_cp]; decide
  let : IsCyclic (MulAut (Cp 7)) := cyclicAut 7
  let : IsCyclic (Cp 6) := inferInstanceAs (IsCyclic (Multiplicative (ZMod 6)))
  exact mulEquivOfCyclicCardEq (hc.trans (card_cp 6).symm)

def col (a : ZMod 6) (x : ZMod 9) := (x.val:ZMod 6)*a

theorem cyclic_eval (f : Cp 9 →* Cp 6) (x : ZMod 9) :
    (f (Multiplicative.ofAdd x)).toAdd = col (f (Multiplicative.ofAdd 1)).toAdd x := by
  have eq : (Multiplicative.ofAdd (1 : ZMod 9))^x.val = Multiplicative.ofAdd x := by
    rw [←ofAdd_nsmul,nsmul_one,ZMod.natCast_zmod_val]
  rw [←eq, map_pow, toAdd_pow, nsmul_eq_mul]; rfl

abbrev V := ZMod 3 × ZMod 3
abbrev Plane := Multiplicative V

def uvec : Plane := Multiplicative.ofAdd (1,0)
def vvec : Plane := Multiplicative.ofAdd (0,1)

def row (a b : ZMod 6) (v : V) :=
  (v.1.val : ZMod 6)*a+(v.2.val:ZMod 6)*b

theorem plane_eval (f : Plane →* Cp 6) (u : V) :
    (f (Multiplicative.ofAdd u)).toAdd = row (f uvec).toAdd (f vvec).toAdd u := by
  have eq : uvec^u.1.val*vvec^u.2.val = Multiplicative.ofAdd u := by
    apply Multiplicative.toAdd.injective
    simp [uvec,vvec,toAdd_pow,nsmul_eq_mul]
  rw [←eq,map_mul,map_pow,map_pow,toAdd_mul,toAdd_pow,toAdd_pow,nsmul_eq_mul,nsmul_eq_mul]
  rfl

def linearPair (u v : V) (x : V) : V :=
  (x.1*u.1+x.2*v.1,x.1*u.2+x.2*v.2)

def linearMap (u v : V) : Plane →* Plane where
  toFun x := Multiplicative.ofAdd (linearPair u v x.toAdd)
  map_one' := by apply Multiplicative.toAdd.injective; ext <;> simp [linearPair]
  map_mul' x y := by apply Multiplicative.toAdd.injective; ext <;> simp [linearPair,add_mul]; all_goals ring

def allowed (a : ZMod 6) := 3*a=0
instance (a : ZMod 6) : Decidable (allowed a) := inferInstanceAs (Decidable (3*a=0))

theorem plane_sig_allowed (f : Plane →* Cp 6) (z : Plane) : allowed (f z).toAdd := by
  have hz : z^3=1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow]
    apply Prod.ext <;> change 3 • (_ : ZMod 3) = 0 <;> rw [nsmul_eq_mul] <;> rw [ZMod.natCast_self,zero_mul]
  have h := congrArg Multiplicative.toAdd ((map_pow f z 3).symm.trans ((congrArg f hz).trans (map_one f)))
  simpa [allowed,toAdd_pow,nsmul_eq_mul] using h

theorem cyclic_allowed (f : Cp 9 →* Cp 6) : allowed (f (Multiplicative.ofAdd 1)).toAdd := by
  let z := f (Multiplicative.ofAdd (1:ZMod 9))
  have hz : z^9=1 := by
    rw [show z=f (Multiplicative.ofAdd (1:ZMod 9)) from rfl, ← map_pow, ←ofAdd_nsmul,nsmul_one]
    rw [ZMod.natCast_self]
    exact map_one f
  have h : (9:ZMod 6)*z.toAdd=0 := by
    have hh : 9 • z.toAdd = 0 := congrArg Multiplicative.toAdd hz
    simpa only [nsmul_eq_mul,Nat.cast_ofNat] using hh
  change 3*z.toAdd=0
  have eq : (9:ZMod 6)=3 := by decide
  rwa [eq] at h


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem compare_plane_signatures :
    ∀ a b c d : ZMod 6, allowed a → allowed b → allowed c → allowed d →
    (a=0 ∧ b=0 ↔ c=0 ∧ d=0) → ∃ u v : V,
      (∀ x y : V, linearPair u v x = linearPair u v y → x=y) ∧
      (∀ x : V, row a b x = row c d (linearPair u v x)) := by
  decide +kernel

def scaleNine (t : ZMod 9) : Cp 9 →* Cp 9 where
  toFun x := Multiplicative.ofAdd (t*x.toAdd)
  map_one' := by apply Multiplicative.toAdd.injective; simp
  map_mul' x y := by apply Multiplicative.toAdd.injective; simp [mul_add]

theorem compare_cyclic_signatures : ∀ a b : ZMod 6, allowed a → allowed b →
    (a=0 ↔ b=0) → ∃ t : ZMod 9,
      (∀ x y : ZMod 9, t*x=t*y → x=y) ∧ ∀ x : ZMod 9, col a x = col b (t*x) := by
  decide +kernel

noncomputable def sig {D : Type} [Group D] (f : D →* MulAut (Cp 7)) : D →* Cp 6 :=
  autSevenEquiv.toMonoidHom.comp f

theorem plane_sig_zero (f : Plane →* MulAut (Cp 7)) :
    ((sig f uvec).toAdd=0 ∧ (sig f vvec).toAdd=0) ↔ f=1 := by
  constructor
  · rintro ⟨h1,h2⟩
    apply MonoidHom.ext; intro x
    apply autSevenEquiv.injective
    change sig f x = _
    apply Multiplicative.toAdd.injective
    simpa [row,h1,h2] using plane_eval (sig f) x.toAdd
  · rintro rfl; simp [sig]

theorem cyclic_sig_zero (f : Cp 9 →* MulAut (Cp 7)) :
    (sig f (Multiplicative.ofAdd 1)).toAdd=0 ↔ f=1 := by
  constructor
  · intro h1
    apply MonoidHom.ext; intro x
    apply autSevenEquiv.injective
    change sig f x = _
    apply Multiplicative.toAdd.injective
    simpa [col,h1] using cyclic_eval (sig f) x.toAdd
  · rintro rfl; simp [sig]

theorem compare_plane (f g : Plane →* MulAut (Cp 7)) (same : f=1 ↔ g=1) :
    Nonempty (SemidirectProduct (Cp 7) Plane f ≃* SemidirectProduct (Cp 7) Plane g) := by
  obtain ⟨u,v,inj,changeSig⟩ := compare_plane_signatures _ _ _ _
    (plane_sig_allowed (sig f) _) (plane_sig_allowed (sig f) _)
    (plane_sig_allowed (sig g) _) (plane_sig_allowed (sig g) _)
    ((plane_sig_zero f).trans (same.trans (plane_sig_zero g).symm))
  let h := linearMap u v
  have hi : Function.Injective h := fun _ _ he => inj _ _ (congrArg Multiplicative.toAdd he)
  let e := MulEquiv.ofBijective h (Finite.injective_iff_bijective.mp hi)
  refine ⟨SemidirectProduct.congr (MulEquiv.refl _) e ?_⟩
  intro x
  have he : f x = g (e x) := by
    apply autSevenEquiv.injective
    apply Multiplicative.toAdd.injective
    exact (plane_eval (sig f) x.toAdd).trans ((changeSig x.toAdd).trans
      (plane_eval (sig g) (linearPair u v x.toAdd)).symm)
  rw [he]; rfl

theorem compare_cyclic (f g : Cp 9 →* MulAut (Cp 7)) (same : f=1 ↔ g=1) :
    Nonempty (SemidirectProduct (Cp 7) (Cp 9) f ≃* SemidirectProduct (Cp 7) (Cp 9) g) := by
  obtain ⟨t,inj,changeSig⟩ := compare_cyclic_signatures _ _
    (cyclic_allowed (sig f)) (cyclic_allowed (sig g))
    ((cyclic_sig_zero f).trans (same.trans (cyclic_sig_zero g).symm))
  let h := scaleNine t
  have hi : Function.Injective h := fun _ _ he => inj _ _ (congrArg Multiplicative.toAdd he)
  let e := MulEquiv.ofBijective h (Finite.injective_iff_bijective.mp hi)
  refine ⟨SemidirectProduct.congr (MulEquiv.refl _) e ?_⟩
  intro x
  have he : f x = g (e x) := by
    apply autSevenEquiv.injective
    apply Multiplicative.toAdd.injective
    exact (cyclic_eval (sig f) x.toAdd).trans ((changeSig x.toAdd).trans
      (cyclic_eval (sig g) (t*x.toAdd)).symm)
  rw [he]; rfl

end Erdos1160Certificate.Semiprime

-- Source module Order63
namespace Erdos1160Certificate.Semiprime
open OfficialCount RankStrata Subgroup

def planeEquiv : Multiplicative (Fin 2 → ZMod 3) ≃* Plane where
  toEquiv := finTwoArrowEquiv (ZMod 3)
  map_mul' _ _ := rfl

theorem order_nine_model (P : Type*) [Group P] [Finite P] (hc : Nat.card P=9) :
    Nonempty (P ≃* Cp 9) ∨ Nonempty (P ≃* Plane) := by
  let : Fact (3 : ℕ).Prime := ⟨by decide⟩
  have hc' : Nat.card P=3^2 := hc
  obtain ⟨d, hd,hd',hQ⟩ := exists_stratum hc' (by decide : 0<2)
  rcases (by omega : d=1 ∨ d=2) with rfl|rfl
  · let : IsCyclic P := rank_one_cyclic hQ
    left
    exact ⟨mulEquivOfCyclicCardEq (hc.trans (card_cp 9).symm)⟩
  · right
    obtain ⟨e⟩ := full_rank_model hc' hQ
    exact ⟨e.trans planeEquiv⟩

theorem order63_model (G : FiniteGrp.{0}) (hc : Nat.card G=63) :
    (∃ f : Cp 9 →* MulAut (Cp 7), Nonempty (G ≃* SemidirectProduct (Cp 7) (Cp 9) f)) ∨
    (∃ g : Plane →* MulAut (Cp 7), Nonempty (G ≃* SemidirectProduct (Cp 7) Plane g)) := by
  classical
  let : Fact (7:ℕ).Prime := ⟨by decide⟩
  let : Fact (3:ℕ).Prime := ⟨by decide⟩
  let P : Sylow 3 G := default
  let Q : Sylow 7 G := default
  have cp : Nat.card P = 9 := by rw [P.card_eq_multiplicity,hc]; decide +kernel
  have cq : Nat.card Q = 7 := by rw [Q.card_eq_multiplicity,hc]; decide +kernel
  have iq : Q.index = 9 := by
    have h := Q.toSubgroup.card_mul_index
    change Nat.card Q * Q.index = Nat.card G at h
    rw [cq,hc] at h; omega
  have c1 : Nat.card (Sylow 7 G) = 1 := by
    have hv := Q.card_dvd_index
    rw [iq] at hv
    have hm := card_sylow_modEq_one 7 G
    change Nat.card (Sylow 7 G) % 7 = 1 % 7 at hm
    have hle := Nat.le_of_dvd (by decide : 0<9) hv
    have check : ∀ k : Fin 10, k.val ∣ 9 → k.val % 7 = 1%7 → k.val=1 := by decide +kernel
    exact check ⟨Nat.card (Sylow 7 G),Nat.lt_succ_of_le hle⟩ hv hm
  let : Subsingleton (Sylow 7 G) := (Nat.card_eq_one_iff_unique.mp c1).1
  let : Q.toSubgroup.Normal := Q.normal_of_subsingleton
  have comp : IsComplement' Q.toSubgroup P.toSubgroup := by
    apply isComplement'_of_coprime
    · rw [cq,cp,hc]
    · rw [cq,cp]; decide
  let en := mulEquivOfPrimeCardEq cq (card_cp 7)
  let e := SemidirectProduct.mulEquivSubgroup comp
  rcases order_nine_model P cp with hp' | hp'
  · obtain ⟨ep⟩ := hp'
    exact Or.inl ⟨_,⟨e.symm.trans (SemidirectProduct.congr' en ep)⟩⟩
  · obtain ⟨ep⟩ := hp'
    exact Or.inr ⟨_,⟨e.symm.trans (SemidirectProduct.congr' en ep)⟩⟩

instance sd7finite {D : Type} [Group D] [Finite D] (φ : D →* MulAut (Cp 7)) :
    Finite (SemidirectProduct (Cp 7) D φ) :=
  Finite.of_equiv (Cp 7 × D) SemidirectProduct.equivProd.symm

def actionSet (D : Type) [Group D] [Finite D] : Set IsoClass :=
  Set.range fun φ : D →* MulAut (Cp 7) => classOf (FiniteGrp.of (SemidirectProduct (Cp 7) D φ))

theorem actionSet_bound (D : Type) [Group D] [Finite D]
    (compare : ∀ f g : D →* MulAut (Cp 7), (f=1 ↔ g=1) →
      Nonempty (SemidirectProduct (Cp 7) D f ≃* SemidirectProduct (Cp 7) D g)) :
    (actionSet D).ncard ≤ 2 := by
  classical
  let cls (φ : D →* MulAut (Cp 7)) := classOf (FiniteGrp.of (SemidirectProduct (Cp 7) D φ))
  have eqv (f g : D →* MulAut (Cp 7)) (same : f=1 ↔ g=1) : cls f=cls g := by
    obtain ⟨e⟩ := compare f g same
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv
      (G:=FiniteGrp.of (SemidirectProduct (Cp 7) D f))
      (H:=FiniteGrp.of (SemidirectProduct (Cp 7) D g)) e)
  by_cases h : ∃ g : D →* MulAut (Cp 7), g≠1
  · obtain ⟨g,hg⟩ := h
    have hsub : actionSet D ⊆ {cls 1,cls g} := by
      rintro _ ⟨f,rfl⟩
      by_cases hf : f=1
      · subst f; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (eqv f g (by simp [hg,hf])))
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by
      by_cases he : cls 1=cls g
      · simp [he]
      · exact (Set.ncard_pair he).le)
  · have hsub : actionSet D ⊆ {cls 1} := by
      rintro _ ⟨f,rfl⟩
      have hf : f=1 := Classical.byContradiction fun h' => h ⟨_,h'⟩
      subst f; rfl
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)

theorem all_order_63 : (classesOfOrder 63).ncard ≤ 4 := by
  classical
  have sub : classesOfOrder 63 ⊆ actionSet (Cp 9) ∪ actionSet Plane := by
    rintro _ ⟨G,hc,rfl⟩
    rcases order63_model G hc with ⟨f,⟨e⟩⟩ | ⟨g,⟨e⟩⟩
    · exact Or.inl ⟨f,Quotient.sound (finiteGrp_iso_of_mulEquiv (G:=FiniteGrp.of
        (SemidirectProduct (Cp 7) (Cp 9) f)) (H:=G) e.symm)⟩
    · exact Or.inr ⟨g,Quotient.sound (finiteGrp_iso_of_mulEquiv (G:=FiniteGrp.of
        (SemidirectProduct (Cp 7) Plane g)) (H:=G) e.symm)⟩
  have hfin (D : Type) [Group D] [Finite D] : (actionSet D).Finite := by
    let : Finite (D →* MulAut (Cp 7)) := Finite.of_injective (fun f : D →* MulAut (Cp 7) => (f : D → MulAut (Cp 7))) DFunLike.coe_injective
    exact Set.finite_range _
  exact (Set.ncard_le_ncard sub ((hfin _).union (hfin _))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (actionSet_bound _ compare_cyclic)
      (actionSet_bound _ compare_plane)))

end Erdos1160Certificate.Semiprime


namespace Erdos1160Certificate.Upper
open OfficialCount

theorem solvable_le_all (n : ℕ) : (solvableClasses n).ncard ≤ (classesOfOrder n).ncard := by
  apply Set.ncard_le_ncard _ (finite_groups_of_order n)
  rintro _ ⟨G, ⟨h,_⟩, rfl⟩
  exact ⟨G,h,rfl⟩

end Erdos1160Certificate.Upper

namespace Erdos1160Certificate.Upper
open OfficialCount

def binaryLower (m : ℕ) :=
  let exponent := (Finset.range (m+1)).sup fun d =>
    let r := m-d
    r*(d*(d+1)/2-r)-d^2
  max m (2^exponent)

end Erdos1160Certificate.Upper
-- Source module FastFactorWindow
namespace Erdos1160Certificate.Upper.FastFactor
open Finset

def primorial16 : ℕ := 30030
def primorial256 : ℕ :=
  64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230

private theorem dvd_primorial16 :
    (List.range 17).all (fun d => decide (d.Prime → d ∣ primorial16)) = true := by
  decide +kernel

private theorem dvd_primorial256 :
    (List.range 257).all (fun d => decide (d.Prime → d ∣ primorial256)) = true := by
  decide +kernel

def primeTest (p : ℕ) : Bool :=
  if p ≤ 16 then
    p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13
  else if p ≤ 256 then
    p.gcd primorial16 == 1
  else
    decide (p ≤ 65536) && (p.gcd primorial256 == 1)

theorem primeTest_sound {p : ℕ} (h : primeTest p = true) : p.Prime := by
  unfold primeTest at h
  split_ifs at h with h1 h2
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide
  · simp only [beq_iff_eq] at h
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have hmp : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hmle : p.minFac ≤ 16 := by nlinarith only [hsq, h2]
    have hd1 : p.minFac ∣ primorial16 :=
      of_decide_eq_true (List.all_eq_true.mp dvd_primorial16 p.minFac (List.mem_range.mpr (by omega))) hmp
    have hd3 : p.minFac ∣ p.gcd primorial16 := Nat.dvd_gcd (Nat.minFac_dvd p) hd1
    rw [h] at hd3
    exact hmp.ne_one (Nat.dvd_one.mp hd3)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hb, hg⟩ := h
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have hmp : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hmle : p.minFac ≤ 256 := by nlinarith only [hsq, hb]
    have hd1 : p.minFac ∣ primorial256 :=
      of_decide_eq_true (List.all_eq_true.mp dvd_primorial256 p.minFac (List.mem_range.mpr (by omega))) hmp
    have hd3 : p.minFac ∣ p.gcd primorial256 := Nat.dvd_gcd (Nat.minFac_dvd p) hd1
    rw [hg] at hd3
    exact hmp.ne_one (Nat.dvd_one.mp hd3)

def oddPrimes256 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

def divPow : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, n, e => (n, e)
  | fuel + 1, p, n, e => if n % p == 0 then divPow fuel p (n / p) (e + 1) else (n, e)

def factorPairs : List ℕ → ℕ → List (ℕ × ℕ)
  | [], n => if n ≤ 1 then [] else [(n, 1)]
  | p :: ps, n =>
    if n ≤ 1 then []
    else if n < p * p then [(n, 1)]
    else if n % p == 0 then
      let r := divPow 16 p (n / p) 1
      (p, r.2) :: factorPairs ps r.1
    else factorPairs ps n

def strictlySortedPos : List (ℕ × ℕ) → Bool
  | [] => true
  | [(p, e)] => decide (0 < e) && primeTest p
  | (p, e) :: (q, f) :: rest =>
      decide (0 < e) && decide (p < q) && primeTest p && strictlySortedPos ((q, f) :: rest)

def pairsProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * pairsProd rest

def validPairs (ps : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  strictlySortedPos ps && (pairsProd ps == n)

def expandPairs : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (p, e) :: rest => List.replicate e p ++ expandPairs rest

theorem expandPairs_prod (ps : List (ℕ × ℕ)) : (expandPairs ps).prod = pairsProd ps := by
  induction ps with
  | nil => rfl
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    simp [expandPairs, pairsProd, List.prod_append, List.prod_replicate, ih]

theorem strictlySortedPos_all {ps : List (ℕ × ℕ)} (h : strictlySortedPos ps = true) :
    (∀ pe ∈ ps, 0 < pe.2 ∧ pe.1.Prime) ∧ (ps.map Prod.fst).Pairwise (· < ·) := by
  induction ps with
  | nil => simp
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    cases rest with
    | nil =>
      simp only [strictlySortedPos, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨?_, by simp⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨h.1, primeTest_sound h.2⟩
    | cons qf tail =>
      rcases qf with ⟨q, f⟩
      simp only [strictlySortedPos, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨he, hpq⟩, hpt⟩, hrest⟩ := h
      obtain ⟨hall, hpw⟩ := ih hrest
      have hhead : ∀ x ∈ (q, f) :: tail, p < x.1 := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact hpq
        · have hlt : q < x.1 :=
            (List.pairwise_cons.mp hpw).1 x.1 (List.mem_map.mpr ⟨x, hmem, rfl⟩)
          exact lt_trans hpq hlt
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact ⟨he, primeTest_sound hpt⟩
        · exact hall x (List.mem_cons.mpr hmem)
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, hpw⟩
        intro r hr
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        exact hhead x hx

theorem expandPairs_prime {ps : List (ℕ × ℕ)} (hall : ∀ pe ∈ ps, pe.1.Prime) :
    ∀ p ∈ expandPairs ps, p.Prime := by
  induction ps with
  | nil => intro p hp; simp [expandPairs] at hp
  | cons pe rest ih =>
    rcases pe with ⟨q, e⟩
    intro p hp
    simp only [expandPairs, List.mem_append, List.mem_replicate] at hp
    rcases hp with ⟨_, rfl⟩ | hmem
    · exact hall (p, e) (List.mem_cons_self ..)
    · exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) p hmem

theorem expandPairs_perm {ps : List (ℕ × ℕ)} {n : ℕ} (h : validPairs ps n = true) :
    (expandPairs ps).Perm n.primeFactorsList := by
  rw [validPairs, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hall, _⟩ := strictlySortedPos_all h.1
  exact Nat.primeFactorsList_unique (expandPairs_prod ps |>.trans h.2)
    (expandPairs_prime fun x hx => (hall x hx).2)

theorem mem_expandPairs_iff {ps : List (ℕ × ℕ)} (hpos : ∀ pe ∈ ps, 0 < pe.2) (p : ℕ) :
    p ∈ expandPairs ps ↔ p ∈ ps.map Prod.fst := by
  induction ps with
  | nil => simp [expandPairs]
  | cons pe rest ih =>
    rcases pe with ⟨q, e⟩
    have he : 0 < e := hpos (q, e) (List.mem_cons_self ..)
    simp only [expandPairs, List.mem_append, List.mem_replicate, List.map_cons, List.mem_cons]
    rw [ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx))]
    constructor
    · rintro (⟨_, rfl⟩ | hmem)
      · exact Or.inl rfl
      · exact Or.inr hmem
    · rintro (rfl | hmem)
      · exact Or.inl ⟨he.ne', rfl⟩
      · exact Or.inr hmem

theorem count_expandPairs_of_not_mem {ps : List (ℕ × ℕ)} {p : ℕ} (h : p ∉ ps.map Prod.fst) :
    (expandPairs ps).count p = 0 := by
  induction ps with
  | nil => simp [expandPairs]
  | cons pe rest ih =>
    rcases pe with ⟨q, e⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [expandPairs, List.count_append, List.count_replicate, beq_iff_eq,
      if_neg (Ne.symm h.1), zero_add]
    exact ih h.2

theorem count_expandPairs_eq {ps : List (ℕ × ℕ)} (hpw : (ps.map Prod.fst).Nodup)
    {p e : ℕ} (hmem : (p, e) ∈ ps) : (expandPairs ps).count p = e := by
  induction ps with
  | nil => simp at hmem
  | cons qf rest ih =>
    rcases qf with ⟨q, f⟩
    simp only [List.map_cons, List.nodup_cons] at hpw
    simp only [List.mem_cons] at hmem
    simp only [expandPairs, List.count_append, List.count_replicate, beq_iff_eq]
    rcases hmem with hEq | hIn
    · cases hEq
      simp [count_expandPairs_of_not_mem hpw.1]
    · have hne : q ≠ p := fun heq => hpw.1 (heq ▸ List.mem_map.mpr ⟨(p, e), hIn, rfl⟩)
      simp [hne, ih hpw.2 hIn]

def val : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, p, n => if n % p == 0 then val k p (n / p) + 1 else 0

theorem val_eq (k : ℕ) {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hb : n < p ^ (k + 1)) :
    val k p n = n.factorization p := by
  induction k generalizing n with
  | zero =>
    simp only [val]
    symm
    exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
      (Nat.lt_of_lt_of_le (by simpa using hb : n < p) (Nat.le_of_dvd hn.bot_lt hd)).false
  | succ k ih =>
    simp only [val, beq_iff_eq]
    split_ifs with h
    · have hd := Nat.dvd_of_mod_eq_zero h
      have hpos := Nat.div_pos (Nat.le_of_dvd hn.bot_lt hd) hp.pos
      have hbound : n / p < p ^ (k + 1) := by
        rw [Nat.div_lt_iff_lt_mul hp.pos]
        simpa only [pow_succ p (k + 1)] using hb
      rw [ih hpos.ne' hbound]
      have f := congrArg (fun m : ℕ => m.factorization p) (Nat.div_mul_cancel hd)
      simpa only [Nat.factorization_mul hpos.ne' hp.ne_zero, Finsupp.add_apply, hp.factorization_self] using f
    · exact (Nat.factorization_eq_zero_of_not_dvd (fun hd => h (Nat.mod_eq_zero_of_dvd hd))).symm

def crossSum (p q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, qpow => val 16 p (qpow - 1) + crossSum p q k (qpow * q)

theorem crossSum_eq (p q : ℕ) : ∀ (k j : ℕ),
    crossSum p q k (q ^ (j + 1)) = ∑ i ∈ range k, val 16 p (q ^ (j + i + 1) - 1)
  | 0, _ => by simp [crossSum]
  | k + 1, j => by
    simp only [crossSum, Finset.sum_range_succ']
    have hpow : q ^ (j + 1) * q = q ^ ((j + 1) + 1) := (pow_succ q (j + 1)).symm
    rw [hpow, crossSum_eq p q k (j + 1), Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hidx : j + 1 + i + 1 = j + (i + 1) + 1 := by omega
    rw [hidx]

def innerCrossSum (p : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (q, eq) :: rest => (if q == p then 0 else crossSum p q eq q) + innerCrossSum p rest

def sumExp : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, e) :: rest => e + sumExp rest

def smallFact : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 24
  | 5 => 120
  | 6 => 720
  | 7 => 5040
  | 8 => 40320
  | 9 => 362880
  | 10 => 3628800
  | n + 1 => (n + 1) * smallFact n

theorem smallFact_eq : ∀ n, smallFact n = n.factorial
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | n + 11 => by
    have ih := smallFact_eq (n + 10)
    change (n + 11) * smallFact (n + 10) = (n + 11).factorial
    rw [ih]
    rfl

def prodFact : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_, e) :: rest => smallFact e * prodFact rest

def weightPairs (all : List (ℕ × ℕ)) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, ep) :: rest =>
      p ^ (cubicMass ep + ep * innerCrossSum p all) * weightPairs all rest

def fastProductPairs (ps : List (ℕ × ℕ)) : ℕ :=
  (smallFact (sumExp ps) / prodFact ps) * weightPairs ps ps

private theorem fold_sum_eq {ps : List (ℕ × ℕ)} (hnd : (ps.map Prod.fst).Nodup)
    (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (hg : ∀ pe ∈ ps, g pe.1 pe.2 = f pe.1) :
    (ps.foldr (fun pe acc => g pe.1 pe.2 + acc) 0) = ∑ p ∈ (ps.map Prod.fst).toFinset, f p := by
  induction ps with
  | nil => simp
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldr_cons, List.map_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hnd.1)]
    rw [hg (p, e) (List.mem_cons_self ..), ih hnd.2 (fun x hx => hg x (List.mem_cons_of_mem _ hx))]

private theorem fold_prod_eq {ps : List (ℕ × ℕ)} (hnd : (ps.map Prod.fst).Nodup)
    (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (hg : ∀ pe ∈ ps, g pe.1 pe.2 = f pe.1) :
    (ps.foldr (fun pe acc => g pe.1 pe.2 * acc) 1) = ∏ p ∈ (ps.map Prod.fst).toFinset, f p := by
  induction ps with
  | nil => simp
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldr_cons, List.map_cons, List.toFinset_cons]
    rw [Finset.prod_insert (by simpa using hnd.1)]
    rw [hg (p, e) (List.mem_cons_self ..), ih hnd.2 (fun x hx => hg x (List.mem_cons_of_mem _ hx))]

theorem fastProductPairs_eq {ps : List (ℕ × ℕ)} {n : ℕ}
    (hc : validPairs ps n = true) (hn : n ≠ 0) (limit : n ≤ 65536) :
    fastProductPairs ps = factorOrderings n * factorWeights n := by
  have perm := expandPairs_perm hc
  rw [validPairs, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hall, hpw⟩ := strictlySortedPos_all hc.1
  have hnd : (ps.map Prod.fst).Nodup := hpw.imp ne_of_lt
  have hS : (ps.map Prod.fst).toFinset = n.primeFactors := by
    ext p
    rw [List.mem_toFinset, ← mem_expandPairs_iff (fun x hx => (hall x hx).1) p]
    simpa only [Nat.primeFactors, List.mem_toFinset] using perm.mem_iff
  have hfac : ∀ pe ∈ ps, pe.2 = n.factorization pe.1 := by
    intro pe hpe
    have hc1 := count_expandPairs_eq hnd hpe
    have hc2 := (perm.count_eq pe.1).trans Nat.primeFactorsList_count_eq
    exact hc1.symm.trans hc2
  have hsum : sumExp ps = ∑ p ∈ n.primeFactors, n.factorization p := by
    have hfold : sumExp ps = ps.foldr (fun pe acc => pe.2 + acc) 0 := by
      clear hall hpw hnd hS hfac perm hc
      induction ps with
      | nil => rfl
      | cons pe rest ih => rcases pe with ⟨p, e⟩; simp [sumExp, ih]
    rw [hfold, fold_sum_eq hnd (fun p => n.factorization p) (fun _ e => e) hfac, hS]
  have hpf : prodFact ps = ∏ p ∈ n.primeFactors, (n.factorization p).factorial := by
    have hfold : prodFact ps = ps.foldr (fun pe acc => smallFact pe.2 * acc) 1 := by
      clear hall hpw hnd hS hfac perm hc hsum
      induction ps with
      | nil => rfl
      | cons pe rest ih => rcases pe with ⟨p, e⟩; simp [prodFact, ih]
    rw [hfold, fold_prod_eq hnd (fun p => (n.factorization p).factorial) (fun _ e => smallFact e)
      (fun pe hpe => by rw [smallFact_eq, hfac pe hpe]), hS]
  have hord : smallFact (sumExp ps) / prodFact ps = factorOrderings n := by
    rw [smallFact_eq, hsum, hpf]
    unfold factorOrderings
    have hspec := Nat.multinomial_spec n.primeFactors (fun p => n.factorization p)
    have hpos : 0 < ∏ p ∈ n.primeFactors, (n.factorization p).factorial :=
      Finset.prod_pos (fun p _ => Nat.factorial_pos _)
    rw [← hspec, Nat.mul_div_cancel_left _ hpos]
  have hcross : ∀ p ∈ n.primeFactors, ∀ pe ∈ ps,
      crossSum p pe.1 pe.2 pe.1 = crossMass n p pe.1 := by
    intro p hp pe hpe
    have hq : pe.1 ∈ n.primeFactors := by
      rw [← hS, List.mem_toFinset]; exact List.mem_map.mpr ⟨pe, hpe, rfl⟩
    have hcs := crossSum_eq p pe.1 pe.2 0
    simp only [Nat.zero_add, pow_one] at hcs
    rw [hcs]
    unfold crossMass
    rw [← hfac pe hpe]
    apply Finset.sum_congr rfl
    intro i hi
    have qp := Nat.prime_of_mem_primeFactors hq
    have pp := Nat.prime_of_mem_primeFactors hp
    have hle : pe.1 ^ (i + 1) ≤ n := (Nat.pow_le_pow_right qp.pos (by
      rw [hfac pe hpe] at hi; exact Finset.mem_range.mp hi)).trans
      (Nat.le_of_dvd hn.bot_lt (Nat.ordProj_dvd n pe.1))
    have hne := Nat.sub_ne_zero_of_lt (one_lt_pow₀ qp.one_lt (Nat.succ_ne_zero i))
    apply val_eq 16 pp hne
    have hpow : (2 : ℕ) ^ 17 ≤ p ^ 17 := Nat.pow_le_pow_left pp.two_le _
    change pe.1 ^ (i + 1) - 1 < p ^ 17
    exact lt_of_le_of_lt (Nat.sub_le _ _)
      (hle.trans_lt (limit.trans_lt (lt_of_lt_of_le (by decide : 65536 < 2 ^ 17) hpow)))
  have hinner : ∀ p ∈ n.primeFactors, innerCrossSum p ps = crossTotal n p := by
    intro p hp
    have hfold : innerCrossSum p ps =
        ps.foldr (fun qe acc => (if qe.1 == p then 0 else crossSum p qe.1 qe.2 qe.1) + acc) 0 := by
      clear hall hpw hnd hS hfac perm hc hsum hpf hord hcross hp
      induction ps with
      | nil => rfl
      | cons qe rest ih => rcases qe with ⟨q, eq⟩; simp [innerCrossSum, ih]
    rw [hfold, fold_sum_eq hnd (fun q => if q = p then 0 else crossMass n p q)
      (fun q eq => if q == p then 0 else crossSum p q eq q) (fun qe hqe => by
        by_cases hqp : qe.1 = p
        · simp [hqp]
        · simp [hqp, hcross p hp qe hqe]), hS]
    unfold crossTotal
    rw [← Finset.sum_erase_add _ _ hp, if_pos rfl, add_zero]
    apply Finset.sum_congr rfl
    intro q hq
    rw [if_neg (Finset.mem_erase.mp hq).1]
  have hwt : weightPairs ps ps = factorWeights n := by
    have hfold : ∀ L : List (ℕ × ℕ), weightPairs ps L =
        L.foldr (fun pe acc => pe.1 ^ (cubicMass pe.2 + pe.2 * innerCrossSum pe.1 ps) * acc) 1 := by
      intro L
      induction L with
      | nil => rfl
      | cons pe rest ih => rcases pe with ⟨p, e⟩; simp [weightPairs, ih]
    rw [hfold ps, fold_prod_eq hnd (fun p => p ^ primeWeight n p)
      (fun p e => p ^ (cubicMass e + e * innerCrossSum p ps)) (fun pe hpe => by
        have hp : pe.1 ∈ n.primeFactors := by
          rw [← hS, List.mem_toFinset]; exact List.mem_map.mpr ⟨pe, hpe, rfl⟩
        simp only [primeWeight, hfac pe hpe, hinner pe.1 hp]), hS]
    rfl
  unfold fastProductPairs
  rw [hord, hwt]

def isPowThree : List (ℕ × ℕ) → Bool
  | [(3, _)] => true
  | _ => false

def fastTest (bound n : ℕ) : Bool :=
  let ps := factorPairs oddPrimes256 n
  validPairs ps n && (isPowThree ps || decide (fastProductPairs ps ≤ bound))

theorem fastTest_spec {bound n : ℕ} (hn : n ≠ 0) (limit : n ≤ 65536)
    (h : fastTest bound n = true) :
    n = 3 ^ (n.factorization 3) ∨ factorOrderings n * factorWeights n ≤ bound := by
  unfold fastTest at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hv, hchk | hchk⟩ := h
  · left
    cases hps : factorPairs oddPrimes256 n with
    | nil => simp [hps, isPowThree] at hchk
    | cons pe rest =>
      rcases pe with ⟨p, e⟩
      cases rest with
      | cons _ _ => simp [hps, isPowThree] at hchk
      | nil =>
        have hp3 : p = 3 := by
          rw [hps] at hchk
          unfold isPowThree at hchk
          split at hchk <;> simp_all
        subst hp3
        rw [hps, validPairs, Bool.and_eq_true, beq_iff_eq] at hv
        have hne : 3 ^ e = n := by simpa [pairsProd] using hv.2
        have hfac : n.factorization 3 = e := by
          rw [← hne, Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
        rw [hfac, hne]
  · right
    rw [← fastProductPairs_eq hv hn limit]
    exact of_decide_eq_true hchk

end Erdos1160Certificate.Upper.FastFactor

namespace Erdos1160Certificate.Upper
open OfficialCount

private theorem sum_primeFactors_one {n p : ℕ} (hs : n.primeFactors = {p}) (f : ℕ → ℕ) :
    (∑ r : n.primeFactors, f r.1) = f p := by
  rw [Finset.sum_coe_sort n.primeFactors f, hs, Finset.sum_singleton]

private theorem sum_primeFactors_two {n p q : ℕ} (hpq : p ≠ q)
    (hs : n.primeFactors = {p, q}) (f : ℕ → ℕ) :
    (∑ r : n.primeFactors, f r.1) = f p + f q := by
  rw [Finset.sum_coe_sort n.primeFactors f, hs, Finset.sum_pair hpq]

private theorem solv_9 : (solvableClasses 9).ncard ≤ 2 :=
  (solvable_le_all 9).trans (OMA.R_Erdos1160_erdos_1160_R1_H1_R1.g_prime_sq_le_two (by decide : Nat.Prime 3))

private theorem solv_25 : (solvableClasses 25).ncard ≤ 2 :=
  (solvable_le_all 25).trans (OMA.R_Erdos1160_erdos_1160_R1_H1_R1.g_prime_sq_le_two (by decide : Nat.Prime 5))

private theorem solv_15 : (solvableClasses 15).ncard ≤ 1 :=
  (solvable_le_all 15).trans
    (OMA.R_Erdos1160_erdos_1160_R1_H1_R1.g_semiprime_le_one (p := 3) (q := 5) (by decide) (by decide) (by decide) (by decide))

private theorem solv_39 : (solvableClasses 39).ncard ≤ 2 :=
  (solvable_le_all 39).trans
    (OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.g_semiprime_le_two (p := 3) (q := 13) (by decide) (by decide) (by decide))

private theorem solv_27 : (solvableClasses 27).ncard ≤ 5 :=
  (solvable_le_all 27).trans (CubeHelper.g_prime_cube_le_five (by decide : Nat.Prime 3) (by decide))

private theorem solv_63 : (solvableClasses 63).ncard ≤ 4 :=
  (solvable_le_all 63).trans Semiprime.all_order_63

private theorem solv_45 : (solvableClasses 45).ncard ≤ 6 := by
  have hstep := numerical_step 45 (by decide)
  rw [sum_primeFactors_two (p := 3) (q := 5) (by decide) (by decide +kernel)
    (fun p => (solvableClasses (45 / p)).ncard * p ^ liftExponent (45 / p) p)] at hstep
  have h1 : liftExponent 15 3 = 1 := by decide +kernel
  have h2 : liftExponent 9 5 = 0 := by decide +kernel
  have ha := solv_15
  have hb := solv_9
  have hstep' : (solvableClasses 45).ncard ≤
      (solvableClasses 15).ncard * 3 ^ liftExponent 15 3 +
      (solvableClasses 9).ncard * 5 ^ liftExponent 9 5 := hstep
  rw [h1, h2] at hstep'
  omega

private theorem solv_75 : (solvableClasses 75).ncard ≤ 32 := by
  have hstep := forced_least_step 75 3 (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : liftExponent 25 3 = 1 := by decide +kernel
  have ha := solv_25
  have hstep' : (solvableClasses 75).ncard ≤ (solvableClasses 25).ncard * 3 ^ liftExponent 25 3 := hstep
  rw [h1] at hstep'
  omega

private theorem solv_117 : (solvableClasses 117).ncard ≤ 32 := by
  have hstep := numerical_step 117 (by decide)
  rw [sum_primeFactors_two (p := 3) (q := 13) (by decide) (by decide +kernel)
    (fun p => (solvableClasses (117 / p)).ncard * p ^ liftExponent (117 / p) p)] at hstep
  have h1 : liftExponent 39 3 = 2 := by decide +kernel
  have h2 : liftExponent 9 13 = 0 := by decide +kernel
  have ha := solv_39
  have hb := solv_9
  have hstep' : (solvableClasses 117).ncard ≤
      (solvableClasses 39).ncard * 3 ^ liftExponent 39 3 +
      (solvableClasses 9).ncard * 13 ^ liftExponent 9 13 := hstep
  rw [h1, h2] at hstep'
  omega

private theorem solv_189 : (solvableClasses 189).ncard ≤ 2048 := by
  have hstep := numerical_step 189 (by decide)
  rw [sum_primeFactors_two (p := 3) (q := 7) (by decide) (by decide +kernel)
    (fun p => (solvableClasses (189 / p)).ncard * p ^ liftExponent (189 / p) p)] at hstep
  have h1 : liftExponent 63 3 = 4 := by decide +kernel
  have h2 : liftExponent 27 7 = 0 := by decide +kernel
  have ha := solv_63
  have hb := solv_27
  have hstep' : (solvableClasses 189).ncard ≤
      (solvableClasses 63).ncard * 3 ^ liftExponent 63 3 +
      (solvableClasses 27).ncard * 7 ^ liftExponent 27 7 := hstep
  rw [h1, h2] at hstep'
  omega

private theorem solv_81_coarse : (solvableClasses 81).ncard ≤ 3645 := by
  have hstep := numerical_step 81 (by decide)
  rw [sum_primeFactors_one (p := 3) (by decide +kernel)
    (fun p => (solvableClasses (81 / p)).ncard * p ^ liftExponent (81 / p) p)] at hstep
  have h1 : liftExponent 27 3 = 6 := by decide +kernel
  have hpow : (3 : ℕ) ^ 6 = 729 := by decide
  have ha := solv_27
  have hstep' : (solvableClasses 81).ncard ≤ (solvableClasses 27).ncard * 3 ^ liftExponent 27 3 := hstep
  rw [h1, hpow] at hstep'
  exact hstep'.trans ((Nat.mul_le_mul_right 729 ha).trans (by decide))

private theorem solv_135 : (solvableClasses 135).ncard ≤ 324 := by
  have h1 := explicit_product_bound 135 (by decide)
  have h2 : FastFactor.fastProductPairs [(3, 3), (5, 1)] = factorOrderings 135 * factorWeights 135 :=
    FastFactor.fastProductPairs_eq (by decide +kernel) (by decide) (by decide)
  have h3 : FastFactor.fastProductPairs [(3, 3), (5, 1)] ≤ 324 := by decide +kernel
  omega

private theorem solv_405 : (solvableClasses 405).ncard ≤ 524288 := by
  have hstep := numerical_step 405 (by decide)
  rw [sum_primeFactors_two (p := 3) (q := 5) (by decide) (by decide +kernel)
    (fun p => (solvableClasses (405 / p)).ncard * p ^ liftExponent (405 / p) p)] at hstep
  have h1 : liftExponent 135 3 = 6 := by decide +kernel
  have h2 : liftExponent 81 5 = 1 := by decide +kernel
  have hpow : (3 : ℕ) ^ 6 = 729 := by decide
  have ha := solv_135
  have hb := solv_81_coarse
  have hstep' : (solvableClasses 405).ncard ≤
      (solvableClasses 135).ncard * 3 ^ liftExponent 135 3 +
      (solvableClasses 81).ncard * 5 ^ liftExponent 81 5 := hstep
  rw [h1, h2, hpow, pow_one] at hstep'
  exact hstep'.trans ((Nat.add_le_add (Nat.mul_le_mul_right 729 ha) (Nat.mul_le_mul_right 5 hb)).trans (by decide))

def isPrimeCubePairs : List (ℕ × ℕ) → Bool
  | [(_, 3)] => true
  | _ => false

def smallFastTest (B : ℕ) (ex : List ℕ) (n : ℕ) : Bool :=
  if n ∈ ex then true
  else
    let ps := FastFactor.factorPairs FastFactor.oddPrimes256 n
    FastFactor.validPairs ps n &&
      (decide (FastFactor.sumExp ps ≤ 2) ||
       isPrimeCubePairs ps ||
       decide (FastFactor.fastProductPairs ps ≤ B))

theorem smallFastTest_spec {B n : ℕ} {ex : List ℕ} (hn1 : 1 < n) (hlim : n ≤ 65536)
    (hodd : Odd n) (hnp : ¬ n.Prime)
    (hp2 : ∀ p : ℕ, p.Prime → n ≠ p ^ 2)
    (hpq : ∀ p q : ℕ, p.Prime → q.Prime → p < q → n ≠ p * q)
    (hnex : n ∉ ex)
    (h : smallFastTest B ex n = true) :
    (∃ p : ℕ, p.Prime ∧ Odd p ∧ n = p ^ 3) ∨ factorOrderings n * factorWeights n ≤ B := by
  unfold smallFastTest at h
  simp only [hnex, ↓reduceIte] at h
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  obtain ⟨hv, (hsum | hcube) | hprod⟩ := h
  · exfalso
    have hsum' := of_decide_eq_true hsum
    have hv' := hv
    rw [FastFactor.validPairs, Bool.and_eq_true, beq_iff_eq] at hv'
    obtain ⟨hall, hpw⟩ := FastFactor.strictlySortedPos_all hv'.1
    generalize hps : FastFactor.factorPairs FastFactor.oddPrimes256 n = ps at hsum' hv' hall hpw
    match ps with
    | [] =>
      simp [FastFactor.pairsProd] at hv'
      omega
    | [(p, e)] =>
      have he1 : 0 < e := (hall (p, e) (List.mem_cons_self ..)).1
      have hp : p.Prime := (hall (p, e) (List.mem_cons_self ..)).2
      simp only [FastFactor.sumExp, Nat.add_zero] at hsum'
      have hne : p ^ e = n := by simpa [FastFactor.pairsProd] using hv'.2
      have : e = 1 ∨ e = 2 := by omega
      rcases this with rfl | rfl
      · rw [pow_one] at hne; exact hnp (hne ▸ hp)
      · exact hp2 p hp hne.symm
    | [(p, e), (q, f)] =>
      have he1 : 0 < e := (hall (p, e) (List.mem_cons_self ..)).1
      have hp : p.Prime := (hall (p, e) (List.mem_cons_self ..)).2
      have hf1 : 0 < f := (hall (q, f) (by simp)).1
      have hq : q.Prime := (hall (q, f) (by simp)).2
      simp only [FastFactor.sumExp, Nat.add_zero] at hsum'
      have he : e = 1 := by omega
      have hf : f = 1 := by omega
      subst he; subst hf
      have hlt : p < q := (List.pairwise_cons.mp hpw).1 q (by simp)
      have hne : p * q = n := by simpa [FastFactor.pairsProd, pow_one, mul_one] using hv'.2
      exact hpq p q hp hq hlt hne.symm
    | (p, e) :: (q, f) :: (r, g) :: rest =>
      have he1 : 0 < e := (hall (p, e) (by simp)).1
      have hf1 : 0 < f := (hall (q, f) (by simp)).1
      have hg1 : 0 < g := (hall (r, g) (by simp)).1
      simp only [FastFactor.sumExp] at hsum'
      omega
  · left
    have hv' := hv
    rw [FastFactor.validPairs, Bool.and_eq_true, beq_iff_eq] at hv'
    obtain ⟨hall, _⟩ := FastFactor.strictlySortedPos_all hv'.1
    cases hps : FastFactor.factorPairs FastFactor.oddPrimes256 n with
    | nil => simp [hps, isPrimeCubePairs] at hcube
    | cons pe rest =>
      rcases pe with ⟨p, e⟩
      cases rest with
      | cons _ _ => simp [hps, isPrimeCubePairs] at hcube
      | nil =>
        have he3 : e = 3 := by
          rw [hps] at hcube
          unfold isPrimeCubePairs at hcube
          split at hcube <;> simp_all
        subst he3
        have hp : p.Prime := (hall (p, 3) (by simp [hps])).2
        rw [hps] at hv'
        have hne : p ^ 3 = n := by simpa [FastFactor.pairsProd] using hv'.2
        have hodd_p : Odd p := by
          by_contra heven
          rw [Nat.not_odd_iff_even] at heven
          have : Even (p ^ 3) := heven.pow_of_ne_zero (by decide)
          rw [hne] at this
          exact (Nat.not_even_iff_odd.mpr hodd) this
        exact ⟨p, hp, hodd_p, hne.symm⟩
  · right
    rw [← FastFactor.fastProductPairs_eq hv (by omega) hlim]
    exact of_decide_eq_true hprod

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem check_m5 :
    (List.range 8).all (fun i => smallFastTest 5 [] (16 + 2 * i + 1)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem check_m6 :
    (List.range 16).all (fun i => smallFastTest 6 [45, 63] (32 + 2 * i + 1)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem check_m7 :
    (List.range 32).all (fun i => smallFastTest 32 [75, 81, 117] (64 + 2 * i + 1)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem check_m8 :
    (List.range 64).all (fun i => smallFastTest 2048 [189, 243] (128 + 2 * i + 1)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem check_m9 :
    (List.range 128).all (fun i => smallFastTest 524288 [405] (256 + 2 * i + 1)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem check_m10 :
    (List.range 256).all (fun i => smallFastTest 4294967296 [729] (512 + 2 * i + 1)) = true := by decide +kernel

private theorem hb5 : 5 ≤ binaryLower 5 := by decide +kernel
private theorem hb6 : 6 ≤ binaryLower 6 := by decide +kernel
private theorem hb7 : 32 ≤ binaryLower 7 := by decide +kernel
private theorem hb8 : 2048 ≤ binaryLower 8 := by decide +kernel
private theorem hb9 : 524288 ≤ binaryLower 9 := by decide +kernel
private theorem hb10 : 4294967296 ≤ binaryLower 10 := by decide +kernel

private theorem finish_from_check {m B n : ℕ} {ex : List ℕ}
    (hm : 5 ≤ m) (hB : B ≤ binaryLower m) (hn1 : 1 < n) (hlim : n ≤ 65536)
    (hodd : Odd n) (hnp : ¬ n.Prime)
    (hp2 : ∀ p : ℕ, p.Prime → n ≠ p ^ 2)
    (hpq : ∀ p q : ℕ, p.Prime → q.Prime → p < q → n ≠ p * q)
    (hnex : n ∉ ex) (h : smallFastTest B ex n = true) :
    (solvableClasses n).ncard ≤ (classesOfOrder (2 ^ m)).ncard := by
  rcases smallFastTest_spec hn1 hlim hodd hnp hp2 hpq hnex h with ⟨p, hp, hop, rfl⟩ | hprod
  · exact ((solvable_le_all _).trans (CubeHelper.g_prime_cube_le_five hp hop)).trans
      (hm.trans (LinearLower.linear_lower m))
  · exact ((explicit_product_bound n (by omega)).trans (hprod.trans hB)).trans
      (complete_lower m (by omega))

end Erdos1160Certificate.Upper

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1_H2_R2.H3 := by
  intro n m hm5 hm10 hodd hnp hp2 hpq h81 h243 h729 hlo hhi
  change (Erdos1160Certificate.Upper.solvableClasses n).ncard ≤
    (Erdos1160Certificate.OfficialCount.classesOfOrder (2 ^ m)).ncard
  obtain ⟨k, hk⟩ := hodd
  have hcases : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · have hi : k - 8 < 8 ∧ 16 + 2 * (k - 8) + 1 = n := by omega
    have hchk := List.all_eq_true.mp Erdos1160Certificate.Upper.check_m5 (k - 8) (List.mem_range.mpr hi.1)
    rw [hi.2] at hchk
    exact Erdos1160Certificate.Upper.finish_from_check (by omega) Erdos1160Certificate.Upper.hb5
      (by omega) (by omega) ⟨k, hk⟩ hnp hp2 hpq (by simp) hchk
  · by_cases h45 : n = 45
    · subst h45
      exact Erdos1160Certificate.Upper.solv_45.trans
        (Erdos1160Certificate.Upper.hb6.trans (Erdos1160Certificate.complete_lower 6 (by decide)))
    by_cases h63 : n = 63
    · subst h63
      exact (Erdos1160Certificate.Upper.solv_63.trans (by decide : 4 ≤ 6)).trans
        (Erdos1160Certificate.Upper.hb6.trans (Erdos1160Certificate.complete_lower 6 (by decide)))
    have hi : k - 16 < 16 ∧ 32 + 2 * (k - 16) + 1 = n := by omega
    have hchk := List.all_eq_true.mp Erdos1160Certificate.Upper.check_m6 (k - 16) (List.mem_range.mpr hi.1)
    rw [hi.2] at hchk
    exact Erdos1160Certificate.Upper.finish_from_check (by omega) Erdos1160Certificate.Upper.hb6
      (by omega) (by omega) ⟨k, hk⟩ hnp hp2 hpq (by simp [h45, h63]) hchk
  · by_cases h75 : n = 75
    · subst h75
      exact Erdos1160Certificate.Upper.solv_75.trans
        (Erdos1160Certificate.Upper.hb7.trans (Erdos1160Certificate.complete_lower 7 (by decide)))
    by_cases h117 : n = 117
    · subst h117
      exact Erdos1160Certificate.Upper.solv_117.trans
        (Erdos1160Certificate.Upper.hb7.trans (Erdos1160Certificate.complete_lower 7 (by decide)))
    have hi : k - 32 < 32 ∧ 64 + 2 * (k - 32) + 1 = n := by omega
    have hchk := List.all_eq_true.mp Erdos1160Certificate.Upper.check_m7 (k - 32) (List.mem_range.mpr hi.1)
    rw [hi.2] at hchk
    exact Erdos1160Certificate.Upper.finish_from_check (by omega) Erdos1160Certificate.Upper.hb7
      (by omega) (by omega) ⟨k, hk⟩ hnp hp2 hpq (by simp [h75, h81, h117]) hchk
  · by_cases h189 : n = 189
    · subst h189
      exact Erdos1160Certificate.Upper.solv_189.trans
        (Erdos1160Certificate.Upper.hb8.trans (Erdos1160Certificate.complete_lower 8 (by decide)))
    have hi : k - 64 < 64 ∧ 128 + 2 * (k - 64) + 1 = n := by omega
    have hchk := List.all_eq_true.mp Erdos1160Certificate.Upper.check_m8 (k - 64) (List.mem_range.mpr hi.1)
    rw [hi.2] at hchk
    exact Erdos1160Certificate.Upper.finish_from_check (by omega) Erdos1160Certificate.Upper.hb8
      (by omega) (by omega) ⟨k, hk⟩ hnp hp2 hpq (by simp [h189, h243]) hchk
  · by_cases h405 : n = 405
    · subst h405
      exact Erdos1160Certificate.Upper.solv_405.trans
        (Erdos1160Certificate.Upper.hb9.trans (Erdos1160Certificate.complete_lower 9 (by decide)))
    have hi : k - 128 < 128 ∧ 256 + 2 * (k - 128) + 1 = n := by omega
    have hchk := List.all_eq_true.mp Erdos1160Certificate.Upper.check_m9 (k - 128) (List.mem_range.mpr hi.1)
    rw [hi.2] at hchk
    exact Erdos1160Certificate.Upper.finish_from_check (by omega) Erdos1160Certificate.Upper.hb9
      (by omega) (by omega) ⟨k, hk⟩ hnp hp2 hpq (by simp [h405]) hchk
  · have hi : k - 256 < 256 ∧ 512 + 2 * (k - 256) + 1 = n := by omega
    have hchk := List.all_eq_true.mp Erdos1160Certificate.Upper.check_m10 (k - 256) (List.mem_range.mpr hi.1)
    rw [hi.2] at hchk
    exact Erdos1160Certificate.Upper.finish_from_check (by omega) Erdos1160Certificate.Upper.hb10
      (by omega) (by omega) ⟨k, hk⟩ hnp hp2 hpq (by simp [h729]) hchk
