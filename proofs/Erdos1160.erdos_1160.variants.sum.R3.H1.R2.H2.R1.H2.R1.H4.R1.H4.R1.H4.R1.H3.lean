import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum.Prime

-- Credit: @rubencampanacho
-- Reuses generic Sylow/transfer helpers and the 288-style Sylow-2 intersection argument
-- from proofs/Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H4.R1.H4.R1.H2.lean.

namespace OMA.EvenSimple508To656

lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { e.permCongr with
    map_mul' := fun p q => by ext y; simp [Equiv.permCongr_apply] }

lemma not_card_prime_pow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k : ℕ) (hp : p.Prime)
    (hcard : Nat.card S = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p S := IsPGroup.of_card hcard
  have hbot_lt : ⊥ < Subgroup.center S := hP.bot_lt_center
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : b ∈ Subgroup.center S := htop ▸ Subgroup.mem_top b
  exact Subgroup.mem_center_iff.mp hb a

lemma toPermHom_quotient_injective {S : Type*} [Group S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ H)) := by
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg⟩ : ∃ g : S, g ∉ H := by
      by_contra! hall; exact hH (eq_top_iff.mpr fun x _ => hall x)
    have hg_ker : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
    let q1 : S ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by rw [MonoidHom.mem_ker.mp hg_ker]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change g • (QuotientGroup.mk (1 : S) : S ⧸ H) = QuotientGroup.mk g
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g; rw [mul_one]
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp (hsmul.symm.trans hact)
    rw [mul_one] at hginv
    exact hg (inv_inv g ▸ H.inv_mem hginv)
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne_top
  exact (MonoidHom.ker_eq_bot_iff φ).mp hker_bot

lemma exists_inj_hom_alternating_of_index {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (H : Subgroup S) (hH : H ≠ ⊤) {m : ℕ} (hidx : H.index = m) :
    ∃ φ : S →* alternatingGroup (Fin m), Function.Injective φ := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
  have hcard_Q : Fintype.card (S ⧸ H) = m := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx]
  let eQ : S ⧸ H ≃ Fin m := Fintype.equivFinOfCardEq hcard_Q
  let φ₀ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hφ₀_inj : Function.Injective φ₀ := toPermHom_quotient_injective H hH
  let φ : S →* Equiv.Perm (Fin m) := (permCongrMulEquiv eQ).toMonoidHom.comp φ₀
  have hφ_inj : Function.Injective φ := (permCongrMulEquiv eQ).injective.comp hφ₀_inj
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ
  have hψ_top : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
    · exfalso; apply hnc
      have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
      exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
    · exact htop
  have hmem_alt : ∀ x : S, φ x ∈ alternatingGroup (Fin m) := fun x => by
    have hx : x ∈ ψ.ker := by rw [hψ_top]; trivial
    exact Equiv.Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hx)
  refine ⟨{ toFun := fun x => ⟨φ x, hmem_alt x⟩
            map_one' := Subtype.ext (map_one φ)
            map_mul' := fun a b => Subtype.ext (map_mul φ a b) },
    fun a b h => hφ_inj (congrArg Subtype.val h)⟩

lemma two_mul_card_dvd_index_factorial {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (H : Subgroup S) (hH : H ≠ ⊤) :
    2 * Nat.card S ∣ H.index.factorial := by
  classical
  let m := H.index
  obtain ⟨φ_alt, hφ_alt_inj⟩ := exists_inj_hom_alternating_of_index hnc H hH (m := m) rfl
  have hS_eq : Nat.card S = Nat.card φ_alt.range :=
    Nat.card_congr (Equiv.ofInjective φ_alt hφ_alt_inj)
  have hdvd_alt : Nat.card S ∣ Nat.card (alternatingGroup (Fin m)) :=
    hS_eq ▸ φ_alt.range.card_subgroup_dvd_card
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt2
    have hm1 : m ≤ 1 := by omega
    have hperm_le1 : Nat.card (alternatingGroup (Fin m)) ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      interval_cases m <;> decide
    have hS_le1 : Nat.card S ≤ 1 :=
      (Nat.card_le_card_of_injective φ_alt hφ_alt_inj).trans hperm_le1
    have hgt1 : 1 < Nat.card S := Finite.one_lt_card
    omega
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm_ge2
  have halt_mul : 2 * Nat.card (alternatingGroup (Fin m)) = m.factorial := by
    rw [Nat.card_eq_fintype_card, two_mul_card_alternatingGroup, Fintype.card_perm, Fintype.card_fin]
  obtain ⟨d, hd⟩ := hdvd_alt
  refine ⟨d, ?_⟩
  rw [← halt_mul, hd, mul_assoc]

lemma sylow_card_of_eq_pow_mul {S : Type*} [Group S] [Finite S]
    (p k m : ℕ) (hp : p.Prime) [Fact p.Prime] (hm0 : m ≠ 0) (hpm : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ k * m) (P : Sylow p S) : Nat.card P = p ^ k := by
  have hfact : (Nat.card S).factorization p = k := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0,
      Nat.Prime.factorization_pow hp, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  rw [P.card_eq_multiplicity, hfact]

lemma not_card_eq_pow_mul_of_not_dvd_half_fact {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hm1 : 1 < m) (hpm : ¬ p ∣ m)
    (hndvd : ¬ (2 * (p ^ k * m) ∣ m.factorial)) (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hP_card : Nat.card P = p ^ k := sylow_card_of_eq_pow_mul p k m hp (by omega) hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hne_top : P.toSubgroup ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hidx; omega
  have hdvd := two_mul_card_dvd_index_factorial hnc P.toSubgroup hne_top
  rw [hcard, hidx] at hdvd
  exact hndvd hdvd

lemma two_le_card_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card S) :
    haveI : Fact p.Prime := ⟨hp⟩
    2 ≤ Nat.card (Sylow p S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  by_contra hlt
  have hsub : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hfact_pos : 1 ≤ (Nat.card S).factorization p :=
    hp.factorization_pos_of_dvd (Nat.card_pos.ne') hdvd
  have hP_gt1 : 1 < Nat.card P := by
    rw [P.card_eq_multiplicity]
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ (Nat.card S).factorization p := Nat.pow_le_pow_right hp.pos hfact_pos
  have hne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot; change Nat.card P.toSubgroup > 1 at hP_gt1; rw [hbot] at hP_gt1; simp at hP_gt1
  have htop : P.toSubgroup = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm).resolve_left hne_bot
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p := by
    have h1 : Nat.card P = p ^ (Nat.card S).factorization p := P.card_eq_multiplicity
    change Nat.card P.toSubgroup = _ at h1; rw [htop] at h1; simpa using h1
  exact not_card_prime_pow hnc p _ hp hS_card

lemma not_card_eq_pow_mul_unique_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (huniq : ∀ d : Fin (m + 1), d.val ∣ m → d.val % p = 1 → d.val = 1)
    (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ Nat.card S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p ^ k := sylow_card_of_eq_pow_mul p k m hp (by omega) hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hdvd : Nat.card (Sylow p S) ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow p S) % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : Nat.card (Sylow p S) ≤ m := Nat.le_of_dvd hm0 hdvd
  have heq1 : Nat.card (Sylow p S) = 1 :=
    huniq ⟨Nat.card (Sylow p S), Nat.lt_succ_of_le hle⟩ hdvd hmod
  omega

lemma subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hc : Nat.card H = Nat.card K) : H = K := by
  classical
  let _ : Fintype H := Fintype.ofFinite _
  let _ : Fintype K := Fintype.ofFinite _
  let inc (x : H) : K := ⟨x.1, hle x.2⟩
  have hinj : Function.Injective inc := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : K → G) h)
  have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
    ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc]⟩
  apply le_antisymm hle
  intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
  have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2

/-- Burnside normal `p`-complement contradiction when `N_S(P) ≤ C_S(P)`. -/
lemma false_of_normalizer_le_centralizer {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (P : Sylow p S) (hP_gt1 : 1 < Nat.card P)
    (hNP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S)) : False := by
  let _ : P.toSubgroup.FiniteIndex := inferInstance
  let K := (MonoidHom.transferSylow P hNP).ker
  have hcomp : K.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNP
  have hK_idx : K.index = Nat.card P := hcomp.symm.index_eq_card
  have hK_ne_top : K ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hK_idx; omega
  have hK_bot : K = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance).resolve_right hK_ne_top
  have hm := K.index_mul_card
  rw [hK_idx, hK_bot, Subgroup.card_bot, mul_one] at hm
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p :=
    hm.symm.trans P.card_eq_multiplicity
  exact not_card_prime_pow hnc p _ hp hS_card

/-- If `|S| = p * m` (`p` prime, `¬ p ∣ m`) and the only `d > 1` dividing `m` with `d % p = 1`
is `d = m`, then `N_S(P) = P ≤ C_S(P)`, contradicting simplicity by Burnside transfer! -/
lemma not_card_eq_prime_mul_self_norm {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p m : ℕ) (hp : p.Prime) (hm1 : 1 < m) (hpm : ¬ p ∣ m)
    (honly : ∀ d : Fin (m + 1), d.val ∣ m → d.val % p = 1 → d.val = 1 ∨ d.val = m)
    (hcard : Nat.card S = p * m) : False := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ Nat.card S := by rw [hcard]; exact dvd_mul_right p m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p := by
    simpa [pow_one] using sylow_card_of_eq_pow_mul p 1 m hp (by omega) hpm (by simpa [pow_one] using hcard) P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm p m] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
  have hdvd : Nat.card (Sylow p S) ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow p S) % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : Nat.card (Sylow p S) ≤ m := Nat.le_of_dvd (by omega) hdvd
  have hnp_or : Nat.card (Sylow p S) = 1 ∨ Nat.card (Sylow p S) = m :=
    honly ⟨Nat.card (Sylow p S), Nat.lt_succ_of_le hle⟩ hdvd hmod
  have hnp_eq : Nat.card (Sylow p S) = m := hnp_or.resolve_left (by omega)
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = m := (Sylow.card_eq_index_normalizer P).symm.trans hnp_eq
  have hN_card : Nat.card N = p := by
    have hmul := N.index_mul_card
    rw [hN_idx, hcard, mul_comm p m] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmul
  have hP_eq_N : P.toSubgroup = N :=
    subgroup_eq_of_le_of_card_eq P.le_normalizer (hP_card.trans hN_card.symm)
  obtain ⟨g₀, hg₀⟩ := (isCyclic_of_prime_card hP_card).exists_generator
  have : IsMulCommutative P.toSubgroup := ⟨⟨fun a b => by
    obtain ⟨u, rfl⟩ := hg₀ a; obtain ⟨v, rfl⟩ := hg₀ b
    exact zpow_mul_comm g₀ u v⟩⟩
  have hNP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S) := by
    change N ≤ Subgroup.centralizer (P : Set S)
    rw [← hP_eq_N]; exact P.le_centralizer
  exact false_of_normalizer_le_centralizer hnc hp P (hP_card.symm ▸ hp.one_lt) hNP

lemma pow_mod_eq_pow {G : Type*} [Group G] {p : ℕ} {x : G} (hxp : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n p]
  rw [pow_add, pow_mul, hxp, one_pow, mul_one]

/- Special Case 1: `|S| = 300 = 5 ^ 2 * 12` (`n_5 = 6` => `600 ∣ 6! = 720` false!) -/


lemma not_simple_of_prime_mod4_eq3_norm_succ {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p q : ℕ} (hp : p.Prime) [Fact p.Prime]
    (hp4 : p % 4 = 3) (hq_even : 2 ∣ q) (hpq_cop : Nat.Coprime p q)
    (P : Sylow p S) (hP_card : Nat.card P = p)
    (hN_idx : (Subgroup.normalizer (P : Set S)).index = p + 1)
    (hN_card : Nat.card (Subgroup.normalizer (P : Set S)) = p * q) : False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let N := Subgroup.normalizer (P : Set S)
  have hN_ne_top : N ≠ ⊤ := by
    intro htop
    have h1 : N.index = p + 1 := hN_idx
    rw [htop, Subgroup.index_top] at h1
    have := hp.pos
    omega
  obtain ⟨x₀, hx₀_gen⟩ := (isCyclic_of_prime_card hP_card).exists_generator
  let x : S := x₀.1
  have hzpow_x : Subgroup.zpowers x = P.toSubgroup := by
    apply le_antisymm (Subgroup.zpowers_le.mpr x₀.2)
    intro z hz; obtain ⟨n, hn⟩ := hx₀_gen ⟨z, hz⟩; exact ⟨n, congrArg Subtype.val hn⟩
  have hord_x : orderOf x = p := by rw [← Nat.card_zpowers, hzpow_x]; exact hP_card
  have hx_powp : x ^ p = 1 := hord_x ▸ pow_orderOf_eq_one x
  have hx_N : x ∈ N := P.le_normalizer x₀.2
  -- Quotient `N ⧸ (P.subgroupOf N)` has card `q`
  let P_N : Subgroup N := P.toSubgroup.subgroupOf N
  have hP_N_norm : P_N.Normal := Subgroup.normal_in_normalizer
  have hP_N_card : Nat.card P_N = p :=
    (Nat.card_congr
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun z => ⟨⟨z.1, P.le_normalizer z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans hP_card
  have hQ_N_card : Nat.card (N ⧸ P_N) = q := by
    have hm := P_N.index_mul_card
    rw [Subgroup.index_eq_card, hP_N_card, hN_card, mul_comm _ p] at hm
    exact Nat.eq_of_mul_eq_mul_left hp.pos hm
  -- `x` fixes NO coset `q₀ ≠ mk 1` in `S ⧸ N`!
  let q1 : S ⧸ N := QuotientGroup.mk 1
  have hx_no_fix : ∀ q₀ : S ⧸ N, q₀ ≠ q1 → x • q₀ ≠ q₀ := by
    intro q₀ hq₀_ne hx_fix
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₀
    change QuotientGroup.mk (x * g) = QuotientGroup.mk g at hx_fix
    have hginv : (x * g)⁻¹ * g ∈ N := QuotientGroup.eq.mp hx_fix
    have hu_N : g⁻¹ * x * g ∈ N := by
      have h := N.inv_mem (by simpa [mul_assoc] using hginv)
      simpa [mul_assoc] using h
    let uN : N := ⟨g⁻¹ * x * g, hu_N⟩
    let uQ : N ⧸ P_N := QuotientGroup.mk uN
    have hu_ord_dvd_p : orderOf uQ ∣ p := by
      apply orderOf_dvd_of_pow_eq_one
      have hu_p : (g⁻¹ * x * g) ^ p = 1 := by
        let φg : S →* S := MulAut.conj g⁻¹
        have hm := map_pow φg x p
        change g⁻¹ * x ^ p * (g⁻¹)⁻¹ = (g⁻¹ * x * (g⁻¹)⁻¹) ^ p at hm
        rw [inv_inv, hx_powp] at hm
        simpa [mul_assoc] using hm.symm
      have huN_p : uN ^ p = 1 := Subtype.ext hu_p
      change QuotientGroup.mk (uN ^ p) = QuotientGroup.mk 1
      rw [huN_p]
    have hu_ord_dvd_q : orderOf uQ ∣ q := hQ_N_card ▸ orderOf_dvd_natCard uQ
    have hu_ord1 : orderOf uQ = 1 := Nat.eq_one_of_dvd_coprimes hpq_cop hu_ord_dvd_p hu_ord_dvd_q
    have huQ_1 : QuotientGroup.mk (s := P_N) uN = QuotientGroup.mk 1 := orderOf_eq_one_iff.mp hu_ord1
    have hu_P : g⁻¹ * x * g ∈ P.toSubgroup := by
      have h1 := P_N.inv_mem (QuotientGroup.eq.mp huQ_1)
      have h2 : uN ∈ P_N := by simpa using h1
      exact h2
    let _ : Fintype P.toSubgroup := Fintype.ofFinite _
    let conjG (z : P.toSubgroup) : P.toSubgroup :=
      ⟨g⁻¹ * z.1 * g, by
        have hz_x : z.1 ∈ Subgroup.zpowers x := hzpow_x.symm ▸ z.2
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hz_x
        rw [← hn]
        let φg : S →* S := MulAut.conj g⁻¹
        have hm := map_zpow φg x n
        change g⁻¹ * x ^ n * (g⁻¹)⁻¹ = (g⁻¹ * x * (g⁻¹)⁻¹) ^ n at hm
        rw [inv_inv] at hm
        rw [hm]
        exact P.toSubgroup.zpow_mem hu_P n⟩
    have hconjG_inj : Function.Injective conjG := fun a b h => by
      have heq : g⁻¹ * a.1 * g = g⁻¹ * b.1 * g := congrArg Subtype.val h
      apply Subtype.ext
      calc a.1 = g * (g⁻¹ * a.1 * g) * g⁻¹ := by group
        _ = g * (g⁻¹ * b.1 * g) * g⁻¹ := by rw [heq]
        _ = b.1 := by group
    have hconjG_bij : Function.Bijective conjG :=
      (Fintype.bijective_iff_injective_and_card conjG).mpr ⟨hconjG_inj, rfl⟩
    have hg_N : g ∈ N := by
      change g ∈ Subgroup.normalizer (P.toSubgroup : Set S)
      rw [Subgroup.mem_normalizer_iff]
      intro y; constructor
      · intro hy
        obtain ⟨z, hz⟩ := hconjG_bij.2 ⟨y, hy⟩
        have hzy : g⁻¹ * z.1 * g = y := congrArg Subtype.val hz
        have hgy : g * y * g⁻¹ = z.1 := by rw [← hzy]; group
        rw [hgy]; exact z.2
      · intro hy
        have h := (conjG ⟨g * y * g⁻¹, hy⟩).2
        change g⁻¹ * (g * y * g⁻¹) * g ∈ P.toSubgroup at h
        rwa [show g⁻¹ * (g * y * g⁻¹) * g = y by group] at h
    apply hq₀_ne
    change QuotientGroup.mk g = QuotientGroup.mk 1
    rw [QuotientGroup.eq]
    simpa using N.inv_mem hg_N
  -- Pick involution `t ∈ N` (`2 ∣ p * q`)
  let _ : Fintype N := Fintype.ofFinite _
  have h2_N : 2 ∣ Fintype.card N := by
    rw [← Nat.card_eq_fintype_card, hN_card]
    exact dvd_mul_of_dvd_right hq_even p
  obtain ⟨t₀, ht₀_ord⟩ := exists_prime_orderOf_dvd_card 2 h2_N
  let t : S := t₀.1
  have ht_N : t ∈ N := t₀.2
  have hord_t : orderOf t = 2 :=
    (orderOf_injective N.subtype Subtype.val_injective t₀).trans ht₀_ord
  have ht_ne1 : t ≠ 1 := fun h => by rw [h, orderOf_one] at hord_t; omega
  have ht_sq : t ^ 2 = 1 := hord_t ▸ pow_orderOf_eq_one t
  -- `⟨t⟩` (`2`-group!) fixes `q1` and at least one `q₀ ≠ q1` (since `|(S ⧸ N) \ {q1}| = p` is odd!)
  let T : Subgroup S := Subgroup.zpowers t
  have hT_card : Nat.card T = 2 := by rw [Nat.card_zpowers, hord_t]
  have hT_pgroup : IsPGroup 2 T := IsPGroup.of_card (n := 1) (by rw [pow_one]; exact hT_card)
  have hT_le_N : T ≤ N := Subgroup.zpowers_le.mpr ht_N
  have hT_fix_q1 : ∀ g : T, g • q1 = q1 := fun g => by
    change QuotientGroup.mk (g.1 * 1) = QuotientGroup.mk 1
    rw [mul_one, QuotientGroup.eq]
    simpa using N.inv_mem (hT_le_N g.2)
  let X_compl := {q : S ⧸ N // q ≠ q1}
  let _ : MulAction T X_compl :=
    { smul := fun g q => ⟨g • q.1, fun h => q.2 (by
        have h1 : g⁻¹ • (g • q.1) = g⁻¹ • q1 := congrArg (fun z => g⁻¹ • z) h
        rw [inv_smul_smul, hT_fix_q1 g⁻¹] at h1; exact h1)⟩
      one_smul := fun q => Subtype.ext (one_smul T q.1)
      mul_smul := fun g₁ g₂ q => Subtype.ext (mul_smul g₁ g₂ q.1) }
  let _ : Fintype (S ⧸ N) := Fintype.ofFinite _
  let _ : Fintype X_compl := Fintype.ofFinite _
  have hcard_Q : Fintype.card (S ⧸ N) = p + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hN_idx]
  have hcard_X : Fintype.card X_compl = p := by
    have hsum : Fintype.card ({q : S ⧸ N // q = q1} ⊕ X_compl) = Fintype.card (S ⧸ N) :=
      Fintype.card_congr (Equiv.sumCompl (fun q : S ⧸ N => q = q1))
    rw [Fintype.card_sum, Fintype.card_unique, hcard_Q] at hsum; omega
  have hmod_fix : Fintype.card X_compl ≡ Fintype.card (MulAction.fixedPoints T X_compl) [MOD 2] := by
    simpa [Nat.card_eq_fintype_card] using hT_pgroup.card_modEq_card_fixedPoints X_compl
  have hfix_pos : 0 < Fintype.card (MulAction.fixedPoints T X_compl) := by
    rw [hcard_X] at hmod_fix
    have hm : p % 2 = Fintype.card (MulAction.fixedPoints T X_compl) % 2 := hmod_fix
    omega
  obtain ⟨⟨⟨q₀, hq₀_ne⟩, hq₀_fix⟩⟩ : Nonempty (MulAction.fixedPoints T X_compl) :=
    Fintype.card_pos_iff.mp hfix_pos
  have ht_fix_q₀ : t • q₀ = q₀ :=
    congrArg Subtype.val (hq₀_fix ⟨t, Subgroup.mem_zpowers t⟩)
  have ht_fix_q1 : t • q1 = q1 := hT_fix_q1 ⟨t, Subgroup.mem_zpowers t⟩
  -- `P` acts transitively on `X_compl` (`p` points: `(x ^ i) • q₀` for `i : Fin p` are distinct!)
  let orbMap (i : Fin p) : X_compl :=
    ⟨(x ^ i.val) • q₀, fun h => hq₀_ne (by
      have h1 : (x ^ i.val)⁻¹ • ((x ^ i.val) • q₀) = (x ^ i.val)⁻¹ • q1 :=
        congrArg (fun z => (x ^ i.val)⁻¹ • z) h
      rw [inv_smul_smul] at h1
      have hq1 : (x ^ i.val)⁻¹ • q1 = q1 := by
        change QuotientGroup.mk ((x ^ i.val)⁻¹ * 1) = QuotientGroup.mk 1
        rw [mul_one, QuotientGroup.eq]
        simpa using N.pow_mem hx_N i.val
      exact h1.trans hq1)⟩
  have horb_inj : Function.Injective orbMap := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (by omega)).symm
    by_contra hne
    have hdiff_pos : 0 < j.val - i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    have hdiff_lt : j.val - i.val < p := by omega
    have hfix_d : (x ^ (j.val - i.val)) • q₀ = q₀ := by
      have heq : (x ^ i.val) • q₀ = (x ^ j.val) • q₀ := congrArg Subtype.val hij
      have h1 : (x ^ i.val)⁻¹ • ((x ^ i.val) • q₀) = (x ^ i.val)⁻¹ • ((x ^ j.val) • q₀) :=
        congrArg (fun z => (x ^ i.val)⁻¹ • z) heq
      rw [inv_smul_smul, ← mul_smul] at h1
      have hpow_d : (x ^ i.val)⁻¹ * x ^ j.val = x ^ (j.val - i.val) := by
        apply mul_left_cancel (a := x ^ i.val)
        calc x ^ i.val * ((x ^ i.val)⁻¹ * x ^ j.val) = x ^ j.val := by group
          _ = x ^ (i.val + (j.val - i.val)) := by rw [Nat.add_sub_of_le hle]
          _ = x ^ i.val * x ^ (j.val - i.val) := pow_add _ _ _
      rw [hpow_d] at h1
      exact h1.symm
    -- Since `0 < d < p` and `p` is prime, `gcd(d, p) = 1`, so `orderOf (x ^ d) = p`? Even simpler:
    -- `Subgroup.zpowers (x ^ d) ≤ P` has `x ^ d ≠ 1`, so `zpowers (x ^ d) = P`, hence `x ∈ zpowers (x ^ d)`!
    let d := j.val - i.val
    have hxd_ne1 : x ^ d ≠ 1 := by
      intro h1
      have hdvd : p ∣ d := hord_x ▸ orderOf_dvd_of_pow_eq_one h1
      have := Nat.eq_zero_of_dvd_of_lt hdvd hdiff_lt
      omega
    have hxd_ord : orderOf (x ^ d) = p := by
      have hp_pow : (x ^ d) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hx_powp, one_pow]
      rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hp_pow) with h1 | hp_eq
      · exact absurd (orderOf_eq_one_iff.mp h1) hxd_ne1
      · exact hp_eq
    have hz_eq : Subgroup.zpowers (x ^ d) = P.toSubgroup :=
      subgroup_eq_of_le_of_card_eq (Subgroup.zpowers_le.mpr (P.toSubgroup.pow_mem x₀.2 d))
        (by rw [Nat.card_zpowers, hxd_ord, hP_card])
    have hx_mem_zd : x ∈ Subgroup.zpowers (x ^ d) := hz_eq.symm ▸ x₀.2
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hx_mem_zd
    have hfix_zpow : ∀ n : ℤ, ((x ^ d) ^ n) • q₀ = q₀ := by
      intro n
      induction n with
      | zero => simp
      | succ k ih => rw [zpow_add, zpow_one, mul_smul, hfix_d, ih]
      | pred k ih =>
        have hinv : (x ^ d)⁻¹ • q₀ = q₀ := by
          have h := congrArg (fun z => (x ^ d)⁻¹ • z) hfix_d
          rw [inv_smul_smul] at h; exact h.symm
        rw [zpow_sub, zpow_one, mul_smul, hinv, ih]
    have hx_fix : x • q₀ = q₀ := by rw [← hm]; exact hfix_zpow m
    exact hx_no_fix q₀ hq₀_ne hx_fix
  have horb_bij : Function.Bijective orbMap :=
    (Fintype.bijective_iff_injective_and_card orbMap).mpr
      ⟨horb_inj, by rw [Fintype.card_fin, hcard_X]⟩
  -- Determine `t * x * t⁻¹ ∈ P = zpowers x`: since `t^2 = 1`, `r^2 ≡ 1 (mod p)` => `r = 1` or `r = p - 1`!
  let powpMap (i : Fin p) : P.toSubgroup := ⟨x ^ i.val, P.toSubgroup.pow_mem x₀.2 i.val⟩
  have hpowp_inj : Function.Injective powpMap := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (by omega)).symm
    have heq : x ^ i.val = x ^ j.val := congrArg Subtype.val hij
    have hsub : x ^ (j.val - i.val) = 1 := by
      apply mul_left_cancel (a := x ^ i.val)
      rw [← pow_add, Nat.add_sub_of_le hle, heq, mul_one]
    have hd : p ∣ j.val - i.val := by
      have hd0 := orderOf_dvd_of_pow_eq_one hsub; rwa [hord_x] at hd0
    exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega)
  let _ : Fintype P.toSubgroup := Fintype.ofFinite _
  have hpowp_bij : Function.Bijective powpMap :=
    (Fintype.bijective_iff_injective_and_card powpMap).mpr
      ⟨hpowp_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
        show Nat.card P.toSubgroup = p from hP_card]⟩
  obtain ⟨r, hr⟩ := hpowp_bij.2 ⟨t * x * t⁻¹, (Subgroup.mem_normalizer_iff.mp ht_N x).mp x₀.2⟩
  have hr_eq : t * x * t⁻¹ = x ^ r.val := (congrArg Subtype.val hr).symm
  have htx_pow : ∀ k : ℕ, t * x ^ k = x ^ (r.val * k) * t := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have htx1 : t * x = x ^ r.val * t := by
        calc t * x = (t * x * t⁻¹) * t := by group
          _ = x ^ r.val * t := by rw [hr_eq]
      calc t * x ^ (k + 1) = (t * x ^ k) * x := by rw [pow_succ, mul_assoc]
        _ = x ^ (r.val * k) * (t * x) := by rw [ih, mul_assoc]
        _ = x ^ (r.val * k) * (x ^ r.val * t) := by rw [htx1]
        _ = x ^ (r.val * (k + 1)) * t := by rw [Nat.mul_succ, pow_add, mul_assoc]
  have hr2_mod : (r.val * r.val) % p = 1 := by
    have h1 : x ^ (r.val * r.val) = x := by
      calc x ^ (r.val * r.val)
          = x ^ (r.val * r.val) * t ^ 2 := by rw [ht_sq, mul_one]
        _ = (x ^ (r.val * r.val) * t) * t := by rw [sq, mul_assoc]
        _ = (t * x ^ r.val) * t := by rw [← htx_pow r.val]
        _ = t * (x ^ (r.val * 1) * t) := by rw [mul_one, mul_assoc]
        _ = t * (t * x ^ 1) := by rw [← htx_pow 1]
        _ = t ^ 2 * x := by rw [pow_one, sq, mul_assoc]
        _ = x := by rw [ht_sq, one_mul]
    have hp_gt1 : 1 < p := hp.one_lt
    have h2 : powpMap ⟨(r.val * r.val) % p, Nat.mod_lt _ hp.pos⟩ = powpMap ⟨1, hp_gt1⟩ := by
      apply Subtype.ext
      change x ^ ((r.val * r.val) % p) = x ^ 1
      rw [pow_mod_eq_pow hx_powp, h1, pow_one]
    exact congrArg Fin.val (hpowp_inj h2)
  -- Since `p` is prime and `r < p`, `p ∣ (r - 1) * (r + 1)` => `r = 1` or `r = p - 1`!
  have hr_cases : r.val = 1 ∨ r.val = p - 1 := by
    have hdvd_prod : p ∣ (r.val - 1) * (r.val + 1) := by
      have hr_ge1 : 1 ≤ r.val := by
        by_contra h0
        have hr0 : r.val = 0 := by omega
        rw [hr0, zero_mul, Nat.zero_mod] at hr2_mod; omega
      have hprod_eq : (r.val - 1) * (r.val + 1) = r.val * r.val - 1 := by
        zify [hr_ge1, show 1 ≤ r.val * r.val by nlinarith]; ring
      rw [hprod_eq]
      have hmod1 : 1 ≡ r.val * r.val [MOD p] :=
        (Nat.mod_eq_of_lt hp.one_lt).trans hr2_mod.symm
      exact (Nat.modEq_iff_dvd' (by nlinarith)).mp hmod1
    rcases hp.dvd_mul.mp hdvd_prod with hd1 | hd2
    · left
      have hr_lt : r.val < p := r.isLt
      have h0 := Nat.eq_zero_of_dvd_of_lt hd1 (by omega)
      have hr_ge1 : 1 ≤ r.val := by
        by_contra h0'; have hr0 : r.val = 0 := by omega
        rw [hr0, zero_mul, Nat.zero_mod] at hr2_mod; omega
      omega
    · right
      have heq_p : r.val + 1 = p := le_antisymm (by have := r.isLt; omega) (Nat.le_of_dvd (by omega) hd2)
      omega
  -- Embed `S` into `Equiv.Perm (S ⧸ N)` (`sign = 1`!)
  let φ₀ : S →* Equiv.Perm (S ⧸ N) := MulAction.toPermHom S (S ⧸ N)
  have hφ₀_inj : Function.Injective φ₀ := toPermHom_quotient_injective N hN_ne_top
  have hsign_t : Equiv.Perm.sign (φ₀ t) = 1 := by
    let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ₀
    have hψ_top : ψ.ker = ⊤ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
      · exfalso; apply hnc
        have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
        exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
      · exact htop
    have ht_ker : t ∈ ψ.ker := by rw [hψ_top]; trivial
    exact MonoidHom.mem_ker.mp ht_ker
  rcases hr_cases with hr1 | hr_pm1
  · -- `r.val = 1` => `φ₀ t` fixes `q1` and every `(x ^ i) • q₀`, so `φ₀ t = 1` => `t = 1`!
    have hφt_one : φ₀ t = 1 := by
      apply Equiv.ext; intro q
      by_cases hq : q = q1
      · rw [hq]; exact ht_fix_q1
      · obtain ⟨i, hi⟩ := horb_bij.2 ⟨q, hq⟩
        have hqi : (x ^ i.val) • q₀ = q := congrArg Subtype.val hi
        rw [← hqi]
        change t • ((x ^ i.val) • q₀) = (x ^ i.val) • q₀
        rw [← mul_smul, htx_pow i.val, hr1, one_mul, mul_smul, ht_fix_q₀]
    exact ht_ne1 (hφ₀_inj (hφt_one.trans (map_one φ₀).symm))
  · -- `r.val = p - 1`: count fixed points of `φ₀ t` on `S ⧸ N`!
    -- On `q1`: fixed! On `(x ^ i) • q₀` (`i : Fin p`): `t • ((x ^ i) • q₀) = (x ^ ((p - 1) * i % p)) • q₀`,
    -- which equals `(x ^ i) • q₀` iff `(p - 1) * i ≡ i (mod p)` iff `2 * i ≡ 0 (mod p)` iff `i = 0`!
    -- So `Function.fixedPoints (φ₀ t)` has EXACTLY `2` elements (`q1` and `q₀`)!
    -- By `Equiv.Perm.sign_of_pow_two_eq_one`, `sign (φ₀ t) = (-1) ^ ((p + 1 - 2) / 2) = (-1) ^ ((p - 1) / 2) = -1` (since `p % 4 = 3`), contradiction!
    have hfix_iff : ∀ q : S ⧸ N, φ₀ t q = q ↔ q = q1 ∨ q = q₀ := by
      intro q
      constructor
      · intro hfix
        by_cases hq : q = q1
        · exact Or.inl hq
        · right
          obtain ⟨i, hi⟩ := horb_bij.2 ⟨q, hq⟩
          have hqi : (x ^ i.val) • q₀ = q := congrArg Subtype.val hi
          have hact : (x ^ (((p - 1) * i.val) % p)) • q₀ = (x ^ i.val) • q₀ := by
            rw [pow_mod_eq_pow hx_powp, ← hr_pm1]
            calc x ^ (r.val * i.val) • q₀
                = (x ^ (r.val * i.val) * t) • q₀ := by rw [mul_smul, ht_fix_q₀]
              _ = (t * x ^ i.val) • q₀ := by rw [htx_pow i.val]
              _ = t • ((x ^ i.val) • q₀) := mul_smul _ _ _
              _ = (x ^ i.val) • q₀ := by rw [hqi]; exact hfix
          have heq_orb : orbMap ⟨((p - 1) * i.val) % p, Nat.mod_lt _ hp.pos⟩ = orbMap i :=
            Subtype.ext hact
          have hmod_eq : ((p - 1) * i.val) % p = i.val := congrArg Fin.val (horb_inj heq_orb)
          have hi0 : i.val = 0 := by
            have h2i_dvd : p ∣ 2 * i.val := by
              have hsum : (p - 1) * i.val + i.val = p * i.val := by
                have hp1 : 1 ≤ p := hp.pos
                zify [hp1]; ring
              have h1 : (((p - 1) * i.val) % p + i.val) % p = (p * i.val) % p := by
                rw [Nat.mod_add_mod, hsum]
              rw [hmod_eq, Nat.mul_mod_right, ← two_mul] at h1
              exact Nat.dvd_of_mod_eq_zero h1
            have hcop2p : Nat.Coprime p 2 :=
              (hp.coprime_iff_not_dvd).mpr fun hd => by
                have := Nat.le_of_dvd (by decide) hd
                omega
            exact Nat.eq_zero_of_dvd_of_lt (hcop2p.dvd_of_dvd_mul_left h2i_dvd) i.isLt
          rw [← hqi, hi0, pow_zero, one_smul]
      · rintro (rfl | rfl)
        · exact ht_fix_q1
        · exact ht_fix_q₀
    have hcard_fix2 : Fintype.card (Function.fixedPoints (φ₀ t)) = 2 := by
      have hq1_fp : q1 ∈ Function.fixedPoints (φ₀ t) := (hfix_iff q1).mpr (Or.inl rfl)
      have hq₀_fp : q₀ ∈ Function.fixedPoints (φ₀ t) := (hfix_iff q₀).mpr (Or.inr rfl)
      let eFix : Fin 2 ≃ Function.fixedPoints (φ₀ t) :=
        { toFun := fun k => if k = 0 then ⟨q1, hq1_fp⟩ else ⟨q₀, hq₀_fp⟩
          invFun := fun z => if z.1 = q1 then 0 else 1
          left_inv := fun k => by
            fin_cases k
            · simp
            · simp [hq₀_ne]
          right_inv := fun ⟨z, hz⟩ => by
            rcases (hfix_iff z).mp hz with rfl | rfl
            · simp
            · simp [hq₀_ne] }
      exact (Fintype.card_congr eFix).symm.trans (Fintype.card_fin 2)
    have hφt_sq : (φ₀ t) ^ 2 = 1 := by rw [← map_pow, ht_sq, map_one]
    have hsign_formula := Equiv.Perm.sign_of_pow_two_eq_one hφt_sq
    rw [hcard_Q, hcard_fix2, hsign_t] at hsign_formula
    have hodd_half : Odd ((p + 1 - 2) / 2) := by
      refine ⟨(p - 3) / 4, ?_⟩
      omega
    rw [hodd_half.neg_one_pow] at hsign_formula
    exact absurd hsign_formula (by decide)


lemma isPGroup_subgroupOf_of_le {G : Type*} [Group G] {p : ℕ}
    {P K N : Subgroup G} (hP : IsPGroup p P) (hKP : K ≤ P) (hKN : K ≤ N) :
    IsPGroup p (K.subgroupOf N) :=
  (hP.to_subgroup (K.subgroupOf P)).of_equiv
    { toFun := fun z => ⟨⟨z.1.1, hKN z.2⟩, z.2⟩
      invFun := fun z => ⟨⟨z.1.1, hKP z.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }


set_option maxHeartbeats 400000 in
lemma not_simple_card_576 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 576) : False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Finite (Sylow 2 S) := finite_sylow S 2
  let _ : Fintype (Sylow 2 S) := Fintype.ofFinite _
  -- 1) Every proper subgroup `H < S` has `Nat.card H ≤ 72` (`8 ≤ H.index` since `576 ∣ H.index!`)
  have hproper_le72 : ∀ H : Subgroup S, H ≠ ⊤ → Nat.card H ≤ 72 := by
    intro H hH
    have hdvd := two_mul_card_dvd_index_factorial hnc H hH
    rw [hcard] at hdvd
    have hidx_ge8 : 8 ≤ H.index := by
      by_contra hlt8
      set idx := H.index
      interval_cases idx <;> revert hdvd <;> decide
    have hm := H.index_mul_card
    rw [hcard] at hm
    have h8 : 8 * Nat.card H ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ hidx_ge8
    omega
  -- 2) `n_2 = 9`, and `N_S(P) = P` (`|P| = 32`) for every `P : Sylow 2 S`
  have hP2_card : ∀ P : Sylow 2 S, Nat.card P = 64 := fun P =>
    sylow_card_of_eq_pow_mul 2 6 9 (by decide) (by decide) (by decide) hcard P
  have hn2_ge2 : 2 ≤ Nat.card (Sylow 2 S) := two_le_card_sylow hnc (by decide) (by omega)
  let P₀ : Sylow 2 S := Classical.arbitrary _
  have hP₀_idx : P₀.toSubgroup.index = 9 := by
    have hm := P₀.toSubgroup.index_mul_card
    change P₀.toSubgroup.index * Nat.card P₀ = Nat.card S at hm
    rw [hP2_card P₀, hcard] at hm; omega
  have hn2_eq9 : Nat.card (Sylow 2 S) = 9 := by
    have hdvd : Nat.card (Sylow 2 S) ∣ 9 := hP₀_idx ▸ Sylow.card_dvd_index P₀
    have hle : Nat.card (Sylow 2 S) ≤ 9 := Nat.le_of_dvd (by decide) hdvd
    have hcases : Nat.card (Sylow 2 S) = 3 ∨ Nat.card (Sylow 2 S) = 9 := by
      set c := Nat.card (Sylow 2 S); interval_cases c <;> omega
    rcases hcases with hc3 | hc9
    · exfalso
      let N := Subgroup.normalizer (P₀ : Set S)
      have hN_idx : N.index = 3 := (Sylow.card_eq_index_normalizer P₀).symm.trans hc3
      have hN_ne_top : N ≠ ⊤ := by intro htop; rw [htop, Subgroup.index_top] at hN_idx; omega
      have hN_card : Nat.card N = 192 := by
        have hm := N.index_mul_card; rw [hN_idx, hcard] at hm; omega
      have := hproper_le72 N hN_ne_top
      omega
    · exact hc9
  have hnorm_eq_self : ∀ P : Sylow 2 S, Subgroup.normalizer (P : Set S) = P.toSubgroup := by
    intro P
    let N := Subgroup.normalizer (P : Set S)
    have hN_idx : N.index = 9 := (Sylow.card_eq_index_normalizer P).symm.trans hn2_eq9
    have hN_card : Nat.card N = 64 := by
      have hm := N.index_mul_card; rw [hN_idx, hcard] at hm; omega
    exact (subgroup_eq_of_le_of_card_eq P.le_normalizer ((hP2_card P).trans hN_card.symm)).symm
  -- 3) For ALL `P, Q : Sylow 2 S`, `4 ≤ Nat.card (P.toSubgroup ⊓ Q.toSubgroup)` (product pigeonhole `1024 > 3 * 288`)
  have hinf_ge8 : ∀ P Q : Sylow 2 S, 8 ≤ Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) := by
    intro P Q
    let _ : Fintype P.toSubgroup := Fintype.ofFinite _
    let _ : Fintype Q.toSubgroup := Fintype.ofFinite _
    let mulPQ (ab : P.toSubgroup × Q.toSubgroup) : S := ab.1.1 * ab.2.1
    let fibCard (s : S) : ℕ := Fintype.card {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s}
    have hsum : ∑ s : S, fibCard s = 4096 := by
      have hsig : Fintype.card (Σ s : S, {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s}) =
          Fintype.card (P.toSubgroup × Q.toSubgroup) :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv mulPQ)
      rw [Fintype.card_sigma, Fintype.card_prod, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, show Nat.card P.toSubgroup = 64 from hP2_card P,
        show Nat.card Q.toSubgroup = 64 from hP2_card Q] at hsig
      exact hsig
    obtain ⟨s₀, _, hs₀_sup⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨1, Finset.mem_univ 1⟩ fibCard
    set M := fibCard s₀
    have h4096_le : 4096 ≤ 576 * M := by
      have hcardS : (Finset.univ : Finset S).card = 576 := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
      rw [← hsum, ← hcardS]
      calc ∑ s ∈ Finset.univ, fibCard s
          ≤ ∑ _s ∈ (Finset.univ : Finset S), M := Finset.sum_le_sum fun s _ => by
              rw [← hs₀_sup]; exact Finset.le_sup (f := fibCard) (Finset.mem_univ s)
        _ = (Finset.univ : Finset S).card * M := by rw [Finset.sum_const, smul_eq_mul]
    have hM_ge8 : 8 ≤ fibCard s₀ := by change 8 ≤ M; omega
    obtain ⟨ab₀⟩ : Nonempty {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s₀} :=
      Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 8) hM_ge8)
    let D : Subgroup S := P.toSubgroup ⊓ Q.toSubgroup
    let _ : Fintype D := Fintype.ofFinite _
    let toD (ab : {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s₀}) : D :=
      ⟨ab₀.1.1.1⁻¹ * ab.1.1.1, P.toSubgroup.mul_mem (P.toSubgroup.inv_mem ab₀.1.1.2) ab.1.1.2, by
        have h0 : ab₀.1.1.1 * ab₀.1.2.1 = s₀ := ab₀.2
        have h1 : ab.1.1.1 * ab.1.2.1 = s₀ := ab.2
        have heq : ab₀.1.1.1⁻¹ * ab.1.1.1 = ab₀.1.2.1 * ab.1.2.1⁻¹ := by
          apply mul_left_cancel (a := ab₀.1.1.1)
          apply mul_right_cancel (b := ab.1.2.1)
          calc ab₀.1.1.1 * (ab₀.1.1.1⁻¹ * ab.1.1.1) * ab.1.2.1
              = ab.1.1.1 * ab.1.2.1 := by group
            _ = ab₀.1.1.1 * ab₀.1.2.1 := h1.trans h0.symm
            _ = ab₀.1.1.1 * (ab₀.1.2.1 * ab.1.2.1⁻¹) * ab.1.2.1 := by group
        rw [heq]
        exact Q.toSubgroup.mul_mem ab₀.1.2.2 (Q.toSubgroup.inv_mem ab.1.2.2)⟩
    have htoD_inj : Function.Injective toD := by
      intro x₁ x₂ hx
      have ha : x₁.1.1.1 = x₂.1.1.1 := mul_left_cancel (congrArg Subtype.val hx)
      have hb : x₁.1.2.1 = x₂.1.2.1 := by
        have h1 : x₁.1.1.1 * x₁.1.2.1 = x₂.1.1.1 * x₂.1.2.1 := x₁.2.trans x₂.2.symm
        rw [ha] at h1
        exact mul_left_cancel h1
      apply Subtype.ext
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    have hM_le_D : fibCard s₀ ≤ Nat.card D := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective toD htoD_inj
    change 8 ≤ Nat.card D
    omega
  -- Helper: if `D < P.toSubgroup` for `P : Sylow 2 S`, then `2 * Nat.card D ∣ Nat.card (P.toSubgroup ⊓ N_S(D))`
  have hnorm_grow : ∀ (P : Sylow 2 S) (D : Subgroup S),
      D ≤ P.toSubgroup → Nat.card D < 64 →
      2 * Nat.card D ∣ Nat.card (P.toSubgroup ⊓ Subgroup.normalizer (D : Set S) : Subgroup S) := by
    intro P D hDP hD_lt
    let DP : Subgroup P.toSubgroup := D.subgroupOf P.toSubgroup
    have hDP_card : Nat.card DP = Nat.card D :=
      Nat.card_congr
        { toFun := fun z => ⟨z.1.1, z.2⟩
          invFun := fun z => ⟨⟨z.1, hDP z.2⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hDP_ne_top : DP ≠ ⊤ := by
      intro htop
      rw [htop, Subgroup.card_top, show Nat.card P.toSubgroup = 64 from hP2_card P] at hDP_card
      omega
    have : Group.IsNilpotent P.toSubgroup := P.isPGroup'.isNilpotent
    have hnc_P : NormalizerCondition P.toSubgroup := Group.normalizerCondition_of_isNilpotent
    let NP_D : Subgroup P.toSubgroup := Subgroup.normalizer (DP : Set P.toSubgroup)
    have hDP_lt_NP : DP < NP_D := lt_of_le_of_ne DP.le_normalizer fun heq =>
      hDP_ne_top (normalizerCondition_iff_only_full_group_self_normalizing.mp hnc_P DP heq.symm)
    let PN : Subgroup S := P.toSubgroup ⊓ Subgroup.normalizer (D : Set S)
    have hmap_le : NP_D.map P.toSubgroup.subtype ≤ PN := by
      rintro g ⟨u, hu, rfl⟩
      refine ⟨u.2, ?_⟩
      change u.1 ∈ Subgroup.normalizer (D : Set S)
      rw [Subgroup.mem_normalizer_iff]
      intro z; constructor
      · intro hz
        have h1 := (Subgroup.mem_normalizer_iff.mp hu ⟨z, hDP hz⟩).mp hz
        exact h1
      · intro hz
        have huz_P : u.1 * z * u.1⁻¹ ∈ P.toSubgroup := hDP hz
        have hz_P : z ∈ P.toSubgroup := by
          have h := P.toSubgroup.mul_mem (P.toSubgroup.mul_mem (P.toSubgroup.inv_mem u.2) huz_P) u.2
          simpa [mul_assoc] using h
        exact (Subgroup.mem_normalizer_iff.mp hu ⟨z, hz_P⟩).mpr hz
    have hNP_card_lt : Nat.card D < Nat.card PN := by
      obtain ⟨u, hu_NP, hu_not_DP⟩ : ∃ u ∈ NP_D, u ∉ DP := by
        by_contra! hall
        exact hDP_lt_NP.ne (le_antisymm hDP_lt_NP.le hall)
      have hD_le_PN : D ≤ PN := le_inf hDP D.le_normalizer
      have hu_PN : u.1 ∈ PN := hmap_le ⟨u, hu_NP, rfl⟩
      have hu_not_D : u.1 ∉ D := hu_not_DP
      by_contra hle_card
      have heq_D_PN := subgroup_eq_of_le_of_card_eq hD_le_PN
        (le_antisymm (Subgroup.card_le_of_le hD_le_PN) (by omega))
      exact hu_not_D (heq_D_PN ▸ hu_PN)
    have hD_dvd_64 : Nat.card D ∣ 64 :=
      (hP2_card P) ▸ Subgroup.card_dvd_of_le hDP
    have hPN_dvd_64 : Nat.card PN ∣ 64 :=
      (hP2_card P) ▸ Subgroup.card_dvd_of_le inf_le_left
    have hD_le64 : Nat.card D ≤ 64 := Nat.le_of_dvd (by decide) hD_dvd_64
    have hPN_le64 : Nat.card PN ≤ 64 := Nat.le_of_dvd (by decide) hPN_dvd_64
    set cd := Nat.card D
    set cpn := Nat.card PN
    interval_cases cd <;> interval_cases cpn <;> omega
  -- 4) Maximize `|P ⊓ Q|` over distinct Sylow 2-subgroups: prove EVERY `P ≠ Q` has `|P ⊓ Q| = 4` and `|N_S(P ⊓ Q)| = 24`!
  let DistPQ := {pq : Sylow 2 S × Sylow 2 S // pq.1 ≠ pq.2}
  let _ : Fintype DistPQ := Fintype.ofFinite _
  have : Nontrivial (Sylow 2 S) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card, hn2_eq9]; decide)
  obtain ⟨P_a, P_b, hPab⟩ := exists_pair_ne (Sylow 2 S)
  let intCard (pq : DistPQ) : ℕ := Nat.card (pq.1.1.toSubgroup ⊓ pq.1.2.toSubgroup : Subgroup S)
  obtain ⟨pq_m, _, hpq_sup⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨⟨(P_a, P_b), hPab⟩, Finset.mem_univ _⟩ intCard
  set k_max := intCard pq_m
  have hk_max_ge : ∀ pq : DistPQ, intCard pq ≤ k_max := fun pq => by
    rw [← hpq_sup]; exact Finset.le_sup (f := intCard) (Finset.mem_univ pq)
  -- For ANY `pq : DistPQ` with `intCard pq = k_max`, `6 * k_max ∣ Nat.card (N_S(P ⊓ Q))` and `Nat.card (N_S(P ⊓ Q)) ≤ 36`!
  have hmax_pair_prop : ∀ (P Q : Sylow 2 S) (hne : P ≠ Q),
      Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = k_max →
      6 * k_max ∣ Nat.card (Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)) ∧
      Nat.card (Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)) ≤ 72 := by
    intro P Q hne hk_eq
    let D : Subgroup S := P.toSubgroup ⊓ Q.toSubgroup
    have hk_D : Nat.card D = k_max := hk_eq
    have hk_ge8 : 8 ≤ k_max := hk_eq ▸ hinf_ge8 P Q
    have hk_lt64 : k_max < 64 := by
      by_contra hge64
      have hle64 : Nat.card D ≤ 64 :=
        Nat.le_of_dvd (by decide) ((hP2_card P) ▸ Subgroup.card_dvd_of_le inf_le_left)
      have hc64 : Nat.card D = 64 := by omega
      have hDP_eq : D = P.toSubgroup := subgroup_eq_of_le_of_card_eq inf_le_left (hc64.trans (hP2_card P).symm)
      have hDQ_eq : D = Q.toSubgroup := subgroup_eq_of_le_of_card_eq inf_le_right (hc64.trans (hP2_card Q).symm)
      exact hne (Sylow.ext (hDP_eq.symm.trans hDQ_eq))
    let N : Subgroup S := Subgroup.normalizer (D : Set S)
    have hN_ne_top : N ≠ ⊤ := by
      intro htop
      have hD_norm : D.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D hD_norm with hbot | hD_top
      · rw [hbot, Subgroup.card_bot] at hk_D; omega
      · rw [hD_top, Subgroup.card_top, hcard] at hk_D; omega
    have hN_le72 : Nat.card N ≤ 72 := hproper_le72 N hN_ne_top
    let PN : Subgroup S := P.toSubgroup ⊓ N
    let QN : Subgroup S := Q.toSubgroup ⊓ N
    have h2k_PN : 2 * k_max ∣ Nat.card PN := hk_D ▸ hnorm_grow P D inf_le_left (hk_D.symm ▸ hk_lt64)
    have h2k_QN : 2 * k_max ∣ Nat.card QN := hk_D ▸ hnorm_grow Q D inf_le_right (hk_D.symm ▸ hk_lt64)
    let _ : Finite (Sylow 2 N) := finite_sylow N 2
    let PN_sub : Subgroup N := PN.subgroupOf N
    let QN_sub : Subgroup N := QN.subgroupOf N
    have hPN_pg : IsPGroup 2 PN_sub := isPGroup_subgroupOf_of_le P.isPGroup' inf_le_left inf_le_right
    have hQN_pg : IsPGroup 2 QN_sub := isPGroup_subgroupOf_of_le Q.isPGroup' inf_le_left inf_le_right
    obtain ⟨T₁, hPN_le_T₁⟩ := hPN_pg.exists_le_sylow
    obtain ⟨T₂, hQN_le_T₂⟩ := hQN_pg.exists_le_sylow
    have hT12_ne : T₁ ≠ T₂ := by
      intro hT_eq
      let U : Subgroup S := T₁.toSubgroup.map N.subtype
      have hU_pg : IsPGroup 2 U := T₁.isPGroup'.map N.subtype
      obtain ⟨R, hU_le_R⟩ := hU_pg.exists_le_sylow
      have hPN_le_PR : PN ≤ P.toSubgroup ⊓ R.toSubgroup :=
        le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hPN_le_T₁ hz, rfl⟩
      have hQN_le_QR : QN ≤ Q.toSubgroup ⊓ R.toSubgroup :=
        le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hT_eq ▸ hQN_le_T₂ hz, rfl⟩
      have hPN_gt : k_max < Nat.card PN := by
        have hpos : 0 < Nat.card PN := Nat.card_pos
        have := Nat.le_of_dvd hpos h2k_PN; omega
      have hQN_gt : k_max < Nat.card QN := by
        have hpos : 0 < Nat.card QN := Nat.card_pos
        have := Nat.le_of_dvd hpos h2k_QN; omega
      have hPR_eq : P = R := by
        by_contra hPR
        have hle := hk_max_ge ⟨(P, R), hPR⟩
        have hgt : k_max < intCard ⟨(P, R), hPR⟩ :=
          lt_of_lt_of_le hPN_gt (Subgroup.card_le_of_le hPN_le_PR)
        omega
      have hQR_eq : Q = R := by
        by_contra hQR
        have hle := hk_max_ge ⟨(Q, R), hQR⟩
        have hgt : k_max < intCard ⟨(Q, R), hQR⟩ :=
          lt_of_lt_of_le hQN_gt (Subgroup.card_le_of_le hQN_le_QR)
        omega
      exact hne (hPR_eq.trans hQR_eq.symm)
    have hn2_N_ge2 : 2 ≤ Nat.card (Sylow 2 N) := by
      have : Nontrivial (Sylow 2 N) := ⟨T₁, T₂, hT12_ne⟩
      exact Finite.one_lt_card
    have h2k_T₁ : 2 * k_max ∣ Nat.card T₁ := by
      have hPN_sub_card : Nat.card PN_sub = Nat.card PN :=
        Nat.card_congr
          { toFun := fun z => ⟨z.1.1, z.2⟩
            invFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact h2k_PN.trans (hPN_sub_card.symm ▸ Subgroup.card_dvd_of_le hPN_le_T₁)
    have hidx_gt1 : 1 < T₁.toSubgroup.index := by
      have hdvd_idx := Sylow.card_dvd_index T₁
      have hpos : 0 < T₁.toSubgroup.index := by
        have hm := T₁.toSubgroup.index_mul_card
        have hcN : 0 < Nat.card N := Nat.card_pos
        by_contra h0; have hz : T₁.toSubgroup.index = 0 := by omega
        rw [hz, zero_mul] at hm; omega
      have := Nat.le_of_dvd hpos hdvd_idx
      omega
    have hnot2_idx : ¬ 2 ∣ T₁.toSubgroup.index := T₁.not_dvd_index
    have hidx_dvd_576 : T₁.toSubgroup.index ∣ 576 := by
      have h1 : T₁.toSubgroup.index ∣ Nat.card N := Subgroup.index_dvd_card T₁.toSubgroup
      exact h1.trans (hcard ▸ N.card_subgroup_dvd_card)
    have h3_dvd_idx : 3 ∣ T₁.toSubgroup.index := by
      have hle576 := Nat.le_of_dvd (by decide) hidx_dvd_576
      set idx := T₁.toSubgroup.index
      interval_cases idx <;> omega
    have h6k_N : 6 * k_max ∣ Nat.card N := by
      rw [← T₁.toSubgroup.index_mul_card]
      obtain ⟨a, ha⟩ := h3_dvd_idx
      obtain ⟨b, hb⟩ := h2k_T₁
      refine ⟨a * b, ?_⟩
      rw [ha, hb]; ring
    exact ⟨h6k_N, hN_le72⟩
  obtain ⟨h6k_m, hNm_le72⟩ := hmax_pair_prop pq_m.1.1 pq_m.1.2 pq_m.2 rfl
  have hk_max_eq8 : k_max = 8 := by
    have hk_ge8 : 8 ≤ k_max := hinf_ge8 pq_m.1.1 pq_m.1.2
    have hpos_Nm : 0 < Nat.card (Subgroup.normalizer ((pq_m.1.1.toSubgroup ⊓ pq_m.1.2.toSubgroup : Subgroup S) : Set S)) :=
      Nat.card_pos
    have h6k_le : 6 * k_max ≤ 72 :=
      (Nat.le_of_dvd hpos_Nm h6k_m).trans hNm_le72
    have hk_dvd64 : k_max ∣ 64 :=
      hP2_card pq_m.1.1 ▸ Subgroup.card_dvd_of_le inf_le_left
    set km := k_max
    change 8 ≤ km at hk_ge8
    change 6 * km ≤ 72 at h6k_le
    change km ∣ 64 at hk_dvd64
    have hkm_le12 : km ≤ 12 := by omega
    interval_cases km <;> omega
  have hall_pair_8_48 : ∀ (P Q : Sylow 2 S), P ≠ Q →
      Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = 8 ∧
      Nat.card (Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)) = 48 ∧
      Nat.card (Sylow 2 (Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S))) = 3 := by
    intro P Q hne
    have hc8 : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = 8 :=
      le_antisymm (hk_max_eq8 ▸ hk_max_ge ⟨(P, Q), hne⟩) (hinf_ge8 P Q)
    obtain ⟨h48_dvd, hle72⟩ := hmax_pair_prop P Q hne (hc8.trans hk_max_eq8.symm)
    rw [hk_max_eq8] at h48_dvd
    let N := Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)
    have hpos : 0 < Nat.card N := Nat.card_pos
    have h48_dvd_N : 48 ∣ Nat.card N := h48_dvd
    have hc88 : Nat.card N = 48 := by
      obtain ⟨m, hm⟩ := h48_dvd_N
      have hle_N : Nat.card N ≤ 72 := hle72
      have hm1 : m = 1 := by omega
      rw [hm, hm1, mul_one]
    let _ : Finite (Sylow 2 N) := finite_sylow N 2
    let T₀ : Sylow 2 N := Classical.arbitrary _
    have hT₀_card : Nat.card T₀ = 16 :=
      sylow_card_of_eq_pow_mul 2 4 3 (by decide) (by decide) (by decide) hc88 T₀
    have hT₀_idx : T₀.toSubgroup.index = 3 := by
      have hm := T₀.toSubgroup.index_mul_card
      change T₀.toSubgroup.index * Nat.card T₀ = Nat.card N at hm
      rw [hT₀_card, hc88] at hm; omega
    have hn2_dvd3 : Nat.card (Sylow 2 N) ∣ 3 := hT₀_idx ▸ Sylow.card_dvd_index T₀
    have hn2_ge2_N : 2 ≤ Nat.card (Sylow 2 N) := by
      by_contra hlt2
      have hsub : Subsingleton (Sylow 2 N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have hPN_dvd : 16 ∣ Nat.card (P.toSubgroup ⊓ N : Subgroup S) := by
        have h0 := hnorm_grow P (P.toSubgroup ⊓ Q.toSubgroup) inf_le_left (by rw [hc8]; decide)
        rwa [hc8] at h0
      let PN_sub : Subgroup N := (P.toSubgroup ⊓ N).subgroupOf N
      have hPN_pg : IsPGroup 2 PN_sub := isPGroup_subgroupOf_of_le P.isPGroup' inf_le_left inf_le_right
      obtain ⟨T₁, hPN_le_T₁⟩ := hPN_pg.exists_le_sylow
      let QN_sub : Subgroup N := (Q.toSubgroup ⊓ N).subgroupOf N
      have hQN_pg : IsPGroup 2 QN_sub := isPGroup_subgroupOf_of_le Q.isPGroup' inf_le_left inf_le_right
      obtain ⟨T₂, hQN_le_T₂⟩ := hQN_pg.exists_le_sylow
      have hT_eq : T₁ = T₂ := Subsingleton.elim T₁ T₂
      obtain ⟨R, hU_le_R⟩ := (T₁.isPGroup'.map N.subtype).exists_le_sylow
      have hPN_card_ge16 : 16 ≤ Nat.card (P.toSubgroup ⊓ N : Subgroup S) :=
        Nat.le_of_dvd Nat.card_pos hPN_dvd
      have hQN_dvd : 16 ∣ Nat.card (Q.toSubgroup ⊓ N : Subgroup S) := by
        have h0 := hnorm_grow Q (P.toSubgroup ⊓ Q.toSubgroup) inf_le_right (by rw [hc8]; decide)
        rwa [hc8] at h0
      have hQN_card_ge16 : 16 ≤ Nat.card (Q.toSubgroup ⊓ N : Subgroup S) :=
        Nat.le_of_dvd Nat.card_pos hQN_dvd
      have hPR : P = R := by
        by_contra hnePR
        have hcPR := le_antisymm (hk_max_eq8 ▸ hk_max_ge ⟨(P, R), hnePR⟩) (hinf_ge8 P R)
        have hlePR : P.toSubgroup ⊓ N ≤ P.toSubgroup ⊓ R.toSubgroup :=
          le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hPN_le_T₁ hz, rfl⟩
        have := Subgroup.card_le_of_le hlePR
        omega
      have hQR : Q = R := by
        by_contra hneQR
        have hcQR := le_antisymm (hk_max_eq8 ▸ hk_max_ge ⟨(Q, R), hneQR⟩) (hinf_ge8 Q R)
        have hleQR : Q.toSubgroup ⊓ N ≤ Q.toSubgroup ⊓ R.toSubgroup :=
          le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hT_eq ▸ hQN_le_T₂ hz, rfl⟩
        have := Subgroup.card_le_of_le hleQR
        omega
      exact hne (hPR.trans hQR.symm)
    have hn2_eq3 : Nat.card (Sylow 2 N) = 3 := by
      have hle3 := Nat.le_of_dvd (by decide) hn2_dvd3
      set c := Nat.card (Sylow 2 N); interval_cases c <;> omega
    exact ⟨hc8, hc88, hn2_eq3⟩
  -- 5) Pick involution `d ∈ P_a ⊓ P_b` (`orderOf d = 2`), show `{P : Sylow 2 S | d ∈ P}` has card `5`!
  let D₀ : Subgroup S := P_a.toSubgroup ⊓ P_b.toSubgroup
  let _ : Fintype D₀ := Fintype.ofFinite _
  have h2_D₀ : 2 ∣ Fintype.card D₀ := by
    rw [← Nat.card_eq_fintype_card, (hall_pair_8_48 P_a P_b hPab).1]; decide
  obtain ⟨d₀, hd₀_ord⟩ := exists_prime_orderOf_dvd_card 2 h2_D₀
  let d : S := d₀.1
  have hord_d : orderOf d = 2 :=
    (orderOf_injective D₀.subtype Subtype.val_injective d₀).trans hd₀_ord
  have hd_ne1 : d ≠ 1 := fun h => by rw [h, orderOf_one] at hord_d; omega
  have hd_sq : d ^ 2 = 1 := hord_d ▸ pow_orderOf_eq_one d
  -- Conjugation action of `S` on `Sylow 2 S` (`9` points): `g • P = P ↔ g ∈ N_S(P) ↔ g ∈ P`!
  let φ_syl : S →* Equiv.Perm (Sylow 2 S) := MulAction.toPermHom S (Sylow 2 S)
  have hfix_syl_iff : ∀ (g : S) (P : Sylow 2 S), φ_syl g P = P ↔ g ∈ P.toSubgroup := by
    intro g P
    change g • P = P ↔ g ∈ P.toSubgroup
    rw [← hnorm_eq_self P]
    -- `g • P = P ↔ g ∈ normalizer P` (`Sylow.smul_eq_iff_mem_normalizer`!)
    exact Sylow.smul_eq_iff_mem_normalizer
  have hφ_syl_inj : Function.Injective φ_syl := by
    have hker_ne_top : φ_syl.ker ≠ ⊤ := by
      intro htop
      -- If `φ_syl.ker = ⊤`, every `g : S` lies in `P_a`, so `P_a = ⊤`, impossible (`32 ≠ 288`)!
      have hP_top : P_a.toSubgroup = ⊤ := eq_top_iff.mpr fun g _ => by
        have hg : φ_syl g P_a = P_a := by rw [MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g)]; rfl
        exact (hfix_syl_iff g P_a).mp hg
      have hc := hP2_card P_a
      change Nat.card P_a.toSubgroup = 64 at hc
      rw [hP_top, Subgroup.card_top, hcard] at hc; omega
    have hbot := (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ_syl.ker inferInstance).resolve_right hker_ne_top
    exact (MonoidHom.ker_eq_bot_iff φ_syl).mp hbot
  have hsign_d : Equiv.Perm.sign (φ_syl d) = 1 := by
    let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ_syl
    have hψ_top : ψ.ker = ⊤ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
      · exfalso; apply hnc
        have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
        exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
      · exact htop
    have hd_ker : d ∈ ψ.ker := by rw [hψ_top]; trivial
    exact MonoidHom.mem_ker.mp hd_ker
  let F := Function.fixedPoints (φ_syl d)
  have hPa_F : P_a ∈ F := (hfix_syl_iff d P_a).mpr d₀.2.1
  have hPb_F : P_b ∈ F := (hfix_syl_iff d P_b).mpr d₀.2.2
  have hr_ge2 : 2 ≤ Fintype.card F := by
    have : Nontrivial F := ⟨⟨P_a, hPa_F⟩, ⟨P_b, hPb_F⟩, fun h => hPab (congrArg Subtype.val h)⟩
    exact Fintype.one_lt_card
  have hcard_Syl9 : Fintype.card (Sylow 2 S) = 9 := by
    rw [← Nat.card_eq_fintype_card, hn2_eq9]
  have hr_lt9 : Fintype.card F < 9 := by
    by_contra hge9
    have hge9' : 9 ≤ Fintype.card F := not_lt.mp hge9
    have hle9 : Fintype.card F ≤ 9 := by
      have := Fintype.card_le_of_injective (Subtype.val : F → Sylow 2 S) Subtype.val_injective
      rwa [hcard_Syl9] at this
    have hall_fix : ∀ P : Sylow 2 S, φ_syl d P = P := by
      have hbij : Function.Bijective (Subtype.val : F → Sylow 2 S) :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨Subtype.val_injective, (le_antisymm hle9 hge9').trans hcard_Syl9.symm⟩
      intro P; obtain ⟨z, rfl⟩ := hbij.2 P; exact z.2
    have hφd_one : φ_syl d = 1 := Equiv.ext hall_fix
    exact hd_ne1 (hφ_syl_inj (hφd_one.trans (map_one φ_syl).symm))
  have hr_odd : Fintype.card F % 2 = 1 := by
    let Td : Subgroup S := Subgroup.zpowers d
    have hTd_pg : IsPGroup 2 Td := IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_zpowers, hord_d])
    have hmod : Nat.card (Sylow 2 S) ≡ Nat.card (MulAction.fixedPoints Td (Sylow 2 S)) [MOD 2] :=
      hTd_pg.card_modEq_card_fixedPoints (Sylow 2 S)
    have hset_eq : MulAction.fixedPoints Td (Sylow 2 S) = F := by
      ext P; constructor
      · intro hP; exact hP ⟨d, Subgroup.mem_zpowers d⟩
      · intro hP ⟨g, hg⟩
        change g • P = P
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        clear hg
        have hdP : d • P = P := hP
        induction n with
        | zero => simp
        | succ k ih => rw [zpow_add, zpow_one, mul_smul, hdP, ih]
        | pred k ih =>
          have hd_inv : d⁻¹ = d := inv_eq_of_mul_eq_one_right (by rwa [← sq])
          rw [zpow_sub, zpow_one, mul_smul, hd_inv, hdP, ih]
    rw [hn2_eq9, hset_eq, Nat.card_eq_fintype_card] at hmod
    have hm : 9 % 2 = Fintype.card F % 2 := hmod
    omega
  have hr_eq5 : Fintype.card F = 5 := by
    have hφd_sq : (φ_syl d) ^ 2 = 1 := by rw [← map_pow, hd_sq, map_one]
    set r := Fintype.card F
    have hsign_eq : (1 : ℤˣ) = (-1) ^ ((9 - r) / 2) := by
      have hs := Equiv.Perm.sign_of_pow_two_eq_one hφd_sq
      rwa [hcard_Syl9, hsign_d] at hs
    interval_cases r
    · exact absurd hr_odd (by decide)
    · exact absurd hsign_eq (by decide)
    · exact absurd hr_odd (by decide)
    · rfl
    · exact absurd hr_odd (by decide)
    · exact absurd hsign_eq (by decide)
    · exact absurd hr_odd (by decide)
  -- 6) Final Steiner triple contradiction (`6 ∣ 20`):
  -- Let `FPairs := {pq : F × F // pq.1 ≠ pq.2}` (`Fintype.card FPairs = 5 * 4 = 20`)!
  -- Group `FPairs` by `intSub pq := pq.1.1.toSubgroup ⊓ pq.2.1.toSubgroup : Subgroup S`!
  -- Show EVERY nonempty fiber of `intSub` has cardinality `3 * 2 = 6`, so `6 ∣ 20`, contradiction!
  let FPairs := {pq : F × F // pq.1 ≠ pq.2}
  let _ : Fintype FPairs := Fintype.ofFinite _
  have hcard_FPairs : Fintype.card FPairs = 20 := by
    have hsum : Fintype.card ({pq : F × F // pq.1 = pq.2} ⊕ FPairs) = Fintype.card (F × F) :=
      Fintype.card_congr (Equiv.sumCompl (fun pq : F × F => pq.1 = pq.2))
    have hdiag : Fintype.card {pq : F × F // pq.1 = pq.2} = Fintype.card F :=
      Fintype.card_congr
        { toFun := fun pq => pq.1.1
          invFun := fun u => ⟨(u, u), rfl⟩
          left_inv := fun ⟨⟨u, v⟩, huv⟩ => by have h : u = v := huv; subst h; rfl
          right_inv := fun _ => rfl }
    rw [Fintype.card_sum, hdiag, Fintype.card_prod, hr_eq5] at hsum
    omega
  let intSub (pq : FPairs) : Subgroup S := pq.1.1.1.toSubgroup ⊓ pq.1.2.1.toSubgroup
  let Im := Set.range intSub
  let _ : Fintype Im := Fintype.ofFinite _
  let intSubIm (pq : FPairs) : Im := ⟨intSub pq, ⟨pq, rfl⟩⟩
  have hfib_card6 : ∀ D_im : Im, Fintype.card {pq : FPairs // intSubIm pq = D_im} = 6 := by
    rintro ⟨D', pq₀, rfl⟩
    let P₁ := pq₀.1.1.1
    let Q₁ := pq₀.1.2.1
    have hP1Q1_ne : P₁ ≠ Q₁ := fun h => pq₀.2 (Subtype.ext h)
    obtain ⟨hD'_card8, hND'_card48, hn2_ND'_eq3⟩ := hall_pair_8_48 P₁ Q₁ hP1Q1_ne
    let ND' := Subgroup.normalizer ((P₁.toSubgroup ⊓ Q₁.toSubgroup : Subgroup S) : Set S)
    let _ : Finite (Sylow 2 ND') := finite_sylow ND' 2
    let _ : Fintype (Sylow 2 ND') := Fintype.ofFinite _
    -- Bijection between `{R : F // P₁ ⊓ Q₁ ≤ R.1.toSubgroup}` and `Sylow 2 ND'` (card `3`)!
    let D'_val : Subgroup S := P₁.toSubgroup ⊓ Q₁.toSubgroup
    have hD'_val_card8 : Nat.card D'_val = 8 := hD'_card8
    have hd_mem_D' : d ∈ D'_val :=
      ⟨(hfix_syl_iff d P₁).mp pq₀.1.1.2, (hfix_syl_iff d Q₁).mp pq₀.1.2.2⟩
    let GoodF := {R : F // D'_val ≤ R.1.toSubgroup}
    let _ : Fintype GoodF := Fintype.ofFinite _
    -- Every `R : GoodF` has `|(R.1 ⊓ ND')| ≥ 8`, and `|Sylow 2 ND'|` elements of `Sylow 2 ND'` have card `8`, so `(R.1 ⊓ ND').subgroupOf ND'` IS a `Sylow 2 ND'`!
    have hGood_to_Syl : ∀ R : GoodF, ∃! T : Sylow 2 ND',
        ((R.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') = T.toSubgroup := by
      intro R
      have h16_dvd : 16 ∣ Nat.card (R.1.1.toSubgroup ⊓ ND' : Subgroup S) := by
        have h0 := hnorm_grow R.1.1 D'_val R.2 (by rw [hD'_val_card8]; decide)
        rwa [hD'_val_card8] at h0
      let RN_sub : Subgroup ND' := (R.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND'
      have hRN_card_ge16 : 16 ≤ Nat.card RN_sub := by
        have heq : Nat.card RN_sub = Nat.card (R.1.1.toSubgroup ⊓ ND' : Subgroup S) :=
          Nat.card_congr
            { toFun := fun z => ⟨z.1.1, z.2⟩, invFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [heq]
        exact Nat.le_of_dvd Nat.card_pos h16_dvd
      have hRN_pg : IsPGroup 2 RN_sub :=
        isPGroup_subgroupOf_of_le R.1.1.isPGroup' inf_le_left inf_le_right
      obtain ⟨T, hRN_le_T⟩ := hRN_pg.exists_le_sylow
      have hT_card16 : Nat.card T = 16 :=
        sylow_card_of_eq_pow_mul 2 4 3 (by decide) (by decide) (by decide) hND'_card48 T
      have hRN_le_16 : Nat.card RN_sub ≤ 16 :=
        (Subgroup.card_le_of_le hRN_le_T).trans (le_of_eq hT_card16)
      have hRN_eq_T : RN_sub = T.toSubgroup :=
        subgroup_eq_of_le_of_card_eq hRN_le_T
          ((le_antisymm hRN_le_16 hRN_card_ge16).trans hT_card16.symm)
      exact ⟨T, hRN_eq_T, fun T' hT' => Sylow.ext (hRN_eq_T.symm.trans hT').symm⟩
    let toSyl (R : GoodF) : Sylow 2 ND' := (hGood_to_Syl R).choose
    have htoSyl_inj : Function.Injective toSyl := by
      intro R₁ R₂ hT
      by_contra hneR
      have hne_syl : R₁.1.1 ≠ R₂.1.1 := fun h => hneR (Subtype.ext (Subtype.ext h))
      have hc8 := (hall_pair_8_48 R₁.1.1 R₂.1.1 hne_syl).1
      have h1 := (hGood_to_Syl R₁).choose_spec.1
      have h2 := (hGood_to_Syl R₂).choose_spec.1
      rw [show (hGood_to_Syl R₁).choose = toSyl R₁ from rfl, hT] at h1
      have heq_sub : ((R₁.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') =
          ((R₂.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') := h1.trans h2.symm
      have hle_int : (R₁.1.1.toSubgroup ⊓ ND' : Subgroup S) ≤ R₁.1.1.toSubgroup ⊓ R₂.1.1.toSubgroup := by
        intro z hz
        refine ⟨hz.1, ?_⟩
        have hz_sub : (⟨z, hz.2⟩ : ND') ∈ (R₁.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND' := hz
        rw [heq_sub] at hz_sub
        exact hz_sub.1
      have h16_dvd : 16 ∣ Nat.card (R₁.1.1.toSubgroup ⊓ ND' : Subgroup S) := by
        have h0 := hnorm_grow R₁.1.1 D'_val R₁.2 (by rw [hD'_val_card8]; decide)
        rwa [hD'_val_card8] at h0
      have h8_le := (Nat.le_of_dvd Nat.card_pos h16_dvd).trans (Subgroup.card_le_of_le hle_int)
      omega
    have htoSyl_surj : Function.Surjective toSyl := by
      intro T
      -- `D'_N := D'_val.subgroupOf ND'` is normal in `ND'` and is a `2`-group (`|D'_N| = 4`), so `D'_N ≤ T` (`sub_normal_le`)!
      let D'_N : Subgroup ND' := D'_val.subgroupOf ND'
      have hD'_N_norm : D'_N.Normal := Subgroup.normal_in_normalizer
      have hD'_pg : IsPGroup 2 D'_N :=
        isPGroup_subgroupOf_of_le P₁.isPGroup' inf_le_left D'_val.le_normalizer
      obtain ⟨T_ext, hD'_le_Text⟩ := hD'_pg.exists_le_sylow
      have hD'_le_T : D'_N ≤ T.toSubgroup := by
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq ND' T_ext T
        intro z hz
        have hgz : g⁻¹ * z * g ∈ D'_N := hD'_N_norm.conj_mem' z hz g
        have h1 : g⁻¹ * z * g ∈ T_ext.toSubgroup := hD'_le_Text hgz
        exact ⟨g⁻¹ * z * g, h1, by simp [MulAut.conj_apply]; group⟩
      obtain ⟨R_syl, hT_le_Rsyl⟩ := (T.isPGroup'.map ND'.subtype).exists_le_sylow
      have hD'_le_Rsyl : D'_val ≤ R_syl.toSubgroup := by
        intro z hz
        exact hT_le_Rsyl ⟨⟨z, D'_val.le_normalizer hz⟩, hD'_le_T hz, rfl⟩
      have hRsyl_F : R_syl ∈ F := (hfix_syl_iff d R_syl).mpr (hD'_le_Rsyl hd_mem_D')
      let R_good : GoodF := ⟨⟨R_syl, hRsyl_F⟩, hD'_le_Rsyl⟩
      refine ⟨R_good, ?_⟩
      have hT_le_RN : T.toSubgroup ≤ (R_syl.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND' := by
        intro z hz
        exact ⟨hT_le_Rsyl ⟨z, hz, rfl⟩, z.2⟩
      have hT_card16 : Nat.card T = 16 :=
        sylow_card_of_eq_pow_mul 2 4 3 (by decide) (by decide) (by decide) hND'_card48 T
      have hchoose_card16 : Nat.card (toSyl R_good) = 16 :=
        sylow_card_of_eq_pow_mul 2 4 3 (by decide) (by decide) (by decide) hND'_card48 (toSyl R_good)
      have hRN_eq := (hGood_to_Syl R_good).choose_spec.1
      change ((R_syl.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') = (toSyl R_good).toSubgroup at hRN_eq
      rw [hRN_eq] at hT_le_RN
      exact (Sylow.ext (subgroup_eq_of_le_of_card_eq hT_le_RN (hT_card16.trans hchoose_card16.symm))).symm
    have hcard_GoodF : Fintype.card GoodF = 3 := by
      rw [Fintype.card_of_bijective ⟨htoSyl_inj, htoSyl_surj⟩, ← Nat.card_eq_fintype_card, hn2_ND'_eq3]
    -- Equivalence `{pq : FPairs // intSubIm pq = ⟨D'_val, ...⟩} ≃ {ab : GoodF × GoodF // ab.1 ≠ ab.2}`!
    let eFib : {pq : FPairs // intSubIm pq = ⟨D'_val, pq₀, rfl⟩} ≃ {ab : GoodF × GoodF // ab.1 ≠ ab.2} :=
      { toFun := fun ⟨pq, hpq⟩ =>
          have heqD : pq.1.1.1.toSubgroup ⊓ pq.1.2.1.toSubgroup = D'_val := congrArg Subtype.val hpq
          ⟨(⟨pq.1.1, heqD ▸ inf_le_left⟩, ⟨pq.1.2, heqD ▸ inf_le_right⟩),
            fun h => pq.2 (congrArg Subtype.val h)⟩
        invFun := fun ⟨⟨a, b⟩, hab⟩ =>
          have hab_F : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
          have hab_syl : a.1.1 ≠ b.1.1 := fun h => hab_F (Subtype.ext h)
          ⟨⟨(a.1, b.1), hab_F⟩, Subtype.ext (by
            change a.1.1.toSubgroup ⊓ b.1.1.toSubgroup = D'_val
            exact (subgroup_eq_of_le_of_card_eq (le_inf a.2 b.2)
              (hD'_card8.trans (hall_pair_8_48 a.1.1 b.1.1 hab_syl).1.symm)).symm)⟩
        left_inv := fun ⟨⟨⟨a, b⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨⟨a, _⟩, ⟨b, _⟩⟩, _⟩ => rfl }
    have hGoodPairs : Fintype.card {ab : GoodF × GoodF // ab.1 ≠ ab.2} = 6 := by
      have hsum : Fintype.card ({ab : GoodF × GoodF // ab.1 = ab.2} ⊕ {ab : GoodF × GoodF // ab.1 ≠ ab.2}) =
          Fintype.card (GoodF × GoodF) :=
        Fintype.card_congr (Equiv.sumCompl (fun ab : GoodF × GoodF => ab.1 = ab.2))
      have hdiag : Fintype.card {ab : GoodF × GoodF // ab.1 = ab.2} = Fintype.card GoodF :=
        Fintype.card_congr
          { toFun := fun ab => ab.1.1
            invFun := fun u => ⟨(u, u), rfl⟩
            left_inv := fun ⟨⟨u, v⟩, huv⟩ => by have h : u = v := huv; subst h; rfl
            right_inv := fun _ => rfl }
      rw [Fintype.card_sum, hdiag, Fintype.card_prod, hcard_GoodF] at hsum
      omega
    exact (Fintype.card_congr eFib).trans hGoodPairs
  have hdiv6 : 6 ∣ 20 := by
    have hsig : Fintype.card (Σ D_im : Im, {pq : FPairs // intSubIm pq = D_im}) = Fintype.card FPairs :=
      Fintype.card_congr (Equiv.sigmaFiberEquiv intSubIm)
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun D_im _ => hfib_card6 D_im,
      Finset.sum_const, smul_eq_mul, hcard_FPairs] at hsig
    exact ⟨(Finset.univ : Finset Im).card, by rw [mul_comm]; exact hsig.symm⟩
  exact absurd hdiv6 (by decide)



lemma normalizer_le_centralizer_of_coprime_pred {S : Type*} [Group S] [Finite S]
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (P : Sylow p S) (hP_card : Nat.card P = p)
    (hcop : Nat.Coprime (Nat.card (Subgroup.normalizer (P : Set S))) (p - 1)) :
    Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S) := by
  classical
  let N := Subgroup.normalizer (P : Set S)
  have hcyc : IsCyclic P.toSubgroup := isCyclic_of_prime_card hP_card
  obtain ⟨g₀, hg₀_gen⟩ := hcyc.exists_generator
  have hg₀_ord : orderOf g₀ = p := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₀_gen, hP_card]
  have hg₀_val_ord : orderOf (g₀ : S) = p :=
    (orderOf_injective P.toSubgroup.subtype Subtype.val_injective g₀).trans hg₀_ord
  intro n hn
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  have hng_mem : n * (g₀ : S) * n⁻¹ ∈ P.toSubgroup :=
    (Subgroup.mem_normalizer_iff.mp hn (g₀ : S)).mp g₀.2
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg₀_gen ⟨n * (g₀ : S) * n⁻¹, hng_mem⟩)
  have hm_val : (g₀ : S) ^ m = n * (g₀ : S) * n⁻¹ := congrArg Subtype.val hm
  have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hmod : ∃ k : ℕ, k < p ∧ n * (g₀ : S) * n⁻¹ = (g₀ : S) ^ k := by
    refine ⟨(m % (p : ℤ)).toNat, ?_, ?_⟩
    · have h1 := Int.emod_nonneg m hp_posZ.ne'
      have h2 := Int.emod_lt_of_pos m hp_posZ
      omega
    · rw [← hm_val]
      have h1 := Int.emod_nonneg m hp_posZ.ne'
      have heq : (g₀ : S) ^ m = (g₀ : S) ^ (m % (p : ℤ)) := by
        rw [← zpow_mod_orderOf, hg₀_val_ord]
      rw [heq, ← zpow_natCast, Int.toNat_of_nonneg h1]
  obtain ⟨k, hk_lt, hk_eq⟩ := hmod
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk_eq
    have hg1 : (g₀ : S) = 1 := by
      calc (g₀ : S) = n⁻¹ * (n * (g₀ : S) * n⁻¹) * n := by group
        _ = n⁻¹ * 1 * n := by rw [hk_eq]
        _ = 1 := by group
    rw [hg1, orderOf_one] at hg₀_val_ord
    exact hp.ne_one hg₀_val_ord.symm
  have hconj_pow : ∀ r : ℕ, n ^ r * (g₀ : S) * (n ^ r)⁻¹ = (g₀ : S) ^ (k ^ r) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      calc n ^ (r + 1) * (g₀ : S) * (n ^ (r + 1))⁻¹
          = n * (n ^ r * (g₀ : S) * (n ^ r)⁻¹) * n⁻¹ := by
            rw [pow_succ', mul_inv_rev]; group
        _ = n * (g₀ : S) ^ (k ^ r) * n⁻¹ := by rw [ih]
        _ = (n * (g₀ : S) * n⁻¹) ^ (k ^ r) := by rw [conj_pow]
        _ = ((g₀ : S) ^ k) ^ (k ^ r) := by rw [hk_eq]
        _ = (g₀ : S) ^ (k ^ (r + 1)) := by rw [← pow_mul, ← pow_succ']
  let d := Nat.card N
  let _ : Fintype N := Fintype.ofFinite N
  have hnd : n ^ d = 1 := by
    have h1 : (⟨n, hn⟩ : N) ^ d = 1 := by
      dsimp only [d]; rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    exact congrArg Subtype.val h1
  have hgk_d : (g₀ : S) ^ (k ^ d) = g₀ := by
    have h := hconj_pow d
    rw [hnd, one_mul, inv_one, mul_one] at h
    exact h.symm
  have hkd_mod : k ^ d ≡ 1 [MOD p] := by
    have h1 : (g₀ : S) ^ (k ^ d) = (g₀ : S) ^ 1 := by simpa using hgk_d
    have h2 : k ^ d % p = 1 % p := by
      rw [← hg₀_val_ord]
      exact (pow_eq_pow_iff_modEq.mp h1)
    exact h2
  have hk_cop : Nat.Coprime k p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk_pos hk_lt)).symm
  have hflt : k ^ (p - 1) ≡ 1 [MOD p] := by
    simpa [Nat.totient_prime hp] using Nat.ModEq.pow_totient hk_cop
  have hk_mod1 : k ≡ 1 [MOD p] := by
    have hku : ((k : ZMod p)) ^ d = 1 := by
      have := (ZMod.natCast_eq_natCast_iff (k ^ d) 1 p).mpr hkd_mod
      simpa using this
    have hkp : ((k : ZMod p)) ^ (p - 1) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff (k ^ (p - 1)) 1 p).mpr hflt
      simpa using this
    have hord1 : orderOf (k : ZMod p) ∣ d := orderOf_dvd_of_pow_eq_one hku
    have hord2 : orderOf (k : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hkp
    have hord_eq1 : orderOf (k : ZMod p) = 1 :=
      Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord1 hord2)
    have hz : (k : ZMod p) = 1 := orderOf_eq_one_iff.mp hord_eq1
    exact (ZMod.natCast_eq_natCast_iff k 1 p).mp (by simpa using hz)
  have hk1 : k = 1 := by
    have h1 : k % p = 1 % p := hk_mod1
    rw [Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt hp.one_lt] at h1
    exact h1
  rw [hk1, pow_one] at hk_eq
  have hcomm_g0 : (g₀ : S) * n = n * (g₀ : S) := by
    calc (g₀ : S) * n = (n * (g₀ : S) * n⁻¹) * n := by rw [hk_eq]
      _ = n * (g₀ : S) := by group
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hg₀_gen ⟨x, hx⟩)
  have hx_eq : x = (g₀ : S) ^ r := (congrArg Subtype.val hr).symm
  rw [hx_eq]
  exact (Commute.zpow_left hcomm_g0 r).eq

lemma not_simple_card_600 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 600) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Finite (Sylow 5 S) := finite_sylow S 5
  have hge2 : 2 ≤ Nat.card (Sylow 5 S) := two_le_card_sylow hnc (by decide) (by rw [hcard]; decide)
  let P : Sylow 5 S := Classical.arbitrary _
  have hP_card : Nat.card P = 25 :=
    sylow_card_of_eq_pow_mul 5 2 24 (by decide) (by decide) (by decide) hcard P
  have hP_idx : P.toSubgroup.index = 24 := by
    have hm := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hm
    rw [hP_card, hcard] at hm; omega
  have hdvd : Nat.card (Sylow 5 S) ∣ 24 := hP_idx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow 5 S) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 S
  have hle : Nat.card (Sylow 5 S) ≤ 24 := Nat.le_of_dvd (by decide) hdvd
  have hn5 : Nat.card (Sylow 5 S) = 6 := by
    set c := Nat.card (Sylow 5 S)
    have hmod' : c % 5 = 1 := hmod
    interval_cases c <;> omega
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = 6 := (Sylow.card_eq_index_normalizer P).symm.trans hn5
  have hN_ne_top : N ≠ ⊤ := by intro htop; rw [htop, Subgroup.index_top] at hN_idx; omega
  have hfact := two_mul_card_dvd_index_factorial hnc N hN_ne_top
  rw [hcard, hN_idx] at hfact
  exact absurd hfact (by decide)

lemma not_simple_card_528 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 528) : False := by
  classical
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : Finite (Sylow 11 S) := finite_sylow S 11
  have hge2 : 2 ≤ Nat.card (Sylow 11 S) := two_le_card_sylow hnc (by decide) (by rw [hcard]; decide)
  let P : Sylow 11 S := Classical.arbitrary _
  have hP_card : Nat.card P = 11 := by
    simpa [pow_one] using sylow_card_of_eq_pow_mul 11 1 48 (by decide) (by decide) (by decide) hcard P
  have hP_idx : P.toSubgroup.index = 48 := by
    have hm := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hm
    rw [hP_card, hcard] at hm; omega
  have hdvd : Nat.card (Sylow 11 S) ∣ 48 := hP_idx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow 11 S) ≡ 1 [MOD 11] := card_sylow_modEq_one 11 S
  have hle : Nat.card (Sylow 11 S) ≤ 48 := Nat.le_of_dvd (by decide) hdvd
  have hn11 : Nat.card (Sylow 11 S) = 12 := by
    set c := Nat.card (Sylow 11 S)
    have hmod' : c % 11 = 1 := hmod
    interval_cases c <;> omega
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = 12 := (Sylow.card_eq_index_normalizer P).symm.trans hn11
  have hN_card : Nat.card N = 11 * 4 := by
    have hm := N.index_mul_card; rw [hN_idx, hcard] at hm; omega
  exact not_simple_of_prime_mod4_eq3_norm_succ hnc (p := 11) (q := 4)
    (by decide) (by decide) (by decide) (by decide) P hP_card hN_idx hN_card

lemma not_simple_card_540 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 540) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Finite (Sylow 5 S) := finite_sylow S 5
  have hge2 : 2 ≤ Nat.card (Sylow 5 S) := two_le_card_sylow hnc (by decide) (by rw [hcard]; decide)
  let P : Sylow 5 S := Classical.arbitrary _
  have hP_card : Nat.card P = 5 := by
    simpa [pow_one] using sylow_card_of_eq_pow_mul 5 1 108 (by decide) (by decide) (by decide) hcard P
  have hP_idx : P.toSubgroup.index = 108 := by
    have hm := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hm
    rw [hP_card, hcard] at hm; omega
  have hdvd : Nat.card (Sylow 5 S) ∣ 108 := hP_idx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow 5 S) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 S
  have hle : Nat.card (Sylow 5 S) ≤ 108 := Nat.le_of_dvd (by decide) hdvd
  have hn5_cases : Nat.card (Sylow 5 S) = 6 ∨ Nat.card (Sylow 5 S) = 36 := by
    set c := Nat.card (Sylow 5 S)
    have hmod' : c % 5 = 1 := hmod
    interval_cases c <;> omega
  let N := Subgroup.normalizer (P : Set S)
  rcases hn5_cases with hn6 | hn36
  · have hN_idx : N.index = 6 := (Sylow.card_eq_index_normalizer P).symm.trans hn6
    have hN_ne_top : N ≠ ⊤ := by intro htop; rw [htop, Subgroup.index_top] at hN_idx; omega
    have hfact := two_mul_card_dvd_index_factorial hnc N hN_ne_top
    rw [hcard, hN_idx] at hfact
    exact absurd hfact (by decide)
  · have hN_idx : N.index = 36 := (Sylow.card_eq_index_normalizer P).symm.trans hn36
    have hN_card : Nat.card N = 15 := by
      have hm := N.index_mul_card; rw [hN_idx, hcard] at hm; omega
    have hle_cent : N ≤ Subgroup.centralizer (P : Set S) :=
      normalizer_le_centralizer_of_coprime_pred (by decide) P hP_card (by rw [hN_card]; decide)
    exact false_of_normalizer_le_centralizer hnc (by decide) P (by omega) hle_cent

lemma not_simple_card_560 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 560) : False := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Finite (Sylow 7 S) := finite_sylow S 7
  let _ : Finite (Sylow 5 S) := finite_sylow S 5
  have h7_ge2 : 2 ≤ Nat.card (Sylow 7 S) := two_le_card_sylow hnc (by decide) (by rw [hcard]; decide)
  let P7 : Sylow 7 S := Classical.arbitrary _
  have hP7_card : Nat.card P7 = 7 := by
    simpa [pow_one] using sylow_card_of_eq_pow_mul 7 1 80 (by decide) (by decide) (by decide) hcard P7
  have hP7_idx : P7.toSubgroup.index = 80 := by
    have hm := P7.toSubgroup.index_mul_card
    change P7.toSubgroup.index * Nat.card P7 = Nat.card S at hm
    rw [hP7_card, hcard] at hm; omega
  have h7_dvd : Nat.card (Sylow 7 S) ∣ 80 := hP7_idx ▸ Sylow.card_dvd_index P7
  have h7_mod : Nat.card (Sylow 7 S) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 S
  have h7_le : Nat.card (Sylow 7 S) ≤ 80 := Nat.le_of_dvd (by decide) h7_dvd
  have hn7 : Nat.card (Sylow 7 S) = 8 := by
    set c := Nat.card (Sylow 7 S)
    have hmod' : c % 7 = 1 := h7_mod
    interval_cases c <;> omega
  let N7 := Subgroup.normalizer (P7 : Set S)
  have hN7_idx : N7.index = 8 := (Sylow.card_eq_index_normalizer P7).symm.trans hn7
  have hN7_card : Nat.card N7 = 70 := by
    have hm := N7.index_mul_card; rw [hN7_idx, hcard] at hm; omega
  let _ : Fintype N7 := Fintype.ofFinite N7
  have h5_N7 : 5 ∣ Fintype.card N7 := by rw [← Nat.card_eq_fintype_card, hN7_card]; decide
  obtain ⟨x₀, hx₀_ord⟩ := exists_prime_orderOf_dvd_card 5 h5_N7
  let x : S := x₀.1
  have hx_ord : orderOf x = 5 :=
    (orderOf_injective N7.subtype Subtype.val_injective x₀).trans hx₀_ord
  have hx_cent : x ∈ Subgroup.centralizer (P7 : Set S) := by
    have hcyc : IsCyclic P7.toSubgroup := isCyclic_of_prime_card hP7_card
    obtain ⟨g₀, hg₀_gen⟩ := hcyc.exists_generator
    have hg₀_ord : orderOf g₀ = 7 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg₀_gen, hP7_card]
    have hg₀_val_ord : orderOf (g₀ : S) = 7 :=
      (orderOf_injective P7.toSubgroup.subtype Subtype.val_injective g₀).trans hg₀_ord
    have hxg_mem : x * (g₀ : S) * x⁻¹ ∈ P7.toSubgroup :=
      (Subgroup.mem_normalizer_iff.mp x₀.2 (g₀ : S)).mp g₀.2
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg₀_gen ⟨x * (g₀ : S) * x⁻¹, hxg_mem⟩)
    have hm_val : (g₀ : S) ^ m = x * (g₀ : S) * x⁻¹ := congrArg Subtype.val hm
    let k := (m % (7 : ℤ)).toNat
    have hk_lt : k < 7 := by
      have h1 := Int.emod_nonneg m (by omega : (7 : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < 7)
      omega
    have hk_eq : x * (g₀ : S) * x⁻¹ = (g₀ : S) ^ k := by
      rw [← hm_val]
      have h1 := Int.emod_nonneg m (by omega : (7 : ℤ) ≠ 0)
      have heq : (g₀ : S) ^ m = (g₀ : S) ^ (m % (7 : ℤ)) := by
        rw [← zpow_mod_orderOf, hg₀_val_ord]; norm_cast
      rw [heq, ← zpow_natCast, Int.toNat_of_nonneg h1]
    have hconj_pow : ∀ r : ℕ, x ^ r * (g₀ : S) * (x ^ r)⁻¹ = (g₀ : S) ^ (k ^ r) := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        calc x ^ (r + 1) * (g₀ : S) * (x ^ (r + 1))⁻¹
            = x * (x ^ r * (g₀ : S) * (x ^ r)⁻¹) * x⁻¹ := by
              rw [pow_succ', mul_inv_rev]; group
          _ = x * (g₀ : S) ^ (k ^ r) * x⁻¹ := by rw [ih]
          _ = (x * (g₀ : S) * x⁻¹) ^ (k ^ r) := by rw [conj_pow]
          _ = ((g₀ : S) ^ k) ^ (k ^ r) := by rw [hk_eq]
          _ = (g₀ : S) ^ (k ^ (r + 1)) := by rw [← pow_mul, ← pow_succ']
    have hx5 : x ^ 5 = 1 := hx_ord ▸ pow_orderOf_eq_one x
    have hgk5 : (g₀ : S) ^ (k ^ 5) = (g₀ : S) ^ 1 := by
      have h := hconj_pow 5; rw [hx5, one_mul, inv_one, mul_one] at h; simpa using h.symm
    have hmod5 : k ^ 5 % 7 = 1 := by
      have h := pow_eq_pow_iff_modEq.mp hgk5
      rw [hg₀_val_ord] at h; exact h
    have hk1 : k = 1 := by interval_cases k <;> omega
    rw [hk1, pow_one] at hk_eq
    have hcomm_g0 : (g₀ : S) * x = x * (g₀ : S) := by
      calc (g₀ : S) * x = (x * (g₀ : S) * x⁻¹) * x := by rw [hk_eq]
        _ = x * (g₀ : S) := by group
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hg₀_gen ⟨y, hy⟩)
    have hy_eq : y = (g₀ : S) ^ r := (congrArg Subtype.val hr).symm
    rw [hy_eq]
    exact (Commute.zpow_left hcomm_g0 r).eq
  let H5 : Subgroup S := Subgroup.zpowers x
  have hH5_card : Nat.card H5 = 5 := by rw [Nat.card_zpowers, hx_ord]
  have hH5_pg : IsPGroup 5 H5 := IsPGroup.of_card (n := 1) (by rw [pow_one, hH5_card])
  obtain ⟨P5, hH5_le⟩ := hH5_pg.exists_le_sylow
  have hP5_card : Nat.card P5 = 5 := by
    simpa [pow_one] using sylow_card_of_eq_pow_mul 5 1 112 (by decide) (by decide) (by decide) hcard P5
  have hP5_eq : P5.toSubgroup = H5 := (subgroup_eq_of_le_of_card_eq hH5_le (hH5_card.trans hP5_card.symm)).symm
  have hP7_le_N5 : P7.toSubgroup ≤ Subgroup.normalizer (P5 : Set S) := by
    intro g hg
    have hcomm : g * x = x * g := Subgroup.mem_centralizer_iff.mp hx_cent g hg
    have hcomm_H5 : ∀ y ∈ H5, g * y * g⁻¹ = y := by
      intro y hy
      obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      have hc : Commute g (x ^ r) := Commute.zpow_right hcomm r
      calc g * x ^ r * g⁻¹ = x ^ r * g * g⁻¹ := by rw [hc.eq]
        _ = x ^ r := by group
    refine Subgroup.mem_normalizer_iff.mpr fun y => ?_
    change y ∈ P5.toSubgroup ↔ g * y * g⁻¹ ∈ P5.toSubgroup
    rw [hP5_eq]
    constructor
    · intro hy; rw [hcomm_H5 y hy]; exact hy
    · intro hy
      have hcomm_inv : g⁻¹ * x = x * g⁻¹ := by
        calc g⁻¹ * x = g⁻¹ * (x * g) * g⁻¹ := by group
          _ = g⁻¹ * (g * x) * g⁻¹ := by rw [hcomm]
          _ = x * g⁻¹ := by group
      obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hy
      have hy_eq : y = g⁻¹ * (g * y * g⁻¹) * g := by group
      rw [hy_eq, ← hr]
      have hc : Commute g⁻¹ (x ^ r) := Commute.zpow_right hcomm_inv r
      have h2 : g⁻¹ * x ^ r * g = x ^ r := by
        calc g⁻¹ * x ^ r * g = x ^ r * g⁻¹ * g := by rw [hc.eq]
          _ = x ^ r := by group
      rw [h2]; exact Subgroup.mem_zpowers_iff.mpr ⟨r, rfl⟩
  let N5 := Subgroup.normalizer (P5 : Set S)
  have h7_dvd_N5 : 7 ∣ Nat.card N5 := hP7_card ▸ Subgroup.card_dvd_of_le hP7_le_N5
  have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := two_le_card_sylow hnc (by decide) (by rw [hcard]; decide)
  have hP5_idx : P5.toSubgroup.index = 112 := by
    have hm := P5.toSubgroup.index_mul_card
    change P5.toSubgroup.index * Nat.card P5 = Nat.card S at hm
    rw [hP5_card, hcard] at hm; omega
  have h5_dvd : Nat.card (Sylow 5 S) ∣ 112 := hP5_idx ▸ Sylow.card_dvd_index P5
  have h5_mod : Nat.card (Sylow 5 S) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 S
  have h5_le : Nat.card (Sylow 5 S) ≤ 112 := Nat.le_of_dvd (by decide) h5_dvd
  have hN5_idx_eq : N5.index = Nat.card (Sylow 5 S) := (Sylow.card_eq_index_normalizer P5).symm
  have hN5_mul : N5.index * Nat.card N5 = 560 := hcard ▸ N5.index_mul_card
  have hn5_eq16 : Nat.card (Sylow 5 S) = 16 := by
    set c := Nat.card (Sylow 5 S)
    have hmod' : c % 5 = 1 := h5_mod
    have h7_not_c : ¬ 7 ∣ c := by
      intro ⟨t, ht⟩
      obtain ⟨u, hu⟩ := h7_dvd_N5
      rw [hN5_idx_eq, ht, hu] at hN5_mul
      have h49 : 49 ∣ 560 := ⟨t * u, by linarith⟩
      exact absurd h49 (by decide)
    interval_cases c <;> omega
  have hN5_card : Nat.card N5 = 35 := by rw [hN5_idx_eq, hn5_eq16] at hN5_mul; omega
  have hle_cent5 : N5 ≤ Subgroup.centralizer (P5 : Set S) :=
    normalizer_le_centralizer_of_coprime_pred (by decide) P5 hP5_card (by rw [hN5_card]; decide)
  exact false_of_normalizer_le_centralizer hnc (by decide) P5 (by omega) hle_cent5

-- Every group of order `p ^ 2` (`p` prime) is commutative.
lemma isMulCommutative_of_card_prime_sq {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) [Fact p.Prime] (hcard : Nat.card G = p ^ 2) :
    IsMulCommutative G := by
  classical
  have hpg : IsPGroup p G := IsPGroup.of_card hcard
  have hG_nt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; nlinarith [hp.two_le])
  have hZ_nt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
  have hZ_gt1 : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card
  have hZ_dvd : Nat.card (Subgroup.center G) ∣ p ^ 2 := hcard ▸ (Subgroup.center G).card_subgroup_dvd_card
  have hZ_cases : Nat.card (Subgroup.center G) = p ∨ Nat.card (Subgroup.center G) = p ^ 2 := by
    rw [Nat.dvd_prime_pow hp] at hZ_dvd
    obtain ⟨k, hk_le, hk_eq⟩ := hZ_dvd
    interval_cases k
    · simp only [pow_zero] at hk_eq; omega
    · left; simpa using hk_eq
    · right; exact hk_eq
  rcases hZ_cases with hZp | hZp2
  · have hq_card : Nat.card (G ⧸ Subgroup.center G) = p := by
      have hm := (Subgroup.center G).index_mul_card
      rw [hZp, hcard, Subgroup.index_eq_card] at hm
      nlinarith [hp.pos]
    have hcyc : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hq_card
    obtain ⟨q₀, hq₀⟩ := hcyc.exists_generator
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₀
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨ma, hma⟩ := Subgroup.mem_zpowers_iff.mp (hq₀ (QuotientGroup.mk a))
    obtain ⟨mb, hmb⟩ := Subgroup.mem_zpowers_iff.mp (hq₀ (QuotientGroup.mk b))
    have hqa : QuotientGroup.mk (g ^ ma) = (QuotientGroup.mk a : G ⧸ Subgroup.center G) := by
      simpa using hma
    have hqb : QuotientGroup.mk (g ^ mb) = (QuotientGroup.mk b : G ⧸ Subgroup.center G) := by
      simpa using hmb
    have hza : (g ^ ma)⁻¹ * a ∈ Subgroup.center G := QuotientGroup.eq.mp hqa
    have hzb : (g ^ mb)⁻¹ * b ∈ Subgroup.center G := QuotientGroup.eq.mp hqb
    let za := (g ^ ma)⁻¹ * a
    let zb := (g ^ mb)⁻¹ * b
    have ha_eq : a = g ^ ma * za := by dsimp only [za]; group
    have hb_eq : b = g ^ mb * zb := by dsimp only [zb]; group
    have hca : ∀ x : G, x * za = za * x := Subgroup.mem_center_iff.mp hza
    have hcb : ∀ x : G, x * zb = zb * x := Subgroup.mem_center_iff.mp hzb
    rw [ha_eq, hb_eq]
    calc g ^ ma * za * (g ^ mb * zb)
        = g ^ ma * (za * g ^ mb) * zb := by rw [mul_assoc (g ^ ma), mul_assoc (g ^ ma), mul_assoc za]
      _ = g ^ ma * (g ^ mb * za) * zb := by rw [← hca (g ^ mb)]
      _ = (g ^ ma * g ^ mb) * (za * zb) := by rw [← mul_assoc (g ^ ma), mul_assoc (g ^ ma * g ^ mb)]
      _ = (g ^ mb * g ^ ma) * (zb * za) := by rw [← zpow_add, add_comm ma mb, zpow_add, hcb za]
      _ = g ^ mb * (g ^ ma * zb) * za := by rw [mul_assoc (g ^ mb), ← mul_assoc (g ^ ma), ← mul_assoc]
      _ = g ^ mb * (zb * g ^ ma) * za := by rw [hcb (g ^ ma)]
      _ = g ^ mb * zb * (g ^ ma * za) := by rw [← mul_assoc (g ^ mb), mul_assoc (g ^ mb * zb)]
  · have hZ_top : Subgroup.center G = ⊤ :=
      subgroup_eq_of_le_of_card_eq le_top (hZp2.trans (by rw [Subgroup.card_top, hcard]))
    refine ⟨⟨fun a b => ?_⟩⟩
    exact Subgroup.mem_center_iff.mp (hZ_top ▸ Subgroup.mem_top b) a

lemma not_simple_card_612 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (hBF : ∀ t₀ : S, orderOf t₀ = 2 →
      ∃ H : Subgroup S, H ≠ ⊤ ∧
        H.index ≤ Nat.card (Subgroup.centralizer ({t₀} : Set S)) ^ 2 ∧
        2 * Nat.card S ∣ H.index.factorial)
    (hcard : Nat.card S = 612) : False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Finite (Sylow 2 S) := finite_sylow S 2
  let _ : Finite (Sylow 3 S) := finite_sylow S 3
  let _ : Finite (Sylow 17 S) := finite_sylow S 17
  let _ : Fintype (Sylow 3 S) := Fintype.ofFinite _
  let _ : Fintype (Sylow 17 S) := Fintype.ofFinite _
  -- 1) Every proper subgroup `H < S` has `17 ≤ H.index` and `Nat.card H ≤ 36`.
  have hproper_idx17 : ∀ H : Subgroup S, H ≠ ⊤ → 17 ≤ H.index := by
    intro H hH
    have hdvd := two_mul_card_dvd_index_factorial hnc H hH
    rw [hcard] at hdvd
    have h17 : 17 ∣ H.index.factorial := dvd_trans (by decide : 17 ∣ 2 * 612) hdvd
    exact (Nat.Prime.dvd_factorial (by decide : Nat.Prime 17)).mp h17
  have hproper_le36 : ∀ H : Subgroup S, H ≠ ⊤ → Nat.card H ≤ 36 := by
    intro H hH
    have h17 := hproper_idx17 H hH
    have hm := H.index_mul_card
    rw [hcard] at hm
    have hle : 17 * Nat.card H ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ h17
    omega
  -- 2) Sylow 3-subgroups: `|P| = 9`, `P` is commutative, `n_3 = 34`, `|N_S(P)| = 18`.
  have hP3_card : ∀ P : Sylow 3 S, Nat.card P = 9 := fun P =>
    sylow_card_of_eq_pow_mul 3 2 68 (by decide) (by decide) (by decide) hcard P
  have hP3_comm : ∀ P : Sylow 3 S, IsMulCommutative P.toSubgroup := fun P =>
    isMulCommutative_of_card_prime_sq (p := 3) (by decide) (hP3_card P)
  have hn3_eq34 : Nat.card (Sylow 3 S) = 34 := by
    have hge2 := two_le_card_sylow hnc (by decide : Nat.Prime 3) (by rw [hcard]; decide)
    let P₀ : Sylow 3 S := Classical.arbitrary _
    have hP₀_idx : P₀.toSubgroup.index = 68 := by
      have hm := P₀.toSubgroup.index_mul_card
      change P₀.toSubgroup.index * Nat.card P₀ = Nat.card S at hm
      rw [hP3_card P₀, hcard] at hm; omega
    have hdvd : Nat.card (Sylow 3 S) ∣ 68 := hP₀_idx ▸ Sylow.card_dvd_index P₀
    have hmod : Nat.card (Sylow 3 S) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 S
    have hle : Nat.card (Sylow 3 S) ≤ 68 := Nat.le_of_dvd (by decide) hdvd
    have hcases : Nat.card (Sylow 3 S) = 4 ∨ Nat.card (Sylow 3 S) = 34 := by
      set c := Nat.card (Sylow 3 S)
      have hmod' : c % 3 = 1 := hmod
      interval_cases c <;> omega
    rcases hcases with h4 | h34
    · exfalso
      let N := Subgroup.normalizer (P₀ : Set S)
      have hN_idx : N.index = 4 := (Sylow.card_eq_index_normalizer P₀).symm.trans h4
      have hN_ne_top : N ≠ ⊤ := by intro htop; rw [htop, Subgroup.index_top] at hN_idx; omega
      have := hproper_idx17 N hN_ne_top
      omega
    · exact h34
  have hN3_card : ∀ P : Sylow 3 S, Nat.card (Subgroup.normalizer (P : Set S)) = 18 := by
    intro P
    let N := Subgroup.normalizer (P : Set S)
    have hN_idx : N.index = 34 := (Sylow.card_eq_index_normalizer P).symm.trans hn3_eq34
    have hm := N.index_mul_card
    rw [hN_idx, hcard] at hm; change Nat.card N = 18; omega
  -- 3) Every involution `t₀` has `Nat.card (centralizer {t₀}) = 12`.
  have hcent_inv_12 : ∀ t₀ : S, orderOf t₀ = 2 →
      Nat.card (Subgroup.centralizer ({t₀} : Set S)) = 12 := by
    intro t₀ ht₀
    let C := Subgroup.centralizer ({t₀} : Set S)
    have hC_ne_top : C ≠ ⊤ := by
      intro htop
      have ht_center : t₀ ∈ Subgroup.center S := by
        rw [Subgroup.mem_center_iff]
        intro g
        have hg : g ∈ C := htop ▸ Subgroup.mem_top g
        exact (Subgroup.mem_centralizer_iff.mp hg t₀ (Set.mem_singleton t₀)).symm
      let Z := Subgroup.zpowers t₀
      have hZ_norm : Z.Normal := ⟨fun x hx g => by
        obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        have hc : g * t₀ = t₀ * g := Subgroup.mem_center_iff.mp ht_center g
        have hcr : Commute g (t₀ ^ r) := Commute.zpow_right hc r
        have heq : g * t₀ ^ r * g⁻¹ = t₀ ^ r := by
          calc g * t₀ ^ r * g⁻¹ = t₀ ^ r * g * g⁻¹ := by rw [hcr.eq]
            _ = t₀ ^ r := by group
        rw [heq]; exact Subgroup.mem_zpowers_iff.mpr ⟨r, rfl⟩⟩
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal Z hZ_norm with hbot | hZ_top
      · have : Nat.card Z = 2 := by rw [Nat.card_zpowers, ht₀]
        rw [hbot, Subgroup.card_bot] at this; omega
      · have : Nat.card Z = 2 := by rw [Nat.card_zpowers, ht₀]
        rw [hZ_top, Subgroup.card_top, hcard] at this; omega
    have hC_le36 : Nat.card C ≤ 36 := hproper_le36 C hC_ne_top
    have hC_dvd : Nat.card C ∣ 612 := hcard ▸ C.card_subgroup_dvd_card
    -- `4 ∣ Nat.card C` since `t₀` lies in an abelian Sylow 2-subgroup `P₂` of order 4.
    have h4_dvd_C : 4 ∣ Nat.card C := by
      let H2 : Subgroup S := Subgroup.zpowers t₀
      have hH2_pg : IsPGroup 2 H2 := IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_zpowers, ht₀])
      obtain ⟨P₂, hH2_le⟩ := hH2_pg.exists_le_sylow
      have hP₂_card : Nat.card P₂ = 4 :=
        sylow_card_of_eq_pow_mul 2 2 153 (by decide) (by decide) (by decide) hcard P₂
      have hP₂_comm : IsMulCommutative P₂.toSubgroup :=
        isMulCommutative_of_card_prime_sq (p := 2) (by decide) hP₂_card
      have ht_in_P₂ : t₀ ∈ P₂.toSubgroup := hH2_le (Subgroup.mem_zpowers t₀)
      have hP₂_le_C : P₂.toSubgroup ≤ C := by
        intro g hg
        rw [Subgroup.mem_centralizer_iff]
        intro x hx; rw [Set.mem_singleton_iff.mp hx]
        exact congrArg Subtype.val (hP₂_comm.is_comm.comm ⟨t₀, ht_in_P₂⟩ ⟨g, hg⟩)
      exact hP₂_card ▸ Subgroup.card_dvd_of_le hP₂_le_C
    -- By `hBF`: `17 ≤ H.index ≤ |C| ^ 2`, so `5 ≤ |C|`.
    obtain ⟨H, hH_ne, hH_le, hH_dvd⟩ := hBF t₀ ht₀
    have h17_le : 17 ≤ H.index := hproper_idx17 H hH_ne
    have hC_ge5 : 5 ≤ Nat.card C := by nlinarith
    have hC_cases : Nat.card C = 12 ∨ Nat.card C = 36 := by
      set c := Nat.card C
      interval_cases c <;> omega
    rcases hC_cases with h12 | h36
    · exact h12
    · exfalso
      -- If `|C| = 36`, `C` contains a Sylow 3-subgroup `R` of `S`, so `t₀ ∈ C(R)` and `|C(R)| = 18 = |N(R)|`!
      let _ : Finite (Sylow 3 C) := finite_sylow C 3
      let R₀ : Sylow 3 C := Classical.arbitrary _
      have hR₀_card : Nat.card R₀ = 9 :=
        sylow_card_of_eq_pow_mul 3 2 4 (by decide) (by decide) (by decide) h36 R₀
      let R_sub : Subgroup S := R₀.toSubgroup.map C.subtype
      have hR_sub_card : Nat.card R_sub = 9 := by
        rw [← hR₀_card]
        exact (Nat.card_congr (Equiv.ofBijective (fun x : R₀.toSubgroup => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : R_sub))
          ⟨fun a b h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)),
           fun ⟨_, ⟨u, hu, rfl⟩⟩ => ⟨⟨u, hu⟩, rfl⟩⟩)).symm
      have hR_pg : IsPGroup 3 R_sub := R₀.isPGroup'.map C.subtype
      obtain ⟨R, hR_le⟩ := hR_pg.exists_le_sylow
      have hR_eq : R_sub = R.toSubgroup :=
        subgroup_eq_of_le_of_card_eq hR_le (hR_sub_card.trans (hP3_card R).symm)
      have hR_comm := hP3_comm R
      have hR_le_CR : R.toSubgroup ≤ Subgroup.centralizer (R : Set S) := by
        intro g hg; rw [Subgroup.mem_centralizer_iff]; intro x hx
        exact congrArg Subtype.val (hR_comm.is_comm.comm ⟨x, hx⟩ ⟨g, hg⟩)
      have ht_in_CR : t₀ ∈ Subgroup.centralizer (R : Set S) := by
        rw [Subgroup.mem_centralizer_iff]; intro x hx
        have hx' : x ∈ R_sub := hR_eq.symm ▸ hx
        obtain ⟨u, _, rfl⟩ := hx'
        exact (Subgroup.mem_centralizer_iff.mp u.2 t₀ (Set.mem_singleton t₀)).symm
      have h9_dvd : 9 ∣ Nat.card (Subgroup.centralizer (R : Set S)) :=
        hP3_card R ▸ Subgroup.card_dvd_of_le hR_le_CR
      have h2_dvd : 2 ∣ Nat.card (Subgroup.centralizer (R : Set S)) := by
        have hle : Subgroup.zpowers t₀ ≤ Subgroup.centralizer (R : Set S) :=
          Subgroup.zpowers_le.mpr ht_in_CR
        have hc2 : Nat.card (Subgroup.zpowers t₀) = 2 := by rw [Nat.card_zpowers, ht₀]
        exact hc2 ▸ Subgroup.card_dvd_of_le hle
      have h18_dvd : 18 ∣ Nat.card (Subgroup.centralizer (R : Set S)) :=
        (by decide : Nat.Coprime 9 2).mul_dvd_of_dvd_of_dvd h9_dvd h2_dvd
      have hCR_le_NR : Subgroup.centralizer (R : Set S) ≤ Subgroup.normalizer (R : Set S) :=
        Subgroup.centralizer_le_normalizer (R : Set S)
      have hCR_le18 : Nat.card (Subgroup.centralizer (R : Set S)) ≤ 18 :=
        (Subgroup.card_le_of_le hCR_le_NR).trans (hN3_card R).le
      have hCR_eq18 : Nat.card (Subgroup.centralizer (R : Set S)) = 18 :=
        le_antisymm hCR_le18 (Nat.le_of_dvd Nat.card_pos h18_dvd)
      have hNR_eq_CR : Subgroup.normalizer (R : Set S) = Subgroup.centralizer (R : Set S) :=
        (subgroup_eq_of_le_of_card_eq hCR_le_NR (hCR_eq18.trans (hN3_card R).symm)).symm
      exact false_of_normalizer_le_centralizer hnc (by decide : Nat.Prime 3) R
        (by rw [hP3_card R]; decide) hNR_eq_CR.le
  -- 4) Helper: if `D ≤ P` has `|D| = 3` and `36 ∣ |N_S(D)|`, no involution lies in `N_S(D) ∩ N_S(P)`.
  have hND_no_inv : ∀ (D : Subgroup S) (P : Sylow 3 S),
      D ≤ P.toSubgroup → Nat.card D = 3 → 36 ∣ Nat.card (Subgroup.normalizer (D : Set S)) →
      ∀ s : S, orderOf s = 2 → s ∈ Subgroup.normalizer (D : Set S) →
        s ∈ Subgroup.normalizer (P : Set S) → False := by
    intro D P hDP hD3 h36_dvd s hs_ord hsD hsP
    let ND := Subgroup.normalizer (D : Set S)
    have hND_ne_top : ND ≠ ⊤ := by
      intro htop
      have hD_norm : D.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D hD_norm with hbot | hD_top
      · rw [hbot, Subgroup.card_bot] at hD3; omega
      · rw [hD_top, Subgroup.card_top, hcard] at hD3; omega
    have hND_card : Nat.card ND = 36 :=
      le_antisymm (hproper_le36 ND hND_ne_top) (Nat.le_of_dvd Nat.card_pos h36_dvd)
    have hP_le_ND : P.toSubgroup ≤ ND := by
      have hP_comm := hP3_comm P
      have hP_le_CD : P.toSubgroup ≤ Subgroup.centralizer (D : Set S) := by
        intro g hg; rw [Subgroup.mem_centralizer_iff]; intro x hx
        exact congrArg Subtype.val (hP_comm.is_comm.comm ⟨x, hDP hx⟩ ⟨g, hg⟩)
      exact hP_le_CD.trans (Subgroup.centralizer_le_normalizer (D : Set S))
    let PN : Subgroup ND := P.toSubgroup.subgroupOf ND
    have hPN_card : Nat.card PN = 9 := by
      rw [← hP3_card P]
      exact Nat.card_congr
        { toFun := fun z => ⟨z.1.1, z.2⟩
          invFun := fun z => ⟨⟨z.1, hP_le_ND z.2⟩, z.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hPN_pg : IsPGroup 3 PN := isPGroup_subgroupOf_of_le P.isPGroup' le_rfl hP_le_ND
    let _ : Finite (Sylow 3 ND) := finite_sylow ND 3
    obtain ⟨T, hPN_le_T⟩ := hPN_pg.exists_le_sylow
    have hT_card : Nat.card T = 9 :=
      sylow_card_of_eq_pow_mul 3 2 4 (by decide) (by decide) (by decide) hND_card T
    have hT_eq_PN : T.toSubgroup = PN :=
      (subgroup_eq_of_le_of_card_eq hPN_le_T (hPN_card.trans hT_card.symm)).symm
    have hT_idx : T.toSubgroup.index = 4 := by
      have hm := T.toSubgroup.index_mul_card
      change T.toSubgroup.index * Nat.card T = Nat.card ND at hm
      rw [hT_card, hND_card] at hm; omega
    have hn3_ND_dvd : Nat.card (Sylow 3 ND) ∣ 4 := hT_idx ▸ Sylow.card_dvd_index T
    have hn3_ND_mod : Nat.card (Sylow 3 ND) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 ND
    have hn3_ND_le : Nat.card (Sylow 3 ND) ≤ 4 := Nat.le_of_dvd (by decide) hn3_ND_dvd
    have hn3_ND_cases : Nat.card (Sylow 3 ND) = 1 ∨ Nat.card (Sylow 3 ND) = 4 := by
      set c := Nat.card (Sylow 3 ND)
      have hmod' : c % 3 = 1 := hn3_ND_mod
      interval_cases c <;> omega
    rcases hn3_ND_cases with h1 | h4
    · -- If `n_3(ND) = 1`, then `PN` is normal in `ND`, so `ND ≤ N_S(P)`, impossible (`36 ≤ 18`)!
      have hNT_idx : (Subgroup.normalizer (T : Set ND)).index = 1 :=
        (Sylow.card_eq_index_normalizer T).symm.trans h1
      have hNT_top : Subgroup.normalizer (T : Set ND) = ⊤ := Subgroup.index_eq_one.mp hNT_idx
      have hND_le_NP : ND ≤ Subgroup.normalizer (P : Set S) := by
        intro g hg
        have hg' : (⟨g, hg⟩ : ND) ∈ Subgroup.normalizer (T : Set ND) := hNT_top ▸ Subgroup.mem_top _
        refine Subgroup.mem_normalizer_iff.mpr fun x => ?_
        constructor
        · intro hx
          have hmem : (⟨g, hg⟩ : ND) * ⟨x, hP_le_ND hx⟩ * (⟨g, hg⟩ : ND)⁻¹ ∈ T.toSubgroup :=
            (Subgroup.mem_normalizer_iff.mp hg' ⟨x, hP_le_ND hx⟩).mp (hT_eq_PN.symm ▸ hx)
          rw [hT_eq_PN] at hmem; exact hmem
        · intro hx
          have hgx_ND : g * x * g⁻¹ ∈ ND := hP_le_ND hx
          have hx_ND : x ∈ ND := by
            have h := ND.mul_mem (ND.mul_mem (ND.inv_mem hg) hgx_ND) hg
            simpa [mul_assoc] using h
          have hmem : (⟨x, hx_ND⟩ : ND) ∈ T.toSubgroup :=
            (Subgroup.mem_normalizer_iff.mp hg' ⟨x, hx_ND⟩).mpr (hT_eq_PN.symm ▸ hx)
          rw [hT_eq_PN] at hmem; exact hmem
      have h36_le18 : 36 ≤ 18 := hND_card ▸ hN3_card P ▸ Subgroup.card_le_of_le hND_le_NP
      omega
    · -- If `n_3(ND) = 4`, then `|N_{ND}(T)| = 9`, so `N_{ND}(T) = T`, contradicting `⟨s, hsD⟩ ∈ N_{ND}(T)`!
      have hNT_idx : (Subgroup.normalizer (T : Set ND)).index = 4 :=
        (Sylow.card_eq_index_normalizer T).symm.trans h4
      have hNT_card : Nat.card (Subgroup.normalizer (T : Set ND)) = 9 := by
        have hm := (Subgroup.normalizer (T : Set ND)).index_mul_card
        rw [hNT_idx, hND_card] at hm; omega
      have hNT_eq_T : Subgroup.normalizer (T : Set ND) = T.toSubgroup :=
        (subgroup_eq_of_le_of_card_eq T.le_normalizer (hT_card.trans hNT_card.symm)).symm
      have hs_in_NT : (⟨s, hsD⟩ : ND) ∈ Subgroup.normalizer (T : Set ND) := by
        refine Subgroup.mem_normalizer_iff.mpr fun u => ?_
        change u ∈ T.toSubgroup ↔ (⟨s, hsD⟩ : ND) * u * (⟨s, hsD⟩ : ND)⁻¹ ∈ T.toSubgroup
        rw [hT_eq_PN]
        exact Subgroup.mem_normalizer_iff.mp hsP u.1
      rw [hNT_eq_T, hT_eq_PN] at hs_in_NT
      have hs_in_P : s ∈ P.toSubgroup := hs_in_NT
      have h2_dvd_9 : 2 ∣ 9 := by
        have hle : Subgroup.zpowers s ≤ P.toSubgroup := Subgroup.zpowers_le.mpr hs_in_P
        have hc2 : Nat.card (Subgroup.zpowers s) = 2 := by rw [Nat.card_zpowers, hs_ord]
        exact hc2 ▸ hP3_card P ▸ Subgroup.card_dvd_of_le hle
      exact absurd h2_dvd_9 (by decide)
  -- 5) Split on whether any two distinct Sylow 3-subgroups intersect nontrivially.
  by_cases hinter : ∃ P Q : Sylow 3 S, P ≠ Q ∧ (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) ≠ ⊥
  · obtain ⟨P, Q, hPQ, hinf_ne⟩ := hinter
    let D : Subgroup S := P.toSubgroup ⊓ Q.toSubgroup
    have hD_dvd9 : Nat.card D ∣ 9 := hP3_card P ▸ Subgroup.card_dvd_of_le inf_le_left
    have hD_gt1 : 1 < Nat.card D := by
      by_contra hle1
      have h1 : Nat.card D = 1 := le_antisymm (by omega) Nat.card_pos
      have hbot : D = ⊥ := (subgroup_eq_of_le_of_card_eq bot_le (by rw [Subgroup.card_bot, h1])).symm
      exact hinf_ne hbot
    have hD_lt9 : Nat.card D < 9 := by
      by_contra hge9
      have hle9 : Nat.card D ≤ 9 := Nat.le_of_dvd (by decide) hD_dvd9
      have h9 : Nat.card D = 9 := by omega
      have hDP := subgroup_eq_of_le_of_card_eq inf_le_left (h9.trans (hP3_card P).symm)
      have hDQ := subgroup_eq_of_le_of_card_eq inf_le_right (h9.trans (hP3_card Q).symm)
      exact hPQ (Sylow.ext (hDP.symm.trans hDQ))
    have hD_card3 : Nat.card D = 3 := by
      set cd := Nat.card D
      interval_cases cd <;> omega
    -- Both `P, Q ≤ N_S(D)`, so `|N_S(D)| = 36`.
    let ND := Subgroup.normalizer (D : Set S)
    have hP_le_ND : P.toSubgroup ≤ ND := by
      have hc := hP3_comm P
      have h1 : P.toSubgroup ≤ Subgroup.centralizer (D : Set S) := fun g hg =>
        Subgroup.mem_centralizer_iff.mpr fun x hx => congrArg Subtype.val (hc.is_comm.comm ⟨x, hx.1⟩ ⟨g, hg⟩)
      exact h1.trans (Subgroup.centralizer_le_normalizer _)
    have hQ_le_ND : Q.toSubgroup ≤ ND := by
      have hc := hP3_comm Q
      have h1 : Q.toSubgroup ≤ Subgroup.centralizer (D : Set S) := fun g hg =>
        Subgroup.mem_centralizer_iff.mpr fun x hx => congrArg Subtype.val (hc.is_comm.comm ⟨x, hx.2⟩ ⟨g, hg⟩)
      exact h1.trans (Subgroup.centralizer_le_normalizer _)
    have hND_ne_top : ND ≠ ⊤ := by
      intro htop
      have hD_norm : D.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D hD_norm with hbot | hD_top
      · rw [hbot, Subgroup.card_bot] at hD_card3; omega
      · rw [hD_top, Subgroup.card_top, hcard] at hD_card3; omega
    have h9_dvd_ND : 9 ∣ Nat.card ND := hP3_card P ▸ Subgroup.card_dvd_of_le hP_le_ND
    have hND_gt9 : 9 < Nat.card ND := by
      by_contra hle9
      have h9 : Nat.card ND = 9 := le_antisymm (by omega) (Nat.le_of_dvd Nat.card_pos h9_dvd_ND)
      have hPN := subgroup_eq_of_le_of_card_eq hP_le_ND ((hP3_card P).trans h9.symm)
      have hQN := subgroup_eq_of_le_of_card_eq hQ_le_ND ((hP3_card Q).trans h9.symm)
      exact hPQ (Sylow.ext (hPN.trans hQN.symm))
    have hND_le36 : Nat.card ND ≤ 36 := hproper_le36 ND hND_ne_top
    have hND_dvd612 : Nat.card ND ∣ 612 := hcard ▸ ND.card_subgroup_dvd_card
    have hND_cases : Nat.card ND = 18 ∨ Nat.card ND = 36 := by
      set c := Nat.card ND; interval_cases c <;> omega
    have hND_eq36 : Nat.card ND = 36 := by
      rcases hND_cases with h18 | h36
      · exfalso
        let _ : Finite (Sylow 3 ND) := finite_sylow ND 3
        let P_N : Subgroup ND := P.toSubgroup.subgroupOf ND
        let Q_N : Subgroup ND := Q.toSubgroup.subgroupOf ND
        have hP_N_pg : IsPGroup 3 P_N := isPGroup_subgroupOf_of_le P.isPGroup' le_rfl hP_le_ND
        have hQ_N_pg : IsPGroup 3 Q_N := isPGroup_subgroupOf_of_le Q.isPGroup' le_rfl hQ_le_ND
        obtain ⟨T₁, h1⟩ := hP_N_pg.exists_le_sylow
        obtain ⟨T₂, h2⟩ := hQ_N_pg.exists_le_sylow
        have hT₁_card : Nat.card T₁ = 9 :=
          sylow_card_of_eq_pow_mul 3 2 2 (by decide) (by decide) (by decide) h18 T₁
        have hT₁_idx : T₁.toSubgroup.index = 2 := by
          have hm := T₁.toSubgroup.index_mul_card
          change T₁.toSubgroup.index * Nat.card T₁ = Nat.card ND at hm
          rw [hT₁_card, h18] at hm; omega
        have hn3_18_dvd : Nat.card (Sylow 3 ND) ∣ 2 := hT₁_idx ▸ Sylow.card_dvd_index T₁
        have hn3_18_mod : Nat.card (Sylow 3 ND) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 ND
        have hn3_18_le : Nat.card (Sylow 3 ND) ≤ 2 := Nat.le_of_dvd (by decide) hn3_18_dvd
        have hn3_18_eq1 : Nat.card (Sylow 3 ND) = 1 := by
          set c := Nat.card (Sylow 3 ND); have hmod' : c % 3 = 1 := hn3_18_mod
          interval_cases c <;> omega
        have hsub : Subsingleton (Sylow 3 ND) := Finite.card_le_one_iff_subsingleton.mp (by omega)
        have hT_eq : T₁ = T₂ := Subsingleton.elim T₁ T₂
        have hP_N_card : Nat.card P_N = 9 := by
          rw [← hP3_card P]
          exact Nat.card_congr { toFun := fun z => ⟨z.1.1, z.2⟩, invFun := fun z => ⟨⟨z.1, hP_le_ND z.2⟩, z.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have hQ_N_card : Nat.card Q_N = 9 := by
          rw [← hP3_card Q]
          exact Nat.card_congr { toFun := fun z => ⟨z.1.1, z.2⟩, invFun := fun z => ⟨⟨z.1, hQ_le_ND z.2⟩, z.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have hPN_eq : P_N = T₁.toSubgroup := subgroup_eq_of_le_of_card_eq h1 (hP_N_card.trans hT₁_card.symm)
        have hQN_eq : Q_N = T₁.toSubgroup := subgroup_eq_of_le_of_card_eq (hT_eq ▸ h2) (hQ_N_card.trans hT₁_card.symm)
        have hPQ_eq : P = Q := Sylow.ext (Subgroup.ext fun x => by
          constructor
          · intro hx
            have hmem : (⟨x, hP_le_ND hx⟩ : ND) ∈ Q_N := hQN_eq.symm ▸ hPN_eq ▸ hx
            exact hmem
          · intro hx
            have hmem : (⟨x, hQ_le_ND hx⟩ : ND) ∈ P_N := hPN_eq.symm ▸ hQN_eq ▸ hx
            exact hmem)
        exact hPQ hPQ_eq
      · exact h36
    -- Pick an involution `s ∈ N_S(P)` (`|N_S(P)| = 18`).
    let NP := Subgroup.normalizer (P : Set S)
    let _ : Fintype NP := Fintype.ofFinite NP
    have h2_NP : 2 ∣ Fintype.card NP := by rw [← Nat.card_eq_fintype_card, hN3_card P]; decide
    obtain ⟨s₀, hs₀_ord⟩ := exists_prime_orderOf_dvd_card 2 h2_NP
    let s : S := s₀.1
    have hs_ord : orderOf s = 2 := (orderOf_injective NP.subtype Subtype.val_injective s₀).trans hs₀_ord
    have hs_sq : s * s = 1 := by have h2 : s ^ 2 = 1 := hs_ord ▸ pow_orderOf_eq_one s; simpa [sq] using h2
    have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs_sq
    -- Check if `s` fixes any non-identity element of `P`.
    by_cases hfix : ∃ y ∈ P.toSubgroup, y ≠ 1 ∧ s * y * s⁻¹ = y
    · obtain ⟨y, hyP, hy1, hsy⟩ := hfix
      -- Get an element `z ∈ P` of order `3` fixed by `s`.
      have hy_ord_dvd : orderOf y ∣ 9 := by
        have h := orderOf_dvd_card (x := (⟨y, hyP⟩ : P.toSubgroup))
        rw [← Nat.card_eq_fintype_card, hP3_card P] at h
        rwa [← orderOf_injective P.toSubgroup.subtype Subtype.val_injective ⟨y, hyP⟩] at h
      have hy_ord_gt1 : 1 < orderOf y := by
        by_contra hle1
        have hpos : 0 < orderOf y := orderOf_pos y
        have h1 : orderOf y = 1 := by omega
        exact hy1 (orderOf_eq_one_iff.mp h1)
      have hord_cases : orderOf y = 3 ∨ orderOf y = 9 := by
        have hle9 := Nat.le_of_dvd (by decide) hy_ord_dvd
        set oy := orderOf y; interval_cases oy <;> omega
      have hsz_exists : ∃ z ∈ P.toSubgroup, orderOf z = 3 ∧ s * z * s⁻¹ = z := by
        rcases hord_cases with h3 | h9
        · exact ⟨y, hyP, h3, hsy⟩
        · refine ⟨y ^ 3, P.toSubgroup.pow_mem hyP 3, ?_, ?_⟩
          · rw [orderOf_pow (x := y) (n := 3), h9]; decide
          · have hcomm_sy : Commute s y := by
              calc s * y = (s * y * s⁻¹) * s := by group
                _ = y * s := by rw [hsy]
            calc s * y ^ 3 * s⁻¹ = y ^ 3 * s * s⁻¹ := by rw [(hcomm_sy.pow_right 3).eq]
              _ = y ^ 3 := by group
      obtain ⟨z, hzP, hz_ord, hsz⟩ := hsz_exists
      let D' : Subgroup S := Subgroup.zpowers z
      have hD'_le_P : D' ≤ P.toSubgroup := Subgroup.zpowers_le.mpr hzP
      have hD'_card3 : Nat.card D' = 3 := by rw [Nat.card_zpowers, hz_ord]
      -- `D' ≤ C_S(s)` (`|C_S(s)| = 12`), and `D'` is normal in `C_S(s)`!
      let Cs := Subgroup.centralizer ({s} : Set S)
      have hCs_card12 : Nat.card Cs = 12 := hcent_inv_12 s hs_ord
      have hs_in_Cs : s ∈ Cs := Subgroup.mem_centralizer_iff.mpr fun _ h => by
        rw [Set.mem_singleton_iff.mp h]
      have hz_in_Cs : z ∈ Cs := Subgroup.mem_centralizer_iff.mpr fun _ h => by
        rw [Set.mem_singleton_iff.mp h]
        calc s * z = (s * z * s⁻¹) * s := by group
          _ = z * s := by rw [hsz]
      have hD'_le_Cs : D' ≤ Cs := Subgroup.zpowers_le.mpr hz_in_Cs
      let D'_sub : Subgroup Cs := D'.subgroupOf Cs
      have hD'_sub_card : Nat.card D'_sub = 3 := by
        rw [← hD'_card3]
        exact Nat.card_congr { toFun := fun u => ⟨u.1.1, u.2⟩, invFun := fun u => ⟨⟨u.1, hD'_le_Cs u.2⟩, u.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hD'_sub_pg : IsPGroup 3 D'_sub := IsPGroup.of_card (n := 1) (by rw [pow_one, hD'_sub_card])
      let _ : Finite (Sylow 3 Cs) := finite_sylow Cs 3
      let _ : Fintype (Sylow 3 Cs) := Fintype.ofFinite _
      let _ : Fintype Cs := Fintype.ofFinite _
      obtain ⟨T₃, hD'_le_T₃⟩ := hD'_sub_pg.exists_le_sylow
      have hT₃_card : Nat.card T₃ = 3 := by
        simpa [pow_one] using sylow_card_of_eq_pow_mul 3 1 4 (by decide) (by decide) (by decide) hCs_card12 T₃
      have hT₃_eq : T₃.toSubgroup = D'_sub :=
        (subgroup_eq_of_le_of_card_eq hD'_le_T₃ (hD'_sub_card.trans hT₃_card.symm)).symm
      have hT₃_idx : T₃.toSubgroup.index = 4 := by
        have hm := T₃.toSubgroup.index_mul_card
        change T₃.toSubgroup.index * Nat.card T₃ = Nat.card Cs at hm
        rw [hT₃_card, hCs_card12] at hm; omega
      have hn3_Cs_dvd : Nat.card (Sylow 3 Cs) ∣ 4 := hT₃_idx ▸ Sylow.card_dvd_index T₃
      have hn3_Cs_mod : Nat.card (Sylow 3 Cs) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 Cs
      have hn3_Cs_le : Nat.card (Sylow 3 Cs) ≤ 4 := Nat.le_of_dvd (by decide) hn3_Cs_dvd
      have hn3_Cs_eq1 : Nat.card (Sylow 3 Cs) = 1 := by
        have hcases : Nat.card (Sylow 3 Cs) = 1 ∨ Nat.card (Sylow 3 Cs) = 4 := by
          set c := Nat.card (Sylow 3 Cs); have hmod' : c % 3 = 1 := hn3_Cs_mod
          interval_cases c <;> omega
        rcases hcases with h1 | h4
        · exact h1
        · exfalso
          -- If `n_3(Cs) = 4`, then `Cs` has `4 * 2 = 8` elements of order 3 and `8` elements of order 6 (`16 > 12`)!
          let E3 : Finset Cs := Finset.univ.filter (fun u : Cs => orderOf u = 3)
          let E6 : Finset Cs := Finset.univ.filter (fun u : Cs => orderOf u = 6)
          have hdisj : Disjoint E3 E6 := Finset.disjoint_left.mpr fun u hu3 hu6 => by
            simp only [E3, E6, Finset.mem_filter, Finset.mem_univ, true_and] at hu3 hu6; omega
          have hE3_ge8 : 8 ≤ E3.card := by
            let f : (Σ Q : Sylow 3 Cs, {u : Q.toSubgroup // u.1 ≠ 1}) → E3 := fun ⟨Q, ⟨u, hu⟩⟩ =>
              ⟨u.1, by
                simp only [E3, Finset.mem_filter, Finset.mem_univ, true_and]
                have hQ3 : Nat.card Q = 3 := by
                  simpa [pow_one] using sylow_card_of_eq_pow_mul 3 1 4 (by decide) (by decide) (by decide) hCs_card12 Q
                have hdvd : orderOf u.1 ∣ 3 := by
                  have h := orderOf_dvd_card (x := u)
                  rw [← Nat.card_eq_fintype_card, hQ3] at h
                  rwa [← orderOf_injective Q.toSubgroup.subtype Subtype.val_injective u] at h
                have hne1 : orderOf u.1 ≠ 1 := fun h => hu (orderOf_eq_one_iff.mp h)
                have hpos : 0 < orderOf u.1 := orderOf_pos u.1
                have hle := Nat.le_of_dvd (by decide) hdvd
                set ou := orderOf u.1; interval_cases ou <;> omega⟩
            have hf_inj : Function.Injective f := by
              rintro ⟨Q₁, ⟨u₁, hu₁⟩⟩ ⟨Q₂, ⟨u₂, hu₂⟩⟩ heq
              have hv : u₁.1 = u₂.1 := congrArg Subtype.val heq
              have hQ12 : Q₁ = Q₂ := by
                have hQ₁3 : Nat.card Q₁ = 3 := by
                  simpa [pow_one] using sylow_card_of_eq_pow_mul 3 1 4 (by decide) (by decide) (by decide) hCs_card12 Q₁
                have hQ₂3 : Nat.card Q₂ = 3 := by
                  simpa [pow_one] using sylow_card_of_eq_pow_mul 3 1 4 (by decide) (by decide) (by decide) hCs_card12 Q₂
                have hu_ord : orderOf u₁.1 = 3 := by
                  have hdvd : orderOf u₁.1 ∣ 3 := by
                    have h := orderOf_dvd_card (x := u₁)
                    rw [← Nat.card_eq_fintype_card, hQ₁3] at h
                    rwa [← orderOf_injective Q₁.toSubgroup.subtype Subtype.val_injective u₁] at h
                  have hne1 : orderOf u₁.1 ≠ 1 := fun h => hu₁ (orderOf_eq_one_iff.mp h)
                  have hpos : 0 < orderOf u₁.1 := orderOf_pos u₁.1
                  have hle := Nat.le_of_dvd (by decide) hdvd
                  set ou := orderOf u₁.1; interval_cases ou <;> omega
                have h1 := subgroup_eq_of_le_of_card_eq (Subgroup.zpowers_le.mpr u₁.2) (by rw [Nat.card_zpowers, hu_ord, hQ₁3])
                have h2 := subgroup_eq_of_le_of_card_eq (Subgroup.zpowers_le.mpr (hv ▸ u₂.2)) (by rw [Nat.card_zpowers, hu_ord, hQ₂3])
                exact Sylow.ext (h1.symm.trans h2)
              subst hQ12
              exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hv)))
            have hcard_dom : Fintype.card (Σ Q : Sylow 3 Cs, {u : Q.toSubgroup // u.1 ≠ 1}) = 8 := by
              rw [Fintype.card_sigma]
              have hterm : ∀ Q : Sylow 3 Cs, Fintype.card {u : Q.toSubgroup // u.1 ≠ 1} = 2 := fun Q => by
                have hQ3 : Nat.card Q = 3 := by
                  simpa [pow_one] using sylow_card_of_eq_pow_mul 3 1 4 (by decide) (by decide) (by decide) hCs_card12 Q
                have hsum := Fintype.card_congr (Equiv.sumCompl (fun u : Q.toSubgroup => u.1 = 1))
                have h1 : Fintype.card {u : Q.toSubgroup // u.1 = 1} = 1 :=
                  Fintype.card_eq_one_iff.mpr ⟨⟨⟨1, Q.toSubgroup.one_mem⟩, rfl⟩, fun ⟨⟨a, _⟩, ha⟩ => Subtype.ext (Subtype.ext ha)⟩
                rw [Fintype.card_sum, h1] at hsum; have hQ3' : Fintype.card Q.toSubgroup = 3 := by rw [← Nat.card_eq_fintype_card]; exact hQ3
                rw [hQ3'] at hsum; change 1 + Fintype.card {u : Q.toSubgroup // u.1 ≠ 1} = 3 at hsum; omega
              simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, h4]
            have hle := Fintype.card_le_of_injective f hf_inj
            rw [hcard_dom, Fintype.card_coe] at hle; exact hle
          -- Multiplying `E3` by `⟨s, hs_in_Cs⟩` injects into `E6`!
          have hE3_le_E6 : E3.card ≤ E6.card := by
            let sC : Cs := ⟨s, hs_in_Cs⟩
            have hsC_ord : orderOf sC = 2 :=
              (orderOf_injective Cs.subtype Subtype.val_injective sC).symm ▸ hs_ord
            let g : E3 → E6 := fun u => ⟨sC * u.1, by
              simp only [E6, Finset.mem_filter, Finset.mem_univ, true_and]
              have hu3 : orderOf u.1 = 3 := (Finset.mem_filter.mp u.2).2
              have hcomm : Commute sC u.1 := Subtype.ext (Subgroup.mem_centralizer_iff.mp u.1.2 s (Set.mem_singleton s))
              have hcop : Nat.Coprime (orderOf sC) (orderOf u.1) := by rw [hsC_ord, hu3]; decide
              rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hsC_ord, hu3]⟩
            have hg_inj : Function.Injective g := fun a b h =>
              Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
            have hle := Fintype.card_le_of_injective g hg_inj
            simpa only [Fintype.card_coe] using hle
          have hle12 : (E3 ∪ E6).card ≤ 12 := by
            have h := Finset.card_le_univ (E3 ∪ E6)
            rwa [← Nat.card_eq_fintype_card, hCs_card12] at h
          rw [Finset.card_union_of_disjoint hdisj] at hle12
          omega
      -- Since `n_3(Cs) = 1`, `D'` is normal in `Cs`, so `Cs ≤ N_S(D')` and `P ≤ N_S(D')` -> `36 ∣ |N_S(D')|`!
      have hNT₃_top : Subgroup.normalizer (T₃ : Set Cs) = ⊤ :=
        Subgroup.index_eq_one.mp ((Sylow.card_eq_index_normalizer T₃).symm.trans hn3_Cs_eq1)
      have hCs_le_ND' : Cs ≤ Subgroup.normalizer (D' : Set S) := by
        intro g hg
        have hg' : (⟨g, hg⟩ : Cs) ∈ Subgroup.normalizer (T₃ : Set Cs) := hNT₃_top ▸ Subgroup.mem_top _
        rw [Subgroup.mem_normalizer_iff]
        intro x
        constructor
        · intro hx
          have hmem : (⟨g, hg⟩ : Cs) * ⟨x, hD'_le_Cs hx⟩ * (⟨g, hg⟩ : Cs)⁻¹ ∈ T₃.toSubgroup :=
            (Subgroup.mem_normalizer_iff.mp hg' ⟨x, hD'_le_Cs hx⟩).mp (hT₃_eq.symm ▸ hx)
          rw [hT₃_eq] at hmem; exact hmem
        · intro hx
          have hgx_Cs : g * x * g⁻¹ ∈ Cs := hD'_le_Cs hx
          have hx_Cs : x ∈ Cs := by
            have h := Cs.mul_mem (Cs.mul_mem (Cs.inv_mem hg) hgx_Cs) hg
            simpa [mul_assoc] using h
          have hmem : (⟨x, hx_Cs⟩ : Cs) ∈ T₃.toSubgroup :=
            (Subgroup.mem_normalizer_iff.mp hg' ⟨x, hx_Cs⟩).mpr (hT₃_eq.symm ▸ hx)
          rw [hT₃_eq] at hmem; exact hmem
      have hP_le_ND' : P.toSubgroup ≤ Subgroup.normalizer (D' : Set S) := by
        have hc := hP3_comm P
        have h1 : P.toSubgroup ≤ Subgroup.centralizer (D' : Set S) := fun g hg =>
          Subgroup.mem_centralizer_iff.mpr fun x hx => congrArg Subtype.val (hc.is_comm.comm ⟨x, hD'_le_P hx⟩ ⟨g, hg⟩)
        exact h1.trans (Subgroup.centralizer_le_normalizer _)
      have h12_dvd : 12 ∣ Nat.card (Subgroup.normalizer (D' : Set S)) :=
        hCs_card12 ▸ Subgroup.card_dvd_of_le hCs_le_ND'
      have h9_dvd : 9 ∣ Nat.card (Subgroup.normalizer (D' : Set S)) :=
        hP3_card P ▸ Subgroup.card_dvd_of_le hP_le_ND'
      have h36_dvd : 36 ∣ Nat.card (Subgroup.normalizer (D' : Set S)) := by
        have h := Nat.lcm_dvd h12_dvd h9_dvd
        simpa [show Nat.lcm 12 9 = 36 by decide] using h
      exact hND_no_inv D' P hD'_le_P hD'_card3 h36_dvd s hs_ord (hCs_le_ND' hs_in_Cs) s₀.2
    · -- `s` fixes no non-identity element of `P`, so `s` inverts every `x ∈ P`, hence `s ∈ N_S(D)`!
      push Not at hfix
      have hs_invert : ∀ x ∈ P.toSubgroup, s * x * s⁻¹ = x⁻¹ := by
        intro x hx
        have hsx_P : s * x * s⁻¹ ∈ P.toSubgroup := (Subgroup.mem_normalizer_iff.mp s₀.2 x).mp hx
        have hprod_P : x * (s * x * s⁻¹) ∈ P.toSubgroup := P.toSubgroup.mul_mem hx hsx_P
        have hcomm_xsx : (s * x * s⁻¹) * x = x * (s * x * s⁻¹) :=
          congrArg Subtype.val ((hP3_comm P).is_comm.comm ⟨s * x * s⁻¹, hsx_P⟩ ⟨x, hx⟩)
        have hprod_fix : s * (x * (s * x * s⁻¹)) * s⁻¹ = x * (s * x * s⁻¹) := by
          calc s * (x * (s * x * s⁻¹)) * s⁻¹
              = (s * x * s⁻¹) * (s * s * x * (s⁻¹ * s⁻¹)) := by group
            _ = (s * x * s⁻¹) * x := by rw [hs_inv, hs_sq]; group
            _ = x * (s * x * s⁻¹) := hcomm_xsx
        have hprod_eq1 : x * (s * x * s⁻¹) = 1 := by
          by_contra hne1
          exact hfix (x * (s * x * s⁻¹)) hprod_P hne1 hprod_fix
        exact eq_inv_of_mul_eq_one_right hprod_eq1
      have hs_in_ND : s ∈ ND := by
        rw [Subgroup.mem_normalizer_iff]
        intro x
        constructor
        · intro hx
          rw [hs_invert x hx.1]
          exact D.inv_mem hx
        · intro hx
          have hgx_P : s * x * s⁻¹ ∈ P.toSubgroup := hx.1
          have hx_P : x ∈ P.toSubgroup := (Subgroup.mem_normalizer_iff.mp s₀.2 x).mpr hgx_P
          rw [hs_invert x hx_P] at hx
          have := D.inv_mem hx
          simpa using this
      exact hND_no_inv D P inf_le_left hD_card3 (by rw [hND_eq36]) s hs_ord hs_in_ND s₀.2
  · -- Case 2: distinct Sylow 3-subgroups intersect trivially (`1 + 51 + 272 + 288 + 1 = 613 > 612`)!
    push Not at hinter
    -- Sylow 17-subgroups: `|Q| = 17`, `n_17 = 18`
    have hP17_card : ∀ Q : Sylow 17 S, Nat.card Q = 17 := fun Q => by
      simpa [pow_one] using sylow_card_of_eq_pow_mul 17 1 36 (by decide) (by decide) (by decide) hcard Q
    have hn17_eq18 : Nat.card (Sylow 17 S) = 18 := by
      have hge2 := two_le_card_sylow hnc (by decide : Nat.Prime 17) (by rw [hcard]; decide)
      let Q₀ : Sylow 17 S := Classical.arbitrary _
      have hQ₀_idx : Q₀.toSubgroup.index = 36 := by
        have hm := Q₀.toSubgroup.index_mul_card
        change Q₀.toSubgroup.index * Nat.card Q₀ = Nat.card S at hm
        rw [hP17_card Q₀, hcard] at hm; omega
      have hdvd : Nat.card (Sylow 17 S) ∣ 36 := hQ₀_idx ▸ Sylow.card_dvd_index Q₀
      have hmod : Nat.card (Sylow 17 S) ≡ 1 [MOD 17] := card_sylow_modEq_one 17 S
      have hle : Nat.card (Sylow 17 S) ≤ 36 := Nat.le_of_dvd (by decide) hdvd
      set c := Nat.card (Sylow 17 S); have hmod' : c % 17 = 1 := hmod
      interval_cases c <;> omega
    -- Pick an involution `t₀ : S`
    have h2_S : 2 ∣ Fintype.card S := by rw [← Nat.card_eq_fintype_card, hcard]; decide
    obtain ⟨t₀, ht₀_ord⟩ := exists_prime_orderOf_dvd_card 2 h2_S
    have hCt₀_card : Nat.card (Subgroup.centralizer ({t₀} : Set S)) = 12 := hcent_inv_12 t₀ ht₀_ord
    -- Partition elements by order: `{1}` (1), order 2 (≥ 51), order 3 or 9 (≥ 272), order 17 (≥ 288), order 6 (≥ 1)
    let A1 : Finset S := Finset.univ.filter (fun g : S => orderOf g = 1)
    let A2 : Finset S := Finset.univ.filter (fun g : S => orderOf g = 2)
    let A3 : Finset S := Finset.univ.filter (fun g : S => orderOf g = 3 ∨ orderOf g = 9)
    let A6 : Finset S := Finset.univ.filter (fun g : S => orderOf g = 6)
    let A17 : Finset S := Finset.univ.filter (fun g : S => orderOf g = 17)
    have hA1 : 1 ≤ A1.card := Finset.one_le_card.mpr ⟨1, by simp [A1]⟩
    -- `A2.card ≥ 51` (conjugacy class of `t₀` has size `|S : C(t₀)| = 51`)
    have hA2 : 51 ≤ A2.card := by
      let C := Subgroup.centralizer ({t₀} : Set S)
      have hC_idx : C.index = 51 := by
        have hm := C.index_mul_card; rw [hCt₀_card, hcard] at hm; omega
      let f : S ⧸ C → A2 := Quotient.lift (fun g : S => ⟨g * t₀ * g⁻¹, by
        simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show g * t₀ * g⁻¹ = (MulAut.conj g) t₀ from rfl, MulEquiv.orderOf_eq, ht₀_ord]⟩)
        (fun a b hab => by
          apply Subtype.ext
          have hmem : a⁻¹ * b ∈ C := QuotientGroup.leftRel_apply.mp hab
          have hcomm : t₀ * (a⁻¹ * b) = (a⁻¹ * b) * t₀ :=
            Subgroup.mem_centralizer_iff.mp hmem t₀ (Set.mem_singleton t₀)
          calc a * t₀ * a⁻¹ = a * (a⁻¹ * b * t₀ * (a⁻¹ * b)⁻¹) * a⁻¹ := by
                rw [← hcomm]; group
            _ = b * t₀ * b⁻¹ := by group)
      have hf_inj : Function.Injective f := by
        intro q₁ q₂ hq
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
        have heq : a * t₀ * a⁻¹ = b * t₀ * b⁻¹ := congrArg Subtype.val hq
        apply QuotientGroup.eq.mpr
        rw [Subgroup.mem_centralizer_iff]
        intro x hx; rw [Set.mem_singleton_iff.mp hx]
        calc t₀ * (a⁻¹ * b) = a⁻¹ * (a * t₀ * a⁻¹) * b := by group
          _ = a⁻¹ * (b * t₀ * b⁻¹) * b := by rw [heq]
          _ = (a⁻¹ * b) * t₀ := by group
      have hle := Fintype.card_le_of_injective f hf_inj
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hC_idx, Fintype.card_coe] at hle
      exact hle
    -- `A3.card ≥ 272` (`34 * 8` disjoint non-identity elements of Sylow 3-subgroups)
    have hA3 : 272 ≤ A3.card := by
      let f : (Σ P : Sylow 3 S, {u : P.toSubgroup // u.1 ≠ 1}) → A3 := fun ⟨P, ⟨u, hu⟩⟩ =>
        ⟨u.1, by
          simp only [A3, Finset.mem_filter, Finset.mem_univ, true_and]
          have hdvd : orderOf u.1 ∣ 9 := by
            have h := orderOf_dvd_card (x := u)
            rw [← Nat.card_eq_fintype_card, hP3_card P] at h
            rwa [← orderOf_injective P.toSubgroup.subtype Subtype.val_injective u] at h
          have hne1 : orderOf u.1 ≠ 1 := fun h => hu (orderOf_eq_one_iff.mp h)
          have hpos : 0 < orderOf u.1 := orderOf_pos u.1
          have hle := Nat.le_of_dvd (by decide) hdvd
          set ou := orderOf u.1; interval_cases ou <;> omega⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨P₁, ⟨u₁, hu₁⟩⟩ ⟨P₂, ⟨u₂, hu₂⟩⟩ heq
        have hv : u₁.1 = u₂.1 := congrArg Subtype.val heq
        have hP12 : P₁ = P₂ := by
          by_contra hne
          have hbot := hinter P₁ P₂ hne
          have hmem : u₁.1 ∈ (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup S) := ⟨u₁.2, hv ▸ u₂.2⟩
          rw [hbot] at hmem
          exact hu₁ hmem
        subst hP12
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hv)))
      have hcard_dom : Fintype.card (Σ P : Sylow 3 S, {u : P.toSubgroup // u.1 ≠ 1}) = 272 := by
        rw [Fintype.card_sigma]
        have hterm : ∀ P : Sylow 3 S, Fintype.card {u : P.toSubgroup // u.1 ≠ 1} = 8 := fun P => by
          have hsum := Fintype.card_congr (Equiv.sumCompl (fun u : P.toSubgroup => u.1 = 1))
          have h1 : Fintype.card {u : P.toSubgroup // u.1 = 1} = 1 :=
            Fintype.card_eq_one_iff.mpr ⟨⟨⟨1, P.toSubgroup.one_mem⟩, rfl⟩, fun ⟨⟨a, _⟩, ha⟩ => Subtype.ext (Subtype.ext ha)⟩
          rw [Fintype.card_sum, h1] at hsum; have hP3' : Fintype.card P.toSubgroup = 9 := by rw [← Nat.card_eq_fintype_card]; exact hP3_card P
          rw [hP3'] at hsum; change 1 + Fintype.card {u : P.toSubgroup // u.1 ≠ 1} = 9 at hsum; omega
        simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hn3_eq34]
      have hle := Fintype.card_le_of_injective f hf_inj
      rw [hcard_dom, Fintype.card_coe] at hle; exact hle
    -- `A17.card ≥ 288` (`18 * 16` disjoint non-identity elements of Sylow 17-subgroups)
    have hA17 : 288 ≤ A17.card := by
      let f : (Σ Q : Sylow 17 S, {u : Q.toSubgroup // u.1 ≠ 1}) → A17 := fun ⟨Q, ⟨u, hu⟩⟩ =>
        ⟨u.1, by
          simp only [A17, Finset.mem_filter, Finset.mem_univ, true_and]
          have hdvd : orderOf u.1 ∣ 17 := by
            have h := orderOf_dvd_card (x := u)
            rw [← Nat.card_eq_fintype_card, hP17_card Q] at h
            rwa [← orderOf_injective Q.toSubgroup.subtype Subtype.val_injective u] at h
          have hne1 : orderOf u.1 ≠ 1 := fun h => hu (orderOf_eq_one_iff.mp h)
          have hpos : 0 < orderOf u.1 := orderOf_pos u.1
          have hle := Nat.le_of_dvd (by decide) hdvd
          set ou := orderOf u.1; interval_cases ou <;> omega⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨Q₁, ⟨u₁, hu₁⟩⟩ ⟨Q₂, ⟨u₂, hu₂⟩⟩ heq
        have hv : u₁.1 = u₂.1 := congrArg Subtype.val heq
        have hQ12 : Q₁ = Q₂ := by
          have hu_ord : orderOf u₁.1 = 17 := by
            have hdvd : orderOf u₁.1 ∣ 17 := by
              have h := orderOf_dvd_card (x := u₁)
              rw [← Nat.card_eq_fintype_card, hP17_card Q₁] at h
              rwa [← orderOf_injective Q₁.toSubgroup.subtype Subtype.val_injective u₁] at h
            have hne1 : orderOf u₁.1 ≠ 1 := fun h => hu₁ (orderOf_eq_one_iff.mp h)
            have hpos : 0 < orderOf u₁.1 := orderOf_pos u₁.1
            have hle := Nat.le_of_dvd (by decide) hdvd
            set ou := orderOf u₁.1; interval_cases ou <;> omega
          have h1 := subgroup_eq_of_le_of_card_eq (Subgroup.zpowers_le.mpr u₁.2) (by rw [Nat.card_zpowers, hu_ord, hP17_card Q₁])
          have h2 := subgroup_eq_of_le_of_card_eq (Subgroup.zpowers_le.mpr (hv ▸ u₂.2)) (by rw [Nat.card_zpowers, hu_ord, hP17_card Q₂])
          exact Sylow.ext (h1.symm.trans h2)
        subst hQ12
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hv)))
      have hcard_dom : Fintype.card (Σ Q : Sylow 17 S, {u : Q.toSubgroup // u.1 ≠ 1}) = 288 := by
        rw [Fintype.card_sigma]
        have hterm : ∀ Q : Sylow 17 S, Fintype.card {u : Q.toSubgroup // u.1 ≠ 1} = 16 := fun Q => by
          have hsum := Fintype.card_congr (Equiv.sumCompl (fun u : Q.toSubgroup => u.1 = 1))
          have h1 : Fintype.card {u : Q.toSubgroup // u.1 = 1} = 1 :=
            Fintype.card_eq_one_iff.mpr ⟨⟨⟨1, Q.toSubgroup.one_mem⟩, rfl⟩, fun ⟨⟨a, _⟩, ha⟩ => Subtype.ext (Subtype.ext ha)⟩
          rw [Fintype.card_sum, h1] at hsum; have hP17' : Fintype.card Q.toSubgroup = 17 := by rw [← Nat.card_eq_fintype_card]; exact hP17_card Q
          rw [hP17'] at hsum; change 1 + Fintype.card {u : Q.toSubgroup // u.1 ≠ 1} = 17 at hsum; omega
        simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hn17_eq18]
      have hle := Fintype.card_le_of_injective f hf_inj
      rw [hcard_dom, Fintype.card_coe] at hle; exact hle
    -- `A6.card ≥ 1` (pick element of order 3 in `C(t₀)`)
    have hA6 : 1 ≤ A6.card := by
      let C := Subgroup.centralizer ({t₀} : Set S)
      let _ : Fintype C := Fintype.ofFinite C
      have h3_C : 3 ∣ Fintype.card C := by rw [← Nat.card_eq_fintype_card, hCt₀_card]; decide
      obtain ⟨x₀, hx₀_ord⟩ := exists_prime_orderOf_dvd_card 3 h3_C
      have hx_ord : orderOf x₀.1 = 3 := (orderOf_injective C.subtype Subtype.val_injective x₀).trans hx₀_ord
      have hcomm : Commute t₀ x₀.1 := Subgroup.mem_centralizer_iff.mp x₀.2 t₀ (Set.mem_singleton t₀)
      have hcop : Nat.Coprime (orderOf t₀) (orderOf x₀.1) := by rw [ht₀_ord, hx_ord]; decide
      refine Finset.one_le_card.mpr ⟨t₀ * x₀.1, ?_⟩
      simp only [A6, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, ht₀_ord, hx_ord]
    -- Disjoint union has card `≥ 1 + 51 + 272 + 1 + 288 = 613 > 612`!
    have hdisj12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun g h1 h2 => by
      simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hdisj12_3 : Disjoint (A1 ∪ A2) A3 := Finset.disjoint_left.mpr fun g h1 h2 => by
      simp only [A1, A2, A3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hdisj123_6 : Disjoint (A1 ∪ A2 ∪ A3) A6 := Finset.disjoint_left.mpr fun g h1 h2 => by
      simp only [A1, A2, A3, A6, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hdisj1236_17 : Disjoint (A1 ∪ A2 ∪ A3 ∪ A6) A17 := Finset.disjoint_left.mpr fun g h1 h2 => by
      simp only [A1, A2, A3, A6, A17, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hle612 : (A1 ∪ A2 ∪ A3 ∪ A6 ∪ A17).card ≤ 612 := by
      have h := Finset.card_le_univ (A1 ∪ A2 ∪ A3 ∪ A6 ∪ A17)
      rwa [← Nat.card_eq_fintype_card, hcard] at h
    rw [Finset.card_union_of_disjoint hdisj1236_17, Finset.card_union_of_disjoint hdisj123_6,
        Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12] at hle612
    omega


lemma not_dvd_half_fact_of_prime_gt (p m : ℕ) (hp : p.Prime) (hgt : m < p) :
    ¬ 2 * (p ^ 1 * m) ∣ m.factorial := by
  intro h
  have hp_dvd : p ∣ m.factorial := dvd_trans ⟨2 * m, by ring⟩ h
  have hle : p ≤ m := (hp.dvd_factorial).mp hp_dvd
  omega

theorem no_simple_between_504_and_660 (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (hBF : ∀ t₀ : S, orderOf t₀ = 2 →
      ∃ H : Subgroup S, H ≠ ⊤ ∧
        H.index ≤ Nat.card (Subgroup.centralizer ({t₀} : Set S)) ^ 2 ∧
        2 * Nat.card S ∣ H.index.factorial)
    (hdvd4 : 4 ∣ Nat.card S) (hgt504 : 504 < Nat.card S) (hlt660 : Nat.card S < 660) : False := by
  obtain ⟨q, hq⟩ := hdvd4
  have hq_gt : 126 < q := by omega
  have hq_lt : q < 165 := by omega
  by_cases hq_mid : q < 146
  · interval_cases q
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 127 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_prime_pow hnc 2 9 (by decide) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 43 1 12 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_prime_mul_self_norm hnc 13 40 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 131 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
    · exact not_simple_card_528 hnc (by omega)
    · exact not_card_eq_pow_mul_unique_sylow hnc 19 1 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 67 1 8 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_simple_card_540 hnc (by omega)
    · exact not_card_eq_pow_mul_unique_sylow hnc 17 1 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 137 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_prime_mul_self_norm hnc 23 24 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 139 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
    · exact not_simple_card_560 hnc (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 47 1 12 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 71 1 8 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_unique_sylow hnc 13 1 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_simple_card_576 hnc (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 29 1 20 (by decide) (by decide) (by decide) (not_dvd_half_fact_of_prime_gt 29 20 (by decide) (by decide)) (by omega)
  · have hq_ge : 146 ≤ q := by omega
    interval_cases q
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 73 1 8 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 7 2 12 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 37 1 16 (by decide) (by decide) (by decide) (not_dvd_half_fact_of_prime_gt 37 16 (by decide) (by decide)) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 149 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
    · exact not_simple_card_600 hnc (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 151 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_unique_sylow hnc 19 1 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_simple_card_612 hnc hBF (by omega)
    · exact not_card_eq_prime_mul_self_norm hnc 11 56 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 31 1 20 (by decide) (by decide) (by decide) (not_dvd_half_fact_of_prime_gt 31 20 (by decide) (by decide)) (by omega)
    · exact not_card_eq_pow_mul_unique_sylow hnc 13 1 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 157 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 79 1 8 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 53 1 12 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 2 7 5 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_unique_sylow hnc 23 1 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 3 4 8 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 163 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
    · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 41 1 16 (by decide) (by decide) (by decide) (not_dvd_half_fact_of_prime_gt 41 16 (by decide) (by decide)) (by omega)

end OMA.EvenSimple508To656

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro hBF S _ _ _ hnc hdvd4 hgt504 hlt660
  exact OMA.EvenSimple508To656.no_simple_between_504_and_660 S hnc (hBF S hnc) hdvd4 hgt504 hlt660
